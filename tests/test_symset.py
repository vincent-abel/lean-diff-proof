"""Tests for the symbolic set library: concrete evaluations, and existence and axiom audit of the laws."""

from __future__ import annotations

import random
import unittest

from lean_diff_proof.runner import VerificationReport, run_lean_verification

HEADER = "import DiffProve.SymSet\nopen DiffProve\n"

# Binders, set type, element type and namespace of the theorems of each representation.
INSTANCES = {
    "nat": ("", "NatSet", "Nat", "NatSet"),
    "bounded": ("{b : Nat}", "BoundedSet b", "Fin b", "BoundedSet"),
    "cofin": ("{α : Type} [DecidableEq α] [Fresh α]", "FinCofin α", "α", "FinCofin"),
    "enum": ("{α : Type} [DecidableEq α] [Enumerable α]", "EnumSet α", "α", "EnumSet"),
    "cube": (
        "{σ τ α β : Type} [SymSet σ α] [SymSet τ β]",
        "CubeSet σ τ",
        "α × β",
        "CubeSet",
    ),
    "prefix": ("", "PrefixSet", "List Char", "SymSet"),
    "literals": ("", "LitSet", "Nat → Bool", "SymSet"),
    # The interface itself, over an arbitrary instance.
    "interface": ("{σ α : Type} [SymSet σ α]", "σ", "α", "SymSet"),
    "record": (
        "{σ α β : Type} [SymSet σ α] [RecordTuple β α]",
        "RecordSet σ β",
        "β",
        "SymSet",
    ),
}

# Law name -> (explicit binders, statement, arguments). `N` is the namespace, `S` and `E` the types.
LAWS = {
    "contains_iff": ("(s : S) (a : E)", "N.contains s a = true ↔ N.mem s a", "s a"),
    "mem_empty": ("(a : E)", "¬ N.mem (N.empty : S) a", "a"),
    "mem_univ": ("(a : E)", "N.mem (N.univ : S) a", "a"),
    "mem_inter": ("(s t : S) (a : E)", "N.mem (N.inter s t) a ↔ N.mem s a ∧ N.mem t a", "s t a"),
    "mem_union": ("(s t : S) (a : E)", "N.mem (N.union s t) a ↔ N.mem s a ∨ N.mem t a", "s t a"),
    "mem_compl": ("(s : S) (a : E)", "N.mem (N.compl s) a ↔ ¬ N.mem s a", "s a"),
    "mem_diff": ("(s t : S) (a : E)", "N.mem (N.diff s t) a ↔ N.mem s a ∧ ¬ N.mem t a", "s t a"),
    "isEmpty_iff": ("(s : S)", "N.isEmpty s = true ↔ ∀ a : E, ¬ N.mem s a", "s"),
    "choose_mem": ("(s : S) (a : E) (h : N.choose s = some a)", "N.mem s a", "s a h"),
    "choose_none_iff": ("(s : S)", "N.choose s = none ↔ N.isEmpty s = true", "s"),
}

OTHER_LAWS = {
    "isEmpty_false_iff": (
        "{σ α : Type} [SymSet σ α] (s : σ) : SymSet.isEmpty s = false ↔ ∃ a, SymSet.mem s a",
        "SymSet.isEmpty_false_iff s",
    ),
    "subset_iff": (
        "{σ α : Type} [SymSet σ α] (s t : σ) :"
        " SymSet.subset s t = true ↔ ∀ a, SymSet.mem s a → SymSet.mem t a",
        "SymSet.subset_iff s t",
    ),
    "nat_range": (
        "(lo hi n : Nat) : (NatSet.range lo hi).mem n ↔ lo ≤ n ∧ n ≤ hi",
        "NatSet.mem_range lo hi n",
    ),
    "nat_at_least": ("(lo n : Nat) : (NatSet.atLeast lo).mem n ↔ lo ≤ n", "NatSet.mem_atLeast lo n"),
    "nat_singleton": ("(m n : Nat) : (NatSet.singleton m).mem n ↔ n = m", "NatSet.mem_singleton m n"),
    "nat_of_ranges": (
        "(l : List (Nat × Nat)) (n : Nat) :"
        " (NatSet.ofRanges l).mem n ↔ ∃ r ∈ l, r.1 ≤ n ∧ n ≤ r.2",
        "NatSet.mem_ofRanges l n",
    ),
    "nat_unique": (
        "(s t : NatSet) (h : ∀ n, s.mem n ↔ t.mem n) : s = t",
        "NatSet.ext_mem s t h",
    ),
    "nat_smallest": (
        "(s : NatSet) (m n : Nat) (h : s.choose = some m) (hn : s.mem n) : m ≤ n",
        "NatSet.choose_le s m n h hn",
    ),
    "bounded_range": (
        "{b : Nat} (lo hi : Nat) (n : Fin b) :"
        " (BoundedSet.range lo hi).mem n ↔ lo ≤ n.val ∧ n.val ≤ hi",
        "BoundedSet.mem_range lo hi n",
    ),
    "bounded_singleton": (
        "{b : Nat} (m n : Fin b) : (BoundedSet.singleton m).mem n ↔ n = m",
        "BoundedSet.mem_singleton m n",
    ),
    "bounded_of_ranges": (
        "{b : Nat} (l : List (Nat × Nat)) (n : Fin b) :"
        " (BoundedSet.ofRanges l).mem n ↔ ∃ r ∈ l, r.1 ≤ n.val ∧ n.val ≤ r.2",
        "BoundedSet.mem_ofRanges l n",
    ),
    "bounded_unique": (
        "{b : Nat} (s t : BoundedSet b) (h : ∀ n, s.mem n ↔ t.mem n) : s = t",
        "BoundedSet.ext_mem s t h",
    ),
    "fresh_spec": (
        "{α : Type} [Fresh α] (xs : List α) : Fresh.fresh xs ∉ xs",
        "Fresh.fresh_not_mem xs",
    ),
    "fresh_string": (
        "(xs : List String) : Fresh.fresh xs ∉ xs",
        "Fresh.fresh_not_mem xs",
    ),
    "fresh_nat": ("(xs : List Nat) : Fresh.fresh xs ∉ xs", "Fresh.fresh_not_mem xs"),
    "fresh_chars": (
        "(xs : List (List Char)) : Fresh.fresh xs ∉ xs",
        "Fresh.fresh_not_mem xs",
    ),
    "prefix_exact": (
        "(n s : List Char) : (PrefixSet.exact n).mem s ↔ s = n",
        "PrefixSet.mem_exact n s",
    ),
    "prefix_of_prefix": (
        "(p s : List Char) : (PrefixSet.ofPrefix p).mem s ↔ p.isPrefixOf s = true",
        "PrefixSet.mem_ofPrefix p s",
    ),
    "literal_holds": ("(i : Nat) (v : Nat → Bool) : (LitSet.holds i).mem v ↔ v i = true", "LitSet.mem_holds i v"),
    "cofin_singleton": (
        "{α : Type} (a b : α) : (FinCofin.singleton a).mem b ↔ b = a",
        "FinCofin.mem_singleton a b",
    ),
    "enum_of_pred": (
        "{α : Type} [DecidableEq α] [Enumerable α] (p : α → Bool) (a : α) :"
        " (EnumSet.ofPred p).mem a ↔ p a = true",
        "EnumSet.mem_ofPred p a",
    ),
    "enum_of_list": (
        "{α : Type} [DecidableEq α] [Enumerable α] (xs : List α) (a : α) :"
        " (EnumSet.ofList xs).mem a ↔ a ∈ xs",
        "EnumSet.mem_ofList xs a",
    ),
    "cube_components": (
        "{σ τ α β : Type} [SymSet σ α] [SymSet τ β] (s : σ) (t : τ) (p : α × β) :"
        " (CubeSet.cube s t).mem p ↔ SymSet.mem s p.1 ∧ SymSet.mem t p.2",
        "CubeSet.mem_cube s t p",
    ),
    "record_box": (
        "(a : BoundedSet 4294967296) (i : FinCofin String) (g : EnumSet (Fin 64)) (s : NatSet)"
        " (f : SymSetExample.Flow) : SymSet.mem (SymSetExample.box a i g s) f ↔"
        " a.mem f.addr ∧ i.mem f.iface ∧ g.mem f.flags ∧ s.mem f.size",
        "SymSetExample.mem_box a i g s f",
    ),
    "partition_disjoint": (
        "{σ α β : Type} [SymSet σ α] (gs : List (σ × β)) (d : β) : (SymSet.partition gs d).Pairwise"
        " fun p q => ∀ a, ¬ (SymSet.mem p.1 a ∧ SymSet.mem q.1 a)",
        "SymSet.partition_disjoint gs d",
    ),
    "partition_cover": (
        "{σ α β : Type} [SymSet σ α] (gs : List (σ × β)) (d : β) (a : α) :"
        " ∃ p ∈ SymSet.partition gs d, SymSet.mem p.1 a",
        "SymSet.partition_cover gs d a",
    ),
    "partition_label": (
        "{σ α β : Type} [SymSet σ α] (gs : List (σ × β)) (d : β) (p : σ × β)"
        " (hp : p ∈ SymSet.partition gs d) (a : α) (ha : SymSet.mem p.1 a) :"
        " p.2 = SymSet.firstMatch gs d a",
        "SymSet.partition_label gs d p hp a ha",
    ),
    "partition_nonempty": (
        "{σ α β : Type} [SymSet σ α] (gs : List (σ × β)) (d : β) (p : σ × β)"
        " (hp : p ∈ SymSet.partition gs d) : ∃ a, SymSet.mem p.1 a",
        "SymSet.partition_nonempty gs d p hp",
    ),
    "partition_correct": (
        "{σ α β : Type} [SymSet σ α] (gs : List (σ × β)) (d : β) :"
        " ((SymSet.partition gs d).Pairwise fun p q => ∀ a, ¬ (SymSet.mem p.1 a ∧ SymSet.mem q.1 a))"
        " ∧ (∀ a : α, ∃ p ∈ SymSet.partition gs d, SymSet.mem p.1 a)"
        " ∧ (∀ p ∈ SymSet.partition gs d, ∀ a : α, SymSet.mem p.1 a →"
        " p.2 = SymSet.firstMatch gs d a)",
        "SymSet.partition_correct gs d",
    ),
}


def intervals(*items: tuple[int, int | None]) -> str:
    """A Lean list of intervals; `None` is the absence of an upper end."""
    parts = [f"⟨{lo}, {'none' if hi is None else f'some {hi}'}⟩" for lo, hi in items]
    return f"([{', '.join(parts)}] : List Interval)"


def ranges(items: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({lo}, {hi})" for lo, hi in items) + "]"


def runs(numbers: set[int], top: int) -> list[tuple[int, int | None]]:
    """Maximal runs of consecutive numbers; a run that reaches `top` has no upper end."""
    out: list[tuple[int, int | None]] = []
    for n in range(top + 1):
        if n in numbers and n - 1 not in numbers:
            out.append((n, n))
        elif n in numbers:
            out[-1] = (out[-1][0], n)
    if out and out[-1][1] == top:
        out[-1] = (out[-1][0], None)
    return out


class SymSetTestCase(unittest.TestCase):
    def verify(self, source: str, names: list[str]) -> VerificationReport:
        return run_lean_verification("symset", source, [(n, "Library", n) for n in names])

    def assert_proved(self, source: str, names: list[str]) -> None:
        report = self.verify(source, names)
        failed = {o.name: o.error_detail for o in report.obligations if not o.passed}
        self.assertEqual(failed, {}, report.raw_output)
        self.assertTrue(report.passed, report.raw_output)

    def check(self, facts: dict[str, str], prelude: str = "") -> None:
        """Each fact must be proved by evaluation."""
        body = "".join(f"theorem {name} : {fact} := by decide\n" for name, fact in facts.items())
        self.assert_proved(HEADER + prelude + body, list(facts))


class TestNatSet(SymSetTestCase):
    def test_construction_is_normalized(self) -> None:
        self.check({
            "empty_range": "(NatSet.range 5 4).intervals = []",
            "one_number": f"(NatSet.singleton 7).intervals = {intervals((7, 7))}",
            "adjacent": f"(NatSet.ofRanges [(1, 3), (4, 6)]).intervals = {intervals((1, 6))}",
            "gap_of_one": f"(NatSet.ofRanges [(1, 3), (5, 6)]).intervals = {intervals((1, 3), (5, 6))}",
            "overlapping": f"(NatSet.ofRanges [(4, 9), (1, 5)]).intervals = {intervals((1, 9))}",
            "nested": f"(NatSet.ofRanges [(1, 9), (3, 4)]).intervals = {intervals((1, 9))}",
            "order_is_irrelevant": "NatSet.ofRanges [(8, 9), (1, 2)] = NatSet.ofRanges [(1, 2), (8, 9)]",
        })

    def test_operations(self) -> None:
        a, b = "(NatSet.ofRanges [(0, 3), (10, 20)])", "(NatSet.ofRanges [(2, 12), (20, 30)])"
        self.check({
            "inter": f"({a}.inter {b}).intervals = {intervals((2, 3), (10, 12), (20, 20))}",
            "union": f"({a}.union {b}).intervals = {intervals((0, 30))}",
            "diff": f"({a}.diff {b}).intervals = {intervals((0, 1), (13, 19))}",
            "compl": f"{a}.compl.intervals = {intervals((4, 9), (21, None))}",
            "compl_twice": f"{a}.compl.compl = {a}",
            "compl_empty": "NatSet.empty.compl = NatSet.univ",
            "compl_univ": "NatSet.univ.compl = NatSet.empty",
            "unbounded": "((NatSet.atLeast 5).inter (NatSet.atLeast 9)) = NatSet.atLeast 9",
            "unbounded_union": "((NatSet.atLeast 5).union (NatSet.range 2 4)) = NatSet.atLeast 2",
            "not_empty": f"{a}.isEmpty = false",
            "is_empty": f"({a}.diff {a}).isEmpty = true",
            "choose": f"({a}.diff {b}).choose = some 0",
            "choose_unbounded": "(NatSet.range 0 99).compl.choose = some 100",
            "choose_empty": "NatSet.empty.choose = none",
            "contains_ends": f"({a}.contains 10 && {a}.contains 20 && !{a}.contains 21) = true",
            "subset": f"SymSet.subset ({a}.inter {b}) {a} = true",
            "not_subset": f"SymSet.subset {a} {b} = false",
        })

    def test_against_explicit_sets(self) -> None:
        rng = random.Random(20)
        top = 30    # every number from `top` on has the same membership as `top`
        facts = {}
        for i in range(12):
            descriptions, sets = [], []
            for _ in range(2):
                spans = [(lo, lo + rng.randint(0, 5)) for lo in rng.choices(range(20), k=rng.randint(0, 4))]
                descriptions.append(f"(NatSet.ofRanges {ranges(spans)})")
                sets.append({n for lo, hi in spans for n in range(lo, hi + 1)})
            (s, t), (x, y), full = descriptions, sets, set(range(top + 1))
            expected = {
                f"{s}.inter {t}": x & y,
                f"{s}.union {t}": x | y,
                f"{s}.diff {t}": x - y,
                f"{s}.compl": full - x,
                f"({s}.compl).inter ({t}.compl)": full - x - y,
                f"({s}.compl).diff {t}": full - x - y,
                f"({s}.compl).union {t}": (full - x) | y,
            }
            for j, (term, numbers) in enumerate(expected.items()):
                facts[f"case_{i}_{j}"] = f"({term}).intervals = {intervals(*runs(numbers, top))}"
        self.check(facts)

    def test_wrong_result_is_rejected(self) -> None:
        source = HEADER + (
            "theorem wrong : ((NatSet.range 1 5).inter (NatSet.range 5 9)).isEmpty = true := by decide\n"
        )
        self.assertFalse(self.verify(source, ["wrong"]).passed)


class TestBoundedSet(SymSetTestCase):
    def test_addresses_and_ports(self) -> None:
        self.check(
            {
                "full_addresses": f"addrs.set.intervals = {intervals((0, 4294967295))}",
                "compl_addresses": "addrs.compl.isEmpty = true",
                "compl_low": f"low.compl.set.intervals = {intervals((1024, 65535))}",
                "clipped": "(BoundedSet.range 60000 70000 : BoundedSet 65536).set.intervals = "
                + intervals((60000, 65535)),
                "only_zero": "(BoundedSet.range 1 65535 : BoundedSet 65536).compl.choose = some 0",
                "only_max": "(BoundedSet.range 0 65534 : BoundedSet 65536).compl.choose = some 65535",
                "contains_max": "(low.contains 65535 = false) ∧ (low.compl.contains 65535 = true)",
                "adjacent_cover": "low.union low.compl = BoundedSet.univ",
                "disjoint": "low.inter low.compl = BoundedSet.empty",
                "diff": "(low.diff (BoundedSet.singleton 22)).set.intervals = "
                + intervals((0, 21), (23, 1023)),
                "of_ranges": "(BoundedSet.ofRanges [(80, 80), (81, 90), (443, 443)]"
                f" : BoundedSet 65536).set.intervals = {intervals((80, 90), (443, 443))}",
                "bound_zero": "(BoundedSet.univ : BoundedSet 0).isEmpty = true",
            },
            prelude=(
                "def addrs : BoundedSet 4294967296 := BoundedSet.univ\n"
                "def low : BoundedSet 65536 := BoundedSet.range 0 1023\n"
            ),
        )


class TestFinCofin(SymSetTestCase):
    def test_strings(self) -> None:
        self.check(
            {
                "fin_fin": 'ab.inter bc = .fin ["b"]',
                "fin_cofin": 'ab.diff bc = .fin ["a"]',
                "cofin_fin": 'ab.compl.inter bc = .fin ["c"]',
                "cofin_cofin": 'ab.compl.inter bc.compl = .cofin ["a", "b", "c"]',
                "union_contains": '((ab.union bc).contains "c" && !(ab.union bc).contains "d") = true',
                "cofin_union": 'ab.compl.union bc = .cofin ["a"]',
                "compl_univ": "(FinCofin.univ : FinCofin String).compl.isEmpty = true",
                "compl_not_empty": "ab.compl.isEmpty = false",
                "choose_fin": 'ab.choose = some "a"',
                "choose_empty": "(ab.inter ab.compl).choose = none",
                "choose_cofin": '(FinCofin.cofin ["x0", "eth0", "x1"]).choose = some "x2"',
                "choose_nat": "(FinCofin.cofin [1, 0, 3]).choose = some 2",
                "choose_chars": "(FinCofin.cofin [['x', '0']]).choose = some ['x', '1']",
            },
            prelude=(
                'def ab : FinCofin String := .fin ["a", "b"]\n'
                'def bc : FinCofin String := .fin ["b", "c"]\n'
            ),
        )


class TestPrefixSet(SymSetTestCase):
    def test_names_and_wildcards(self) -> None:
        self.check(
            {
                "prefix_holds": 'eth.contains "eth".toList && eth.contains "eth10".toList && !eth.contains "et".toList',
                "exact_holds": 'eth0.contains "eth0".toList && !eth0.contains "eth01".toList',
                "diff": '(SymSet.diff eth eth0 : PrefixSet).contains "eth1".toList && '
                '!(SymSet.diff eth eth0 : PrefixSet).contains "eth0".toList',
                "inside": "SymSet.isEmpty (SymSet.diff eth0 eth : PrefixSet)",
                "nested_prefixes": 'SymSet.isEmpty (SymSet.diff (PrefixSet.ofPrefix "eth1".toList) eth : PrefixSet)',
                "union_contains": '(SymSet.union eth lo : PrefixSet).contains "lo".toList',
                "empty_name": '(SymSet.compl eth : PrefixSet).contains [] && !eth.contains []',
                "choose_after_prefix": 'SymSet.choose (SymSet.diff eth eth0 : PrefixSet) = some "eth1".toList',
                "choose_exact": "SymSet.choose eth0 = some \"eth0\".toList",
                "choose_other": 'SymSet.choose (SymSet.compl (SymSet.union eth lo) : PrefixSet) = some "x0".toList',
                "choose_empty": "SymSet.choose (SymSet.diff eth0 eth : PrefixSet) = none",
            },
            prelude=(
                'def eth : PrefixSet := PrefixSet.ofPrefix "eth".toList\n'
                'def eth0 : PrefixSet := PrefixSet.exact "eth0".toList\n'
                'def lo : PrefixSet := PrefixSet.exact "lo".toList\n'
            ),
        )


class TestLitSet(SymSetTestCase):
    def test_unknown_booleans(self) -> None:
        self.check(
            {
                "contradiction": "SymSet.isEmpty (SymSet.inter (LitSet.holds 1) (SymSet.compl (LitSet.holds 1)) : LitSet)",
                "excluded_middle": "SymSet.isEmpty (SymSet.compl (SymSet.union (LitSet.holds 1) (SymSet.compl (LitSet.holds 1)))"
                " : LitSet)",
                "choose": "((SymSet.diff (LitSet.holds 1) (LitSet.holds 2) : LitSet).choose.map fun v => (v 1, v 2))"
                " = some (true, false)",
                "two_unknowns": "!SymSet.isEmpty (SymSet.diff (LitSet.holds 1) (LitSet.holds 2) : LitSet)",
            }
        )


class TestEnumSet(SymSetTestCase):
    def test_flags_bool_and_custom_enum(self) -> None:
        self.check(
            {
                "bool_compl": "(EnumSet.ofList [true]).compl = EnumSet.ofList [false]",
                "bool_univ": "(EnumSet.ofList [true, false]) = EnumSet.univ",
                "bool_choose": "(EnumSet.ofList [true]).choose = some true",
                "enum_union": "(EnumSet.ofList [Color.red]).union (EnumSet.ofList [Color.blue])"
                " = (EnumSet.ofList [Color.green]).compl",
                "enum_choose_none": "(EnumSet.empty : EnumSet Color).choose = none",
                "syn_choose": "syn.choose = some 2",
                "syn_inter": "(syn.inter ack).choose = some 18",
                "syn_diff": "((syn.diff ack).contains 2 && !(syn.diff ack).contains 18) = true",
                "max_flag": "(syn.contains 63 && !syn.compl.contains 63 && syn.compl.contains 0) = true",
                "flags_cover": "syn.union syn.compl = EnumSet.univ",
                "flags_empty": "(syn.inter syn.compl).isEmpty = true",
            },
            prelude=(
                "inductive Color where | red | green | blue deriving DecidableEq\n"
                "instance : Enumerable Color where\n"
                "  elems := [.red, .green, .blue]\n"
                "  nodup := by decide\n"
                "  complete a := by cases a <;> decide\n"
                "def syn : EnumSet (Fin 64) := EnumSet.ofPred fun f => f.val &&& 2 == 2\n"
                "def ack : EnumSet (Fin 64) := EnumSet.ofPred fun f => f.val &&& 16 == 16\n"
            ),
        )


class TestCubeSet(SymSetTestCase):
    def test_pairs(self) -> None:
        self.check(
            {
                "corner": "(square.diff quarter).contains (9, 9) = true",
                "removed": "(square.diff quarter).contains (2, 2) = false",
                "two_cubes": "(square.diff quarter).cubes.length = 2",
                "unrelated_cube_is_whole": "quarter.diff far = quarter",
                "compl_outside": "(square.compl.contains (0, 10) && square.compl.contains (10, 0)) = true",
                "compl_twice": "(square.compl.compl.diff square).isEmpty = true",
                "subset": "SymSet.subset quarter square = true",
                "not_subset": "SymSet.subset square quarter = false",
                "counterexample": "(square.diff quarter).choose = some (5, 0)",
                "union": "((quarter.union far).contains (20, 20) && (quarter.union far).contains (4, 4)"
                " && !(quarter.union far).contains (20, 4)) = true",
                "empty_component": "(CubeSet.cube NatSet.empty NatSet.univ).cubes = []",
                "compl_univ": "(CubeSet.univ : CubeSet NatSet NatSet).compl.isEmpty = true",
                "choose_empty": "(quarter.inter far).choose = none",
            },
            prelude=(
                "def square : CubeSet NatSet NatSet := .cube (.range 0 9) (.range 0 9)\n"
                "def quarter : CubeSet NatSet NatSet := .cube (.range 0 4) (.range 0 4)\n"
                "def far : CubeSet NatSet NatSet := .cube (.range 20 29) (.range 20 29)\n"
            ),
        )

    def test_record_with_four_fields(self) -> None:
        self.check(
            {
                "in_lan": 'SymSet.contains lan ⟨167772161, "eth0", 2, 100⟩ = true',
                "other_iface": 'SymSet.contains lan ⟨167772161, "eth1", 2, 100⟩ = false',
                "compl_iface": 'SymSet.contains (SymSet.compl lan) ⟨167772161, "eth1", 2, 100⟩ = true',
                "big_is_not_lan": "SymSet.subset lan big = false",
                "counterexample": 'SymSet.choose (SymSet.diff lan big) = some ⟨167772160, "eth0", 0, 0⟩',
                "partial_overlap": "(SymSet.choose (SymSet.inter lan big)).map (·.size) = some 1501",
                "excluded_middle": "SymSet.isEmpty (SymSet.inter lan (SymSet.compl lan)) = true",
                "outside": "(SymSet.choose (SymSet.diff big lan)).isSome = true",
                "compl_twice": "SymSet.subset (SymSet.compl (SymSet.compl lan)) lan = true",
            },
            prelude=(
                "open SymSetExample\n"
                "def lan : FlowSet :=\n"
                '  box (.range 167772160 184549375) (.fin ["eth0"]) .univ .univ\n'
                'def big : FlowSet := box .univ (.cofin ["lo"]) .univ (.atLeast 1501)\n'
            ),
        )


class TestPartition(SymSetTestCase):
    def test_three_guards(self) -> None:
        self.check(
            {
                "pieces": '(SymSet.partition guards "drop").map (fun p => (p.1.intervals, p.2)) = ['
                f'({intervals((10, 20))}, "a"), ({intervals((5, 9), (21, 30))}, "b"),'
                f' ({intervals((40, None))}, "c"), ({intervals((0, 4), (31, 39))}, "drop")]',
                "first_guard_wins": 'SymSet.firstMatch guards "drop" 15 = "a"',
                "second_guard": 'SymSet.firstMatch guards "drop" 25 = "b"',
                "third_guard": 'SymSet.firstMatch guards "drop" 1000 = "c"',
                "default_label": 'SymSet.firstMatch guards "drop" 0 = "drop"',
                "shadowed_guard_has_no_piece": "(SymSet.partition"
                " [(NatSet.range 0 9, 1), (NatSet.range 3 4, 2), (NatSet.atLeast 8, 3)] 0).map (·.2)"
                " = [1, 3]",
                "no_guard": "SymSet.partition ([] : List (NatSet × Nat)) 7 = [(NatSet.univ, 7)]",
            },
            prelude=(
                "def guards : List (NatSet × String) :=\n"
                '  [(.range 10 20, "a"), (.range 5 30, "b"), (.atLeast 40, "c")]\n'
            ),
        )


class TestLaws(SymSetTestCase):
    def test_laws_of_every_instance(self) -> None:
        source, names = HEADER, []
        for key, (binders, set_type, elem_type, namespace) in INSTANCES.items():
            for law, (args, statement, values) in LAWS.items():
                text = f"{args} : {statement}"
                # The element type first: `: E` would also match the start of `: EnumSet α`.
                text = text.replace(": E", f": {elem_type}").replace(": S)", f": {set_type})")
                text = text.replace("N.", f"{namespace}.")
                names.append(f"{key}_{law}")
                source += (
                    f"theorem {names[-1]} {binders} {text} := by exact {namespace}.{law} {values}\n"
                )
        self.assertEqual(len(names), 90)
        self.assert_proved(source, names)

    def test_other_named_theorems(self) -> None:
        source = HEADER + "".join(
            f"theorem {name} {statement} := by exact {term}\n"
            for name, (statement, term) in OTHER_LAWS.items()
        )
        self.assert_proved(source, list(OTHER_LAWS))


if __name__ == "__main__":
    unittest.main()
