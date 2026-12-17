/-
  DiffProve.Regex
  ---------------
  Regular expressions with the search semantics of PCRE, as used by nginx for `location ~`,
  `rewrite` and `if`:
    - a pattern is searched for anywhere in the subject, unless `^` or `$` anchors it;
    - `$` matches at the end and before a final newline, `.` matches anything but a newline;
    - alternatives and repetitions are tried in the order of a backtracking engine, so the first
      result also gives the captures `$1`, `$2`, ...
  One character stands for one byte: nginx compiles its patterns without the UTF flag.

  Every function is structurally recursive, so `decide` can evaluate a match in the kernel. A
  repetition stops after `min` rounds plus one round per remaining character: a round beyond the
  minimum has to consume something.
-/

namespace DiffProve

inductive Regex where
  | empty
  | lit (text : String)
  | cls (negated : Bool) (ranges : List (Nat × Nat))   -- inclusive ranges of character codes
  | bol                                                -- `^`
  | eol                                                -- `$`
  | seq (a b : Regex)
  | alt (a b : Regex)
  | rep (r : Regex) (min : Nat) (max : Option Nat) (greedy : Bool)   -- `none` = no maximum
  | group (index : Nat) (r : Regex)                    -- capturing group
  deriving DecidableEq, Repr

namespace Regex

/-- A position in the subject, with the text captured so far (latest capture first). -/
structure Pos where
  rest     : List Char
  atStart  : Bool
  captures : List (Nat × List Char) := []

def inRanges (ranges : List (Nat × Nat)) (code : Nat) : Bool :=
  ranges.any fun range => Nat.ble range.1 code && Nat.ble code range.2

def lowerCode (code : Nat) : Nat :=
  if Nat.ble 65 code && Nat.ble code 90 then code + 32 else code

/-- The other case of an ASCII letter, any other character being left as it is. -/
def swapCase (code : Nat) : Nat :=
  if Nat.ble 65 code && Nat.ble code 90 then code + 32
  else if Nat.ble 97 code && Nat.ble code 122 then code - 32
  else code

def sameChar (nocase : Bool) (a b : Char) : Bool :=
  if nocase then Nat.beq (lowerCode a.toNat) (lowerCode b.toNat) else Nat.beq a.toNat b.toNat

def matchLit (nocase : Bool) : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | c :: cs, d :: rest => if sameChar nocase c d then matchLit nocase cs rest else none

/-- Repetition of `step`: `min` mandatory rounds, then optional ones that make progress. -/
def iterate (step : Pos → List Pos) (greedy : Bool) : Nat → Nat → Option Nat → Pos → List Pos
  | 0, 0, _, p => [p]
  | 0, _ + 1, _, _ => []
  | fuel + 1, min + 1, max, p =>
    (step p).flatMap (iterate step greedy fuel min (max.map (· - 1)))
  | _ + 1, 0, some 0, p => [p]
  | fuel + 1, 0, max, p =>
    let more := (step p).flatMap fun q =>
      if Nat.blt q.rest.length p.rest.length then
        iterate step greedy fuel 0 (max.map (· - 1)) q
      else []
    if greedy then more ++ [p] else p :: more

/-- The ends of the matches that start at a position, in the order of a backtracking engine. -/
def run (nocase : Bool) : Regex → Pos → List Pos
  | empty, p => [p]
  | lit text, p =>
    match text.toList with
    | [] => [p]
    | c :: cs =>
      match matchLit nocase (c :: cs) p.rest with
      | some rest => [{ p with rest := rest, atStart := false }]
      | none => []
  | cls negated ranges, p =>
    match p.rest with
    | [] => []
    | c :: rest =>
      let found := inRanges ranges c.toNat || (nocase && inRanges ranges (swapCase c.toNat))
      if found != negated then [{ p with rest := rest, atStart := false }] else []
  | bol, p => if p.atStart then [p] else []
  | eol, p =>
    match p.rest with
    | [] => [p]
    | [c] => if Nat.beq c.toNat 10 then [p] else []
    | _ => []
  | seq a b, p => (run nocase a p).flatMap (run nocase b)
  | alt a b, p => run nocase a p ++ run nocase b p
  | rep r min max greedy, p => iterate (run nocase r) greedy (min + p.rest.length + 1) min max p
  | group index r, p =>
    (run nocase r p).map fun q =>
      { q with captures := (index, p.rest.take (p.rest.length - q.rest.length)) :: q.captures }

/-- First match, trying every start position from left to right. Gives its captures. -/
def searchFrom (nocase : Bool) (r : Regex) : Bool → List Char → Option (List (Nat × List Char))
  | atStart, [] => (run nocase r { rest := [], atStart }).head?.map (·.captures)
  | atStart, c :: rest =>
    match (run nocase r { rest := c :: rest, atStart }).head? with
    | some p => some p.captures
    | none => searchFrom nocase r false rest

def search (r : Regex) (nocase : Bool) (subject : String) : Option (List (Nat × List Char)) :=
  searchFrom nocase r true subject.toList

/-- Whether the pattern matches somewhere in the subject. -/
def test (r : Regex) (nocase : Bool) (subject : String) : Bool :=
  (r.search nocase subject).isSome

/-- The text of `$index`, empty if the group took no part in the match. -/
def capture (captures : List (Nat × List Char)) (index : Nat) : String :=
  match captures.find? (fun c => Nat.beq c.1 index) with
  | some c => String.ofList c.2
  | none => ""

end Regex

end DiffProve
