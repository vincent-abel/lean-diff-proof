# Paper

`main.tex` is the paper, `appendix.tex` the Lean statements of its appendix (copied from
`lean_core/DiffProve`), and `references.bib` its bibliography. `main.pdf` is the named variant.

## Building

You need `pdflatex`, `bibtex` and `latexmk`, with the packages of a standard TeX Live installation
(`listings`, `pgfplots`, `tikz`, `booktabs`, `titlesec`).

Named variant, with the author and the repository URL:

```sh
cd paper
latexmk -pdf main.tex
```

Anonymous variant, for double-blind review. It defines `\ANON` before `main.tex` is read, which sets
`\anonymoustrue`: the author block, the repository URL and the artifact link are replaced.

```sh
cd paper
latexmk -pdf -jobname=main-anon -pdflatex='pdflatex %O "\def\ANON{}\input{%S}"' main.tex
```

The result is `main-anon.pdf`; it is not committed. `latexmk -C` and
`latexmk -C -jobname=main-anon` remove the build files.

## Where the numbers come from

Every number of the evaluation comes from the repository. By table and figure:

- Figure 2 (scalability) and Table 8 (Appendix C): `benchmarks/run_benchmarks.py --repeats 3
  --timeout 30 --baseline none` (see `benchmarks/README.md`);
- walkthrough times (Section 6, setup): `lean-diff-proof verify` on `examples/firewall` and
  `examples/nginx`, with `--engine compiled` and `--engine kernel`, median of three runs;
- Table 3 (fixture sets): `tests/test_symbolic_cli.py` (`TestAgainstProofEngine`),
  `tests/test_infer_firewall.py`, `tests/test_infer_nginx.py`, `tests/test_nginx_replay.py`;
- Table 4 (answers of the checker and static fragment): `docs/coverage.md`;
- Section 6.2 and Appendix B (kernel engine: certificates, bounds, memory limit, cost):
  `docs/diffprove-check.md`, measured with `scripts/kernel_budget.py`;
- Section 6.4 and Table 5 (real firewalls, large pairs): `docs/firewall-intent.md`,
  `docs/baselines.md`; the changed lines count the `-A` lines that differ between the two dumps;
- Table 6 and Section 6.5 (Nginx histories and replay): `docs/real-nginx-history.md`;
- Section 6.6 (models against the kernel and Nginx, Z3 oracle): `docs/differential-runs.md`,
  `docs/firewall-model-gap.md`, `docs/model-gap.md`, `docs/baselines.md`;
- fffuu comparison (Section 7): `docs/baselines.md`;
- intent-scope illustration (Section 2.4) and planned agent experiment (Section 8): `docs/agent-eval.md`.
