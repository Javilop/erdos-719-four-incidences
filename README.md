# Four incidences on lightly marked rows

Javi Lopez · 18 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](LEAN.md) · [Public checks](https://github.com/Javilop/erdos-719-four-incidences/actions/workflows/verify.yml) · [Erdős Problem 719](https://www.erdosproblems.com/719)

## Result

In a finite family of distinct four-sets, a packing has no repeated triple. Fix a maximum packing. At a packed member U, mark the triples shared with sets outside the packing that meet only U in a triple.

- With zero or one marked triple, allow up to four occurrences of each triple of U.
- With two or more marked triples, allow up to three occurrences of each triple of U.
- Triples outside the packing have no multiplicity restriction.

If one maximum packing passes this test, a cover by triples costs at most three times the packing number. There is no upper bound on the number of packed members or points.

For a triple system, apply this test to the family of tetrahedra, separately in each component under sharing a triple. Section 20 gives the resulting case of the Erdős–Sauer decomposition bound and the higher-rank link application. This is a **partial result**. The mixed hypothesis is essential to the scope of the theorem stated here. It does not settle uniform multiplicity four or the general problem.

## Proof

The [Lean 4 supplement](LEAN.md) proves the mixed incidence theorem, the bound on three covers and the decomposition consequences with the component or link hypotheses. The [audit](formal/Audit.lean) checks the general argument separately from the tests of local configurations. It starts with the three-color method of [Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/f52a94a8521f3c746e514e5f06e9d9279bb65230/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md). The fourth occurrence allows complete components on four variables to persist. The proof uses their connectors either to pay for omissions in two components at once or to force exchanges in a maximum packing. Sections 10–11 describe the exceptional local row in the lateral case.

## Reproduce the supplementary tests

Use Python 3.10 or later and a C++20 compiler. The checks have no package or network dependency.

```sh
sha256sum --check SHA256SUMS
python3 -B checks/verify.py
```

On macOS the first command can be replaced by `shasum -a 256 -c SHA256SUMS`. To choose another compiler, set `CXX` in the environment. The driver uses a temporary build directory and compares the output with [the counts](checks/counts.txt).

- [exchanges.cpp](checks/exchanges.cpp) enumerates the private replacements at three or four marked positions, and local configurations at one or two ends of a connector. For each source it reports the number of joins, single-end tests, blocked single-end tests, two-end tests and blocked two-end tests. A blocked test means that the direct exchange is unavailable. The code checks the stated restrictions in precisely those cases. The counting conventions are in [checks/README.md](checks/README.md).
- [schedules.py](checks/schedules.py) tests the local simultaneous choices, record pairings, color schedules, accounting for equal common faces and small instances of the examples.
- [verify.py](checks/verify.py) also builds four altered tests in temporary files. Each stronger false claim must fail at the intended assertion. One removes the exceptional lateral row, another demands three indices at every blocked cyclic row.

These tests exercise local arguments. A green run verifies the stated checks. The general packing, graph and covering arguments are in the paper.

## Attribution and licenses

Javi Lopez directed the work and used OpenAI Codex extensively for research, proof development, implementation, testing and writing. The paper cites the prior work of Aharoni and Zerbib, Yu, Davis and contributors, and Erdős. See [source notes](THIRD-PARTY-NOTICES.md).

[MIT](LICENSE) covers the original code. [CC BY 4.0](LICENSE-DATA) covers the paper and original explanatory material and data where applicable.
