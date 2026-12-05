# gradient-key-lean

Lean 4 proofs of results of *The Estimated Cost of Gradient Search Tree on Binary Words*: Lemmas 3.1–3.3 and Theorem 3.4
(Section 3, the uniform bounds), Proposition 4.1 (with the integrality of the B_k and the rationality of the a_j),
Corollary 5.1, Propositions 6.1 and 6.2, Lemma A.1 and Proposition A.2 (the path formula, its pruning claim and
equation (A1)). Also: `C_avg(3,5;G) = C_min(5) < C_avg(4,5;G)`; the 41 exact values for `n ≤ 6` given by Propositions 4.1,
6.1 and 6.2; the integrality of `(2^n)_m C_avg(n,m;G)` and the uniqueness of the `a_j` from `N_m(0),…,N_m(M-1)`; the
reduction to missing sets containing `0`; the maximum-length formula; and, from earlier versions of the article, the
example (3,4), the row-by-row recurrence for F_n and Table 2 rows `n ≤ 3`. The computations of gradient-key-impl are not
formalized. Directory and declaration names (`Section3/`, `Section4/`, `theorem_4_4`) keep an earlier numbering:
`Section3/` holds Sections 4–6 and Appendix A of the article, `Section4/` holds Section 3.
`FORMALIZATION_STATUS.md` maps each result to its declaration.
Code and data of the article: [gradient-key-impl](https://github.com/leshikus/gradient-key-impl). MIT licence.

The final theorem of Section 3 (Theorem 3.4) is `GradientKey.Concrete.theorem_4_4` in `Section4/Theorem44.lean`:

```
theorem_4_4 : ∀ (n m : ℕ) (hm : 2 ≤ m) (hsize : m ≤ 2 ^ n),
  tG n m ⋯ ≤ displayedBound n m ∧
    tG n m ⋯ < Real.logb 2 ↑m + 2 + 2 * Real.log (2 * ↑(Nat.log 2 m)) ∧
      tG n m ⋯ < Real.logb 2 ↑m + 1 + (↑(Nat.log 2 m) - 1) / (↑n - ↑(Nat.log 2 m) + 1) ∧
        (2 * Nat.log 2 m - 2 ≤ n → tG n m ⋯ < Real.logb 2 ↑m + 2)

'GradientKey.Concrete.theorem_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`tG n m` is `C_avg(n,m;G)`: the average over binary `n × m` tables with distinct columns of `(1/m) ∑_j L_j`, where `L_j` is the
number of depths with a fork on the path of column `j`, and `G` tests the first row of largest quality `min(k, s-k)`.

## Build

```sh
lake exe cache get                  # Mathlib build cache
lake build                          # builds Section3 and Section4
lake env lean Section4/Check.lean   # prints the theorem, the definitions and the axioms
lake env lean Section3/Check3.lean  # the same for Section 3
```

Lean and Mathlib are pinned to `v4.36.0` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
CI (`.github/workflows/lean.yml`) runs `lake build`, both checkers and `ci/check_proofs.py` on every push.
Rules for changes: `CONTRIBUTING.md`.

## Layout

- `Section3/`: the results of Sections 4–6 and Appendix A; module list in `FORMALIZATION_STATUS.md`.
- `Section4/`: the proof of Section 3 (uniform bounds); `Section4/STATUS.md` maps each result to its declaration.
- `ci/`: `check_proofs.py` (shortcuts, roots, axioms), `expected_theorems.txt`, `generate_exact.py` (exact values from
  `data/fixed_n.csv`, a copy of `gradient-key-impl/data/small/fixed_n.csv`).
- `drafts/`: the prompt of the current review. The original drafts and compiler logs are in the history (`aa1652f`).
