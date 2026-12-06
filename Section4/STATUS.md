# Section 3 of the article (uniform bounds) in Lean: status

The directory `Section4/` and the name `theorem_4_4` keep an earlier numbering of the article. `Section4/` also holds
Section 5 of the supplement (the `README.md` of gradient-key-impl, statement numbers with the prefix S).

Lean `v4.36.0`, Mathlib `v4.36.0` (commit pinned in `lake-manifest.json`).
`lake build Section4` and `lake env lean Section4/Check.lean` exit with 0.
No `sorry`, `admit`, `axiom`, `unsafe` or `native_decide` in `Section4/*.lean`.
`#print axioms theorem_4_4`: `propext`, `Classical.choice`, `Quot.sound`.

## Verification matrix

| Result | Lean declaration | Status | Hypotheses beyond the article's |
|---|---|---|---|
| Greedy invariants (nesting, split, no reuse, end by depth `n`, path tail) | `P1_GreedyPath`: `p1_no_row_reuse`, `p1_terminates_by_n`, `p1_sample_hTail`, `p1_finitePathData` | formally proved | none |
| Lemma 3.1(i) (recurrence) | `Lemma41.concrete_expectedExcess_succ` | formally proved | none |
| Lemma 3.1(ii) (`C_avg(n,m;G) ≤ ∑ p_i + E(s_h-1)`) | `Theorem44.concrete_expectedTail` (from `FinitePathData.expectedTail` with `p1_finitePathData`) | formally proved | none |
| Lemma 3.1(iii) for a fixed full binary tree (total leaf depth `= m log_2 m +` the sum of the entropy deficiencies) | `GoodForks.entropy_identity_tree` | formally proved | none |
| Lemma 3.1(iii) averaged over the path of a random column | | not formalized | |
| Lemma 3.2, the inserted row and the first estimate `E v_r(S) ≤ 1` | `RowDeletion.conditional_inserted_imbalance_exact`, `_le_one` | formally proved | none |
| Lemma 3.2, the second estimate (entropy tail `2^{1-z}`) | | not formalized | |
| Lemma S5.1 (the quadratic tail `2e^{-z/2}`; the tail of Lemma 3.2 in earlier versions) | `Hoeffding.conditional_inserted_imbalance_tail` | formally proved | none |
| Conditioning on `∂_r A = B`, `j = j₀` | `P3_ConditionalFibre.sampleFibreEquiv`, `unconditional_row_mean_le_one`, `unconditional_row_tail_of_extension_tails` | formally proved | none |
| Deleted path, pair closure, prefix coupling | `DeletedPath.delCand_congr`, `delCand_pairClosed`, `delCand_eq_candidateAt` | formally proved | none |
| Lemma 3.3, the first estimate `V_i ≤ n/(n-i)` | `Lemma43.expectedImbalance_le_rows` | formally proved | none |
| Lemma 3.3, the second estimate (entropy tail `(2n/(n-i)) 2^{-z}`) | | not formalized | |
| Lemma S5.2 (the logarithmic bound on `V_i`; the second estimate of Lemma 3.3 in earlier versions) | `Lemma43.expectedImbalance_le_log` (truncation: `Truncation.sum_on_event_le_phi`); the bound `2 + 2 ln(2n/(n-i))`: `GradientKeySection4.imbalance_of_lemma_4_3` | formally proved | none |
| Lemma 3.4 (good forks, on full binary trees) | `GoodForks.good_forks_bound` | formally proved | none |
| Theorem 3.5(a) and Proposition S5.3(a), from the estimates above | `GradientKeySection4.theorem_4_4_from_finite_paths` | formally proved | the Lemma 3.1/3.3 estimates, discharged below |
| `E[sampleDepth] = C_avg(n,m;G)` | `Theorem44.expectedDepth_eq_tG`, `leafDepth_eq_pathDepth` | formally proved | none |
| Sample space nonempty | `Theorem44.sample_nonempty` | formally proved | none |
| Final theorem: Proposition S5.3(a) (first and second conjuncts), Theorem 3.5(a) (third), and `C_avg(n,m;G) < log_2 m + 2` for `2ℓ_m - 2 ≤ n` (fourth) | `Theorem44.theorem_4_4` | formally proved | only `2 ≤ m`, `m ≤ 2^n`, and `2ℓ_m - 2 ≤ n` in the fourth conjunct |
| Theorem 3.5(b) | | not formalized | |
| Proposition S5.3(b) | | not formalized | |

## What was done to each draft

| Draft | Use |
|---|---|
| Baseline v4 | 11 compiler errors fixed in place (including the P9 `partner_twice` orientation; the same reversal also occurred in `duplicate_sign_sum_zero`); `finiteAverage` API made public; `Fintype (ValidTable n m)` instance added |
| P1 | compiler errors fixed; used as is |
| P2 | errors fixed; `fiber` takes `[DecidableEq C]`; connected to `candidateAt` in `Lemma41.lean` |
| P3 | errors fixed; duplicate `Fintype` instance removed; used as is |
| P4 | not used: it models the full path with its own available-row state, not the baseline `candidateAt`. `DeletedPath.lean` defines `G(∂_r A)` directly with the baseline's `greedyRow` rule and proves the coupling against `candidateAt`. |
| P5 | errors fixed; its exact mgf (`unique_sign_mgf_exact`) feeds the Chernoff bound in `Hoeffding.lean` |
| P6 | not used: its interface hypotheses are proved directly in `Lemma43.lean`. |
| P7 | errors fixed; `htrunc` proved in `Truncation.lean` (layer cake for the counting measure, split at `z = 2 ln(2/q)`) |
| P8 | not used: not on the dependency path of `theorem_4_4`; removed in the cleanup |
| P9 | patch applied; its Python check passes |

The original drafts (P0–P10), their Python regression scripts and the compiler logs are in the history of this
repository (commit `aa1652f` and before).
