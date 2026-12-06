# Formalization status

Lean `v4.36.0`, Mathlib `v4.36.0`. `lake build` exits with 0. No `sorry`, `admit`, `axiom`, `unsafe` or
`native_decide` in `Section3/*.lean` or `Section4/*.lean`. Every final theorem below depends only on `propext`,
`Classical.choice`, `Quot.sound` (CI prints the axiom reports). CI runs both checkers,
`ci/AuditAll.lean` and `ci/check_proofs.py`: no proof shortcuts outside comments, every module a Lake root, an axiom
report with only these three axioms for every theorem in `ci/expected_theorems.txt`, and (`ci/AuditAll.lean`) the
same three axioms for every constant declared in any module of the project, with no axiom, `unsafe` constant,
`implemented_by` or `extern` declared (the only `partial` definitions are the `_unsafe_rec` helpers that Lean
generates for the code of computable recursive definitions).

The model is the article's: `Table n m = Fin n → Fin m → Bool`, `DistinctColumns`, `greedyRow` = the first row of
largest quality `min(k, s-k)`, `leafDepth` = number of forks on the path of a column, `cost = (1/m) ∑_j L_j`,
`tG n m = C_avg(n,m;G)` (average over `𝒜_{n,m}`), `completeCost m = C_min(m) = ℓ + 2 - 2^{ℓ+1}/m`. Statement numbers are
those of the article *The Average Cost of Gradient Search Trees on Random Binary Words* (Section 3: uniform bounds;
Section 4: exact formulas and exponential convergence) and of its supplement, the `README.md` of gradient-key-impl
(prefix S; its Section 2: exact formula by summation over paths; Section 3: nearly complete tables; Section 4: exact
formulas and computed values; Section 5: uniform bounds by the split imbalance; Section 6: computational algorithms).

Directory and declaration names (`Section3/`, `Section4/`, `theorem_4_4`, `prop32_*`) keep an earlier numbering:
`Section3/` holds Section 4 of the article and Sections 2–4 and 6 of the supplement, `Section4/` holds Section 3 of
the article and Section 5 of the supplement. Docstrings and comments in the `.lean` files also keep earlier numbers:

- Lemma 4.1 there is Lemma 3.1(i)–(ii); Lemma 4.2 is the first estimate of Lemma 3.2 and Lemma S5.1 (the quadratic
  tail); Lemma 4.3 is the first estimate of Lemma 3.3 and Lemma S5.2 (the logarithmic bound); Theorem 4.4 is
  Theorem 3.5(a) and Proposition S5.3(a).
- Proposition 3.2 is Proposition S2.2 (its Möbius step is Lemma S2.1); Proposition 3.3 is Proposition 4.1;
  Corollary 3.4 is Corollary 4.2; Propositions 3.5 and 3.6 are Propositions S3.1 and S3.2.
- Earlier versions of the supplement numbered Lemmas S6.1–S6.4 as S4.1–S4.4 and Remark S4.2 as S4.5. Earlier
  versions of the article numbered Lemmas 3.1–3.3 as now, with the quadratic tails of Lemmas S5.1 and S5.2 as their
  second estimates, and Theorem 3.5(a) and Proposition S5.3(a) as Theorem 3.4.
- `t_{n,m}(G)` and `C(m)` are `C_avg(n,m;G)` and `C_min(m)`. `V_j` of the Lean files is `U_j` of the supplement.

Status: *formally proved* (a Lean proof checked by CI), *computed* (an exact computation of gradient-key-impl,
checked there by an independent method; not a Lean proof), *not formalized*.

| Result | Lean | Status |
|---|---|---|
| Lemma S2.1: the number of matrices with distinct columns and row `i` in `R_i` is `∑_p μ(p) ∏_i r_i(p)` | `card_valid_with_row_constraints` (`Section3/PathMobius.lean`); set partitions as Mathlib's `OrderedFinpartition` (blocks ordered by their largest element), `R_i` given by a predicate `P i` | formally proved |
| Proposition S2.2: `C_avg(n,m;G) = (2^n)_m⁻¹ ∑_s ∏_{j<d} C(s_j-1,s_{j+1}-1) ∑_ρ ∑_p μ(p) ∏_i r_i^ρ(p)`, for any fixed candidate sets per chain | `prop_path_formula_sets` (`Section3/PathFormula.lean`), from `card_path_eq` (`PathEvent`, one family of candidate sets) | formally proved |
| — the grouped form, equation (S1): `C_avg(n,m;G) = (2^n)_m⁻¹ ∑_s ∏_{j<d} C(s_j-1,s_{j+1}-1) ∑_λ ∏_j c(λ_j) F_n` | `prop_path_formula` (`tG n m hn = pathFormulaRHS n m`, `0 < n`, `2 ≤ m`); per-chain identity `chain_count` (the summand of a chain is the number of valid tables in which column `j₀` has candidate sets of the chain's sizes) | formally proved |
| — each chain term is a nonnegative integer; a chain of depth `0` contributes `(2^n)_m` | `chain_term_natural`, `chain_term_nonneg`, `path_chain_term_depth_zero` (`Section3/PathFormula.lean`), from `chain_count` | formally proved |
| — pruning: a chain contributes `0` if `q_j(n-j) < s_j - 1` or `max(Δ_j, s_{j+1}) > 2^{n-j-1}` for some `j < d` | `prop_path_prune`, from `path_shape_bounds` (the inequalities hold for every path that occurs) (`Section3/PathPrune.lean`) | formally proved |
| — the example `(n,m) = (3,4)` of earlier versions of the article, on the definitions: the chains are `(4)`, `(4,2)`, `(4,3)`, `(4,3,2)`; chain terms `1680`, `1488`, `144`, `96` (`c(λ)` and `F_3` for each type; for `(4,2)`: `(W(∅),W({0})) = (10,16), (6,8), (6,8), (2,4)`, `V_0 = 2`, `F_3 = 1032, 296, 296, 56`); `(2^3)_4⁻¹ · 3408 = 3408/1680`, equal to `example_n3_m4` | `example34_chains`, `example34_chain4`, `example34_chain42`, `example34_chain43`, `example34_chain432`, `example34_coeff`, `example34_W`, `example34_V`, `example34_F`, `example34_F43`, `example34_F432`, `example34_rhs`, `example34_tG`, `path_formula_n3_m4_total` (`Section3/PathExample.lean`) | formally proved |
| Recurrence for `F_n` (supplement, Section 6, step 4 of the evaluation of the path formula): `D_i(M)` = sum over injective `ρ : M → {1,…,i}` of `∏_{i'∉im ρ} W(M_{i'}) ∏_{j∈M} V_j(M_{ρ(j)})`, `M_{i'} = {j ∈ M : ρ(j) < i'}`; `D_0(∅)=1`, `D_0(M)=0` for `M≠∅`, `D_{i+1}(M) = D_i(M)W(M) + ∑_{j∈M} D_i(M∖{j})V_j(M∖{j})`; `F_n = D_n({0,…,d-1})` | `pathD` (the recurrence, as a definition), `pathD_eq_sum` (the sum over `M ↪ Fin i`, any `i`, `M`), `pathF_eq_pathD`; `pathD_empty` (`D_i(∅) = W(∅)^i`), `pathD_eq_zero_of_lt_card` (`|M| > i`); example `(4,2)`: `example34_D` (`D_3 = 1032, 296, 296, 56` from `W`, `V_0`), `example34_F_eq_D` (`Section3/PathRecurrence.lean`). Not the C++ engine | formally proved |
| Proposition 4.1 (`prop:small-m`): `X_avg(n,m;G) = C_avg(n,m;G) - C_min(m) = N_m(n)/(2^n)_m`, `N_m(n) = ∑_{j=1}^M a_j (2j)^n` | `prop_small_m` (`Section3/SmallM.lean`) | formally proved |
| — `B_k ≥ 0`, `B_M = 0`, all `B_k = 0` for `m ≤ 3`, `B_{m-1} > 0` for `m ≥ 4`, `M = 2^{m-1}` | `Bint_nonneg`, `Bint_numTypes`, `Bint_small`, `Bint_comb`, `numTypes_eq` | formally proved |
| — `m - 1 ≤ J < M`, `a_J = B_J/J! > 0` | `J_bounds`, `coeffA_J` | formally proved |
| — `N_m(n) = 2^n ∑_k B_k S(n,k)`; `k! S(n,k) = ∑_j (-1)^{k-j} C(k,j) j^n` | `prop32_stirling_form`, `prop32_stirling_identity` (`Section3/SmallItems.lean`) | formally proved |
| — `B_k = ∑_{T ∈ 𝒯_k} (C(G(T)) - C_min(m))` (`T : Fin k ↪ Ty`, `G(T)` on `tblOf T`), `k ≥ 1` | `Bk_eq_tuple_sum` | formally proved |
| Lemma S6.1: the `B_k` are integers: column symmetry `∑_{T∈𝒯_k} ∑_j L_j = m ∑_{T∈𝒯_k} L_1`; `m! ∣ 2^k |𝒯_k|` (free action of column permutations on the representative tables); `m ∣ m B_k` for every `k` | `sum_ldepth_eq`, `factorial_dvd_card`, `Bint_dvd`, `Bk_integer` (`Section3/BkInteger.lean`; hypothesis `0 < m` only) | formally proved |
| Lemma S6.1: the `a_j` are rational | `coeffA_rational` (`Section3/BkInteger.lean`) | formally proved |
| Lemma S6.2(a): `N_m(n) = 0` for `1 ≤ n < ⌈log_2 m⌉`, that is `2^n < m` | `numer_eq_zero_of_two_pow_lt` | formally proved |
| Lemma S6.2(b): `N_m(0) = 0`, via `∑_k (-1)^k B_k/k! = 0` (constant row type inserted) | `numer_zero`, `alt_sum_Bint` (`Section3/NumerZero.lean`) | formally proved |
| Examples (earlier versions of the article): `C_avg(n,2^n;G) = n`, `C_avg(1,2;G) = 1`, `C_avg(n,2;G) = 1`, `C_avg(3,4;G) = 3408/1680`, `C_avg(4,11;G) - C_min(11) = 1/3003`, `C_avg(4,10;G) - C_min(10) = 18/5005` | `example_full`, `example_n1_m2`, `example_m2`, `example_n3_m4`, `example_n4_m11`, `example_n4_m10` (`Section3/Examples.lean`) | formally proved |
| Proposition S4.1 (a remark at the end of Section 4 in earlier versions of the article): `C_avg(3,5;G) = C_min(5) < C_avg(4,5;G)` | `strict_five` (`Section3/StrictFive.lean`): Proposition S3.1 at `(3,5)`; at `(4,5)`, `N_5(4) = 2^4 ∑_k B_k S(4,k) > 0` from `B_k ≥ 0`, `B_4 > 0`, `S(4,4) = 1` | formally proved |
| Exact values `C_avg(n,m;G)`, `n ≤ 6`, for the 41 pairs with `m ≤ 3`, `2^n ≤ m + n`, `m + n + 1 = 2^n` or `m + n + 2 = 2^n` (values of `data/small/fixed_n.csv`) | `exact_n<n>_m<m>` (`Section3/ExactAnalytic.lean`, generated by `ci/generate_exact.py` from `data/fixed_n.csv`), from `excess_small`, `prop_dense`, `prop_near_dense_one`, `prop_near_dense_two`; `C_min(m)` for `2 ≤ m ≤ 64`: `completeCost_val_<m>` | formally proved |
| Table 2 of earlier versions of the article, rows `n = 1, 2, 3`: maxima `0, 0, 1/35`, attained at `m = 2`, `m = 2`, `m = 4`; for `n = 3`, `m = 4` is the only maximizer | `table2_n1_bound`, `table2_n1_attained`, `table2_n2_bound`, `table2_n2_attained`, `table2_n3_bound`, `table2_n3_attained`, `table2_n3_unique` (`Section3/Table2Small.lean`) | formally proved |
| Remark S2.3 and Lemma S6.3: `(2^n)_m C_avg(n,m;G) = ∑_{A∈𝒜_{n,m}} L_j(A)` for every column `j`, an integer; `N_m(n) = (2^n)_m C_avg(n,m;G) - (2^n)_m C_min(m)` for `2 ≤ m ≤ 2^n`; the `M` values `N_m(0),…,N_m(M-1)` determine `a_1,…,a_M` (Vandermonde system on the nodes `2,4,…,2M`) | `sum_table_leafDepth_eq`, `scaled_tG_eq_column_sum`, `tG_scaled_natural`, `numer_eq_scaled_sub`, `coeffA_determined`, `sampleNumer_eq`, `coeffA_determined_samples` (`Section3/Interpolation.lean`) | formally proved |
| Lemma S6.4, averaging over the missing words (used by `gradient_complement` of gradient-key-impl): translation by `v` keeps the total depth and maps the missing set `R` to `R ⊕ v`; `(R,w) ↦ (R⊕w,w)` gives `r ∑_{|R|=r} f(R) = 2^n ∑_{|R|=r, 0∈R} f(R)`; the mean total depth over the sets of `r ≥ 1` missing words equals the mean over those containing `0`; `D(R)` is the total depth of every table with missing set `R`, and `∑_A D(A) = m! ∑_R D(R)` | `translate_totalDepth`, `translate_missing`, `missing_weighted_count`, `missing_mean_eq_of_invariant`, `totalDepth_eq_of_missing_eq`, `missingDepth_eq_table`, `sum_totalDepth_eq_missing`, `missing_mean_eq` (`Section3/Translation.lean`) | formally proved |
| Remark S4.2, the expected maximum leaf depth: for an integer statistic `Φ` of row lists invariant under complementing rows and under keeping first appearances, and `0` when the rows do not separate the columns, `∑_A Φ(A) = 2^n ∑_k S(n,k) B_k(Φ)`, and `= ∑_j a_j(Φ)(2j)^n` for `n ≥ 1` (`B_k(D - cdepth m) = m B_k`); for `L_max = max_j L_j`: `L^max_avg(n,m;G) - ⌈log_2 m⌉ = N^max_m(n)/(2^n)_m`, `N^max_m(n) = 2^n ∑_k B^max_k S(n,k)`, `2 ≤ m ≤ 2^n` | `sum_stat_eq`, `statB_excess`, `sum_stat_numer`, `prop_max_length`, `prop_max_length_stirling` (`Section3/MaxLength.lean`; `tGmax`, `BmaxInt`, `coeffAmax`, `numerMax`) | formally proved |
| Corollary 4.2 (`cor:exp`), with explicit `C`, `N₀` | `cor_exp` (`Section3/Asymptotic.lean`) | formally proved |
| Proposition 4.1, `m ≤ 3`: excess `0` | `excess_small` | formally proved |
| Proposition S3.1, pointwise and average | `prop_dense_cost`, `prop_dense` (`Section3/Dense.lean`) | formally proved |
| Proposition S3.2, `m = 2^n - n - 1`, `n ≥ 3` | `prop_near_dense_one` (`Section3/NearDense.lean`) | formally proved |
| Proposition S3.2, `m = 2^n - n - 2`, `n ≥ 4` | `prop_near_dense_two` (`Section3/NearDense2.lean`) | formally proved |
| Lemma 3.1(i): `E(s_{i+1} - 1) = (E(s_i - 1) - p_i + V_i)/2` | `concrete_expectedExcess_succ` (`Section4/Lemma41.lean`); see `Section4/STATUS.md` | formally proved |
| Lemma 3.1(ii): `C_avg(n,m;G) ≤ ∑_{i<h} p_i + E(s_h - 1)` | `concrete_expectedTail` (`Section4/Theorem44.lean`) | formally proved |
| Lemma 3.1(iii) for a fixed full binary tree: total leaf depth `= m log_2 m +` the sum of the entropy deficiencies of the forks | `entropy_identity_tree` (`Section4/GoodForks.lean`, trees as the inductive type `FullTree`) | formally proved |
| Lemma 3.1(iii): `C_avg(n,m;G) - log_2 m = E ∑_{i<L_j} D_i/s_i`, the identity above averaged over the path of a random column in `G(A)` | | not formalized |
| Lemma 3.2, the inserted row and the first estimate: given `A^{(-r)} = B` and `j = j₀`, row `r` is uniform on the rows that make the columns distinct, and `E v_r(S) ≤ 1` | `conditional_inserted_imbalance_exact`, `conditional_inserted_imbalance_le_one` (`Section4/GradientKeySection4.lean`); `sampleFibreEquiv`, `unconditional_row_mean_le_one` (`Section4/P3_ConditionalFibre.lean`) | formally proved |
| Lemma 3.2, the second estimate: `Pr(D_r(S) > z) ≤ 2^{1-z}` (relative-entropy form of Hoeffding's inequality) | | not formalized |
| Lemma 3.3, the first estimate: `V_i ≤ n/(n-i)` | `expectedImbalance_le_rows` (`Section4/Lemma43.lean`), `delCand_eq_candidateAt` (`Section4/DeletedPath.lean`) | formally proved |
| Lemma 3.3, the second estimate: `Pr(D_i > z) ≤ (2n/(n-i)) 2^{-z}` | | not formalized |
| Lemma 3.4 (good forks): for every full binary tree with `m ≥ 2` leaves and `T > 0`, the forks of entropy deficiency at most `T` contribute at most `(T/2 + 1) m` | `good_forks_bound` (`Section4/GoodForks.lean`) | formally proved (the statement on full binary trees; its application to `G(A)` in Theorem 3.5(b) is not formalized) |
| Theorem 3.5(a): `C_avg(n,m;G) < log_2 m + 1 + (ℓ_m - 1)/(n - ℓ_m + 1)`; hence `C_avg(n,m;G) < log_2 m + 2` for `n ≥ 2ℓ_m - 2` | `theorem_4_4`, third and fourth conjuncts (`Section4/Theorem44.lean`) | formally proved |
| Theorem 3.5(b): `C_avg(n,m;G) < log_2 m + 3 + (1/2) log_2(ℓ_m (1 + ln(2ℓ_m)))` | | not formalized |
| Lemma S5.1: `Pr(v_r(S) > z) ≤ 2e^{-z/2}` given `A^{(-r)} = B`, `j = j₀` | `conditional_inserted_imbalance_tail` (`Section4/Hoeffding.lean`), `unconditional_row_tail_of_extension_tails` (`Section4/P3_ConditionalFibre.lean`) | formally proved |
| Lemma S5.2: `V_i ≤ 2p_i(1 + ln(2n/((n-i)p_i)))` and `V_i ≤ 2 + 2 ln(2n/(n-i))` | `expectedImbalance_le_log` (`Section4/Lemma43.lean`), `sum_on_event_le_phi` (`Section4/Truncation.lean`); the second bound: `imbalance_of_lemma_4_3` (`Section4/GradientKeySection4.lean`) | formally proved |
| Proposition S5.3(a): the displayed bound and `C_avg(n,m;G) < log_2 m + 2 + 2 ln(2ℓ_m)` | `theorem_4_4`, first and second conjuncts (`displayedBound`) | formally proved |
| Proposition S5.3(b): `C_avg(n,m;G) < log_2 m + 2 + ln(2ℓ_m)` | | not formalized |
| Remark S3.3: the bound `m ≥ 2^n - n` of Proposition S3.1 is sharp for `n ≥ 3` | follows from `prop_near_dense_one`; not stated in Lean | not formalized |
| Remark S2.3: `(2^n)_m ≤ T ≤ (m-1)(2^n)_m` (the integrality of `T` is `tG_scaled_natural`) | | not formalized |
| Exact formulas for `m ≤ 13`: the solution of the Vandermonde system for the `a_j` (`data/small/formula_m*.json` of gradient-key-impl) | | computed |
| Exact values for `n ≤ 6` other than the 41 analytic pairs, the other exact values of gradient-key-impl, and Table 2 rows `n ≥ 4` of earlier versions of the article | | computed |
| The classical facts the article cites for `C_min(m)`: its minimality over all binary trees with `m` leaves and Kraft's inequality `C_min(m) ≥ log_2 m` (the Lean statements use the closed form `completeCost m = ℓ + 2 - 2^{ℓ+1}/m`) | | not formalized |

The programs of gradient-key-impl (the engines and the enumeration of the missing words) are not formalized.

## Modules of `Section3/` (dependency order)

| Module | Content |
|---|---|
| `TreeDepth` | total depth `D(S)` of the greedy subtree on a candidate set; `D(S) = |S| + D(S_1) + D(S_0)` |
| `Dense` | `cdepth`, `completeCost`; subcubes with at most `k` missing words; Proposition S3.1 |
| `Missing` | missing words, `|S_b| + r_b = 2^{k-1}`, radius-1 balls, the classification lemma, children |
| `NearBall` | `k + 1` missing words: excess `1` iff the missing words form a ball |
| `Counting` | `𝒜_{n,m} ≃ (Fin m ↪ {0,1}^n)`, `m!` tables per set of columns, `X_avg(n,m;G)` as a mean of `D - cdepth` |
| `NearDense` | Proposition S3.2, first formula |
| `Optimal` | `cdepth` is the least total depth; balanced forks; `m ≤ 3`; the comb |
| `RowList` | the tree of a row list; invariance under complements and repeated rows |
| `StirlingSum` | `k! S(n,k) = ∑_j (-1)^{k-j} C(k,j) j^n` |
| `FirstsCount` | `∑_τ Φ(firsts τ) = ∑_k S(n,k) ∑_{e : Fin k ↪ T} Φ(e)` |
| `SmallM` | types, `B_k`, `a_j`, `N_m(n)`; Proposition 4.1 and the properties of `B_k`, `J` |
| `Asymptotic` | Corollary 4.2 |
| `NearTwo`, `NearTwoTop`, `NearTwoSets`, `PairCount`, `NearTwoCount`, `NearDense2` | Proposition S3.2, second formula |
| `Check3` | `#check` and `#print axioms` of the final theorems |
| `Mobius` | Lemma S2.1, step: `∑_p μ(p) [x constant on the blocks of p] = [x injective]` over `OrderedFinpartition m` |
| `SmallItems` | Stirling form of Proposition 4.1, `B_k` as a sum over `𝒯_k`, `N_m(n) = 0` for `2^n < m` (Lemma S6.2(a)) |
| `NumerZero` | a constant row inserted into a row list leaves the tree unchanged; `B_{k+1} = B'_{k+1} + (k+1)B'_k`; `N_m(0) = 0` (Lemma S6.2(b)) |
| `Examples` | `C_min(2^k) = k` and exact instances of Propositions 4.1, S3.1, S3.2 |
| `PathFork` | fork counting: `tG_eq_forkTableCounts` |
| `PathShape` | shape of candidate-set chains: `pathFork_depth_lt_n`, `pathFork_size_budget` |
| `PathGreedy` | one greedy step: `pathOneStepTest_iff` |
| `PathFactor` | Möbius step and row factorization: `card_row_constraints_constOn` |
| `PathMobius` | Lemma S2.1: `card_valid_with_row_constraints` |
| `PathRows` | path conditions on rows for fixed candidate sets: `fixedPath_mobius_factor` |
| `PathDefs` | definitions of the right-hand side: chains, `c(λ)`, `W`, `V_j`, `F_n` |
| `PathChainBridge` | every fork gives a chain: `pathChainOfFork_sizes` |
| `PathEvent` | path conditions ⇔ greedy path; count for one family of candidate sets: `card_path_eq` |
| `PathCells` | Möbius inversion within cells: `card_path_cells` |
| `PathCoeff`, `PathCoeff2` | `∑_{type λ} μ = c(λ)`: `sum_mu_by_type` |
| `PathBlocks` | rows constant on blocks: `card_rows_eq_blk` |
| `PathRowCount` | row counts depend only on block sizes: `rowcount_eq_cntU` |
| `PathGroup` | grouping by types: `sum_mu_pi` |
| `PathWV` | row counts are `W` and `V_j`: `cntU_W`, `cntU_V` |
| `PathFixed` | count for one family of candidate sets, grouped: `card_path_fixed` |
| `PathFamily` | number of families: `card_pathFams` |
| `PathFormula` | Proposition S2.2 and equation (S1): `prop_path_formula_sets`, `prop_path_formula`, `chain_count`; `chain_term_natural`, `path_chain_term_depth_zero` |
| `PathPrune` | pruning: `prop_path_prune`, `path_shape_bounds` |
| `PathExample` | the example `(3,4)`: `example34_chains`, `example34_chain4/42/43/432`, `example34_rhs`, `example34_tG` |
| `PathRecurrence` | the row-by-row recurrence for `F_n`: `pathD`, `pathD_eq_sum`, `pathF_eq_pathD`, `example34_D` |
| `BkInteger` | Lemma S6.1: the `B_k` are integers: `sum_ldepth_eq`, `factorial_dvd_card`, `Bint_dvd`, `Bk_integer`; the `a_j` are rational: `coeffA_rational` |
| `StrictFive` | `C_avg(3,5;G) = C_min(5) < C_avg(4,5;G)` (Proposition S4.1) |
| `ExactAnalytic` | `C_min(m)` for `m ≤ 64`; 41 exact values from Propositions 4.1, S3.1, S3.2 (generated) |
| `Table2Small` | Table 2, rows `n ≤ 3` (generated) |
| `Interpolation` | `(2^n)_m C_avg(n,m;G)` is a column sum (Remark S2.3); uniqueness of the `a_j` from `N_m(0..M-1)` (Lemma S6.3) |
| `Translation` | translation `w ↦ w ⊕ v`; the double count of `(R,w)`; mean over missing sets containing `0` (Lemma S6.4) |
| `MaxLength` | the counting argument for any statistic of first appearances; the expected maximum leaf depth (Remark S4.2) |
| `GoodForks` (in `Section4/`) | full binary trees; `entropy_identity_tree`; the potential `Φ` and `good_forks_bound` |
