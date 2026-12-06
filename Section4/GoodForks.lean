import Mathlib

/-!
# Entropy identity and good forks of a full binary tree

`entropy_identity_tree`: the total leaf depth is `m * log2 m` plus the sum of the entropy deficiencies of the forks.
`good_forks_bound` (Lemma 3.4): the forks of deficiency at most `T` contribute at most `(T / 2 + 1) * m`.
-/

namespace GoodForks

/-- Binary entropy in bits. -/
noncomputable def H2 (q : ℝ) : ℝ := Real.binEntropy q / Real.log 2

-- `FullTree.ctorIdx` has an `implemented_by` helper, which `ci/AuditAll.lean` rejects
set_option genCtorIdx false in
/-- Full binary trees. -/
inductive FullTree
  | leaf : FullTree
  | node : FullTree → FullTree → FullTree

/-- Number of leaves. -/
def leaves : FullTree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

/-- Entropy deficiency of a fork whose children have `a` and `b` leaves. -/
noncomputable def defic (a b : ℕ) : ℝ := ((a : ℝ) + b) * (1 - H2 ((a : ℝ) / ((a : ℝ) + b)))

/-- Sum of the depths of the leaves. -/
noncomputable def totalDepth : FullTree → ℝ
  | .leaf => 0
  | .node l r => (leaves l : ℝ) + leaves r + totalDepth l + totalDepth r

/-- Sum of the deficiencies of all forks. -/
noncomputable def devSum : FullTree → ℝ
  | .leaf => 0
  | .node l r => defic (leaves l) (leaves r) + devSum l + devSum r

/-- Sum of the deficiencies of the forks of deficiency at most `T`. -/
noncomputable def goodSum (T : ℝ) : FullTree → ℝ
  | .leaf => 0
  | .node l r =>
      (if defic (leaves l) (leaves r) ≤ T then defic (leaves l) (leaves r) else 0)
        + goodSum T l + goodSum T r

lemma leaves_pos (t : FullTree) : 1 ≤ leaves t := by
  induction t with
  | leaf => simp [leaves]
  | node l r hl hr => simp only [leaves]; omega

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Chain rule of the entropy, natural logarithms. -/
lemma chain (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a + b) * Real.binEntropy (a / (a + b))
      = (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b := by
  have hs : 0 < a + b := by linarith
  have h1 : 1 - a / (a + b) = b / (a + b) := by
    rw [eq_div_iff hs.ne', sub_mul, div_mul_cancel₀ _ hs.ne']; ring
  rw [Real.binEntropy, h1, Real.log_inv, Real.log_inv, Real.log_div ha.ne' hs.ne',
    Real.log_div hb.ne' hs.ne']
  field_simp
  ring

lemma defic_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    defic a b = ((a : ℝ) + b)
      - (((a : ℝ) + b) * Real.log ((a : ℝ) + b) - a * Real.log a - b * Real.log b) / Real.log 2 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hL := log_two_pos.ne'
  rw [← chain a b ha' hb', defic, H2]
  field_simp

lemma defic_nonneg (a b : ℕ) : 0 ≤ defic a b :=
  mul_nonneg (by positivity) (sub_nonneg.2 ((div_le_one log_two_pos).2 Real.binEntropy_le_log_two))

lemma defic_comm (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : defic a b = defic b a := by
  rw [defic_eq a b ha hb, defic_eq b a hb ha, add_comm (b : ℝ) a]; ring

/-- The potential of the unrestricted sum. -/
noncomputable def F (s : ℝ) : ℝ := (s + 1) / 2 - 1 / s - Real.log s / Real.log 2

lemma F_one : F 1 = 0 := by simp [F]

lemma F_two : F 2 = 0 := by
  have hL := log_two_pos.ne'
  rw [F, div_self hL]; norm_num

lemma F_split (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a : ℝ) + b) * F ((a : ℝ) + b)
      = defic a b + a * F a + b * F b + ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : (0 : ℝ) < (a : ℝ) + b := by linarith
  have hL := log_two_pos.ne'
  rw [defic_eq a b ha hb, F, F, F]
  field_simp
  ring

/-- The potential of the good forks. -/
noncomputable def Phi (T : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else min (F n) (T / 2 + 1 - T / n)

lemma Phi_one (T : ℝ) : Phi T 1 = 0 := by simp [Phi]

lemma Phi_le_F (T : ℝ) (n : ℕ) (hn : 1 ≤ n) : Phi T n ≤ F n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Phi, if_neg (by omega)]; exact min_le_left _ _
  · have h1 : n = 1 := by omega
    subst h1
    rw [Phi_one, Nat.cast_one, F_one]

lemma mul_Phi_le (T : ℝ) (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) * Phi T n ≤ n * (T / 2 + 1) - T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Phi, if_neg (by omega)]
  calc (n : ℝ) * min (F n) (T / 2 + 1 - T / n)
      ≤ n * (T / 2 + 1 - T / n) := mul_le_mul_of_nonneg_left (min_le_right _ _) hn'.le
    _ = n * (T / 2 + 1) - T := by field_simp

lemma alg_big (s X L T u v : ℝ) (hsu : s * u = 1) (hLv : L * v = 1) (hu : 0 ≤ u)
    (hu2 : u ≤ 1 / 2) (hv : 0 ≤ v) (hX : L + 1 ≤ X) (hT : s - (1 + X) * v ≤ T) :
    (s + 1) / 2 - u - X * v ≤ T / 2 + 1 - T * u := by
  have h1 := mul_le_mul_of_nonneg_right hT (by linarith : 0 ≤ 1 / 2 - u)
  have h2 : 0 ≤ v / 2 * (X - L - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (1 + X) * u * v :=
    mul_nonneg (mul_nonneg (by nlinarith [mul_pos (by linarith : (0:ℝ) < 1) (by linarith : (0:ℝ) < 1)]) hu) hv
  have h4 : (s - (1 + X) * v) * (1 / 2 - u) + 1 - ((s + 1) / 2 - u - X * v)
      = v / 2 * (X - L - 1) + u + (1 + X) * u * v := by
    linear_combination (-1 : ℝ) * hsu + (v / 2 - v / 2 + 1 / 2) * hLv
  linarith

/-- A good fork with a single-leaf child satisfies the first branch of the potential. -/
lemma F_le_of_good (T : ℝ) (hT : 0 < T) (b : ℕ) (hb : 2 ≤ b) (hD : defic 1 b ≤ T) :
    F ((1 : ℝ) + b) ≤ T / 2 + 1 - T / ((1 : ℝ) + b) := by
  have hL := log_two_pos
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hs0 : (0 : ℝ) < 1 + b := by linarith
  have hu0 : (0 : ℝ) < 1 / ((1 : ℝ) + b) := by positivity
  have hu3 : 1 / ((1 : ℝ) + b) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [F, div_eq_mul_one_div (Real.log ((1 : ℝ) + b)) (Real.log 2), div_eq_mul_one_div T ((1 : ℝ) + b)]
  rcases le_or_gt 5 b with h5 | h5
  · have h5' : (5 : ℝ) ≤ b := by exact_mod_cast h5
    have hb0 : (0 : ℝ) < b := by linarith
    have h3 : (1 : ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).2 (by have := Real.exp_one_lt_d9; norm_num at this; linarith)
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hX : Real.log 2 + 1 ≤ Real.log ((1 : ℝ) + b) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 6) (by linarith : (6 : ℝ) ≤ 1 + b)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs0 hb0)
    rw [Real.log_div hs0.ne' hb0.ne'] at hlog
    have hbl : (b : ℝ) * (Real.log ((1 : ℝ) + b) - Real.log b) ≤ 1 := by
      calc (b : ℝ) * (Real.log ((1 : ℝ) + b) - Real.log b)
          ≤ b * (((1 : ℝ) + b) / b - 1) := mul_le_mul_of_nonneg_left hlog hb0.le
        _ = 1 := by field_simp; ring
    have hD' := defic_eq 1 b le_rfl (by omega)
    rw [Nat.cast_one, Real.log_one, mul_zero, sub_zero, div_eq_mul_one_div] at hD'
    have hv : (0 : ℝ) < 1 / Real.log 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : ((1 : ℝ) + b) * Real.log ((1 : ℝ) + b) - b * Real.log b
        ≤ 1 + Real.log ((1 : ℝ) + b)) hv.le
    exact alg_big _ _ (Real.log 2) T _ _ (mul_one_div_cancel hs0.ne') (mul_one_div_cancel hL.ne')
      hu0.le (by linarith) hv.le hX (by linarith)
  · have hTu : 0 ≤ T * (1 / 2 - 1 / ((1 : ℝ) + b)) := mul_nonneg hT.le (by linarith)
    have hb5 : (b : ℝ) ≤ 4 := by exact_mod_cast (by omega : b ≤ 4)
    have hw : (b : ℝ) / 2 ≤ Real.log ((1 : ℝ) + b) * (1 / Real.log 2) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ hL]
      rcases Nat.lt_or_ge b 3 with h3 | h3
      · have hb2 : (b : ℝ) ≤ 2 := by exact_mod_cast (by omega : b ≤ 2)
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 1 + b)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - b) hL.le]
      · have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast h3
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 1 + b)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - b) hL.le]
    linarith

lemma key_le (T : ℝ) (hT : 0 < T) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    (if defic a b ≤ T then defic a b else 0) + a * Phi T a + b * Phi T b
      ≤ ((a : ℝ) + b) * Phi T (a + b) := by
  have hD0 := defic_nonneg a b
  have hD'D : (if defic a b ≤ T then defic a b else 0) ≤ defic a b := by split_ifs <;> linarith
  have hD'T : (if defic a b ≤ T then defic a b else 0) ≤ T := by split_ifs <;> linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hFa := mul_le_mul_of_nonneg_left (Phi_le_F T a ha) (by linarith : (0 : ℝ) ≤ a)
  have hFb := mul_le_mul_of_nonneg_left (Phi_le_F T b hb) (by linarith : (0 : ℝ) ≤ b)
  have hI := F_split a b ha hb
  have hnn : 0 ≤ ((a : ℝ) - 1) * ((b : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have hPhi : Phi T (a + b) = min (F ((a : ℝ) + b)) (T / 2 + 1 - T / ((a : ℝ) + b)) := by
    rw [Phi, if_neg (by omega), Nat.cast_add]
  rw [hPhi]
  rcases le_or_gt (F ((a : ℝ) + b)) (T / 2 + 1 - T / ((a : ℝ) + b)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h.le]
    have hs : ((a : ℝ) + b) * (T / 2 + 1 - T / ((a : ℝ) + b)) = ((a : ℝ) + b) * (T / 2 + 1) - T := by
      have : (0 : ℝ) < (a : ℝ) + b := by linarith
      field_simp
    rw [hs]
    have hb2 : 2 ≤ b := by
      by_contra hcon
      obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
      rw [show ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) = 2 by norm_num, F_two] at h
      linarith
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · obtain rfl : a = 1 := by omega
      rw [Phi_one, Nat.cast_one]
      by_cases hDT : defic 1 b ≤ T
      · have := F_le_of_good T hT b hb2 hDT
        rw [Nat.cast_one] at h
        linarith
      · rw [if_neg hDT]
        have := mul_Phi_le T b hb2
        linarith
    · have h1 := mul_Phi_le T a ha2
      have h2 := mul_Phi_le T b hb2
      linarith

/-- The potential dominates the good deficiency of a fork plus the potentials of the children. -/
lemma key (T : ℝ) (hT : 0 < T) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if defic a b ≤ T then defic a b else 0) + a * Phi T a + b * Phi T b
      ≤ ((a : ℝ) + b) * Phi T (a + b) := by
  rcases le_total a b with h | h
  · exact key_le T hT a b ha hb h
  · have := key_le T hT b a hb ha h
    rw [defic_comm b a hb ha, Nat.add_comm b a] at this
    linarith

lemma goodSum_le_Phi (T : ℝ) (hT : 0 < T) (t : FullTree) :
    goodSum T t ≤ (leaves t : ℝ) * Phi T (leaves t) := by
  induction t with
  | leaf => simp [goodSum, leaves, Phi_one]
  | node l r hl hr =>
    simp only [goodSum, leaves, Nat.cast_add]
    have := key T hT (leaves l) (leaves r) (leaves_pos l) (leaves_pos r)
    linarith

end GoodForks

open GoodForks

/-- Entropy identity: total leaf depth is `m * log2 m` plus the deficiencies of the forks. -/
theorem entropy_identity_tree (t : FullTree) :
    totalDepth t = (leaves t : ℝ) * Real.logb 2 (leaves t) + devSum t := by
  induction t with
  | leaf => simp [totalDepth, leaves, devSum]
  | node l r hl hr =>
    have hL := log_two_pos.ne'
    simp only [totalDepth, devSum, leaves, Nat.cast_add]
    rw [hl, hr, defic_eq _ _ (leaves_pos l) (leaves_pos r)]
    simp only [← Real.log_div_log]
    field_simp
    ring

/-- Lemma 3.4: the forks of deficiency at most `T` contribute at most `(T / 2 + 1) * m`. -/
theorem good_forks_bound (T : ℝ) (hT : 0 < T) (t : FullTree) (ht : 2 ≤ leaves t) :
    goodSum T t ≤ (T / 2 + 1) * leaves t := by
  have h1 := goodSum_le_Phi T hT t
  have h2 := mul_Phi_le T (leaves t) ht
  linarith
