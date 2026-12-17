import OMAStatements.S_mo_346267

-- Problem: Farthest points from the E7 and E6 root systems on the sphere
-- Upstream: formal-conjectures statements/mo-346267.lean:0 (declaration OMA.S_mo_346267.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P346267

open OMA.S_mo_346267

/-! ### 1. General reduction from `Farthest` to inner-product bounds -/

private lemma dist_eq_sqrt_of_norm_sq_two {x y : E} (hx : ‖x‖ ^ 2 = 2) (hy : ‖y‖ ^ 2 = 2) :
    dist x y = Real.sqrt (4 - 2 * inner ℝ x y) := by
  rw [dist_eq_norm]
  have hsq : ‖x - y‖ ^ 2 = 4 - 2 * inner ℝ x y := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma farthest_eq_of_inner {S A B : Set E} {m : ℝ}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hB_sub : B ⊆ S)
    (hS_norm : ∀ x ∈ S, ‖x‖ ^ 2 = 2)
    (hA_norm : ∀ a ∈ A, ‖a‖ ^ 2 = 2)
    (h_le : ∀ b ∈ B, ∀ a ∈ A, inner ℝ b a ≤ m)
    (h_att : ∀ b ∈ B, ∃ a ∈ A, m ≤ inner ℝ b a)
    (h_rig : ∀ x ∈ S, (∀ a ∈ A, inner ℝ x a ≤ m) → x ∈ B) :
    Farthest S A = B := by
  have hB_dist : ∀ b ∈ B, Metric.infDist b A = Real.sqrt (4 - 2 * m) := by
    intro b hb
    apply le_antisymm
    · rcases h_att b hb with ⟨a, ha, hma⟩
      calc Metric.infDist b A ≤ dist b a := Metric.infDist_le_dist_of_mem ha
        _ = Real.sqrt (4 - 2 * inner ℝ b a) :=
            dist_eq_sqrt_of_norm_sq_two (hS_norm b (hB_sub hb)) (hA_norm a ha)
        _ ≤ Real.sqrt (4 - 2 * m) := Real.sqrt_le_sqrt (by linarith)
    · rw [Metric.le_infDist hA_ne]
      intro a ha
      rw [dist_eq_sqrt_of_norm_sq_two (hS_norm b (hB_sub hb)) (hA_norm a ha)]
      exact Real.sqrt_le_sqrt (by linarith [h_le b hb a ha])
  have h_not_mem_lt : ∀ y ∈ S, y ∉ B → Metric.infDist y A < Real.sqrt (4 - 2 * m) := by
    intro y hy hyB
    have hex : ∃ a ∈ A, m < inner ℝ y a := by
      by_contra h
      push Not at h
      exact hyB (h_rig y hy h)
    rcases hex with ⟨a, ha, hma⟩
    have hnn : 0 ≤ 4 - 2 * inner ℝ y a := by
      have hsq : 0 ≤ ‖y - a‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, hS_norm y hy, hA_norm a ha] at hsq
      linarith
    calc Metric.infDist y A ≤ dist y a := Metric.infDist_le_dist_of_mem ha
      _ = Real.sqrt (4 - 2 * inner ℝ y a) :=
          dist_eq_sqrt_of_norm_sq_two (hS_norm y hy) (hA_norm a ha)
      _ < Real.sqrt (4 - 2 * m) := Real.sqrt_lt_sqrt hnn (by linarith)
  ext x
  constructor
  · rintro ⟨hxS, hmax⟩
    by_contra hxB
    rcases hB_ne with ⟨b, hb⟩
    have h1 : Real.sqrt (4 - 2 * m) ≤ Metric.infDist x A := by
      rw [← hB_dist b hb]
      exact hmax b (hB_sub hb)
    exact not_lt_of_ge h1 (h_not_mem_lt x hxS hxB)
  · intro hxB
    refine ⟨hB_sub hxB, fun y hyS => ?_⟩
    rw [hB_dist x hxB]
    by_cases hyB : y ∈ B
    · rw [hB_dist y hyB]
    · exact le_of_lt (h_not_mem_lt y hyS hyB)

/-! ### 2. Basic vector helpers and coordinate permutations -/

private lemma norm_sq_eq_sum (x : E) : ‖x‖ ^ 2 = ∑ k : Fin 8, (x.ofLp k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  congr 1; ext k; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum (x y : E) : inner ℝ x y = ∑ k : Fin 8, x.ofLp k * y.ofLp k := by
  rw [PiLp.inner_apply]
  congr 1; ext k; simp [mul_comm]

private def vec8 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : E :=
  WithLp.toLp 2 ![x0, x1, x2, x3, x4, x5, x6, x7]

private def permVec (σ : Equiv.Perm (Fin 8)) (x : E) : E :=
  WithLp.toLp 2 (fun k => x.ofLp (σ k))

private lemma permVec_apply (σ : Equiv.Perm (Fin 8)) (x : E) (k : Fin 8) :
    (permVec σ x).ofLp k = x.ofLp (σ k) := rfl

private lemma permVec_inv (σ : Equiv.Perm (Fin 8)) (x : E) :
    permVec σ⁻¹ (permVec σ x) = x := by
  ext k
  simp [permVec]

private lemma permVec_sum (σ : Equiv.Perm (Fin 8)) (x : E) :
    ∑ k : Fin 8, (permVec σ x).ofLp k = ∑ k : Fin 8, x.ofLp k :=
  Equiv.sum_comp σ (fun k => x.ofLp k)

private lemma permVec_norm_sq (σ : Equiv.Perm (Fin 8)) (x : E) :
    ‖permVec σ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  exact Equiv.sum_comp σ (fun k => (x.ofLp k) ^ 2)

private lemma permVec_inner (σ : Equiv.Perm (Fin 8)) (x y : E) :
    inner ℝ (permVec σ x) (permVec σ y) = inner ℝ x y := by
  rw [inner_eq_sum, inner_eq_sum]
  exact Equiv.sum_comp σ (fun k => x.ofLp k * y.ofLp k)

private lemma permVec_mem_E7roots (σ : Equiv.Perm (Fin 8)) {x : E} (hx : x ∈ E7roots) :
    permVec σ x ∈ E7roots := by
  rcases hx with ⟨i, j, hij, hcoord⟩ | ⟨hhalf, hsum⟩
  · left
    refine ⟨σ⁻¹ i, σ⁻¹ j, fun h => hij (σ⁻¹.injective h), fun k => ?_⟩
    rw [permVec_apply, hcoord (σ k)]
    have hi : (σ k = i) ↔ (k = σ⁻¹ i) :=
      ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
    have hj : (σ k = j) ↔ (k = σ⁻¹ j) :=
      ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
    simp only [hi, hj]
  · right
    refine ⟨fun k => hhalf (σ k), ?_⟩
    rw [permVec_sum]
    exact hsum

private lemma permVec_mem_E7dualMin (σ : Equiv.Perm (Fin 8)) {v : E} (hv : v ∈ E7dualMin) :
    permVec σ v ∈ E7dualMin := by
  rcases hv with ⟨hsum, hnorm, hint⟩
  refine ⟨by rw [permVec_sum]; exact hsum, by rw [permVec_norm_sq]; exact hnorm, fun r hr => ?_⟩
  have h1 : inner ℝ (permVec σ v) r = inner ℝ v (permVec σ⁻¹ r) := by
    have := permVec_inner σ v (permVec σ⁻¹ r)
    rw [show permVec σ (permVec σ⁻¹ r) = r by ext k; simp [permVec]] at this
    exact this
  rw [h1]
  exact hint (permVec σ⁻¹ r) (permVec_mem_E7roots σ⁻¹ hr)

private def Preserves01 (σ : Equiv.Perm (Fin 8)) : Prop :=
  (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)

private lemma Preserves01.symm {σ : Equiv.Perm (Fin 8)} (h : Preserves01 σ) :
    Preserves01 σ⁻¹ := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; exact ⟨(Equiv.symm_apply_eq σ).mpr h0.symm, (Equiv.symm_apply_eq σ).mpr h1.symm⟩
  · right; exact ⟨(Equiv.symm_apply_eq σ).mpr h1.symm, (Equiv.symm_apply_eq σ).mpr h0.symm⟩

private lemma permVec_add01 {σ : Equiv.Perm (Fin 8)} (hσ : Preserves01 σ) (x : E) :
    (permVec σ x).ofLp 0 + (permVec σ x).ofLp 1 = x.ofLp 0 + x.ofLp 1 := by
  rcases hσ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [permVec, h0, h1]
  · simp [permVec, h0, h1, add_comm]

private lemma permVec_mem_E6roots {σ : Equiv.Perm (Fin 8)} (hσ : Preserves01 σ)
    {x : E} (hx : x ∈ E6roots) : permVec σ x ∈ E6roots := by
  refine ⟨permVec_mem_E7roots σ hx.1, ?_⟩
  rw [permVec_add01 hσ]
  exact hx.2

private lemma permVec_mem_E6dualMin {σ : Equiv.Perm (Fin 8)} (hσ : Preserves01 σ)
    {v : E} (hv : v ∈ E6dualMin) : permVec σ v ∈ E6dualMin := by
  rcases hv with ⟨hsum, h01, hnorm, hint⟩
  refine ⟨by rw [permVec_sum]; exact hsum, by rw [permVec_add01 hσ]; exact h01,
    by rw [permVec_norm_sq]; exact hnorm, fun r hr => ?_⟩
  have h1 : inner ℝ (permVec σ v) r = inner ℝ v (permVec σ⁻¹ r) := by
    have := permVec_inner σ v (permVec σ⁻¹ r)
    rw [show permVec σ (permVec σ⁻¹ r) = r by ext k; simp [permVec]] at this
    exact this
  rw [h1]
  exact hint (permVec σ⁻¹ r) (permVec_mem_E6roots hσ.symm hr)

/-! ### 3. Sorting permutations -/

private lemma exists_perm_antitone (x : E) :
    ∃ σ : Equiv.Perm (Fin 8), Antitone (fun k => (permVec σ x).ofLp k) := by
  let σ : Equiv.Perm (Fin 8) := Tuple.sort (fun k : Fin 8 => -x.ofLp k)
  refine ⟨σ, fun i j hij => ?_⟩
  have h := Tuple.monotone_sort (fun k : Fin 8 => -x.ofLp k) hij
  simp only [Function.comp_apply] at h
  change x.ofLp (σ j) ≤ x.ofLp (σ i)
  linarith

private def lift6 (τ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 8) where
  toFun k := if h : k.1 < 2 then k else ⟨(τ ⟨k.1 - 2, by omega⟩).1 + 2, by omega⟩
  invFun k := if h : k.1 < 2 then k else ⟨(τ⁻¹ ⟨k.1 - 2, by omega⟩).1 + 2, by omega⟩
  left_inv k := by
    by_cases h : k.1 < 2
    · simp [h]
    · have h1 : ¬ ((τ ⟨k.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      ext
      simp only [h, ↓reduceDIte, h1]
      have hsub : (⟨(τ ⟨k.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 6) =
          τ ⟨k.1 - 2, by omega⟩ := by ext; simp
      have hinv : τ⁻¹ (τ ⟨k.1 - 2, by omega⟩) = ⟨k.1 - 2, by omega⟩ := by simp
      rw [hsub, hinv]
      dsimp; omega
  right_inv k := by
    by_cases h : k.1 < 2
    · simp [h]
    · have h1 : ¬ ((τ⁻¹ ⟨k.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      ext
      simp only [h, ↓reduceDIte, h1]
      have hsub : (⟨(τ⁻¹ ⟨k.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin 6) =
          τ⁻¹ ⟨k.1 - 2, by omega⟩ := by ext; simp
      have hinv : τ (τ⁻¹ ⟨k.1 - 2, by omega⟩) = ⟨k.1 - 2, by omega⟩ := by simp
      rw [hsub, hinv]
      dsimp; omega

private lemma exists_perm6_sorted (x : E) (h01 : x.ofLp 0 + x.ofLp 1 = 0) :
    ∃ σ : Equiv.Perm (Fin 8), Preserves01 σ ∧
      0 ≤ (permVec σ x).ofLp 0 ∧
      (permVec σ x).ofLp 3 ≤ (permVec σ x).ofLp 2 ∧
      (permVec σ x).ofLp 4 ≤ (permVec σ x).ofLp 3 ∧
      (permVec σ x).ofLp 5 ≤ (permVec σ x).ofLp 4 ∧
      (permVec σ x).ofLp 6 ≤ (permVec σ x).ofLp 5 ∧
      (permVec σ x).ofLp 7 ≤ (permVec σ x).ofLp 6 := by
  let σ1 : Equiv.Perm (Fin 8) := if 0 ≤ x.ofLp 0 then 1 else Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 6) := Tuple.sort (fun i : Fin 6 => -x.ofLp ⟨i.1 + 2, by omega⟩)
  let σ : Equiv.Perm (Fin 8) := σ1 * lift6 τ
  have hlift0 : lift6 τ 0 = 0 := by simp [lift6]
  have hlift1 : lift6 τ 1 = 1 := by simp [lift6]
  have hσ1_ge2 : ∀ k : Fin 8, 2 ≤ k.1 → σ1 k = k := by
    intro k hk
    dsimp [σ1]
    split_ifs
    · rfl
    · apply Equiv.swap_apply_of_ne_of_ne <;> intro heq <;> subst heq <;> omega
  have hσ_ge2 : ∀ i : Fin 6, σ ⟨i.1 + 2, by omega⟩ = ⟨(τ i).1 + 2, by omega⟩ := by
    intro i
    change σ1 (lift6 τ ⟨i.1 + 2, by omega⟩) = _
    have hlt : ¬ (i.1 + 2 < 2) := by omega
    have h1 : lift6 τ ⟨i.1 + 2, by omega⟩ = ⟨(τ i).1 + 2, by omega⟩ := by
      ext
      simp only [lift6, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
      have hi : (⟨i.1 + 2 - 2, by omega⟩ : Fin 6) = i := by ext; simp
      rw [hi]
    rw [h1, hσ1_ge2 _ (by dsimp; omega)]
  have hmono : ∀ i j : Fin 6, i ≤ j →
      (permVec σ x).ofLp ⟨j.1 + 2, by omega⟩ ≤ (permVec σ x).ofLp ⟨i.1 + 2, by omega⟩ := by
    intro i j hij
    rw [permVec_apply, permVec_apply, hσ_ge2 i, hσ_ge2 j]
    have h := Tuple.monotone_sort (fun k : Fin 6 => -x.ofLp ⟨k.1 + 2, by omega⟩) hij
    simp only [Function.comp_apply] at h
    linarith
  refine ⟨σ, ?_, ?_, hmono 0 1 (by decide), hmono 1 2 (by decide),
    hmono 2 3 (by decide), hmono 3 4 (by decide), hmono 4 5 (by decide)⟩
  · change (σ1 (lift6 τ 0) = 0 ∧ σ1 (lift6 τ 1) = 1) ∨
        (σ1 (lift6 τ 0) = 1 ∧ σ1 (lift6 τ 1) = 0)
    rw [hlift0, hlift1]
    dsimp [σ1]
    split_ifs
    · left; simp
    · right; simp
  · rw [permVec_apply]
    change 0 ≤ x.ofLp (σ1 (lift6 τ 0))
    rw [hlift0]
    dsimp [σ1]
    split_ifs with h0
    · simpa using h0
    · simp only [Equiv.swap_apply_left]
      linarith

/-! ### 4. Norms, Cauchy-Schwarz integrality, and canonical vectors -/

private lemma E7roots_norm_sq {r : E} (hr : r ∈ E7roots) : ‖r‖ ^ 2 = 2 := by
  rw [norm_sq_eq_sum]
  rcases hr with ⟨i, j, hij, hcoord⟩ | ⟨hhalf, _⟩
  · have h1 : ∀ k : Fin 8, (r.ofLp k) ^ 2 =
        (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
      intro k
      rw [hcoord k]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    simp [h1, Finset.sum_add_distrib]; norm_num
  · have h1 : ∀ k : Fin 8, (r.ofLp k) ^ 2 = 1 / 4 := by
      intro k
      rcases hhalf k with h | h <;> rw [h] <;> norm_num
    simp [h1]; norm_num

private lemma E7roots_sum {r : E} (hr : r ∈ E7roots) : ∑ k : Fin 8, r.ofLp k = 0 := by
  rcases hr with ⟨i, j, _, hcoord⟩ | ⟨_, hsum⟩
  · simp [hcoord]
  · exact hsum

private lemma E7roots_sub_sphere7 : E7roots ⊆ sphere7 :=
  fun _ hr => ⟨E7roots_sum hr, E7roots_norm_sq hr⟩

private lemma E6roots_sub_sphere6 : E6roots ⊆ sphere6 :=
  fun _ hr => ⟨E7roots_sum hr.1, hr.2, E7roots_norm_sq hr.1⟩

private lemma scaled_E7dualMin_sub_sphere7 : scaled (Real.sqrt (4 / 3)) E7dualMin ⊆ sphere7 := by
  rintro _ ⟨v, ⟨hsum, hnorm, _⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · change ∑ k : Fin 8, Real.sqrt (4 / 3) * v.ofLp k = 0
    rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), hnorm]
    norm_num

private lemma scaled_E6dualMin_sub_sphere6 : scaled (Real.sqrt (3 / 2)) E6dualMin ⊆ sphere6 := by
  rintro _ ⟨v, ⟨hsum, h01, hnorm, _⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · change ∑ k : Fin 8, Real.sqrt (3 / 2) * v.ofLp k = 0
    rw [← Finset.mul_sum, hsum, mul_zero]
  · change Real.sqrt (3 / 2) * v.ofLp 0 + Real.sqrt (3 / 2) * v.ofLp 1 = 0
    rw [← mul_add, h01, mul_zero]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), hnorm]
    norm_num

private lemma inner_le_one_of_E7dualMin {v r : E} (hv : v ∈ E7dualMin) (hr : r ∈ E7roots) :
    inner ℝ v r ≤ 1 := by
  rcases hv.2.2 r hr with ⟨n, hn⟩
  have hcs : |inner ℝ v r| ≤ ‖v‖ * ‖r‖ := abs_real_inner_le_norm v r
  have hsq : (inner ℝ v r) ^ 2 ≤ ‖v‖ ^ 2 * ‖r‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hcs
    nlinarith [sq_abs (inner ℝ v r)]
  rw [hv.2.1, E7roots_norm_sq hr, hn] at hsq
  have hni : n < 2 := by
    by_contra h
    push Not at h
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    nlinarith
  have hn1 : n ≤ 1 := by omega
  rw [hn]
  exact_mod_cast hn1

private lemma inner_le_one_of_E6dualMin {v r : E} (hv : v ∈ E6dualMin) (hr : r ∈ E6roots) :
    inner ℝ v r ≤ 1 := by
  rcases hv.2.2.2 r hr with ⟨n, hn⟩
  have hcs : |inner ℝ v r| ≤ ‖v‖ * ‖r‖ := abs_real_inner_le_norm v r
  have hsq : (inner ℝ v r) ^ 2 ≤ ‖v‖ ^ 2 * ‖r‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hcs
    nlinarith [sq_abs (inner ℝ v r)]
  rw [hv.2.2.1, E7roots_norm_sq hr.1, hn] at hsq
  have hni : n < 2 := by
    by_contra h
    push Not at h
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    nlinarith
  have hn1 : n ≤ 1 := by omega
  rw [hn]
  exact_mod_cast hn1

/-! ### 5. Explicit canonical vectors -/

private noncomputable def r7a : E := vec8 1 0 0 0 0 0 0 (-1)
private noncomputable def r7b : E := vec8 (1/2) (1/2) (1/2) (1/2) (-1/2) (-1/2) (-1/2) (-1/2)
private noncomputable def u7a : E := vec8 (3/4) (3/4) (-1/4) (-1/4) (-1/4) (-1/4) (-1/4) (-1/4)
private noncomputable def u7b : E := vec8 (1/4) (1/4) (1/4) (1/4) (1/4) (1/4) (-3/4) (-3/4)

private noncomputable def r6a : E := vec8 1 (-1) 0 0 0 0 0 0
private noncomputable def r6b : E := vec8 0 0 1 0 0 0 0 (-1)
private noncomputable def r6c : E := vec8 (1/2) (-1/2) (1/2) (1/2) (1/2) (-1/2) (-1/2) (-1/2)
private noncomputable def w6a : E := vec8 0 0 (2/3) (2/3) (-1/3) (-1/3) (-1/3) (-1/3)
private noncomputable def w6b : E := vec8 0 0 (1/3) (1/3) (1/3) (1/3) (-2/3) (-2/3)
private noncomputable def w6c : E := vec8 (1/2) (-1/2) (5/6) (-1/6) (-1/6) (-1/6) (-1/6) (-1/6)
private noncomputable def w6d : E := vec8 (1/2) (-1/2) (1/6) (1/6) (1/6) (1/6) (1/6) (-5/6)

private lemma r7a_mem : r7a ∈ E7roots := by
  left; refine ⟨0, 7, by decide, fun k => ?_⟩
  fin_cases k <;> simp [r7a, vec8]

private lemma r7b_mem : r7b ∈ E7roots := by
  right
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [r7b, vec8] <;> norm_num
  · rw [Fin.sum_univ_eight]; simp [r7b, vec8]; norm_num

private lemma r6a_mem : r6a ∈ E6roots := by
  refine ⟨?_, by simp [r6a, vec8]⟩
  left; refine ⟨0, 1, by decide, fun k => ?_⟩
  fin_cases k <;> simp [r6a, vec8]

private lemma r6b_mem : r6b ∈ E6roots := by
  refine ⟨?_, by simp [r6b, vec8]⟩
  left; refine ⟨2, 7, by decide, fun k => ?_⟩
  fin_cases k <;> simp [r6b, vec8]

private lemma r6c_mem : r6c ∈ E6roots := by
  refine ⟨?_, by simp [r6c, vec8]; norm_num⟩
  right
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [r6c, vec8] <;> norm_num
  · rw [Fin.sum_univ_eight]; simp [r6c, vec8]; norm_num

private lemma inner_with_type1 {v r : E} {i j : Fin 8}
    (hcoord : ∀ k : Fin 8, r.ofLp k = (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0) :
    inner ℝ v r = v.ofLp i - v.ofLp j := by
  rw [inner_eq_sum]
  have h1 : ∀ k : Fin 8, v.ofLp k * r.ofLp k =
      (if k = i then v.ofLp i else 0) - (if k = j then v.ofLp j else 0) := by
    intro k
    rw [hcoord k]
    split_ifs <;> simp_all
  simp [h1]

private lemma u7a_mem : u7a ∈ E7dualMin := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eight]; simp [u7a, vec8]; norm_num
  · rw [norm_sq_eq_sum, Fin.sum_univ_eight]; simp [u7a, vec8]; norm_num
  · intro r hr
    rcases hr with ⟨i, j, _, hcoord⟩ | ⟨hhalf, hsum⟩
    · rw [inner_with_type1 hcoord]
      have hvals : ∀ k : Fin 8, u7a.ofLp k = 3/4 ∨ u7a.ofLp k = -1/4 := by
        intro k; fin_cases k <;> simp [u7a, vec8]
      rcases hvals i with hi | hi <;> rcases hvals j with hj | hj
      · exact ⟨0, by rw [hi, hj]; norm_num⟩
      · exact ⟨1, by rw [hi, hj]; norm_num⟩
      · exact ⟨-1, by rw [hi, hj]; norm_num⟩
      · exact ⟨0, by rw [hi, hj]; norm_num⟩
    · rw [Fin.sum_univ_eight] at hsum
      have hval : inner ℝ u7a r = r.ofLp 0 + r.ofLp 1 := by
        rw [inner_eq_sum, Fin.sum_univ_eight]
        simp only [u7a, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hval]
      rcases hhalf 0 with h0 | h0 <;> rcases hhalf 1 with h1 | h1
      · exact ⟨1, by rw [h0, h1]; norm_num⟩
      · exact ⟨0, by rw [h0, h1]; norm_num⟩
      · exact ⟨0, by rw [h0, h1]; norm_num⟩
      · exact ⟨-1, by rw [h0, h1]; norm_num⟩

private lemma u7b_mem : u7b ∈ E7dualMin := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eight]; simp [u7b, vec8]; norm_num
  · rw [norm_sq_eq_sum, Fin.sum_univ_eight]; simp [u7b, vec8]; norm_num
  · intro r hr
    rcases hr with ⟨i, j, _, hcoord⟩ | ⟨hhalf, hsum⟩
    · rw [inner_with_type1 hcoord]
      have hvals : ∀ k : Fin 8, u7b.ofLp k = 1/4 ∨ u7b.ofLp k = -3/4 := by
        intro k; fin_cases k <;> simp [u7b, vec8]
      rcases hvals i with hi | hi <;> rcases hvals j with hj | hj
      · exact ⟨0, by rw [hi, hj]; norm_num⟩
      · exact ⟨1, by rw [hi, hj]; norm_num⟩
      · exact ⟨-1, by rw [hi, hj]; norm_num⟩
      · exact ⟨0, by rw [hi, hj]; norm_num⟩
    · rw [Fin.sum_univ_eight] at hsum
      have hval : inner ℝ u7b r = -(r.ofLp 6 + r.ofLp 7) := by
        rw [inner_eq_sum, Fin.sum_univ_eight]
        simp only [u7b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hval]
      rcases hhalf 6 with h6 | h6 <;> rcases hhalf 7 with h7 | h7
      · exact ⟨-1, by rw [h6, h7]; norm_num⟩
      · exact ⟨0, by rw [h6, h7]; norm_num⟩
      · exact ⟨0, by rw [h6, h7]; norm_num⟩
      · exact ⟨1, by rw [h6, h7]; norm_num⟩

private lemma E6roots_type1_dichotomy {r : E} {i j : Fin 8} (hij : i ≠ j)
    (hcoord : ∀ k : Fin 8, r.ofLp k = (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0)
    (h01 : r.ofLp 0 + r.ofLp 1 = 0) :
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∨ (2 ≤ i.1 ∧ 2 ≤ j.1) := by
  have h0 := hcoord 0
  have h1 := hcoord 1
  fin_cases i <;> fin_cases j <;> simp_all

private lemma w6a_mem : w6a ∈ E6dualMin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eight]; simp [w6a, vec8]; norm_num
  · simp [w6a, vec8]
  · rw [norm_sq_eq_sum, Fin.sum_univ_eight]; simp [w6a, vec8]; norm_num
  · intro r ⟨hr7, h01⟩
    rcases hr7 with ⟨i, j, hij, hcoord⟩ | ⟨hhalf, hsum⟩
    · rw [inner_with_type1 hcoord]
      rcases E6roots_type1_dichotomy hij hcoord h01 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hi2, hj2⟩
      · exact ⟨0, by simp [w6a, vec8]⟩
      · exact ⟨0, by simp [w6a, vec8]⟩
      · have hvals : ∀ k : Fin 8, 2 ≤ k.1 → w6a.ofLp k = 2/3 ∨ w6a.ofLp k = -1/3 := by
          intro k hk; fin_cases k <;> simp [w6a, vec8] at hk ⊢
        rcases hvals i hi2 with hi | hi <;> rcases hvals j hj2 with hj | hj
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
        · exact ⟨1, by rw [hi, hj]; norm_num⟩
        · exact ⟨-1, by rw [hi, hj]; norm_num⟩
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
    · rw [Fin.sum_univ_eight] at hsum
      have hval : inner ℝ w6a r = r.ofLp 2 + r.ofLp 3 := by
        rw [inner_eq_sum, Fin.sum_univ_eight]
        simp only [w6a, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hval]
      rcases hhalf 2 with h2 | h2 <;> rcases hhalf 3 with h3 | h3
      · exact ⟨1, by rw [h2, h3]; norm_num⟩
      · exact ⟨0, by rw [h2, h3]; norm_num⟩
      · exact ⟨0, by rw [h2, h3]; norm_num⟩
      · exact ⟨-1, by rw [h2, h3]; norm_num⟩

private lemma w6b_mem : w6b ∈ E6dualMin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eight]; simp [w6b, vec8]; norm_num
  · simp [w6b, vec8]
  · rw [norm_sq_eq_sum, Fin.sum_univ_eight]; simp [w6b, vec8]; norm_num
  · intro r ⟨hr7, h01⟩
    rcases hr7 with ⟨i, j, hij, hcoord⟩ | ⟨hhalf, hsum⟩
    · rw [inner_with_type1 hcoord]
      rcases E6roots_type1_dichotomy hij hcoord h01 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hi2, hj2⟩
      · exact ⟨0, by simp [w6b, vec8]⟩
      · exact ⟨0, by simp [w6b, vec8]⟩
      · have hvals : ∀ k : Fin 8, 2 ≤ k.1 → w6b.ofLp k = 1/3 ∨ w6b.ofLp k = -2/3 := by
          intro k hk; fin_cases k <;> simp [w6b, vec8] at hk ⊢
        rcases hvals i hi2 with hi | hi <;> rcases hvals j hj2 with hj | hj
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
        · exact ⟨1, by rw [hi, hj]; norm_num⟩
        · exact ⟨-1, by rw [hi, hj]; norm_num⟩
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
    · rw [Fin.sum_univ_eight] at hsum
      have hval : inner ℝ w6b r = -(r.ofLp 6 + r.ofLp 7) := by
        rw [inner_eq_sum, Fin.sum_univ_eight]
        simp only [w6b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hval]
      rcases hhalf 6 with h6 | h6 <;> rcases hhalf 7 with h7 | h7
      · exact ⟨-1, by rw [h6, h7]; norm_num⟩
      · exact ⟨0, by rw [h6, h7]; norm_num⟩
      · exact ⟨0, by rw [h6, h7]; norm_num⟩
      · exact ⟨1, by rw [h6, h7]; norm_num⟩

private lemma w6c_mem : w6c ∈ E6dualMin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eight]; simp [w6c, vec8]; norm_num
  · simp [w6c, vec8]; norm_num
  · rw [norm_sq_eq_sum, Fin.sum_univ_eight]; simp [w6c, vec8]; norm_num
  · intro r ⟨hr7, h01⟩
    rcases hr7 with ⟨i, j, hij, hcoord⟩ | ⟨hhalf, hsum⟩
    · rw [inner_with_type1 hcoord]
      rcases E6roots_type1_dichotomy hij hcoord h01 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hi2, hj2⟩
      · exact ⟨1, by simp [w6c, vec8]; norm_num⟩
      · exact ⟨-1, by simp [w6c, vec8]; norm_num⟩
      · have hvals : ∀ k : Fin 8, 2 ≤ k.1 → w6c.ofLp k = 5/6 ∨ w6c.ofLp k = -1/6 := by
          intro k hk; fin_cases k <;> simp [w6c, vec8] at hk ⊢
        rcases hvals i hi2 with hi | hi <;> rcases hvals j hj2 with hj | hj
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
        · exact ⟨1, by rw [hi, hj]; norm_num⟩
        · exact ⟨-1, by rw [hi, hj]; norm_num⟩
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
    · rw [Fin.sum_univ_eight] at hsum
      have hval : inner ℝ w6c r = r.ofLp 0 + r.ofLp 2 := by
        rw [inner_eq_sum, Fin.sum_univ_eight]
        simp only [w6c, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hval]
      rcases hhalf 0 with h0 | h0 <;> rcases hhalf 2 with h2 | h2
      · exact ⟨1, by rw [h0, h2]; norm_num⟩
      · exact ⟨0, by rw [h0, h2]; norm_num⟩
      · exact ⟨0, by rw [h0, h2]; norm_num⟩
      · exact ⟨-1, by rw [h0, h2]; norm_num⟩

private lemma w6d_mem : w6d ∈ E6dualMin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eight]; simp [w6d, vec8]; norm_num
  · simp [w6d, vec8]; norm_num
  · rw [norm_sq_eq_sum, Fin.sum_univ_eight]; simp [w6d, vec8]; norm_num
  · intro r ⟨hr7, h01⟩
    rcases hr7 with ⟨i, j, hij, hcoord⟩ | ⟨hhalf, hsum⟩
    · rw [inner_with_type1 hcoord]
      rcases E6roots_type1_dichotomy hij hcoord h01 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hi2, hj2⟩
      · exact ⟨1, by simp [w6d, vec8]; norm_num⟩
      · exact ⟨-1, by simp [w6d, vec8]; norm_num⟩
      · have hvals : ∀ k : Fin 8, 2 ≤ k.1 → w6d.ofLp k = 1/6 ∨ w6d.ofLp k = -5/6 := by
          intro k hk; fin_cases k <;> simp [w6d, vec8] at hk ⊢
        rcases hvals i hi2 with hi | hi <;> rcases hvals j hj2 with hj | hj
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
        · exact ⟨1, by rw [hi, hj]; norm_num⟩
        · exact ⟨-1, by rw [hi, hj]; norm_num⟩
        · exact ⟨0, by rw [hi, hj]; norm_num⟩
    · rw [Fin.sum_univ_eight] at hsum
      have hval : inner ℝ w6d r = r.ofLp 0 - r.ofLp 7 := by
        rw [inner_eq_sum, Fin.sum_univ_eight]
        simp only [w6d, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hval]
      rcases hhalf 0 with h0 | h0 <;> rcases hhalf 7 with h7 | h7
      · exact ⟨0, by rw [h0, h7]; norm_num⟩
      · exact ⟨1, by rw [h0, h7]; norm_num⟩
      · exact ⟨-1, by rw [h0, h7]; norm_num⟩
      · exact ⟨0, by rw [h0, h7]; norm_num⟩

/-! ### 6. The four Handelman algebraic rigidity lemmas -/

private lemma eq_vec8_of_coords {x : E} {c0 c1 c2 c3 c4 c5 c6 c7 : ℝ}
    (h0 : x.ofLp 0 = c0) (h1 : x.ofLp 1 = c1) (h2 : x.ofLp 2 = c2) (h3 : x.ofLp 3 = c3)
    (h4 : x.ofLp 4 = c4) (h5 : x.ofLp 5 = c5) (h6 : x.ofLp 6 = c6) (h7 : x.ofLp 7 = c7) :
    x = vec8 c0 c1 c2 c3 c4 c5 c6 c7 := by
  ext k
  fin_cases k <;> simp [vec8, h0, h1, h2, h3, h4, h5, h6, h7]

private lemma case1_alg {a0 a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (h01 : a1 ≤ a0) (h12 : a2 ≤ a1) (h23 : a3 ≤ a2) (h34 : a4 ≤ a3)
    (h45 : a5 ≤ a4) (h56 : a6 ≤ a5) (h67 : a7 ≤ a6)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 = 0)
    (hu1 : a0 - a7 ≤ 1) (hu2 : a0 + a1 + a2 + a3 ≤ 1)
    (hsq : a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2 = 3 / 2) :
    (a0 = 3/4 ∧ a1 = 3/4 ∧ a2 = -1/4 ∧ a3 = -1/4 ∧ a4 = -1/4 ∧ a5 = -1/4 ∧ a6 = -1/4 ∧ a7 = -1/4) ∨
    (a0 = 1/4 ∧ a1 = 1/4 ∧ a2 = 1/4 ∧ a3 = 1/4 ∧ a4 = 1/4 ∧ a5 = 1/4 ∧ a6 = -3/4 ∧ a7 = -3/4) := by
  set d0 := a0 - a1
  set d1 := a1 - a2
  set d2 := a2 - a3
  set d3 := a3 - a4
  set d4 := a4 - a5
  set d5 := a5 - a6
  set d6 := a6 - a7
  set u1 := 1 - a0 + a7
  set u2 := 1 - a0 - a1 - a2 - a3
  have hd0 : 0 ≤ d0 := by linarith
  have hd1 : 0 ≤ d1 := by linarith
  have hd2 : 0 ≤ d2 := by linarith
  have hd3 : 0 ≤ d3 := by linarith
  have hd4 : 0 ≤ d4 := by linarith
  have hd5 : 0 ≤ d5 := by linarith
  have hd6 : 0 ≤ d6 := by linarith
  have hhu1 : 0 ≤ u1 := by linarith
  have hhu2 : 0 ≤ u2 := by linarith
  have hp15 : 0 ≤ d1 * d5 := mul_nonneg hd1 hd5
  have hzero : (5 / 8 : ℝ) * d0 + (3 / 8 : ℝ) * d2 + (3 / 4 : ℝ) * d3 + (3 / 8 : ℝ) * d4 +
      (5 / 8 : ℝ) * d6 + (5 / 4 : ℝ) * u1 + (2 : ℝ) * (d1 * d5) ≤ 0 := by
    have hrest : 0 ≤
      (7 / 8 : ℝ) * (d0 * d1) + (1 / 2 : ℝ) * (d0 * d4) + (15 / 8 : ℝ) * (d0 * d5) +
      (3 / 2 : ℝ) * (d0 * d6) + (1 : ℝ) * (d0 * u1) + (1 / 8 : ℝ) * (d1 * d2) +
      (1 / 4 : ℝ) * (d1 * d3) + (9 / 8 : ℝ) * (d1 * d4) + (15 / 8 : ℝ) * (d1 * d6) +
      (7 / 4 : ℝ) * (d1 * u1) + (1 : ℝ) * (d2 * d3) + (3 / 2 : ℝ) * (d2 * d4) +
      (9 / 8 : ℝ) * (d2 * d5) + (1 / 2 : ℝ) * (d2 * d6) + (3 / 2 : ℝ) * (d2 * u2) +
      (1 : ℝ) * (d3 * d4) + (1 / 4 : ℝ) * (d3 * d5) + (5 / 4 : ℝ) * (d3 * u2) +
      (1 / 8 : ℝ) * (d4 * d5) + (3 / 2 : ℝ) * (d4 * u2) + (7 / 8 : ℝ) * (d5 * d6) +
      (7 / 4 : ℝ) * (d5 * u1) + (1 : ℝ) * (d6 * u1) + (1 / 4 : ℝ) * (u1 * u2) := by positivity
    have hid : (3 / 2 : ℝ) - (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2) =
        (5 / 8 : ℝ) * d0 + (3 / 8 : ℝ) * d2 + (3 / 4 : ℝ) * d3 + (3 / 8 : ℝ) * d4 +
        (5 / 8 : ℝ) * d6 + (5 / 4 : ℝ) * u1 + (2 : ℝ) * (d1 * d5) +
        ((7 / 8 : ℝ) * (d0 * d1) + (1 / 2 : ℝ) * (d0 * d4) + (15 / 8 : ℝ) * (d0 * d5) +
        (3 / 2 : ℝ) * (d0 * d6) + (1 : ℝ) * (d0 * u1) + (1 / 8 : ℝ) * (d1 * d2) +
        (1 / 4 : ℝ) * (d1 * d3) + (9 / 8 : ℝ) * (d1 * d4) + (15 / 8 : ℝ) * (d1 * d6) +
        (7 / 4 : ℝ) * (d1 * u1) + (1 : ℝ) * (d2 * d3) + (3 / 2 : ℝ) * (d2 * d4) +
        (9 / 8 : ℝ) * (d2 * d5) + (1 / 2 : ℝ) * (d2 * d6) + (3 / 2 : ℝ) * (d2 * u2) +
        (1 : ℝ) * (d3 * d4) + (1 / 4 : ℝ) * (d3 * d5) + (5 / 4 : ℝ) * (d3 * u2) +
        (1 / 8 : ℝ) * (d4 * d5) + (3 / 2 : ℝ) * (d4 * u2) + (7 / 8 : ℝ) * (d5 * d6) +
        (7 / 4 : ℝ) * (d5 * u1) + (1 : ℝ) * (d6 * u1) + (1 / 4 : ℝ) * (u1 * u2)) := by
      have ha7 : a7 = -(a0 + a1 + a2 + a3 + a4 + a5 + a6) := by linarith only [hsum]
      dsimp only [d0, d1, d2, d3, d4, d5, d6, u1, u2]
      rw [ha7]; ring
    linarith only [hrest, hid, hsq]
  have h0 : d0 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  have h2 : d2 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  have h3 : d3 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  have h4 : d4 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  have h6 : d6 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  have h7 : u1 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  have h15 : d1 * d5 = 0 := by linarith only [hzero, hd0, hd2, hd3, hd4, hd6, hhu1, hp15]
  clear hzero hp15 hsq
  rcases mul_eq_zero.mp h15 with h1 | h5
  · right; refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

private lemma case2_alg {a0 a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (h01 : a1 ≤ a0) (h12 : a2 ≤ a1) (h23 : a3 ≤ a2) (h34 : a4 ≤ a3)
    (h45 : a5 ≤ a4) (h56 : a6 ≤ a5) (h67 : a7 ≤ a6)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 = 0)
    (hu1 : a0 + a1 ≤ 1) (hu2 : -(a6 + a7) ≤ 1)
    (hsq : a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2 = 2) :
    (a0 = 1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = -1) ∨
    (a0 = 1/2 ∧ a1 = 1/2 ∧ a2 = 1/2 ∧ a3 = 1/2 ∧ a4 = -1/2 ∧ a5 = -1/2 ∧ a6 = -1/2 ∧ a7 = -1/2) := by
  set d0 := a0 - a1
  set d1 := a1 - a2
  set d2 := a2 - a3
  set d3 := a3 - a4
  set d4 := a4 - a5
  set d5 := a5 - a6
  set d6 := a6 - a7
  set u1 := 1 - a0 - a1
  set u2 := 1 + a6 + a7
  have hd0 : 0 ≤ d0 := by linarith
  have hd1 : 0 ≤ d1 := by linarith
  have hd2 : 0 ≤ d2 := by linarith
  have hd3 : 0 ≤ d3 := by linarith
  have hd4 : 0 ≤ d4 := by linarith
  have hd5 : 0 ≤ d5 := by linarith
  have hd6 : 0 ≤ d6 := by linarith
  have hhu1 : 0 ≤ u1 := by linarith
  have hhu2 : 0 ≤ u2 := by linarith
  have hp03 : 0 ≤ d0 * d3 := mul_nonneg hd0 hd3
  have hp36 : 0 ≤ d3 * d6 := mul_nonneg hd3 hd6
  have hzero : (1 : ℝ) * d1 + (1 / 2 : ℝ) * d2 + (1 / 2 : ℝ) * d4 + (1 : ℝ) * d5 +
      (2 / 3 : ℝ) * u1 + (2 / 3 : ℝ) * u2 + (3 / 2 : ℝ) * (d0 * d3) +
      (1 / 2 : ℝ) * (d3 * d6) ≤ 0 := by
    have hrest : 0 ≤
      (1 : ℝ) * (d0 * d1) + (5 / 4 : ℝ) * (d0 * d2) + (1 / 4 : ℝ) * (d0 * d4) +
      (4 / 3 : ℝ) * (d0 * u1) + (1 : ℝ) * (d1 * d2) + (2 : ℝ) * (d1 * d3) +
      (7 / 6 : ℝ) * (d1 * u1) + (1 / 2 : ℝ) * (d1 * u2) + (1 : ℝ) * (d2 * d3) +
      (1 / 4 : ℝ) * (d2 * d6) + (7 / 4 : ℝ) * (d2 * u1) + (5 / 12 : ℝ) * (d2 * u2) +
      (7 / 3 : ℝ) * (d3 * u1) + (1 / 3 : ℝ) * (d3 * u2) + (1 : ℝ) * (d4 * d5) +
      (5 / 4 : ℝ) * (d4 * d6) + (5 / 12 : ℝ) * (d4 * u1) + (7 / 4 : ℝ) * (d4 * u2) +
      (1 : ℝ) * (d5 * d6) + (1 / 2 : ℝ) * (d5 * u1) + (7 / 6 : ℝ) * (d5 * u2) +
      (4 / 3 : ℝ) * (d6 * u2) + (2 / 3 : ℝ) * (u1 * u2) := by positivity
    have hid : (2 : ℝ) - (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2) =
        (1 : ℝ) * d1 + (1 / 2 : ℝ) * d2 + (1 / 2 : ℝ) * d4 + (1 : ℝ) * d5 +
        (2 / 3 : ℝ) * u1 + (2 / 3 : ℝ) * u2 + (3 / 2 : ℝ) * (d0 * d3) +
        (1 / 2 : ℝ) * (d3 * d6) +
        ((1 : ℝ) * (d0 * d1) + (5 / 4 : ℝ) * (d0 * d2) + (1 / 4 : ℝ) * (d0 * d4) +
        (4 / 3 : ℝ) * (d0 * u1) + (1 : ℝ) * (d1 * d2) + (2 : ℝ) * (d1 * d3) +
        (7 / 6 : ℝ) * (d1 * u1) + (1 / 2 : ℝ) * (d1 * u2) + (1 : ℝ) * (d2 * d3) +
        (1 / 4 : ℝ) * (d2 * d6) + (7 / 4 : ℝ) * (d2 * u1) + (5 / 12 : ℝ) * (d2 * u2) +
        (7 / 3 : ℝ) * (d3 * u1) + (1 / 3 : ℝ) * (d3 * u2) + (1 : ℝ) * (d4 * d5) +
        (5 / 4 : ℝ) * (d4 * d6) + (5 / 12 : ℝ) * (d4 * u1) + (7 / 4 : ℝ) * (d4 * u2) +
        (1 : ℝ) * (d5 * d6) + (1 / 2 : ℝ) * (d5 * u1) + (7 / 6 : ℝ) * (d5 * u2) +
        (4 / 3 : ℝ) * (d6 * u2) + (2 / 3 : ℝ) * (u1 * u2)) := by
      have ha7 : a7 = -(a0 + a1 + a2 + a3 + a4 + a5 + a6) := by linarith only [hsum]
      dsimp only [d0, d1, d2, d3, d4, d5, d6, u1, u2]
      rw [ha7]; ring
    linarith only [hrest, hid, hsq]
  have h1 : d1 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h2 : d2 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h4 : d4 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h5 : d5 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h7 : u1 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h8 : u2 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h03 : d0 * d3 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  have h36 : d3 * d6 = 0 := by linarith only [hzero, hd1, hd2, hd4, hd5, hhu1, hhu2, hp03, hp36]
  clear hzero hp03 hp36 hsq
  by_cases h3 : d3 = 0
  · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · have h0 : d0 = 0 := (mul_eq_zero.mp h03).resolve_right h3
    have h6 : d6 = 0 := (mul_eq_zero.mp h36).resolve_left h3
    right; refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

private lemma case3_alg {a0 a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (ha0 : 0 ≤ a0) (h01 : a0 + a1 = 0)
    (h23 : a3 ≤ a2) (h34 : a4 ≤ a3) (h45 : a5 ≤ a4) (h56 : a6 ≤ a5) (h67 : a7 ≤ a6)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 = 0)
    (hu1 : 2 * a0 ≤ 1) (hu2 : a2 - a7 ≤ 1) (hu3 : a0 + a2 + a3 + a4 ≤ 1)
    (hsq : a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2 = 4 / 3) :
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 2/3 ∧ a3 = 2/3 ∧ a4 = -1/3 ∧ a5 = -1/3 ∧ a6 = -1/3 ∧ a7 = -1/3) ∨
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 1/3 ∧ a3 = 1/3 ∧ a4 = 1/3 ∧ a5 = 1/3 ∧ a6 = -2/3 ∧ a7 = -2/3) ∨
    (a0 = 1/2 ∧ a1 = -1/2 ∧ a2 = 5/6 ∧ a3 = -1/6 ∧ a4 = -1/6 ∧ a5 = -1/6 ∧ a6 = -1/6 ∧ a7 = -1/6) ∨
    (a0 = 1/2 ∧ a1 = -1/2 ∧ a2 = 1/6 ∧ a3 = 1/6 ∧ a4 = 1/6 ∧ a5 = 1/6 ∧ a6 = 1/6 ∧ a7 = -5/6) := by
  set d2 := a2 - a3
  set d3 := a3 - a4
  set d4 := a4 - a5
  set d5 := a5 - a6
  set d6 := a6 - a7
  set u1 := 1 - 2 * a0
  set u2 := 1 - a2 + a7
  set u3 := 1 - a0 - a2 - a3 - a4
  have hd2 : 0 ≤ d2 := by linarith
  have hd3 : 0 ≤ d3 := by linarith
  have hd4 : 0 ≤ d4 := by linarith
  have hd5 : 0 ≤ d5 := by linarith
  have hd6 : 0 ≤ d6 := by linarith
  have hhu1 : 0 ≤ u1 := by linarith
  have hhu2 : 0 ≤ u2 := by linarith
  have hhu3 : 0 ≤ u3 := by linarith
  have hp0u : 0 ≤ a0 * u1 := mul_nonneg ha0 hhu1
  have hp2u : 0 ≤ d2 * u1 := mul_nonneg hd2 hhu1
  have hp6u : 0 ≤ d6 * u1 := mul_nonneg hd6 hhu1
  have hp23 : 0 ≤ d2 * d3 := mul_nonneg hd2 hd3
  have hp25 : 0 ≤ d2 * d5 := mul_nonneg hd2 hd5
  have hp26 : 0 ≤ d2 * d6 := mul_nonneg hd2 hd6
  have hp35 : 0 ≤ d3 * d5 := mul_nonneg hd3 hd5
  have hp36 : 0 ≤ d3 * d6 := mul_nonneg hd3 hd6
  have hp56 : 0 ≤ d5 * d6 := mul_nonneg hd5 hd6
  have hzero : (1 / 3 : ℝ) * d4 + (5 / 6 : ℝ) * u2 + (1 : ℝ) * (a0 * u1) +
      (1 / 2 : ℝ) * (d2 * u1) + (1 / 2 : ℝ) * (d6 * u1) +
      (1 / 3 : ℝ) * (d2 * d3) + (1 : ℝ) * (d2 * d5) + (4 / 3 : ℝ) * (d2 * d6) +
      (4 / 3 : ℝ) * (d3 * d5) + (1 : ℝ) * (d3 * d6) + (1 / 3 : ℝ) * (d5 * d6) ≤ 0 := by
    have hrest : 0 ≤
      (1 / 3 : ℝ) * (d2 * d4) + (5 / 6 : ℝ) * (d2 * u2) + (5 / 6 : ℝ) * (d3 * d4) +
      (1 / 3 : ℝ) * (d3 * u2) + (1 : ℝ) * (d3 * u3) + (5 / 6 : ℝ) * (d4 * d5) +
      (1 / 3 : ℝ) * (d4 * d6) + (1 : ℝ) * (d4 * u3) + (1 / 3 : ℝ) * (d5 * u2) +
      (1 : ℝ) * (d5 * u3) + (5 / 6 : ℝ) * (d6 * u2) + (1 / 2 : ℝ) * (u1 * u2) := by positivity
    have hid : (4 / 3 : ℝ) - (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2) =
        (1 / 3 : ℝ) * d4 + (5 / 6 : ℝ) * u2 + (1 : ℝ) * (a0 * u1) +
        (1 / 2 : ℝ) * (d2 * u1) + (1 / 2 : ℝ) * (d6 * u1) +
        (1 / 3 : ℝ) * (d2 * d3) + (1 : ℝ) * (d2 * d5) + (4 / 3 : ℝ) * (d2 * d6) +
        (4 / 3 : ℝ) * (d3 * d5) + (1 : ℝ) * (d3 * d6) + (1 / 3 : ℝ) * (d5 * d6) +
        ((1 / 3 : ℝ) * (d2 * d4) + (5 / 6 : ℝ) * (d2 * u2) + (5 / 6 : ℝ) * (d3 * d4) +
        (1 / 3 : ℝ) * (d3 * u2) + (1 : ℝ) * (d3 * u3) + (5 / 6 : ℝ) * (d4 * d5) +
        (1 / 3 : ℝ) * (d4 * d6) + (1 : ℝ) * (d4 * u3) + (1 / 3 : ℝ) * (d5 * u2) +
        (1 : ℝ) * (d5 * u3) + (5 / 6 : ℝ) * (d6 * u2) + (1 / 2 : ℝ) * (u1 * u2)) := by
      have ha1 : a1 = -a0 := by linarith only [h01]
      have ha7 : a7 = -(a2 + a3 + a4 + a5 + a6) := by linarith only [h01, hsum]
      dsimp only [d2, d3, d4, d5, d6, u1, u2, u3]
      rw [ha1, ha7]; ring
    linarith only [hrest, hid, hsq]
  have h4 : d4 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_u2 : u2 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_0u : a0 * u1 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_2u : d2 * u1 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_6u : d6 * u1 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_23 : d2 * d3 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_25 : d2 * d5 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_26 : d2 * d6 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_35 : d3 * d5 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_36 : d3 * d6 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  have h_56 : d5 * d6 = 0 := by linarith only [hzero, hd4, hhu2, hp0u, hp2u, hp6u, hp23, hp25, hp26, hp35, hp36, hp56]
  clear hzero hp0u hp2u hp6u hp23 hp25 hp26 hp35 hp36 hp56 hsq
  rcases mul_eq_zero.mp h_0u with h0 | hu1z
  · have hu1ne : u1 ≠ 0 := by linarith
    have h2 : d2 = 0 := (mul_eq_zero.mp h_2u).resolve_right hu1ne
    have h6 : d6 = 0 := (mul_eq_zero.mp h_6u).resolve_right hu1ne
    rcases mul_eq_zero.mp h_35 with h3 | h5
    · right; left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
  · by_cases h2 : d2 = 0
    · by_cases h3 : d3 = 0
      · by_cases h5 : d5 = 0
        · right; right; right; refine ⟨by linarith, by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith, by linarith⟩
        · have h6 : d6 = 0 := (mul_eq_zero.mp h_56).resolve_left h5
          linarith
      · have h5 : d5 = 0 := (mul_eq_zero.mp h_35).resolve_left h3
        have h6 : d6 = 0 := (mul_eq_zero.mp h_36).resolve_left h3
        linarith
    · have h3 : d3 = 0 := (mul_eq_zero.mp h_23).resolve_left h2
      have h5 : d5 = 0 := (mul_eq_zero.mp h_25).resolve_left h2
      have h6 : d6 = 0 := (mul_eq_zero.mp h_26).resolve_left h2
      right; right; left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩

private lemma case4_alg {a0 a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (ha0 : 0 ≤ a0) (h01 : a0 + a1 = 0)
    (h23 : a3 ≤ a2) (h34 : a4 ≤ a3) (h45 : a5 ≤ a4) (h56 : a6 ≤ a5) (h67 : a7 ≤ a6)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 = 0)
    (hu1 : a2 + a3 ≤ 1) (hu2 : -(a6 + a7) ≤ 1) (hu3 : a0 + a2 ≤ 1) (hu4 : a0 - a7 ≤ 1)
    (hsq : a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2 = 2) :
    (a0 = 1 ∧ a1 = -1 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0) ∨
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = -1) ∨
    (a0 = 1/2 ∧ a1 = -1/2 ∧ a2 = 1/2 ∧ a3 = 1/2 ∧ a4 = 1/2 ∧ a5 = -1/2 ∧ a6 = -1/2 ∧ a7 = -1/2) := by
  set d2 := a2 - a3
  set d3 := a3 - a4
  set d4 := a4 - a5
  set d5 := a5 - a6
  set d6 := a6 - a7
  set u1 := 1 - a2 - a3
  set u2 := 1 + a6 + a7
  set u3 := 1 - a0 - a2
  set u4 := 1 - a0 + a7
  have hd2 : 0 ≤ d2 := by linarith
  have hd3 : 0 ≤ d3 := by linarith
  have hd4 : 0 ≤ d4 := by linarith
  have hd5 : 0 ≤ d5 := by linarith
  have hd6 : 0 ≤ d6 := by linarith
  have hhu1 : 0 ≤ u1 := by linarith
  have hhu2 : 0 ≤ u2 := by linarith
  have hhu3 : 0 ≤ u3 := by linarith
  have hhu4 : 0 ≤ u4 := by linarith
  have hp02 : 0 ≤ a0 * d2 := mul_nonneg ha0 hd2
  have hp06 : 0 ≤ a0 * d6 := mul_nonneg ha0 hd6
  have hp4u : 0 ≤ d4 * u1 := mul_nonneg hd4 hhu1
  have hzero : (1 / 4 : ℝ) * d3 + (3 / 4 : ℝ) * d5 + (3 / 4 : ℝ) * u3 + (1 / 4 : ℝ) * u4 +
      (1 : ℝ) * (a0 * d2) + (2 : ℝ) * (a0 * d6) + (3 / 2 : ℝ) * (d4 * u1) ≤ 0 := by
    have hrest : 0 ≤
      (2 : ℝ) * (a0 * u4) + (1 / 2 : ℝ) * (d2 * d4) + (5 / 6 : ℝ) * (d2 * u2) +
      (1 : ℝ) * (d2 * u3) + (1 : ℝ) * (d3 * d4) + (1 : ℝ) * (d3 * u1) +
      (2 / 3 : ℝ) * (d3 * u2) + (1 / 2 : ℝ) * (d4 * u2) + (4 / 3 : ℝ) * (d5 * u2) +
      (1 / 6 : ℝ) * (d6 * u2) + (1 : ℝ) * (d6 * u4) + (1 : ℝ) * (u2 * u3) := by positivity
    have hid : (2 : ℝ) - (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2) =
        (1 / 4 : ℝ) * d3 + (3 / 4 : ℝ) * d5 + (3 / 4 : ℝ) * u3 + (1 / 4 : ℝ) * u4 +
        (1 : ℝ) * (a0 * d2) + (2 : ℝ) * (a0 * d6) + (3 / 2 : ℝ) * (d4 * u1) +
        ((2 : ℝ) * (a0 * u4) + (1 / 2 : ℝ) * (d2 * d4) + (5 / 6 : ℝ) * (d2 * u2) +
        (1 : ℝ) * (d2 * u3) + (1 : ℝ) * (d3 * d4) + (1 : ℝ) * (d3 * u1) +
        (2 / 3 : ℝ) * (d3 * u2) + (1 / 2 : ℝ) * (d4 * u2) + (4 / 3 : ℝ) * (d5 * u2) +
        (1 / 6 : ℝ) * (d6 * u2) + (1 : ℝ) * (d6 * u4) + (1 : ℝ) * (u2 * u3)) := by
      have ha1 : a1 = -a0 := by linarith only [h01]
      have ha7 : a7 = -(a2 + a3 + a4 + a5 + a6) := by linarith only [h01, hsum]
      dsimp only [d2, d3, d4, d5, d6, u1, u2, u3, u4]
      rw [ha1, ha7]; ring
    linarith only [hrest, hid, hsq]
  have h3 : d3 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  have h5 : d5 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  have h_u3 : u3 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  have h_u4 : u4 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  have h_02 : a0 * d2 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  have h_06 : a0 * d6 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  have h_4u : d4 * u1 = 0 := by linarith only [hzero, hd3, hd5, hhu3, hhu4, hp02, hp06, hp4u]
  clear hzero hp02 hp06 hp4u hsq
  by_cases h0 : a0 = 0
  · right; left; refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · have h2 : d2 = 0 := (mul_eq_zero.mp h_02).resolve_left h0
    have h6 : d6 = 0 := (mul_eq_zero.mp h_06).resolve_left h0
    rcases mul_eq_zero.mp h_4u with h4 | hu1z
    · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · right; right; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩

/-! ### 7. Rigidity and attainment for E7 and E6 -/

private lemma E7_dual_rigidity {y : E} (hsum : ∑ k, y.ofLp k = 0) (hnorm : ‖y‖ ^ 2 = 3 / 2)
    (hle : ∀ r ∈ E7roots, inner ℝ y r ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 8), permVec σ y = u7a ∨ permVec σ y = u7b := by
  rcases exists_perm_antitone y with ⟨σ, hanti⟩
  refine ⟨σ, ?_⟩
  set z := permVec σ y
  have hzsum : ∑ k : Fin 8, z.ofLp k = 0 := by rw [permVec_sum]; exact hsum
  have hznorm : ‖z‖ ^ 2 = 3 / 2 := by rw [permVec_norm_sq]; exact hnorm
  have hzle : ∀ r ∈ E7roots, inner ℝ z r ≤ 1 := by
    intro r hr
    have h1 : inner ℝ z r = inner ℝ y (permVec σ⁻¹ r) := by
      have := permVec_inner σ y (permVec σ⁻¹ r)
      rw [show permVec σ (permVec σ⁻¹ r) = r by ext k; simp [permVec]] at this
      exact this
    rw [h1]
    exact hle _ (permVec_mem_E7roots σ⁻¹ hr)
  have hr7a := hzle r7a r7a_mem
  have hr7b := hzle r7b r7b_mem
  rw [Fin.sum_univ_eight] at hzsum
  rw [norm_sq_eq_sum, Fin.sum_univ_eight] at hznorm
  rw [inner_eq_sum, Fin.sum_univ_eight] at hr7a hr7b
  simp only [r7a, r7b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr7a hr7b
  have hres := case1_alg
    (hanti (by decide : (0 : Fin 8) ≤ 1)) (hanti (by decide : (1 : Fin 8) ≤ 2))
    (hanti (by decide : (2 : Fin 8) ≤ 3)) (hanti (by decide : (3 : Fin 8) ≤ 4))
    (hanti (by decide : (4 : Fin 8) ≤ 5)) (hanti (by decide : (5 : Fin 8) ≤ 6))
    (hanti (by decide : (6 : Fin 8) ≤ 7))
    hzsum (by linarith) (by linarith) hznorm
  rcases hres with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7

private lemma E7_root_rigidity {x : E} (hsum : ∑ k, x.ofLp k = 0) (hnorm : ‖x‖ ^ 2 = 2)
    (hle : ∀ v ∈ E7dualMin, inner ℝ x v ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 8), permVec σ x = r7a ∨ permVec σ x = r7b := by
  rcases exists_perm_antitone x with ⟨σ, hanti⟩
  refine ⟨σ, ?_⟩
  set z := permVec σ x
  have hzsum : ∑ k : Fin 8, z.ofLp k = 0 := by rw [permVec_sum]; exact hsum
  have hznorm : ‖z‖ ^ 2 = 2 := by rw [permVec_norm_sq]; exact hnorm
  have hzle : ∀ v ∈ E7dualMin, inner ℝ z v ≤ 1 := by
    intro v hv
    have h1 : inner ℝ z v = inner ℝ x (permVec σ⁻¹ v) := by
      have := permVec_inner σ x (permVec σ⁻¹ v)
      rw [show permVec σ (permVec σ⁻¹ v) = v by ext k; simp [permVec]] at this
      exact this
    rw [h1]
    exact hle _ (permVec_mem_E7dualMin σ⁻¹ hv)
  have hu7a := hzle u7a u7a_mem
  have hu7b := hzle u7b u7b_mem
  rw [Fin.sum_univ_eight] at hzsum
  rw [norm_sq_eq_sum, Fin.sum_univ_eight] at hznorm
  rw [inner_eq_sum, Fin.sum_univ_eight] at hu7a hu7b
  simp only [u7a, u7b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu7a hu7b
  have hres := case2_alg
    (hanti (by decide : (0 : Fin 8) ≤ 1)) (hanti (by decide : (1 : Fin 8) ≤ 2))
    (hanti (by decide : (2 : Fin 8) ≤ 3)) (hanti (by decide : (3 : Fin 8) ≤ 4))
    (hanti (by decide : (4 : Fin 8) ≤ 5)) (hanti (by decide : (5 : Fin 8) ≤ 6))
    (hanti (by decide : (6 : Fin 8) ≤ 7))
    hzsum (by linarith) (by linarith) hznorm
  rcases hres with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7

private lemma E6_dual_rigidity {y : E} (hsum : ∑ k, y.ofLp k = 0)
    (h01 : y.ofLp 0 + y.ofLp 1 = 0) (hnorm : ‖y‖ ^ 2 = 4 / 3)
    (hle : ∀ r ∈ E6roots, inner ℝ y r ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 8), Preserves01 σ ∧
      (permVec σ y = w6a ∨ permVec σ y = w6b ∨ permVec σ y = w6c ∨ permVec σ y = w6d) := by
  rcases exists_perm6_sorted y h01 with ⟨σ, hσ, ha0, h23, h34, h45, h56, h67⟩
  refine ⟨σ, hσ, ?_⟩
  set z := permVec σ y
  have hzsum : ∑ k : Fin 8, z.ofLp k = 0 := by rw [permVec_sum]; exact hsum
  have hz01 : z.ofLp 0 + z.ofLp 1 = 0 := by rw [permVec_add01 hσ]; exact h01
  have hznorm : ‖z‖ ^ 2 = 4 / 3 := by rw [permVec_norm_sq]; exact hnorm
  have hzle : ∀ r ∈ E6roots, inner ℝ z r ≤ 1 := by
    intro r hr
    have h1 : inner ℝ z r = inner ℝ y (permVec σ⁻¹ r) := by
      have := permVec_inner σ y (permVec σ⁻¹ r)
      rw [show permVec σ (permVec σ⁻¹ r) = r by ext k; simp [permVec]] at this
      exact this
    rw [h1]
    exact hle _ (permVec_mem_E6roots hσ.symm hr)
  have hr6a := hzle r6a r6a_mem
  have hr6b := hzle r6b r6b_mem
  have hr6c := hzle r6c r6c_mem
  rw [Fin.sum_univ_eight] at hzsum
  rw [norm_sq_eq_sum, Fin.sum_univ_eight] at hznorm
  rw [inner_eq_sum, Fin.sum_univ_eight] at hr6a hr6b hr6c
  simp only [r6a, r6b, r6c, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hr6a hr6b hr6c
  have hres := case3_alg ha0 hz01 h23 h34 h45 h56 h67 hzsum
    (by linarith) (by linarith) (by linarith) hznorm
  rcases hres with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; right; left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; right; right; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7

private lemma E6_root_rigidity {x : E} (hsum : ∑ k, x.ofLp k = 0)
    (h01 : x.ofLp 0 + x.ofLp 1 = 0) (hnorm : ‖x‖ ^ 2 = 2)
    (hle : ∀ v ∈ E6dualMin, inner ℝ x v ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 8), Preserves01 σ ∧
      (permVec σ x = r6a ∨ permVec σ x = r6b ∨ permVec σ x = r6c) := by
  rcases exists_perm6_sorted x h01 with ⟨σ, hσ, ha0, h23, h34, h45, h56, h67⟩
  refine ⟨σ, hσ, ?_⟩
  set z := permVec σ x
  have hzsum : ∑ k : Fin 8, z.ofLp k = 0 := by rw [permVec_sum]; exact hsum
  have hz01 : z.ofLp 0 + z.ofLp 1 = 0 := by rw [permVec_add01 hσ]; exact h01
  have hznorm : ‖z‖ ^ 2 = 2 := by rw [permVec_norm_sq]; exact hnorm
  have hzle : ∀ v ∈ E6dualMin, inner ℝ z v ≤ 1 := by
    intro v hv
    have h1 : inner ℝ z v = inner ℝ x (permVec σ⁻¹ v) := by
      have := permVec_inner σ x (permVec σ⁻¹ v)
      rw [show permVec σ (permVec σ⁻¹ v) = v by ext k; simp [permVec]] at this
      exact this
    rw [h1]
    exact hle _ (permVec_mem_E6dualMin hσ.symm hv)
  have hw6a := hzle w6a w6a_mem
  have hw6b := hzle w6b w6b_mem
  have hw6c := hzle w6c w6c_mem
  have hw6d := hzle w6d w6d_mem
  rw [Fin.sum_univ_eight] at hzsum
  rw [norm_sq_eq_sum, Fin.sum_univ_eight] at hznorm
  rw [inner_eq_sum, Fin.sum_univ_eight] at hw6a hw6b hw6c hw6d
  simp only [w6a, w6b, w6c, w6d, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hw6a hw6b hw6c hw6d
  have hres := case4_alg ha0 hz01 h23 h34 h45 h56 h67 hzsum
    (by linarith) (by linarith) (by linarith) (by linarith) hznorm
  rcases hres with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; left; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7
  · right; right; exact eq_vec8_of_coords h0 h1 h2 h3 h4 h5 h6 h7

/-! ### 8. The four main equalities -/

private lemma part1 : Farthest sphere7 E7roots = scaled (Real.sqrt (4 / 3)) E7dualMin := by
  have hc_pos : 0 < Real.sqrt (4 / 3) := Real.sqrt_pos.mpr (by norm_num)
  apply farthest_eq_of_inner (m := Real.sqrt (4 / 3))
  · exact ⟨r7a, r7a_mem⟩
  · exact ⟨_, u7a, u7a_mem, rfl⟩
  · exact scaled_E7dualMin_sub_sphere7
  · exact fun x hx => hx.2
  · exact fun r hr => E7roots_norm_sq hr
  · rintro _ ⟨v, hv, rfl⟩ r hr
    rw [real_inner_smul_left]
    nlinarith [inner_le_one_of_E7dualMin hv hr]
  · rintro _ ⟨v, hv, rfl⟩
    rcases E7_dual_rigidity hv.1 hv.2.1 (fun r hr => inner_le_one_of_E7dualMin hv hr) with
      ⟨σ, hσ | hσ⟩
    · refine ⟨permVec σ⁻¹ r7a, permVec_mem_E7roots σ⁻¹ r7a_mem, ?_⟩
      rw [real_inner_smul_left]
      have hin : inner ℝ v (permVec σ⁻¹ r7a) = inner ℝ u7a r7a := by
        rw [← hσ, ← permVec_inner σ v (permVec σ⁻¹ r7a),
          show permVec σ (permVec σ⁻¹ r7a) = r7a by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [u7a, r7a, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨permVec σ⁻¹ r7a, permVec_mem_E7roots σ⁻¹ r7a_mem, ?_⟩
      rw [real_inner_smul_left]
      have hin : inner ℝ v (permVec σ⁻¹ r7a) = inner ℝ u7b r7a := by
        rw [← hσ, ← permVec_inner σ v (permVec σ⁻¹ r7a),
          show permVec σ (permVec σ⁻¹ r7a) = r7a by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [u7b, r7a, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
  · intro x ⟨hsum, hnorm⟩ hle
    let y : E := (Real.sqrt (4 / 3))⁻¹ • x
    have hysum : ∑ k : Fin 8, y.ofLp k = 0 := by
      change ∑ k : Fin 8, (Real.sqrt (4 / 3))⁻¹ * x.ofLp k = 0
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hynorm : ‖y‖ ^ 2 = 3 / 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num), hnorm]
      norm_num
    have hyle : ∀ r ∈ E7roots, inner ℝ y r ≤ 1 := by
      intro r hr
      rw [real_inner_smul_left]
      have := hle r hr
      have hinv : 0 < (Real.sqrt (4 / 3))⁻¹ := inv_pos.mpr hc_pos
      have hm := mul_le_mul_of_nonneg_left this hinv.le
      rwa [inv_mul_cancel₀ hc_pos.ne'] at hm
    have hy_mem : y ∈ E7dualMin := by
      rcases E7_dual_rigidity hysum hynorm hyle with ⟨σ, hσ | hσ⟩
      · rw [← permVec_inv σ y, hσ]; exact permVec_mem_E7dualMin σ⁻¹ u7a_mem
      · rw [← permVec_inv σ y, hσ]; exact permVec_mem_E7dualMin σ⁻¹ u7b_mem
    refine ⟨y, hy_mem, ?_⟩
    simp [y, smul_smul]

private lemma part2 : Farthest sphere7 (scaled (Real.sqrt (4 / 3)) E7dualMin) = E7roots := by
  have hc_pos : 0 < Real.sqrt (4 / 3) := Real.sqrt_pos.mpr (by norm_num)
  apply farthest_eq_of_inner (m := Real.sqrt (4 / 3))
  · exact ⟨_, u7a, u7a_mem, rfl⟩
  · exact ⟨r7a, r7a_mem⟩
  · exact E7roots_sub_sphere7
  · exact fun x hx => hx.2
  · exact fun a ha => (scaled_E7dualMin_sub_sphere7 ha).2
  · rintro r hr _ ⟨v, hv, rfl⟩
    rw [real_inner_smul_right, real_inner_comm]
    nlinarith [inner_le_one_of_E7dualMin hv hr]
  · intro r hr
    rcases E7_root_rigidity (E7roots_sum hr) (E7roots_norm_sq hr)
        (fun v hv => by rw [real_inner_comm]; exact inner_le_one_of_E7dualMin hv hr) with
      ⟨σ, hσ | hσ⟩
    · refine ⟨_, ⟨permVec σ⁻¹ u7a, permVec_mem_E7dualMin σ⁻¹ u7a_mem, rfl⟩, ?_⟩
      rw [real_inner_smul_right]
      have hin : inner ℝ r (permVec σ⁻¹ u7a) = inner ℝ r7a u7a := by
        rw [← hσ, ← permVec_inner σ r (permVec σ⁻¹ u7a),
          show permVec σ (permVec σ⁻¹ u7a) = u7a by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [r7a, u7a, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨_, ⟨permVec σ⁻¹ u7a, permVec_mem_E7dualMin σ⁻¹ u7a_mem, rfl⟩, ?_⟩
      rw [real_inner_smul_right]
      have hin : inner ℝ r (permVec σ⁻¹ u7a) = inner ℝ r7b u7a := by
        rw [← hσ, ← permVec_inner σ r (permVec σ⁻¹ u7a),
          show permVec σ (permVec σ⁻¹ u7a) = u7a by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [r7b, u7a, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
  · intro x ⟨hsum, hnorm⟩ hle
    have hxle : ∀ v ∈ E7dualMin, inner ℝ x v ≤ 1 := by
      intro v hv
      have h := hle _ ⟨v, hv, rfl⟩
      rw [real_inner_smul_right] at h
      nlinarith
    rcases E7_root_rigidity hsum hnorm hxle with ⟨σ, hσ | hσ⟩
    · rw [← permVec_inv σ x, hσ]; exact permVec_mem_E7roots σ⁻¹ r7a_mem
    · rw [← permVec_inv σ x, hσ]; exact permVec_mem_E7roots σ⁻¹ r7b_mem

private lemma part3 : Farthest sphere6 E6roots = scaled (Real.sqrt (3 / 2)) E6dualMin := by
  have hc_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  apply farthest_eq_of_inner (m := Real.sqrt (3 / 2))
  · exact ⟨r6a, r6a_mem⟩
  · exact ⟨_, w6a, w6a_mem, rfl⟩
  · exact scaled_E6dualMin_sub_sphere6
  · exact fun x hx => hx.2.2
  · exact fun r hr => E7roots_norm_sq hr.1
  · rintro _ ⟨v, hv, rfl⟩ r hr
    rw [real_inner_smul_left]
    nlinarith [inner_le_one_of_E6dualMin hv hr]
  · rintro _ ⟨v, hv, rfl⟩
    rcases E6_dual_rigidity hv.1 hv.2.1 hv.2.2.1
        (fun r hr => inner_le_one_of_E6dualMin hv hr) with ⟨σ, hσp, hσ | hσ | hσ | hσ⟩
    · refine ⟨permVec σ⁻¹ r6b, permVec_mem_E6roots hσp.symm r6b_mem, ?_⟩
      rw [real_inner_smul_left]
      have hin : inner ℝ v (permVec σ⁻¹ r6b) = inner ℝ w6a r6b := by
        rw [← hσ, ← permVec_inner σ v (permVec σ⁻¹ r6b),
          show permVec σ (permVec σ⁻¹ r6b) = r6b by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [w6a, r6b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨permVec σ⁻¹ r6b, permVec_mem_E6roots hσp.symm r6b_mem, ?_⟩
      rw [real_inner_smul_left]
      have hin : inner ℝ v (permVec σ⁻¹ r6b) = inner ℝ w6b r6b := by
        rw [← hσ, ← permVec_inner σ v (permVec σ⁻¹ r6b),
          show permVec σ (permVec σ⁻¹ r6b) = r6b by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [w6b, r6b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨permVec σ⁻¹ r6b, permVec_mem_E6roots hσp.symm r6b_mem, ?_⟩
      rw [real_inner_smul_left]
      have hin : inner ℝ v (permVec σ⁻¹ r6b) = inner ℝ w6c r6b := by
        rw [← hσ, ← permVec_inner σ v (permVec σ⁻¹ r6b),
          show permVec σ (permVec σ⁻¹ r6b) = r6b by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [w6c, r6b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨permVec σ⁻¹ r6b, permVec_mem_E6roots hσp.symm r6b_mem, ?_⟩
      rw [real_inner_smul_left]
      have hin : inner ℝ v (permVec σ⁻¹ r6b) = inner ℝ w6d r6b := by
        rw [← hσ, ← permVec_inner σ v (permVec σ⁻¹ r6b),
          show permVec σ (permVec σ⁻¹ r6b) = r6b by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [w6d, r6b, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
  · intro x ⟨hsum, h01, hnorm⟩ hle
    let y : E := (Real.sqrt (3 / 2))⁻¹ • x
    have hysum : ∑ k : Fin 8, y.ofLp k = 0 := by
      change ∑ k : Fin 8, (Real.sqrt (3 / 2))⁻¹ * x.ofLp k = 0
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hy01 : y.ofLp 0 + y.ofLp 1 = 0 := by
      change (Real.sqrt (3 / 2))⁻¹ * x.ofLp 0 + (Real.sqrt (3 / 2))⁻¹ * x.ofLp 1 = 0
      rw [← mul_add, h01, mul_zero]
    have hynorm : ‖y‖ ^ 2 = 4 / 3 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num), hnorm]
      norm_num
    have hyle : ∀ r ∈ E6roots, inner ℝ y r ≤ 1 := by
      intro r hr
      rw [real_inner_smul_left]
      have := hle r hr
      have hinv : 0 < (Real.sqrt (3 / 2))⁻¹ := inv_pos.mpr hc_pos
      have hm := mul_le_mul_of_nonneg_left this hinv.le
      rwa [inv_mul_cancel₀ hc_pos.ne'] at hm
    have hy_mem : y ∈ E6dualMin := by
      rcases E6_dual_rigidity hysum hy01 hynorm hyle with ⟨σ, hσp, hσ | hσ | hσ | hσ⟩
      · rw [← permVec_inv σ y, hσ]; exact permVec_mem_E6dualMin hσp.symm w6a_mem
      · rw [← permVec_inv σ y, hσ]; exact permVec_mem_E6dualMin hσp.symm w6b_mem
      · rw [← permVec_inv σ y, hσ]; exact permVec_mem_E6dualMin hσp.symm w6c_mem
      · rw [← permVec_inv σ y, hσ]; exact permVec_mem_E6dualMin hσp.symm w6d_mem
    refine ⟨y, hy_mem, ?_⟩
    simp [y, smul_smul]

private lemma part4 : Farthest sphere6 (scaled (Real.sqrt (3 / 2)) E6dualMin) = E6roots := by
  have hc_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  apply farthest_eq_of_inner (m := Real.sqrt (3 / 2))
  · exact ⟨_, w6a, w6a_mem, rfl⟩
  · exact ⟨r6a, r6a_mem⟩
  · exact E6roots_sub_sphere6
  · exact fun x hx => hx.2.2
  · exact fun a ha => (scaled_E6dualMin_sub_sphere6 ha).2.2
  · rintro r hr _ ⟨v, hv, rfl⟩
    rw [real_inner_smul_right, real_inner_comm]
    nlinarith [inner_le_one_of_E6dualMin hv hr]
  · intro r hr
    rcases E6_root_rigidity (E7roots_sum hr.1) hr.2 (E7roots_norm_sq hr.1)
        (fun v hv => by rw [real_inner_comm]; exact inner_le_one_of_E6dualMin hv hr) with
      ⟨σ, hσp, hσ | hσ | hσ⟩
    · refine ⟨_, ⟨permVec σ⁻¹ w6c, permVec_mem_E6dualMin hσp.symm w6c_mem, rfl⟩, ?_⟩
      rw [real_inner_smul_right]
      have hin : inner ℝ r (permVec σ⁻¹ w6c) = inner ℝ r6a w6c := by
        rw [← hσ, ← permVec_inner σ r (permVec σ⁻¹ w6c),
          show permVec σ (permVec σ⁻¹ w6c) = w6c by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [r6a, w6c, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨_, ⟨permVec σ⁻¹ w6c, permVec_mem_E6dualMin hσp.symm w6c_mem, rfl⟩, ?_⟩
      rw [real_inner_smul_right]
      have hin : inner ℝ r (permVec σ⁻¹ w6c) = inner ℝ r6b w6c := by
        rw [← hσ, ← permVec_inner σ r (permVec σ⁻¹ w6c),
          show permVec σ (permVec σ⁻¹ w6c) = w6c by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [r6b, w6c, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · refine ⟨_, ⟨permVec σ⁻¹ w6c, permVec_mem_E6dualMin hσp.symm w6c_mem, rfl⟩, ?_⟩
      rw [real_inner_smul_right]
      have hin : inner ℝ r (permVec σ⁻¹ w6c) = inner ℝ r6c w6c := by
        rw [← hσ, ← permVec_inner σ r (permVec σ⁻¹ w6c),
          show permVec σ (permVec σ⁻¹ w6c) = w6c by ext k; simp [permVec]]
      rw [hin, inner_eq_sum, Fin.sum_univ_eight]
      simp only [r6c, w6c, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
  · intro x ⟨hsum, h01, hnorm⟩ hle
    have hxle : ∀ v ∈ E6dualMin, inner ℝ x v ≤ 1 := by
      intro v hv
      have h := hle _ ⟨v, hv, rfl⟩
      rw [real_inner_smul_right] at h
      nlinarith
    rcases E6_root_rigidity hsum h01 hnorm hxle with ⟨σ, hσp, hσ | hσ | hσ⟩
    · rw [← permVec_inv σ x, hσ]; exact permVec_mem_E6roots hσp.symm r6a_mem
    · rw [← permVec_inv σ x, hσ]; exact permVec_mem_E6roots hσp.symm r6b_mem
    · rw [← permVec_inv σ x, hσ]; exact permVec_mem_E6roots hσp.symm r6c_mem

end OMA.P346267

theorem OMA.solution : type_of% @OMA.S_mo_346267.main :=
  ⟨⟨OMA.P346267.part1, OMA.P346267.part2⟩, ⟨OMA.P346267.part3, OMA.P346267.part4⟩⟩
