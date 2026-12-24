import OMAReductions.R_mo_506044_R3_H1_R1
import Mathlib

/-!
# Attainment for two-class pair weights

Step mo-506044.R3.H1.R1.H2. Credit: @istamenkovic.
Source: https://mathoverflow.net/questions/506044

Compactify each family by allowing all three pair weights to vary. A maximizer
with a nonzero inside or outside coefficient rescales into the required family.
For a cross-only maximizer, stationarity in the constant direction forces its
nonnegative scores to be constant on their support. A single crossing pair has
smaller support and at least as large a moment ratio. A finite maximum over
vertex subsets completes the attainment argument.
-/

open Finset Filter Topology
namespace PairAttainment

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e23041919ee/reductions/mo-506044.R1.lean (via LTS Wiki)
/-- The homogeneous fourth-moment bound is attained on the unit sphere.
Testing the extremum along each line in the subspace gives the cubic identity. -/
theorem exists_optimizer {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (nonzero : ∃ u ∈ S, u ≠ 0) :
    ∃ y ∈ S, (∑ i, y i ^ 2) = 1 ∧
      (∀ z ∈ S, (∑ i, z i ^ 4) ≤ (∑ i, y i ^ 4) * (∑ i, z i ^ 2) ^ 2) ∧
      ∀ z ∈ S, (∑ i, y i ^ 3 * z i) = (∑ i, y i ^ 4) * (∑ i, y i * z i) := by
  classical
  let Q (x : ι → ℝ) := ∑ i, x i ^ 2
  let P (x : ι → ℝ) := ∑ i, x i ^ 4
  let A : Set (ι → ℝ) := (S : Set (ι → ℝ)) ∩ {x | Q x = 1}
  have single (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ Q x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have positive (x : ι → ℝ) (hx : x ≠ 0) : 0 < Q x := by
    by_contra! neg
    apply hx
    funext i
    have hi := single x i
    change x i = 0
    nlinarith [sq_nonneg (x i)]
  have scale (x : ι → ℝ) (c : ℝ) (p : ℕ) :
      (∑ i, (c • x) i ^ p) = c^p * (∑ i, x i ^ p) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have unit (x : ι → ℝ) (hx : x∈S) (hp : 0<Q x) : (Real.sqrt (Q x))⁻¹ • x ∈ A := by
    refine ⟨S.smul_mem _ hx, ?_⟩
    change (∑ i, ((Real.sqrt (Q x))⁻¹ • x) i ^ 2) = 1
    rw [scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨u,hu,une⟩ := nonzero
  have ne : A.Nonempty := ⟨_, unit u hu (positive u une)⟩
  have compact : IsCompact A := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply S.closed_of_finiteDimensional.inter
      exact isClosed_eq (show Continuous Q by dsimp [Q]; fun_prop) continuous_const
    · apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)⟩
      have hq : Q x = 1 := hx.2
      have hi := single x i
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1)]
  obtain ⟨y,hy,extreme⟩ := compact.exists_isMaxOn ne
    (show Continuous P by dsimp [P]; fun_prop).continuousOn
  have normy : Q y = 1 := hy.2
  have upper (z : ι → ℝ) (hz : z ∈ S) : P z ≤ P y * (Q z)^2 := by
    by_cases zer : z=0
    · simp [zer, P, Q]
    have pos := positive z zer
    have atz := extreme (unit z hz pos)
    change (∑ i, ((Real.sqrt (Q z))⁻¹ • z) i ^ 4) ≤ P y at atz
    rw [scale, inv_pow, show Real.sqrt (Q z)^4=(Q z)^2 by
      rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt pos.le]] at atz
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mp
    simpa [P, div_eq_inv_mul] using atz
  refine ⟨y,hy.1,normy,upper,?_⟩
  intro z hz
  let line (t:ℝ) := y+t•z
  let G (t:ℝ) := P (line t) - P y * (Q (line t))^2
  have atMax : IsLocalMax G 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := upper (line t) (S.add_mem hy.1 (S.smul_mem t hz))
    have g0 : G 0=0 := by simp [G,line,normy]
    change G t ≤ G 0
    rw [g0]
    exact sub_nonpos.mpr h
  have dline (i : ι) : HasDerivAt (fun t => line t i) (z i) 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).mul_const (z i)).const_add (y i)
  have dQ : HasDerivAt (fun t => Q (line t)) (2 * ∑ i,y i*z i) 0 := by
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (dline i).fun_pow 2)
    simpa [Q,line,Finset.mul_sum,mul_assoc] using h
  have dP : HasDerivAt (fun t => P (line t)) (4 * ∑ i,y i^3*z i) 0 := by
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (dline i).fun_pow 4)
    simpa [P,line,Finset.mul_sum,mul_assoc] using h
  have der := dP.sub ((dQ.fun_pow 2).const_mul (P y))
  have vanish := atMax.hasDerivAt_eq_zero der
  simp [line,normy] at vanish
  change (∑ i,y i^3*z i) = P y * ∑ i,y i*z i
  linarith


theorem flat_of_moment_eq {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (h : (∑ i, f i ^ 4) * (∑ i, f i) = (∑ i, f i ^ 3) * (∑ i, f i ^ 2))
    (i j : ι) (hi : 0 < f i) (hj : 0 < f j) : f i = f j := by
  have nonneg (a b : ι) : 0 ≤ f a * f b * (f a - f b)^2 * (f a + f b) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf a) (hf b)) (sq_nonneg _)) (add_nonneg (hf a) (hf b))
  have total : (∑ a, ∑ b, f a * f b * (f a - f b)^2 * (f a + f b)) = 0 := by
    calc
      _ = ∑ a, ∑ b, (f a^4 * f b + f b^4 * f a - f a^3 * f b^2 - f b^3 * f a^2) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = 2 * ((∑ a, f a^4) * (∑ a, f a) - (∑ a, f a^3) * (∑ a, f a^2)) := by
        simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]
        ring
      _ = 0 := by rw [h]; ring
  have row : ∑ b, f i * f b * (f i - f b)^2 * (f i + f b) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => nonneg a b))).mp total i (mem_univ i)
  have term := (sum_eq_zero_iff_of_nonneg (fun b _ => nonneg i b)).mp row j (mem_univ j)
  have sqzero : (f i - f j)^2 = 0 := by
    rcases mul_eq_zero.mp term with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact False.elim ((mul_pos hi hj).ne' h)
      · exact h
    · exact False.elim ((add_pos hi hj).ne' h)
  nlinarith [sq_nonneg (f i - f j)]

noncomputable def M {ι : Type*} [Fintype ι] (f : ι → ℝ) (p : ℕ) : ℝ := ∑ i, f i ^ p

noncomputable def ratio {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := M f 4 / M f 2 ^ 2

theorem M_smul {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (p : ℕ) :
    M (c • f) p = c^p * M f p := by
  simp [M, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

theorem ratio_smul {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : c ≠ 0) :
    ratio (c • f) = ratio f := by
  unfold ratio
  rw [M_smul, M_smul, mul_pow, ← pow_mul]
  norm_num
  exact mul_div_mul_left _ _ (pow_ne_zero 4 hc)

theorem indicator_bound {ι : Type*} [Fintype ι] (f b : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hq : 0 < M f 2)
    (hm : M f 4 * M f 1 = M f 3 * M f 2)
    (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hs : ∀ i, b i = 1 → 0 < f i)
    (hne : ∃ j, b j = 1) : ratio f ≤ ratio b := by
  obtain ⟨j, hj⟩ := hne
  have hjf := hs j hj
  have flat (i : ι) (hi : 0 < f i) : f i = f j :=
    flat_of_moment_eq f hf (by simpa [M] using hm) i j hi hjf
  have point (i : ι) : f i = 0 ∨ f i = f j := by
    rcases (hf i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (flat i h)
  have fourth : M f 4 = (f j)^2 * M f 2 := by
    simp only [M, mul_sum]
    apply sum_congr rfl
    intro i _
    rcases point i with h | h <;> rw [h] <;> ring
  have bfourth : M b 4 = M b 2 := by
    apply sum_congr rfl
    intro i _
    rcases hb i with h | h <;> simp [h]
  have bpos : 0 < M b 2 := by
    have h := single_le_sum (fun i _ => sq_nonneg (b i)) (mem_univ j)
    change b j ^ 2 ≤ M b 2 at h
    rw [hj] at h
    norm_num at h
    linarith
  have compare : (f j)^2 * M b 2 ≤ M f 2 := by
    simp only [M, mul_sum]
    apply sum_le_sum
    intro i _
    rcases hb i with h | h
    · simp [h, sq_nonneg]
    · rw [h, flat i (hs i h)]
      simp
  have rf : ratio f = (f j)^2 / M f 2 := by
    unfold ratio
    rw [fourth]
    field_simp
  have rb : ratio b = 1 / M b 2 := by
    unfold ratio
    rw [bfourth]
    field_simp
  rw [rf, rb]
  exact (div_le_div_iff₀ hq bpos).mpr (by simpa using compare)

open OMA.S_mo_506044

abbrev Slice (v k : ℕ) := ↥((univ : Finset (Fin v)).powersetCard k)

noncomputable def score {v k : ℕ} (w : Finset (Fin v) → ℝ) (W : Slice v k) : ℝ :=
  ∑ e ∈ W.val.powersetCard 2, w e

theorem slice_card {v k : ℕ} (W : Slice v k) : W.val.card = k :=
  (mem_powersetCard.mp W.property).2

theorem M_score {v k : ℕ} (w : Finset (Fin v) → ℝ) (p : ℕ) :
    M (score (k := k) w) p = moment k p w := by
  exact sum_coe_sort _ (fun W : Finset (Fin v) => (∑ e ∈ W.powersetCard 2, w e)^p)

def threeClass {v : ℕ} (A : Finset (Fin v)) (t : Fin 3 → ℝ) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A then t 0 else if Disjoint e A then t 2 else t 1

noncomputable def scoreMap {v k : ℕ} (A : Finset (Fin v)) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Slice v k → ℝ) where
  toFun t := score (threeClass A t)
  map_add' x y := by
    funext W
    simp only [score, threeClass, Pi.add_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> rfl
  map_smul' c x := by
    funext W
    simp only [score, threeClass, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> rfl

theorem scoreMap_const {v k : ℕ} (A : Finset (Fin v)) (c : ℝ) (W : Slice v k) :
    scoreMap A (fun _ => c) W = (k.choose 2 : ℝ) * c := by
  simp [scoreMap, score, threeClass, card_powersetCard, slice_card, mul_comm]

theorem single_pair_score {v k : ℕ} (B : Finset (Fin v)) (hB : B.card = 2)
    (W : Slice v k) : score (twoClass B 0 0) W = if B ⊆ W.val then 1 else 0 := by
  classical
  have eq (e : Finset (Fin v)) (he : e ∈ W.val.powersetCard 2) : (e ⊆ B) ↔ e = B := by
    constructor
    · intro hs
      exact eq_of_subset_of_card_le hs (by rw [hB, (mem_powersetCard.mp he).2])
    · rintro rfl
      exact Subset.rfl
  calc
    _ = ∑ e ∈ W.val.powersetCard 2, if e = B then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro e he
      simp [twoClass, eq e he]
    _ = _ := by simp [mem_powersetCard, hB]

theorem scoreMap_scale {v k : ℕ} (A : Finset (Fin v)) (t : Fin 3 → ℝ) (ht : t 0 ≠ 0) :
    scoreMap (k := k) A t = t 0 • score (twoClass A (t 1 / t 0) (t 2 / t 0)) := by
  funext W
  simp only [scoreMap, LinearMap.coe_mk, AddHom.coe_mk, score, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [threeClass, twoClass]
  split_ifs <;> field_simp

theorem scoreMap_compl_scale {v k : ℕ} (A : Finset (Fin v)) (t : Fin 3 → ℝ) (ht : t 2 ≠ 0) :
    scoreMap (k := k) A t = t 2 • score (twoClass Aᶜ (t 1 / t 2) (t 0 / t 2)) := by
  funext W
  simp only [scoreMap, LinearMap.coe_mk, AddHom.coe_mk, score, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  have dis : Disjoint e A ↔ e ⊆ Aᶜ := subset_compl_iff_disjoint_right.symm
  have disc : Disjoint e Aᶜ ↔ e ⊆ A := by
    simpa using (subset_compl_iff_disjoint_right (s := e) (t := Aᶜ)).symm
  have excl : ¬ (e ⊆ A ∧ e ⊆ Aᶜ) := by
    rintro ⟨ha, hb⟩
    have he0 : e = ∅ := subset_empty.mp (by simpa using subset_inter ha hb)
    have he2 := (mem_powersetCard.mp he).2
    simp [he0] at he2
  simp only [threeClass, twoClass, dis, disc]
  by_cases ha : e ⊆ A <;> by_cases hb : e ⊆ Aᶜ
  · exact False.elim (excl ⟨ha, hb⟩)
  · simp only [ha, hb, ↓reduceIte]
    field_simp
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceIte]
    field_simp

theorem positive_of_scaled_unit {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ)
    (h : M (c • f) 2 = 1) : 0 < M f 2 := by
  rw [M_smul] at h
  by_contra! hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hn
  linarith

theorem realize_nonzero {v k : ℕ} (A : Finset (Fin v)) (t : Fin 3 → ℝ)
    (hq : M (scoreMap (k := k) A t) 2 = 1) (ht : t 0 ≠ 0 ∨ t 2 ≠ 0) :
    ∃ (B : Finset (Fin v)) (c d : ℝ), 0 < moment k 2 (twoClass B c d) ∧
      M (scoreMap (k := k) A t) 4 = ratio (score (k := k) (twoClass B c d)) := by
  have hr : ratio (scoreMap (k := k) A t) = M (scoreMap (k := k) A t) 4 := by
    simp [ratio, hq]
  rcases ht with ht | ht
  · have hs := scoreMap_scale (k := k) A t ht
    refine ⟨A, t 1 / t 0, t 2 / t 0, ?_, ?_⟩
    · rw [← M_score]
      exact positive_of_scaled_unit _ _ (hs ▸ hq)
    · rw [← hr, hs, ratio_smul _ _ ht]
  · have hs := scoreMap_compl_scale (k := k) A t ht
    refine ⟨Aᶜ, t 1 / t 2, t 0 / t 2, ?_, ?_⟩
    · rw [← M_score]
      exact positive_of_scaled_unit _ _ (hs ▸ hq)
    · rw [← hr, hs, ratio_smul _ _ ht]

def crossWeight {v : ℕ} (A : Finset (Fin v)) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A then 0 else if Disjoint e A then 0 else 1

theorem cross_nonneg {v : ℕ} (A : Finset (Fin v)) (e : Finset (Fin v)) :
    0 ≤ crossWeight A e := by unfold crossWeight; split_ifs <;> norm_num

theorem score_cross_nonneg {v k : ℕ} (A : Finset (Fin v)) (W : Slice v k) :
    0 ≤ score (crossWeight A) W := sum_nonneg fun e _ => cross_nonneg A e

theorem scoreMap_cross {v k : ℕ} (A : Finset (Fin v)) (t : Fin 3 → ℝ)
    (h0 : t 0 = 0) (h2 : t 2 = 0) :
    scoreMap (k := k) A t = t 1 • score (crossWeight A) := by
  funext W
  simp only [scoreMap, LinearMap.coe_mk, AddHom.coe_mk, score, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [threeClass, crossWeight, h0, h2]
  split_ifs <;> ring

theorem moment_eq_of_scaled_stationarity {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hq : M (c • f) 2 = 1)
    (hs : M (c • f) 3 = M (c • f) 4 * M (c • f) 1) :
    M f 4 * M f 1 = M f 3 * M f 2 := by
  simp only [M_smul, pow_one] at hq hs
  have he : c^3 * (M f 3 * M f 2 - M f 4 * M f 1) = 0 := by
    linear_combination (M f 2) * hs + (c^3 * M f 4 * M f 1) * hq
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 3 hc)
  linarith

theorem cross_candidate {v k : ℕ} (A : Finset (Fin v))
    (hq : 0 < M (score (k := k) (crossWeight A)) 2)
    (hm : M (score (k := k) (crossWeight A)) 4 * M (score (k := k) (crossWeight A)) 1 =
      M (score (k := k) (crossWeight A)) 3 * M (score (k := k) (crossWeight A)) 2) :
    ∃ B : Finset (Fin v), 0 < moment k 2 (twoClass B 0 0) ∧
      ratio (score (k := k) (crossWeight A)) ≤ ratio (score (k := k) (twoClass B 0 0)) := by
  classical
  have hp : ∃ W : Slice v k, 0 < score (crossWeight A) W := by
    by_contra! h
    have hz : M (score (k := k) (crossWeight A)) 2 = 0 := by
      apply sum_eq_zero
      intro W _
      have hw := le_antisymm (h W) (score_cross_nonneg A W)
      simp [hw]
    linarith
  obtain ⟨W, hW⟩ := hp
  obtain ⟨B, hBW, hBpos⟩ :=
    (sum_pos_iff_of_nonneg (fun e _ => cross_nonneg A e)).mp hW
  have hB := (mem_powersetCard.mp hBW).2
  have hBcross : crossWeight A B = 1 := by
    unfold crossWeight at *
    split_ifs at hBpos ⊢ <;> norm_num at *
  let b : Slice v k → ℝ := score (twoClass B 0 0)
  have bformula (T : Slice v k) : b T = if B ⊆ T.val then 1 else 0 := single_pair_score B hB T
  have bw : b W = 1 := by rw [bformula, if_pos (mem_powersetCard.mp hBW).1]
  have bpos : 0 < M b 2 := by
    have h := single_le_sum (fun T _ => sq_nonneg (b T)) (mem_univ W)
    change b W ^ 2 ≤ M b 2 at h
    rw [bw] at h
    norm_num at h
    linarith
  refine ⟨B, ?_, ?_⟩
  · exact (M_score _ 2) ▸ bpos
  · apply indicator_bound _ b (score_cross_nonneg A) hq hm
    · intro T
      rw [bformula]
      split_ifs <;> simp
    · intro T hT
      have hsub : B ⊆ T.val := by
        by_contra hn
        rw [bformula, if_neg hn] at hT
        norm_num at hT
      have hle := single_le_sum (fun e _ => cross_nonneg A e)
        (mem_powersetCard.mpr ⟨hsub, hB⟩)
      change crossWeight A B ≤ score (crossWeight A) T at hle
      rw [hBcross] at hle
      linarith
    · exact ⟨W, bw⟩

theorem local_candidate {v k : ℕ} (hk : 3 ≤ k) (hv : 2*k ≤ v) (A : Finset (Fin v)) :
    ∃ (B : Finset (Fin v)) (c d : ℝ), 0 < moment k 2 (twoClass B c d) ∧
      ∀ a b : ℝ, 0 < moment k 2 (twoClass A a b) →
        ratio (score (k := k) (twoClass A a b)) ≤ ratio (score (k := k) (twoClass B c d)) := by
  classical
  let L := scoreMap (k := k) A
  have hc : 0 < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (show 2 ≤ k by omega)
  obtain ⟨W, hW⟩ := powersetCard_nonempty.mpr
    (show k ≤ (univ : Finset (Fin v)).card by simp; omega)
  let W₀ : Slice v k := ⟨W, hW⟩
  have one_range : (1 : Slice v k → ℝ) ∈ L.range := by
    refine ⟨fun _ => 1 / (k.choose 2 : ℝ), ?_⟩
    funext T
    change scoreMap A (fun _ => 1 / (k.choose 2 : ℝ)) T = 1
    rw [scoreMap_const]
    field_simp
  have nonzero : ∃ u ∈ L.range, u ≠ 0 := by
    refine ⟨1, one_range, ?_⟩
    intro h
    have h' := congrFun h W₀
    norm_num at h'
  obtain ⟨y, hy, hq, hbound, hstationary⟩ := exists_optimizer L.range nonzero
  obtain ⟨t, rfl⟩ := hy
  change M (L t) 2 = 1 at hq
  have hs : M (L t) 3 = M (L t) 4 * M (L t) 1 := by
    simpa [M] using hstationary 1 one_range
  have candidate : ∃ (B : Finset (Fin v)) (c d : ℝ),
      0 < moment k 2 (twoClass B c d) ∧ M (L t) 4 ≤ ratio (score (k := k) (twoClass B c d)) := by
    by_cases ht : t 0 ≠ 0 ∨ t 2 ≠ 0
    · obtain ⟨B, c, d, hp, he⟩ := realize_nonzero A t hq ht
      exact ⟨B, c, d, hp, he.le⟩
    · push Not at ht
      have he : L t = t 1 • score (k := k) (crossWeight A) := scoreMap_cross A t ht.1 ht.2
      have ht1 : t 1 ≠ 0 := by
        intro hz
        rw [he, hz] at hq
        simp [M] at hq
      have hq' : M (t 1 • score (k := k) (crossWeight A)) 2 = 1 := he ▸ hq
      have hp := positive_of_scaled_unit _ _ hq'
      have hm := moment_eq_of_scaled_stationarity _ _ ht1 hq' (he ▸ hs)
      obtain ⟨B, hb, hle⟩ := cross_candidate A hp hm
      refine ⟨B, 0, 0, hb, ?_⟩
      calc
        M (L t) 4 = ratio (L t) := by simp [ratio, hq]
        _ = ratio (score (k := k) (crossWeight A)) := by rw [he, ratio_smul _ _ ht1]
        _ ≤ _ := hle
  obtain ⟨B, c, d, hp, hdom⟩ := candidate
  refine ⟨B, c, d, hp, ?_⟩
  intro a b hab
  let u : Fin 3 → ℝ := ![1, a, b]
  have hu : L u = score (k := k) (twoClass A a b) := by
    funext T
    simp [L, u, scoreMap, score, threeClass, twoClass]
  have hupper := hbound (L u) (show L u ∈ L.range from ⟨u, rfl⟩)
  rw [hu] at hupper
  have hpos : 0 < M (score (k := k) (twoClass A a b)) 2 := by simpa [M_score] using hab
  apply le_trans ?_ hdom
  exact (div_le_iff₀ (sq_pos_of_pos hpos)).mpr hupper

theorem attainment (v k : ℕ) (hk : 3 ≤ k) (hv : 2*k ≤ v) :
    ∃ (B : Finset (Fin v)) (c d : ℝ), 0 < moment k 2 (twoClass B c d) ∧
      ∀ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) →
        moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2 ≤
          moment k 4 (twoClass B c d) / moment k 2 (twoClass B c d)^2 := by
  classical
  choose B c d hpos hmax using (fun A : Finset (Fin v) => local_candidate hk hv A)
  obtain ⟨A₀, hA₀⟩ := Finite.exists_max
    (fun A : Finset (Fin v) => ratio (score (k := k) (twoClass (B A) (c A) (d A))))
  refine ⟨B A₀, c A₀, d A₀, hpos A₀, ?_⟩
  intro A a b hp
  simpa only [ratio, M_score] using (hmax A a b hp).trans (hA₀ A)

end PairAttainment

theorem OMA.solution : OMA.R_mo_506044_R3_H1_R1.H2 := by
  intro v k hk hv
  exact PairAttainment.attainment v k hk hv
