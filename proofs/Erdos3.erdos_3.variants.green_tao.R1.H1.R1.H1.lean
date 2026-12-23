import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1
import Mathlib

/-!
Finite Cauchy–Schwarz averaging bounds the contribution of each balanced factor
by its cube average. The four contributions telescope to the difference between
the normalized progression count and the fourth power of the density.
-/
-- Credit: @DTitovAI

open scoped BigOperators
open Finset

namespace OMA.APCount

noncomputable section

private theorem averageProduct {X K : Type*} [Fintype X] [Fintype K] (h : X → K → ℝ) :
    (𝔼 z : X × K, h z.1 z.2) = 𝔼 x : X, 𝔼 k : K, h x k := by
  rw [← Finset.univ_product_univ, Finset.expect_product']

private def doubled {X K : Type*} [AddCommGroup X] [AddCommGroup K]
    (d : K →+ X) (f : X → ℝ) (z : X × K) : ℝ :=
  f z.1 * f (z.1 + d z.2)

private theorem doubled_mul {X K : Type*} [AddCommGroup X] [AddCommGroup K]
    (d : K →+ X) (f g : X → ℝ) (z : X × K) :
    doubled d (fun x => f x * g x) z = doubled d f z * doubled d g z := by
  unfold doubled
  ring

private def liftShift {X K : Type*} [AddCommGroup X] [AddCommGroup K]
    (d : K →+ X) : K →+ X × K where
  toFun t := (d t, 0)
  map_zero' := by simp
  map_add' := by simp

private theorem liftShift_apply {X K : Type*} [AddCommGroup X] [AddCommGroup K]
    (d : K →+ X) (t : K) : liftShift d t = (d t, 0) := rfl

private theorem doubled_invariant {X K : Type*} [AddCommGroup X] [AddCommGroup K]
    (d e : K →+ X) (f : X → ℝ) (hf : ∀ x t, f (x + e t) = f x) (z : X × K) (t : K) :
    doubled d f (z + liftShift e t) = doubled d f z := by
  rcases z with ⟨x, s⟩
  change f (x + e t) * f ((x + e t) + d (s + 0)) = f x * f (x + d s)
  rw [add_zero, hf x t, show (x + e t) + d s = (x + d s) + e t by abel, hf (x + d s) t]

private theorem doubled_bounded {X K : Type*} [AddCommGroup X] [AddCommGroup K]
    (d : K →+ X) (f : X → ℝ) (hf : ∀ x, f x ^ 2 ≤ 1) (z : X × K) :
    doubled d f z ^ 2 ≤ 1 := by
  simpa only [doubled, mul_pow, one_mul] using
    mul_le_mul (hf z.1) (hf (z.1 + d z.2)) (sq_nonneg _) zero_le_one

private theorem squared_average {X K : Type*} [Fintype X] [Fintype K]
    [AddCommGroup X] [AddCommGroup K] (d : K →+ X) (h : X → ℝ) :
    (𝔼 x : X, (𝔼 t : K, h (x + d t)) ^ 2) = 𝔼 z : X × K, doubled d h z := by
  classical
  calc
    _ = 𝔼 x : X, 𝔼 t : K, 𝔼 u : K, h (x + d t) * h (x + d u) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [pow_two, Fintype.expect_mul_expect]
    _ = 𝔼 t : K, 𝔼 x : X, 𝔼 u : K, h (x + d t) * h (x + d u) :=
      Finset.expect_comm _ _ _
    _ = 𝔼 _t : K, 𝔼 z : X × K, doubled d h z := by
      apply Finset.expect_congr rfl
      intro t _
      rw [← averageProduct]
      refine Fintype.expect_equiv ((Equiv.addRight (d t)).prodCongr (Equiv.addRight (-t)))
        _ _ ?_
      intro z
      change h (z.1 + d t) * h (z.1 + d z.2) =
        h (z.1 + d t) * h ((z.1 + d t) + d (z.2 + -t))
      rw [map_add, map_neg]
      congr 2
      abel
    _ = _ := Fintype.expect_const _

private theorem shift_cauchy {X K : Type*} [Fintype X] [Fintype K]
    [AddCommGroup X] [AddCommGroup K] (d : K →+ X) (w h : X → ℝ)
    (hw : ∀ x, w x ^ 2 ≤ 1) (inv : ∀ x t, w (x + d t) = w x) :
    (𝔼 x : X, w x * h x) ^ 2 ≤ 𝔼 z : X × K, doubled d h z := by
  classical
  let mean (x : X) := 𝔼 t : K, h (x + d t)
  have eq : (𝔼 x : X, w x * mean x) = 𝔼 x : X, w x * h x := calc
    _ = 𝔼 x : X, 𝔼 t : K, w (x + d t) * h (x + d t) := by
      simp only [mean, Finset.mul_expect, inv]
    _ = 𝔼 t : K, 𝔼 x : X, w (x + d t) * h (x + d t) :=
      Finset.expect_comm _ _ _
    _ = 𝔼 _t : K, 𝔼 x : X, w x * h x := by
      apply Finset.expect_congr rfl
      intro t _
      exact Fintype.expect_equiv (Equiv.addRight (d t)) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _
  rw [← eq, ← squared_average d h]
  calc
    _ ≤ (𝔼 x : X, w x ^ 2) * (𝔼 x : X, mean x ^ 2) :=
      Finset.expect_mul_sq_le_sq_mul_sq _ w mean
    _ ≤ 1 * (𝔼 x : X, mean x ^ 2) := by
      have bw : (𝔼 x : X, w x ^ 2) ≤ 1 := by
        exact Finset.expect_le Finset.univ_nonempty (fun x _ => hw x)
      exact mul_le_mul_of_nonneg_right bw (Finset.expect_nonneg fun x _ => sq_nonneg _)
    _ = _ := one_mul _

private theorem three_cauchy {X K : Type*} [Fintype X] [Fintype K]
    [AddCommGroup X] [AddCommGroup K] (d₁ d₂ d₃ : K →+ X) (w₁ w₂ w₃ g : X → ℝ)
    (b₁ : ∀ x, w₁ x ^ 2 ≤ 1) (b₂ : ∀ x, w₂ x ^ 2 ≤ 1) (b₃ : ∀ x, w₃ x ^ 2 ≤ 1)
    (i₁ : ∀ x t, w₁ (x + d₁ t) = w₁ x) (i₂ : ∀ x t, w₂ (x + d₂ t) = w₂ x)
    (i₃ : ∀ x t, w₃ (x + d₃ t) = w₃ x) :
    (𝔼 x : X, w₁ x * (w₂ x * (w₃ x * g x))) ^ 8 ≤
      𝔼 v : ((X × K) × K) × K,
        doubled (liftShift (liftShift d₃)) (doubled (liftShift d₂) (doubled d₁ g)) v := by
  let E₀ := 𝔼 x : X, w₁ x * (w₂ x * (w₃ x * g x))
  let E₁ := 𝔼 u : X × K, doubled d₁ w₂ u * (doubled d₁ w₃ u * doubled d₁ g u)
  let E₂ := 𝔼 v : (X × K) × K,
    doubled (liftShift d₂) (doubled d₁ w₃) v * doubled (liftShift d₂) (doubled d₁ g) v
  have h₁ : E₀ ^ 2 ≤ E₁ := by
    simpa only [E₀, E₁, doubled_mul] using
      shift_cauchy d₁ w₁ (fun x => w₂ x * (w₃ x * g x)) b₁ i₁
  have h₂ : E₁ ^ 2 ≤ E₂ := by
    simpa only [E₁, E₂, doubled_mul] using
      shift_cauchy (liftShift d₂) (doubled d₁ w₂) (fun u => doubled d₁ w₃ u * doubled d₁ g u)
        (doubled_bounded d₁ w₂ b₂) (doubled_invariant d₁ d₂ w₂ i₂)
  have h₃ := shift_cauchy (liftShift (liftShift d₃))
    (doubled (liftShift d₂) (doubled d₁ w₃)) (doubled (liftShift d₂) (doubled d₁ g))
    (doubled_bounded (liftShift d₂) _ (doubled_bounded d₁ w₃ b₃))
    (doubled_invariant (liftShift d₂) (liftShift d₃) _ (doubled_invariant d₁ d₃ w₃ i₃))
  have middle : E₀ ^ 4 ≤ E₂ := by
    simpa only [← pow_mul] using (pow_le_pow_left₀ (sq_nonneg E₀) h₁ 2).trans h₂
  have final : (E₀ ^ 4) ^ 2 ≤ _ :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ E₀ ^ 4) middle 2).trans h₃
  simpa only [E₀, ← pow_mul] using final

section Field
variable {K : Type*} [Field K]

private def affine (a : K) (p : K × K) : K :=
  p.1 + a * p.2

private def direction (a : K) : K →+ K × K where
  toFun t := (t, -(t * a⁻¹))
  map_zero' := by simp
  map_add' x y := by simp [add_mul, add_comm]

private theorem direction_apply (a t : K) : direction a t = (t, -(t * a⁻¹)) := rfl

private theorem affine_invariant (a : K) (ha : a ≠ 0) (x : K × K) (t : K) :
    affine a (x + direction a t) = affine a x := by
  change x.1 + t + a * (x.2 + -(t * a⁻¹)) = x.1 + a * x.2
  have eq : a * (t * a⁻¹) = t := by field_simp
  rw [mul_add, mul_neg, eq]
  ring

variable [Fintype K]

private def cubeValue (g : K → ℝ) (x s t u : K) : ℝ :=
  g x * g (x + s) * g (x + t) * g (x + s + t) *
    g (x + u) * g (x + s + u) * g (x + t + u) * g (x + s + t + u)

private def cubeAverage (g : K → ℝ) : ℝ :=
  𝔼 x : K, 𝔼 s : K, 𝔼 t : K, 𝔼 u : K, cubeValue g x s t u

private theorem cube_of_directions (a b c : K) (g : K → ℝ) :
    (𝔼 v : (((K × K) × K) × K) × K,
      doubled (liftShift (liftShift (direction c)))
        (doubled (liftShift (direction b)) (doubled (direction a) (fun x => g x.1))) v)
      = cubeAverage g := by
  let X := K × K
  have pointwise (v : ((X × K) × K) × K) :
      doubled (liftShift (liftShift (direction c)))
        (doubled (liftShift (direction b)) (doubled (direction a) (fun x => g x.1))) v =
      cubeValue g v.1.1.1.1 v.1.1.2 v.1.2 v.2 := by
    rcases v with ⟨⟨⟨⟨x, y⟩, s⟩, t⟩, u⟩
    simp only [doubled, liftShift_apply, direction_apply, Prod.mk_add_mk, add_zero, cubeValue]
    change g x * g (x + s) * (g (x + t) * g (x + t + s)) *
      (g (x + u) * g (x + u + s) * (g (x + u + t) * g (x + u + t + s))) = _
    have hst : x + t + s = x + s + t := by abel
    have hsu : x + u + s = x + s + u := by abel
    have htu : x + u + t = x + t + u := by abel
    have hstu : x + u + t + s = x + s + t + u := by abel
    rw [hst, hsu, hstu, htu]
    ring
  calc
    _ = 𝔼 v : ((X × K) × K) × K, cubeValue g v.1.1.1.1 v.1.1.2 v.1.2 v.2 :=
      Finset.expect_congr rfl fun v _ => pointwise v
    _ = 𝔼 x : K, 𝔼 _y : K, 𝔼 s : K, 𝔼 t : K, 𝔼 u : K, cubeValue g x s t u := by
      rw [← averageProduct (fun (x _y : K) => 𝔼 s : K, 𝔼 t : K, 𝔼 u : K, cubeValue g x s t u),
        ← averageProduct (fun (p : X) (s : K) => 𝔼 t : K, 𝔼 u : K, cubeValue g p.1 s t u),
        ← averageProduct (fun (p : X × K) (t : K) => 𝔼 u : K, cubeValue g p.1.1 p.2 t u),
        ← averageProduct (fun (p : (X × K) × K) (u : K) => cubeValue g p.1.1.1 p.1.2 p.2 u)]
    _ = _ := by
      unfold cubeAverage
      apply Finset.expect_congr rfl
      intro x _
      exact Fintype.expect_const _

private theorem centered_bound {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (f₁ f₂ f₃ g : K → ℝ) (b₁ : ∀ x, f₁ x ^ 2 ≤ 1) (b₂ : ∀ x, f₂ x ^ 2 ≤ 1)
    (b₃ : ∀ x, f₃ x ^ 2 ≤ 1) :
    (𝔼 x : K × K, f₁ (affine a x) * (f₂ (affine b x) * (f₃ (affine c x) * g x.1))) ^ 8 ≤
      cubeAverage g := by
  rw [← cube_of_directions a b c g]
  exact three_cauchy (direction a) (direction b) (direction c)
    (fun x => f₁ (affine a x)) (fun x => f₂ (affine b x)) (fun x => f₃ (affine c x))
    (fun x => g x.1) (fun x => b₁ _) (fun x => b₂ _) (fun x => b₃ _)
    (fun x t => congrArg f₁ (affine_invariant a ha x t))
    (fun x t => congrArg f₂ (affine_invariant b hb x t))
    (fun x t => congrArg f₃ (affine_invariant c hc x t))

private def progression (a b c d : K) (w₁ w₂ w₃ g : K → ℝ) : ℝ :=
  𝔼 x : K × K, w₁ (affine a x) * (w₂ (affine b x) * (w₃ (affine c x) * g (affine d x)))

private theorem progression_bound {a b c d : K} (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d)
    (w₁ w₂ w₃ g : K → ℝ) (b₁ : ∀ x, w₁ x ^ 2 ≤ 1) (b₂ : ∀ x, w₂ x ^ 2 ≤ 1)
    (b₃ : ∀ x, w₃ x ^ 2 ≤ 1) :
    progression a b c d w₁ w₂ w₃ g ^ 8 ≤ cubeAverage g := by
  let start : K × K ≃ K × K :=
    { toFun := fun z => (z.1 + d * z.2, z.2)
      invFun := fun z => (z.1 - d * z.2, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right z.1 (d * z.2)) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel z.1 (d * z.2)) rfl }
  have line (s : K) (x : K × K) : affine (s - d) (start x) = affine s x := by
    change x.1 + d * x.2 + (s - d) * x.2 = x.1 + s * x.2
    ring
  have eq : progression a b c d w₁ w₂ w₃ g =
      𝔼 x : K × K, w₁ (affine (a - d) x) * (w₂ (affine (b - d) x) *
        (w₃ (affine (c - d) x) * g x.1)) := by
    unfold progression
    apply Fintype.expect_equiv start
    intro x
    rw [line a x, line b x, line c x]
    rfl
  rw [eq]
  exact centered_bound (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc)
    w₁ w₂ w₃ g b₁ b₂ b₃

end Field

private theorem lower_of_eighth {x u δ : ℝ} (hδ : 0 ≤ δ) (hx : x ^ 8 ≤ u)
    (hu : u ≤ δ ^ 8) : -δ ≤ x := by
  have habs : |x| ≤ δ := by
    by_contra! lt
    have h := pow_lt_pow_left₀ lt hδ (by decide : (8 : ℕ) ≠ 0)
    have same : |x| ^ 8 = x ^ 8 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [same] at h
    exact h.not_ge (hx.trans hu)
  exact (abs_le.mp habs).1

private theorem target : OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1.H1 := by
  classical
  intro p hpPrime hp η hη _ A small
  let K := ZMod p
  let f (x : K) : ℝ := if x ∈ A then 1 else 0
  let μ : ℝ := (A.card : ℝ) / p
  let c (_x : K) : ℝ := μ
  let g (x : K) : ℝ := f x - μ
  have pp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
  have hμ1 : μ ≤ 1 := by
    apply (div_le_iff₀ pp).mpr
    rw [one_mul]
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hf (x : K) : f x ^ 2 ≤ 1 := by
    by_cases h : x ∈ A <;> simp [f, h]
  have hc (x : K) : c x ^ 2 ≤ 1 := by
    simpa only [c, pow_two, one_mul] using mul_le_mul hμ1 hμ1 hμ0 zero_le_one
  have hcube : cubeAverage g ≤ (η / 16) ^ 8 := by
    have scaled : cubeAverage g =
        (∑ x : K, ∑ s : K, ∑ t : K, ∑ u : K, cubeValue g x s t u) / (p : ℝ) ^ 4 := by
      simp only [cubeAverage, Finset.expect_eq_sum_div_card, Finset.card_univ, K, ZMod.card,
        ← Finset.sum_div, div_div, pow_succ, pow_zero, one_mul, mul_assoc]
    rw [scaled]
    apply (div_le_iff₀ (pow_pos pp _)).mpr
    exact small
  have apart (i j : ℕ) (hi : i < p) (hj : j < p) (h : i ≠ j) : (i : K) ≠ (j : K) := by
    intro he
    apply h
    have vals := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at vals
    exact vals
  have n₀₁ : (0 : K) ≠ 1 := zero_ne_one
  have n₀₂ : (0 : K) ≠ 2 := by simpa using apart 0 2 (by omega) (by omega) (by decide)
  have n₀₃ : (0 : K) ≠ 3 := by simpa using apart 0 3 (by omega) (by omega) (by decide)
  have n₁₂ : (1 : K) ≠ 2 := by simpa using apart 1 2 (by omega) (by omega) (by decide)
  have n₁₃ : (1 : K) ≠ 3 := by simpa using apart 1 3 (by omega) (by omega) (by decide)
  have n₂₃ : (2 : K) ≠ 3 := by simpa using apart 2 3 (by omega) (by omega) (by decide)
  let e₀ := progression (1 : K) 2 3 0 f f f g
  let e₁ := progression (0 : K) 2 3 1 c f f g
  let e₂ := progression (0 : K) 1 3 2 c c f g
  let e₃ := progression (0 : K) 1 2 3 c c c g
  have eps : 0 ≤ η / 16 := by positivity
  have b₀ : -(η / 16) ≤ e₀ :=
    lower_of_eighth eps (progression_bound n₀₁.symm n₀₂.symm n₀₃.symm f f f g hf hf hf) hcube
  have b₁ : -(η / 16) ≤ e₁ :=
    lower_of_eighth eps (progression_bound n₀₁ n₁₂.symm n₁₃.symm c f f g hc hf hf) hcube
  have b₂ : -(η / 16) ≤ e₂ :=
    lower_of_eighth eps (progression_bound n₀₂ n₁₂ n₂₃.symm c c f g hc hc hf) hcube
  have b₃ : -(η / 16) ≤ e₃ :=
    lower_of_eighth eps (progression_bound n₀₃ n₁₃ n₂₃ c c c g hc hc hc) hcube
  let ap := 𝔼 z : K × K,
    f (affine 0 z) * (f (affine 1 z) * (f (affine 2 z) * f (affine 3 z)))
  have telescope : ap = μ ^ 4 + e₀ + e₁ + e₂ + e₃ := calc
    _ = 𝔼 z : K × K, (μ ^ 4 +
        f (affine 1 z) * (f (affine 2 z) * (f (affine 3 z) * g (affine 0 z))) +
        c (affine 0 z) * (f (affine 2 z) * (f (affine 3 z) * g (affine 1 z))) +
        c (affine 0 z) * (c (affine 1 z) * (f (affine 3 z) * g (affine 2 z))) +
        c (affine 0 z) * (c (affine 1 z) * (c (affine 2 z) * g (affine 3 z)))) := by
      apply Finset.expect_congr rfl
      intro z _
      dsimp only [c, g]
      ring
    _ = _ := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const, e₀, e₁, e₂, e₃, progression]
  have ap_eq : ap = ∑ z : K × K,
      if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧ z.1 + 3 * z.2 ∈ A
      then (1 : ℝ) / (p : ℝ) ^ 2 else 0 := by
    unfold ap
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, K, ZMod.card,
      ← pow_two, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp only [affine, zero_mul, add_zero, one_mul, f]
    by_cases h₀ : z.1 ∈ A <;> by_cases h₁ : z.1 + z.2 ∈ A <;>
      by_cases h₂ : z.1 + 2 * z.2 ∈ A <;> by_cases h₃ : z.1 + 3 * z.2 ∈ A <;>
      simp [h₀, h₁, h₂, h₃]
  change μ ^ 4 ≤ η + _
  rw [← ap_eq, telescope]
  linarith

end
end OMA.APCount

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1.H1 := OMA.APCount.target
