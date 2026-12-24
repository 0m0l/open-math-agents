import OMAStatements.S_mo_428350
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_428350 Finsupp

namespace CrossedProof
noncomputable section

variable {F E G : Type} [Field F] [Field E] [Algebra F E] [Group G]
  (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)

lemma cm_zero (x : G →₀ E) : crossedMul τ c x 0 = 0 := by
  simp [crossedMul]

lemma zero_cm (x : G →₀ E) : crossedMul τ c 0 x = 0 := by
  simp [crossedMul]

lemma add_cm (x y z : G →₀ E) :
    crossedMul τ c (x + y) z = crossedMul τ c x z + crossedMul τ c y z := by
  unfold crossedMul
  apply sum_add_index'
  · simp
  · intros
    simp [add_mul, single_add, Finsupp.sum, Finset.sum_add_distrib]

lemma cm_add (x y z : G →₀ E) :
    crossedMul τ c x (y + z) = crossedMul τ c x y + crossedMul τ c x z := by
  unfold crossedMul
  have H (g : G) (a : E) := sum_add_index' (f := y) (g := z)
    (h := fun h b => single (g * h) (a * τ g b * (c g h : E)))
    (by simp) (by intros; simp [mul_add, add_mul, single_add])
  simp only [H]
  simp [Finsupp.sum, Finset.sum_add_distrib]

lemma cm_single (g h : G) (a b : E) :
    crossedMul τ c (single g a) (single h b) =
      single (g * h) (a * τ g b * (c g h : E)) := by
  simp [crossedMul, sum_single_index]

lemma cm_assoc (hc : IsTwoCocycle τ c) (x y z : G →₀ E) :
    crossedMul τ c (crossedMul τ c x y) z = crossedMul τ c x (crossedMul τ c y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [zero_cm]
  | add x x' hx hx' => rw [add_cm, add_cm, add_cm, hx, hx']
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [zero_cm, cm_zero]
    | add y y' hy hy' => rw [cm_add, add_cm, add_cm, cm_add, hy, hy']
    | single h b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [cm_zero]
      | add z z' hz hz' => rw [cm_add, cm_add, cm_add, hz, hz']
      | single k d =>
        simp only [cm_single, map_mul, AlgEquiv.mul_apply, mul_assoc]
        congr 1
        rw [hc]
        ring

lemma left_unit (hc : IsTwoCocycle τ c) (t : F) (x : G →₀ E) :
    crossedMul τ c (t • crossedOne c) x = t • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [cm_zero]
  | add x y hx hy => rw [cm_add, hx, hy, smul_add]
  | single g a =>
    have H : (c 1 g : E) = (c 1 1 : E) := by
      apply mul_left_cancel₀ (c 1 g).ne_zero
      simpa using hc 1 1 g
    simp only [crossedOne, smul_single, cm_single, one_mul, H, map_one,
      AlgEquiv.one_apply, Algebra.smul_def]
    congr 1
    rw [mul_right_comm _ a, mul_assoc (algebraMap F E t) _ (c 1 1 : E), Units.inv_mul, mul_one]

lemma right_unit (hc : IsTwoCocycle τ c) (t : F) (x : G →₀ E) :
    crossedMul τ c x (t • crossedOne c) = t • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [zero_cm]
  | add x y hx hy => rw [add_cm, hx, hy, smul_add]
  | single g a =>
    have H : τ g (c 1 1 : E) = (c g 1 : E) := by
      apply mul_right_cancel₀ (c g 1).ne_zero
      simpa using hc g 1 1
    simp only [crossedOne, smul_single, cm_single, mul_one, ← H,
      Algebra.smul_def, map_mul, AlgEquiv.commutes]
    congr 1
    rw [mul_assoc, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one, mul_comm]

abbrev cpRing (hc : IsTwoCocycle τ c) : Ring (G →₀ E) where
  __ := (inferInstance : AddCommGroup (G →₀ E))
  mul := crossedMul τ c
  one := crossedOne c
  mul_assoc := cm_assoc τ c hc
  one_mul x := by simpa using! left_unit τ c hc 1 x
  mul_one x := by simpa using! right_unit τ c hc 1 x
  left_distrib := cm_add τ c
  right_distrib := add_cm τ c
  zero_mul := zero_cm τ c
  mul_zero := cm_zero τ c

abbrev cpAlg (hc : IsTwoCocycle τ c) : @Algebra F (G →₀ E) _ (cpRing τ c hc).toSemiring :=
  letI := cpRing τ c hc
  Algebra.ofModule' (left_unit τ c hc) (right_unit τ c hc)

lemma cpSpec (hc : IsTwoCocycle τ c) :
    IsCrossedProductAlgebra τ c (cpRing τ c hc) (cpAlg τ c hc) := by
  refine ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, ?_⟩
  intro t x
  change t • x = (algebraMap F E t) • x
  ext g
  simp [Algebra.smul_def]

variable (α : G → Eˣ)

section
omit [Group G]

def scale (x : G →₀ E) : G →₀ E :=
  x.sum fun g a => single g (a * (α g : E))

lemma scale_single (g : G) (a : E) :
    scale α (single g a) = single g (a * (α g : E)) := by
  simp [scale, sum_single_index]

lemma scale_add (x y : G →₀ E) :
    scale α (x + y) = scale α x + scale α y := by
  unfold scale
  apply sum_add_index'
  · simp
  · intros
    simp [add_mul, single_add]

lemma scale_smul (t : E) (x : G →₀ E) : scale α (t • x) = t • scale α x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [scale]
  | add x y hx hy => rw [smul_add, scale_add, hx, hy, scale_add, smul_add]
  | single g a => simp [smul_single, scale_single, mul_assoc]

lemma scale_inv (x : G →₀ E) : scale α⁻¹ (scale α x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [scale]
  | add x y hx hy => rw [scale_add, scale_add, hx, hy]
  | single g a => simp [scale_single]

def rescale : (G →₀ E) ≃ (G →₀ E) where
  toFun := scale α
  invFun := scale α⁻¹
  left_inv := scale_inv α
  right_inv x := by simpa using scale_inv α⁻¹ x

end

lemma scale_cm (c' : G → G → Eˣ) (hα : ∀ g h : G, (c' g h : E) =
    (α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E))
    (x y : G →₀ E) :
    scale α (crossedMul τ c' x y) = crossedMul τ c (scale α x) (scale α y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [scale, zero_cm]
  | add x x' hx hx' => rw [add_cm, scale_add, hx, hx', scale_add, add_cm]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [scale, cm_zero]
    | add y y' hy hy' => rw [cm_add, scale_add, hy, hy', scale_add, cm_add]
    | single h b =>
      rw [cm_single, scale_single, scale_single, scale_single, cm_single, hα, map_mul]
      congr 1
      rw [mul_assoc, mul_right_comm _ (c g h : E), mul_assoc _ _ (α (g * h) : E),
        Units.inv_mul, mul_one]
      ring

def liftEquiv {K A B : Type} [CommSemiring K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (e : A ≃ B)
    (ha : ∀ x y, e (x + y) = e x + e y) (hm : ∀ x y, e (x * y) = e x * e y)
    (hs : ∀ (t : K) x, e (t • x) = t • e x) : A ≃ₐ[K] B :=
  let f : A ≃+* B := { e with map_add' := ha, map_mul' := hm }
  AlgEquiv.ofRingEquiv (f := f) fun t => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (hs t 1).trans (congrArg (t • ·) (map_one f))

lemma iso (r : Ring (G →₀ E)) (a : @Algebra F (G →₀ E) _ r.toSemiring)
    (hr : IsCrossedProductAlgebra τ c r a)
    (c' : G → G → Eˣ) (hα : ∀ g h : G, (c' g h : E) =
      (α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E))
    (r' : Ring (G →₀ E)) (a' : @Algebra F (G →₀ E) _ r'.toSemiring)
    (hr' : IsCrossedProductAlgebra τ c' r' a') :
    ∃ e : @AlgEquiv F (G →₀ E) (G →₀ E) _ r'.toSemiring r.toSemiring a' a,
      ∀ (g : G) (x : E), e (single g x) = single g (x * (α g : E)) := by
  obtain ⟨ha, _, hm, _, hs⟩ := hr
  obtain ⟨ha', _, hm', _, hs'⟩ := hr'
  refine ⟨@liftEquiv F _ _ _ r'.toSemiring r.toSemiring a' a (rescale α) ?_ ?_ ?_,
    scale_single α⟩
  · intro x y
    change scale α (r'.add x y) = r.add (scale α x) (scale α y)
    rw [ha', ha, scale_add]
  · intro x y
    change scale α (r'.mul x y) = r.mul (scale α x) (scale α y)
    rw [hm', hm, scale_cm τ c α c' hα]
  · intro t x
    change scale α (a'.smul t x) = a.smul t (scale α x)
    rw [hs', hs, scale_smul]

end
end CrossedProof

open CrossedProof

theorem OMA.solution : type_of% @OMA.S_mo_428350.main := by
  intro F E G _ _ _ _ τ c hc
  refine ⟨cpRing τ c hc, cpAlg τ c hc, cpSpec τ c hc, ?_⟩
  intro c' α hα
  exact iso τ c α _ _ (cpSpec τ c hc) c' hα
