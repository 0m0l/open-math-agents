import OMAStatements.S_mo_254825
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Tactic

-- Adapted from the Apache-2.0 open batch PR #186568 by xor2k.

open scoped TensorProduct Matrix
open TensorProduct

namespace OMA.Mo254825

noncomputable section

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
local instance : LieRing Mat₂ := LieRing.ofAssociativeRing

private def tr : Mat₂ →ₗ[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin 2) ℂ ℂ).restrictScalars ℝ

private def P : LieSubalgebra ℝ Mat₂ :=
  { LinearMap.ker tr with
    lie_mem' := fun {x y} _ _ => LinearMap.mem_ker.mpr
      (LieAlgebra.matrix_trace_commutator_zero (Fin 2) ℂ x y) }

private theorem mem_P (x : Mat₂) : x ∈ P ↔ tr x = 0 := LinearMap.mem_ker

private theorem tr_apply (x : Mat₂) : tr x = x 0 0 + x 1 1 := by
  change Matrix.trace x = _
  simp [Matrix.trace, Fin.sum_univ_two]

private def X (a b c : ℂ) : P :=
  ⟨!![a, b; c, -a], by rw [mem_P, tr_apply]; simp⟩

private theorem X_lie (a b c d e f : ℂ) :
    ⁅X a b c, X d e f⁆ = X (b * f - e * c) (2 * (a * e - d * b)) (2 * (c * d - f * a)) := by
  apply Subtype.ext
  change (X a b c : Mat₂) * (X d e f : Mat₂) - (X d e f : Mat₂) * (X a b c : Mat₂) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X] <;> ring

private theorem X_add (a b c d e f : ℂ) :
    X a b c + X d e f = X (a + d) (b + e) (c + f) := by
  apply Subtype.ext
  change (X a b c : Mat₂) + (X d e f : Mat₂) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, add_comm]

private theorem X_repr (x : P) : X ((x : Mat₂) 0 0) ((x : Mat₂) 0 1) ((x : Mat₂) 1 0) = x := by
  have hx := (mem_P (x : Mat₂)).mp x.property
  rw [tr_apply, add_eq_zero_iff_neg_eq] at hx
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, hx]

private theorem X_ne_zero {a b c : ℂ} (ha : a ≠ 0) : X a b c ≠ 0 := by
  intro h
  exact ha (congrArg (fun x : P => (x : Mat₂) 0 0) h)

-- A nonzero real ideal contains all complex multiples of the upper matrix unit.
private theorem simple : LieAlgebra.IsSimple ℝ P := by
  constructor
  · intro J
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    right
    obtain ⟨x, hx, hx0⟩ := J.toSubmodule.ne_bot_iff.mp
      (fun h => hJ (LieSubmodule.toSubmodule_injective h))
    change x ∈ J at hx
    rw [← X_repr x] at hx hx0
    generalize (x : Mat₂) 0 0 = a at hx hx0
    generalize (x : Mat₂) 0 1 = b at hx hx0
    generalize (x : Mat₂) 1 0 = c at hx hx0
    have ideal_lie (u v : P) (hv : v ∈ J) : ⁅u, v⁆ ∈ J := J.lie_mem hv
    have e_mem : ∀ t : ℂ, X 0 t 0 ∈ J := by
      intro t
      by_cases hc : c = 0
      · subst c
        by_cases hb : b = 0
        · subst b
          have ha : a ≠ 0 := by
            rintro rfl
            exact hx0 (by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [X])
          have hh := ideal_lie (X 0 (-t / (2 * a)) 0) _ hx
          rw [X_lie] at hh
          convert hh using 1
          simp
          field_simp
        · have hh := ideal_lie (X (t / (2 * b)) 0 0) _ hx
          rw [X_lie] at hh
          convert hh using 1
          simp
          field_simp
      · have hh := ideal_lie (X 0 (-t / (2 * c)) 0) _ hx
        have hh' := ideal_lie (X 0 1 0) _ hh
        simp only [X_lie, zero_mul, mul_zero, sub_zero, zero_sub, mul_one] at hh'
        have ht : 2 * -(-t / (2 * c) * c) = t := by field_simp
        rwa [ht] at hh'
    have h_mem (t : ℂ) : X t 0 0 ∈ J := by
      simpa [X_lie] using ideal_lie (X 0 0 1) _ (e_mem (-t))
    have f_mem (t : ℂ) : X 0 0 t ∈ J := by
      have hh := ideal_lie (X 0 0 1) _ (h_mem (t / 2))
      have ht : 2 * (t / 2) = t := by ring
      simpa [X_lie, ht] using hh
    apply top_unique
    intro y _
    rw [← X_repr y]
    simpa [X_add] using J.add_mem
      (J.add_mem (h_mem ((y : Mat₂) 0 0)) (e_mem ((y : Mat₂) 0 1))) (f_mem ((y : Mat₂) 1 0))
  · intro h
    have hz : ⁅X 0 1 0, X 0 0 1⁆ = 0 := h.trivial _ _
    rw [X_lie] at hz
    exact X_ne_zero (by norm_num) hz

local instance : LieAlgebra.IsSimple ℝ P := simple

private def dual : P ≃ₗ[ℝ] Module.Dual ℝ P :=
  (killingForm ℝ P).toDual (LieAlgebra.IsKilling.killingForm_nondegenerate ℝ P)

-- The Killing form identifies the adjoint tensor square with the endomorphism space.
private def tensorEnd : P ⊗[ℝ] P ≃ₗ[ℝ] Module.End ℝ P :=
  (TensorProduct.congr dual (LinearEquiv.refl ℝ P)).trans (dualTensorHomEquiv ℝ P P)

private theorem tensorEnd_tmul (a b x : P) :
    tensorEnd (a ⊗ₜ[ℝ] b) x = killingForm ℝ P a x • b := by
  simp [tensorEnd, dual, dualTensorHomEquiv, dualTensorHom_apply,
    LinearMap.BilinForm.toDual_def]

private theorem tensorEnd_lie (p : P) (t : P ⊗[ℝ] P) (x : P) :
    tensorEnd ⁅p, t⁆ x = ⁅p, tensorEnd t x⁆ - tensorEnd t ⁅p, x⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [TensorProduct.LieModule.lie_tmul_right, tensorEnd_tmul,
      LieModule.traceForm_apply_lie_apply', sub_eq_add_neg, add_comm]
  | add s t hs ht =>
    simp only [lie_add, map_add, LinearMap.add_apply, hs, ht]
    abel

private def scale (c : ℂ) (x : P) : P :=
  ⟨c • (x : Mat₂), by
    have h : Matrix.trace (x : Mat₂) = 0 := (mem_P _).mp x.property
    change Matrix.trace (c • (x : Mat₂)) = 0
    simp [Matrix.trace_smul, h]⟩

private def scales : ℂ →ₗ[ℝ] Module.End ℝ P where
  toFun c :=
    { toFun := scale c
      map_add' := fun x y => Subtype.ext (smul_add c (x : Mat₂) (y : Mat₂))
      map_smul' := fun r x => Subtype.ext (smul_comm c r (x : Mat₂)) }
  map_add' c d := LinearMap.ext fun x => Subtype.ext (add_smul c d (x : Mat₂))
  map_smul' r c := LinearMap.ext fun x => Subtype.ext (smul_assoc r c (x : Mat₂))

private theorem scales_inj : Function.Injective scales := by
  intro c d h
  have hh := congrArg (fun T : Module.End ℝ P => (T (X 1 0 0) : Mat₂) 0 0) h
  change c * 1 = d * 1 at hh
  simpa using hh

private theorem scale_lie (p : P) (c : ℂ) (x : P) :
    ⁅p, scale c x⁆ = scale c ⁅p, x⁆ := by
  apply Subtype.ext
  change (p : Mat₂) * (c • (x : Mat₂)) - (c • (x : Mat₂)) * (p : Mat₂) =
      c • ((p : Mat₂) * (x : Mat₂) - (x : Mat₂) * (p : Mat₂))
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

-- Complex scalar multiplication commutes with the adjoint action.
private def invariantTensor : ℂ →ₗ[ℝ] P ⊗[ℝ] P :=
  tensorEnd.symm.toLinearMap.comp scales

private theorem invariantTensor_inj : Function.Injective invariantTensor :=
  tensorEnd.symm.injective.comp scales_inj

private theorem invariantTensor_lie (p : P) (c : ℂ) : ⁅p, invariantTensor c⁆ = 0 := by
  apply tensorEnd.injective
  ext x
  simp only [tensorEnd_lie, map_zero, LinearMap.zero_apply]
  have h (y : P) : tensorEnd (invariantTensor c) y = scale c y := by
    change tensorEnd (tensorEnd.symm (scales c)) y = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h, h, scale_lie, sub_self]

private def Q : LieSubmodule ℝ P Mat₂ := ⊤

private def qTrace : Q →ₗ[ℝ] ℂ := tr.comp Q.toSubmodule.subtype

private theorem qTrace_surj : Function.Surjective qTrace := by
  intro c
  refine ⟨⟨!![c, 0; 0, 0], LieSubmodule.mem_top (R := ℝ) (L := P) _⟩, ?_⟩
  change tr (!![c, 0; 0, 0] : Mat₂) = c
  simp [tr_apply]

private theorem quotient_dim :
    Module.finrank ℝ (Q.toSubmodule ⧸ P.toSubmodule.comap Q.toSubmodule.subtype) = 2 := by
  change Module.finrank ℝ (Q ⧸ LinearMap.ker qTrace) = 2
  rw [(qTrace.quotKerEquivOfSurjective qTrace_surj).finrank_eq, Complex.finrank_real_complex]

private def delta : Q →ₗ⁅ℝ, P⁆ (P ⊗[ℝ] P) where
  toLinearMap := invariantTensor.comp qTrace
  map_lie' := by
    intro p x
    change invariantTensor (Matrix.trace ⁅(p : Mat₂), (x : Mat₂)⁆) =
      ⁅p, invariantTensor (qTrace x)⁆
    rw [invariantTensor_lie, LieAlgebra.matrix_trace_commutator_zero, map_zero]

private theorem delta_eq_zero (x : Q) : delta x = 0 ↔ (x : Mat₂) ∈ P := by
  change invariantTensor (tr (x : Mat₂)) = 0 ↔ tr (x : Mat₂) = 0
  rw [← invariantTensor.map_zero, invariantTensor_inj.eq_iff]

private theorem delta_lie (p : P) (x : Q) : ⁅p, delta x⁆ = 0 :=
  invariantTensor_lie p (qTrace x)

private def embed : (P ⊗[ℝ] P) →ₗ[ℝ] (Mat₂ ⊗[ℝ] Mat₂) :=
  TensorProduct.map P.toSubmodule.subtype P.toSubmodule.subtype

private def primitive (z : Mat₂) : Mat₂ ⊗[ℝ] Mat₂ := (1 : Mat₂) ⊗ₜ[ℝ] z + z ⊗ₜ[ℝ] (1 : Mat₂)

private theorem trace_scalar (c : ℂ) : tr (c • (1 : Mat₂)) = 2 * c := by
  change Matrix.trace (c • (1 : Mat₂)) = _
  rw [Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

-- Subtracting a scalar matrix gives a traceless matrix with the same commutator action.
private theorem exists_traceless (z : Mat₂) : ∃ p : P, ∀ x : P, ⁅z, (x : Mat₂)⁆ = (⁅p, x⁆ : P).val := by
  let c : ℂ := tr z / 2
  let p : P := ⟨z - c • (1 : Mat₂), by
    rw [mem_P, map_sub, trace_scalar]
    dsimp [c]
    ring⟩
  refine ⟨p, fun x => ?_⟩
  change z * (x : Mat₂) - (x : Mat₂) * z =
    (z - c • (1 : Mat₂)) * (x : Mat₂) - (x : Mat₂) * (z - c • (1 : Mat₂))
  rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  abel

private theorem primitive_comm (z : Mat₂) (p : P)
    (hp : ∀ x : P, ⁅z, (x : Mat₂)⁆ = (⁅p, x⁆ : P).val) (t : P ⊗[ℝ] P) :
    primitive z * embed t - embed t * primitive z = embed ⁅p, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [primitive, embed, TensorProduct.LieModule.lie_tmul_right, map_add,
      TensorProduct.map_tmul, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    change (a : Mat₂) ⊗ₜ[ℝ] (z * (b : Mat₂)) + (z * (a : Mat₂)) ⊗ₜ[ℝ] (b : Mat₂) -
      ((a : Mat₂) ⊗ₜ[ℝ] ((b : Mat₂) * z) + ((a : Mat₂) * z) ⊗ₜ[ℝ] (b : Mat₂)) =
      (⁅p, a⁆ : P).val ⊗ₜ[ℝ] (b : Mat₂) + (a : Mat₂) ⊗ₜ[ℝ] (⁅p, b⁆ : P).val
    rw [← hp a, ← hp b]
    simp only [Ring.lie_def, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  | add s t hs ht =>
    simp only [lie_add, map_add, ← hs, ← ht, mul_add, add_mul]
    abel

private theorem comm_delta (z : Mat₂) (w : Q) :
    primitive z * embed (delta w) - embed (delta w) * primitive z = 0 := by
  obtain ⟨p, hp⟩ := exists_traceless z
  rw [primitive_comm z p hp, delta_lie, map_zero]

private theorem qEmbed_inj :
    Function.Injective (TensorProduct.map Q.toSubmodule.subtype (LinearMap.id : Mat₂ →ₗ[ℝ] Mat₂)) :=
  (TensorProduct.congr (Submodule.topEquiv : Q ≃ₗ[ℝ] Mat₂) (LinearEquiv.refl ℝ Mat₂)).injective

end
end OMA.Mo254825

open OMA.Mo254825 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254825.main) := by
  intro h
  let _ : LieAlgebra.IsSimple ℝ P := simple
  obtain ⟨z, w, -, -, -, u, hu, hne⟩ :=
    h ℝ Mat₂ P Q (fun x _ => LieSubmodule.mem_top (R := ℝ) (L := P) x)
      quotient_dim.ge delta delta_eq_zero
  change TensorProduct.map Q.toSubmodule.subtype LinearMap.id u =
    (embed (delta z) * primitive (w : Mat₂) -
      primitive (w : Mat₂) * embed (delta z)) +
    (primitive (z : Mat₂) * embed (delta w) -
      embed (delta w) * primitive (z : Mat₂)) at hu
  rw [comm_delta] at hu
  have hw := comm_delta (w : Mat₂) z
  rw [sub_eq_zero.mp hw, sub_self, zero_add] at hu
  have hzero : u = 0 := qEmbed_inj (hu.trans (map_zero _).symm)
  exact hne (hzero ▸ map_zero _)
