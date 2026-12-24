import OMAStatements.S_mo_234486
import Mathlib

open OMA.S_mo_234486

namespace OMA.P_mo_234486

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

lemma conj_mul (U V : A) (h : V * U = 1) (X Y : A) :
    (U * X * V) * (U * Y * V) = U * (X * Y) * V := by
  simp only [mul_assoc]
  rw [← mul_assoc V U, h, one_mul]

lemma conj_cancel (U V : A) (h : V * U = 1) (X : A) :
    V * (U * X * V) * U = X := by
  simp only [mul_assoc]
  rw [← mul_assoc V U, h, one_mul, mul_one]

lemma twist_comp (f g : A →ₗ[K] K) (X : A) :
    centralTwist f (centralTwist g X) =
      centralTwist (f + g + f 1 • g) X := by
  simp only [centralTwist, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, smul_eq_mul, add_smul]
  rw [mul_comm (g X) (f 1)]
  abel

lemma twist_valid (f : A →ₗ[K] K) (hf : ∀ X Y, f (lieBr X Y) = 0)
    (hn : 1 + f 1 ≠ 0) :
    (∀ X Y, lieBr (centralTwist f X) (centralTwist f Y) =
      centralTwist f (lieBr X Y)) ∧
    (∀ X, centralTwist (-(1 + f 1)⁻¹ • f) (centralTwist f X) = X ∧
      centralTwist f (centralTwist (-(1 + f 1)⁻¹ • f) X) = X) ∧
    Function.Bijective (centralTwist f) := by
  let a : K := -(1 + f 1)⁻¹
  let g : A →ₗ[K] K := a • f
  have hgf : g + f + g 1 • f = 0 := by
    apply LinearMap.ext
    intro X
    simp only [g, a, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul]
    field_simp <;> ring
  have hfg : f + g + f 1 • g = 0 := by
    apply LinearMap.ext
    intro X
    simp only [g, a, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul]
    field_simp <;> ring
  have hl (X : A) : centralTwist g (centralTwist f X) = X := by
    rw [twist_comp, hgf]
    simp [centralTwist]
  have hr (X : A) : centralTwist f (centralTwist g X) = X := by
    rw [twist_comp, hfg]
    simp [centralTwist]
  refine ⟨?_, fun X => ⟨hl X, hr X⟩, Function.bijective_iff_has_inverse.mpr
    ⟨centralTwist g, hl, hr⟩⟩
  intro X Y
  simp only [centralTwist, hf, zero_smul, add_zero]
  simp only [lieBr, add_mul, mul_add, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
  rw [mul_comm (f X) (f Y)]
  abel

open Matrix

lemma transpose_two :
    ∃ U V : Matrix (Fin 2) (Fin 2) K, U * V = 1 ∧ V * U = 1 ∧
      ∀ X, -X.transpose = traceTwist (-1 : K) (U * X * V) := by
  refine ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [traceTwist, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [Matrix.one_apply] <;> ring

lemma transpose_outer (n : ℕ) (hn : 3 ≤ n)
    (U V : Matrix (Fin n) (Fin n) K) (c : K) (hu : U * V = 1)
    (hv : V * U = 1)
    (h : ∀ X : Matrix (Fin n) (Fin n) K, -X.transpose = traceTwist c (U * X * V)) :
    False := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hjk : j ≠ k := by simp [j, k]
  have hik : i ≠ k := by simp [i, k]
  let E (a b : Fin n) : Matrix (Fin n) (Fin n) K := Matrix.single a b 1
  have he (a b : Fin n) (hab : a ≠ b) : U * E a b * V = -E b a := by
    have ht : (U * E a b * V).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, hv, one_mul]
      exact Matrix.trace_single_eq_of_ne _ _ _ hab
    simpa [E, traceTwist, ht, show (Matrix.single a b (1 : K)) = E a b from rfl] using
      (h (E a b)).symm
  have hm := conj_mul U V hv (E i j) (E j k)
  have hp : E i j * E j k = E i k := by simp [E]
  rw [he i j hij, he j k hjk, hp, he i k hik, neg_mul_neg,
    Matrix.single_mul_single_of_ne 1 j i k hik 1] at hm
  simpa [E] using congrArg (fun M : Matrix (Fin n) (Fin n) K => M k i) hm

end OMA.P_mo_234486

open OMA.P_mo_234486

theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  constructor
  · intro K A _ _ _ _
    refine ⟨?_, ?_, twist_valid, twist_comp, ?_, ?_⟩
    · intro U V hu hv
      refine ⟨?_, Function.bijective_iff_has_inverse.mpr
        ⟨fun X => V * X * U, conj_cancel U V hv, conj_cancel V U hu⟩⟩
      intro X Y
      simp only [lieBr, conj_mul U V hv, mul_sub, sub_mul]
    · intro τ hmul h1 hb
      refine ⟨?_, Function.Bijective.comp ⟨neg_injective, neg_surjective⟩ hb, ?_⟩
      · intro X Y
        simp [lieBr, hmul, neg_sub]
      · intro hA h
        letI := hA
        have hm : algebraMap K A (-1) = algebraMap K A 1 := by simpa [h1] using h
        have hk := (FaithfulSMul.algebraMap_injective K A) hm
        norm_num at hk
    · intro hs f hf
      have hz : f = 0 := by
        ext X
        obtain ⟨l, rfl⟩ := hs X
        induction l with
        | nil => simp
        | cons p l ih => simpa [hf] using ih
      exact ⟨hz, by simp [hz, centralTwist]⟩
    · intro σ hmul
      constructor
      · intro X Y hx hy
        simp [lieBr, hmul, hx, hy, neg_sub]
      · intro U V X hu hv hx
        simp [hmul, hu, hv, hx, mul_assoc]
  · intro K _ _ n hn
    refine ⟨?_, transpose_two, transpose_outer n⟩
    intro c hc
    let f : Matrix (Fin n) (Fin n) K →ₗ[K] K := c • Matrix.traceLinearMap (Fin n) K K
    have hf (X Y) : f (lieBr X Y) = 0 := by
      simp [f, lieBr, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
    have h1 : 1 + f 1 ≠ 0 := by
      simpa [f, Matrix.trace_one, mul_comm c] using hc
    obtain ⟨hb, _, hj⟩ := twist_valid f hf h1
    refine ⟨hb, hj, ?_⟩
    constructor
    · intro h
      let i : Fin n := ⟨0, by omega⟩
      have hi := congrArg (fun X : Matrix (Fin n) (Fin n) K => X i i)
        (h (Matrix.single i i 1))
      simp [traceTwist] at hi
      exact hi
    · rintro rfl X
      simp [traceTwist]
