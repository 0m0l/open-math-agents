import OMAStatements.S_mo_500876
import Mathlib

open Matrix
open OMA.S_mo_500876

namespace OMA.P_mo_500876

/-- In a field with `q ^ 2` elements, raising to the power `q` is additive over finite sums. -/
lemma sum_pow_q (q : ℕ) (K : Type*) [Field K] [Fintype K] (hK : Fintype.card K = q ^ 2)
    {ι : Type*} (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have hdvd : q ∣ ringChar K ^ (n : ℕ) := by
    rw [← hn, hK]; exact Dvd.intro_left (q ^ 1) (by ring)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have : Fact (ringChar K).Prime := ⟨hp⟩
  have : CharP K (ringChar K) := ringChar.charP K
  exact sum_pow_char_pow (ringChar K) j s f

/-- A unitary matrix preserves the Hermitian norm form. -/
lemma herm_mulVec (q : ℕ) (K : Type*) [Field K] [Fintype K] (hK : Fintype.card K = q ^ 2)
    (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnitary q g) (v : Fin 3 → K) :
    ∑ i, (g *ᵥ v) i ^ (q + 1) = ∑ i, v i ^ (q + 1) := by
  have h1 : ∀ i, (g *ᵥ v) i ^ q = (g.map (· ^ q) *ᵥ (fun k => v k ^ q)) i := by
    intro i
    simp only [mulVec, dotProduct, Matrix.map_apply]
    rw [sum_pow_q q K hK]
    exact Finset.sum_congr rfl (fun j _ => mul_pow _ _ _)
  have h2 : ∑ i, (g *ᵥ v) i ^ (q + 1) = (g *ᵥ v) ⬝ᵥ (g.map (· ^ q) *ᵥ (fun k => v k ^ q)) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl (fun i _ => by rw [← h1 i, pow_succ']; )
  rw [h2, ← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul]
  unfold IsUnitary at hg
  rw [hg, vecMul_one]
  simp only [dotProduct]
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ'])

/-- A unitary matrix acts injectively. -/
lemma unitary_injective (q : ℕ) (K : Type*) [Field K]
    (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnitary q g) : Function.Injective g.mulVecLin := by
  have hdet : g.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hg
    rw [det_mul, det_transpose, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  exact mulVec_injective_of_det_ne_zero hdet

/-- The Hermitian norm form vanishes at a nonzero multiple iff it vanishes at the vector. -/
lemma herm_smul (q : ℕ) (K : Type*) [Field K] (a : Kˣ) (w : Fin 3 → K) :
    ∑ i, (a • w) i ^ (q + 1) = 0 ↔ ∑ i, w i ^ (q + 1) = 0 := by
  have : ∑ i, (a • w) i ^ (q + 1) = (a : K) ^ (q + 1) * ∑ i, w i ^ (q + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [Units.smul_def, mul_pow])
  rw [this]
  simp

end OMA.P_mo_500876

open OMA.P_mo_500876 in
theorem OMA.solution : type_of% @OMA.S_mo_500876.main := by
  intro q K _ _ hK Q Q' _ _ h
  obtain ⟨g, hg, c, hc, hQ⟩ := h
  have hinj := unitary_injective q K g hg
  set φ : Projectivization K (Fin 3 → K) → Projectivization K (Fin 3 → K) :=
    Projectivization.map g.mulVecLin hinj with hφ
  have hφinj : Function.Injective φ := Projectivization.map_injective _ hinj
  have : Finite (Projectivization K (Fin 3 → K)) :=
    Finite.of_surjective (fun v : { v : Fin 3 → K // v ≠ 0 } => Projectivization.mk' K v)
      (fun P => ⟨⟨P.rep, P.rep_nonzero⟩, P.mk_rep⟩)
  have hφsurj : Function.Surjective φ := Finite.surjective_of_injective hφinj
  have key : conicPoints Q ∩ hermitianCurve q K = φ ⁻¹' (conicPoints Q' ∩ hermitianCurve q K) := by
    ext P
    have hne : g *ᵥ P.rep ≠ 0 := by
      intro h0
      exact P.rep_nonzero (hinj (by simpa using h0))
    have hP : φ P = Projectivization.mk K (g *ᵥ P.rep) hne := by
      conv_lhs => rw [← P.mk_rep]
      rfl
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (g *ᵥ P.rep) hne
    simp only [Set.mem_inter_iff, Set.mem_preimage, conicPoints, hermitianCurve, Set.mem_ofPred_eq]
    rw [hP, ← ha, herm_smul, herm_mulVec q K hK g hg, Units.smul_def, QuadraticMap.map_smul, hQ]
    simp [hc]
  rw [key]
  exact Set.ncard_preimage_of_injective_subset_range hφinj (fun x _ => hφsurj x)
