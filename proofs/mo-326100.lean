import OMAStatements.S_mo_326100
import Mathlib
open scoped TensorProduct ComplexConjugate
open TensorProduct

private lemma coords (K : Type) [Field K] [Algebra ℝ K] (x : ℂ ⊗[ℝ] K) : ∃ a b : K, x = 1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d, by simp [tmul_add]; abel⟩
  | tmul z k =>
    refine ⟨z.re • k,z.im • k, ?_⟩
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    congr 1
    apply Complex.ext <;> simp

private lemma indep (K : Type) [Field K] [Algebra ℝ K] (a b : K) (h : 1 ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · simpa using congrArg ((TensorProduct.lid ℝ K).toLinearMap.comp (Complex.reCLM.toLinearMap.rTensor K)) h
  · simpa using congrArg ((TensorProduct.lid ℝ K).toLinearMap.comp (Complex.imCLM.toLinearMap.rTensor K)) h

private lemma red (K : Type) [Field K] [Algebra ℝ K] : IsReduced (ℂ ⊗[ℝ] K) := by
  rw [isReduced_iff_pow_one_lt 2 (by decide)]
  intro x hx
  obtain ⟨a,b,rfl⟩ := coords K x
  have hz := indep K (a*a-b*b) (a*b+a*b) (by
    convert hx using 1
    simp [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, tmul_sub, tmul_add, mul_comm b a, sub_eq_add_neg, Complex.I_mul_I, tmul_neg, neg_tmul]; abel)
  haveI : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℝ) ((algebraMap ℝ K).injective (by simpa using h))⟩
  rcases hz with ⟨h₁,h₂⟩
  have hab : a*b=0 := by linear_combination (1/2:K)*h₂
  rcases mul_eq_zero.mp hab with h | h <;> simp_all
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro h
  obtain ⟨I,hI,_,hc⟩ := h ℝ ℂ (fun K _ _ => ⟨inferInstance,red K⟩)
  rcases eq_bot_or_eq_top I with he | he
  · subst I
    specialize hc ℂ
    let e : (ℂ ⧸ (⊥ : Ideal ℂ)) ≃ₐ[ℝ] ℂ := { RingEquiv.quotientBot ℂ with commutes' := fun _ => rfl }
    let R := (ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] ℂ
    let f : R →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift e.toAlgHom (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all ..)
    let g : R →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift e.toAlgHom Complex.conjAe.toAlgHom (fun _ _ => Commute.all ..)
    let p : PrimeSpectrum R := ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩
    let q : PrimeSpectrum R := ⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime _⟩
    have : Module.Finite ℝ R := by dsimp [R]; infer_instance
    have : IsArtinianRing R := IsArtinianRing.of_finite ℝ R
    haveI : DiscreteTopology (PrimeSpectrum R) := inferInstance
    have hpq : p = q := hc.isPreconnected.subsingleton (Set.mem_univ _) (Set.mem_univ _)
    let t : R := e.symm Complex.I ⊗ₜ[ℝ] (1:ℂ) - 1 ⊗ₜ[ℝ] Complex.I
    have ht : t ∈ p.asIdeal := by
      change f t = 0
      rw [map_sub]; change e (e.symm _) * 1 - e 1 * Complex.I = 0
      simp
    rw [hpq] at ht
    change g t = 0 at ht
    rw [show g t = g (e.symm Complex.I ⊗ₜ[ℝ] (1:ℂ)) - g (1 ⊗ₜ[ℝ] Complex.I) from map_sub ..] at ht
    change e (e.symm _) * conj 1 - e 1 * conj Complex.I = 0 at ht
    simp at ht
  · exact hI he
