import OMAReductions.R_wpc_nakayama_conjecture_R1

namespace OMA.R_wpc_nakayama_conjecture_R1_H2_R1

/-- Characteristic-zero noncommutative non-semisimple Nakayama conjecture (`3 ≤ dim_k A`). -/
def H1 : Prop :=
  ∀ (k A : Type) [Field k] [CharZero k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1)),
    3 ≤ Module.finrank k A →
    ¬ IsSemisimpleRing A →
    (∃ x y : A, x * y ≠ y * x) →
    (∀ n : ℕ, d n ≠ 0) →
    (∀ n : ℕ, ¬ Function.Injective (d n)) →
    Function.Injective d₀ →
    LinearMap.range d₀ = LinearMap.ker (d 0) →
    (∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) →
    Module.Injective A A

/-- Positive-characteristic noncommutative non-semisimple Nakayama conjecture (`3 ≤ dim_k A`,
`CharP k p` for a prime `p`). -/
def H2 : Prop :=
  ∀ (k A : Type) [Field k] (p : ℕ) [CharP k p], p.Prime →
    ∀ [Ring A] [Algebra k A] [FiniteDimensional k A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1)),
    3 ≤ Module.finrank k A →
    ¬ IsSemisimpleRing A →
    (∃ x y : A, x * y ≠ y * x) →
    (∀ n : ℕ, d n ≠ 0) →
    (∀ n : ℕ, ¬ Function.Injective (d n)) →
    Function.Injective d₀ →
    LinearMap.range d₀ = LinearMap.ker (d 0) →
    (∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) →
    Module.Injective A A

section

/-- Every semisimple ring is left self-injective (`Module.Injective A A`), since every
injective linear map `f : X →ₗ[A] Y` splits via a complement of `range f`. -/
private lemma injective_self_of_isSemisimpleRing (A : Type) [Ring A] [IsSemisimpleRing A] :
    Module.Injective A A := by
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  rcases exists_isCompl (LinearMap.range f) with ⟨K, hK⟩
  let e : LinearMap.range f ≃ₗ[A] X :=
    (LinearEquiv.ofInjective f hf).symm
  let p : Y →ₗ[A] LinearMap.range f := Submodule.projectionOnto (LinearMap.range f) K hK
  refine ⟨g.comp (e.toLinearMap.comp p), fun x => ?_⟩
  have hmem : f x ∈ LinearMap.range f := ⟨x, rfl⟩
  have hp : p (f x) = ⟨f x, hmem⟩ :=
    Submodule.projectionOnto_apply_left hK ⟨f x, hmem⟩
  have he : e ⟨f x, hmem⟩ = x := by
    apply hf
    have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f hf) ⟨f x, hmem⟩
    exact congrArg Subtype.val this
  simp [LinearMap.comp_apply, hp, he]

/-- Any noncommutative finite-dimensional `k`-algebra has `3 ≤ Module.finrank k A`,
witnessed by the `k`-linear independence of `![1, x, y]` for any noncommuting pair `x, y`. -/
private lemma three_le_finrank_of_noncomm {k A : Type} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] {x y : A} (hxy : x * y ≠ y * x) :
    3 ≤ Module.finrank k A := by
  let v : Fin 3 → A := ![1, x, y]
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (1 : A) + c 1 • x + c 2 • y = 0 := by
      simpa [v, Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hy : y = (-(c 2)⁻¹ * c 0) • (1 : A) + (-(c 2)⁻¹ * c 1) • x := by
        have h1 : c 2 • y = -(c 0 • (1 : A) + c 1 • x) := eq_neg_of_add_eq_zero_right hsum
        have h2' := congrArg (fun z : A => (c 2)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
        rw [h2', smul_neg, smul_add, smul_smul, smul_smul, neg_add]
        simp only [neg_mul, neg_smul]
      apply hxy
      rw [hy]
      simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hsum1 : c 0 • (1 : A) + c 1 • x = 0 := by
      simpa [hc2] using hsum
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hx : x = (-(c 1)⁻¹ * c 0) • (1 : A) := by
        have h0 : c 1 • x = -(c 0 • (1 : A)) := eq_neg_of_add_eq_zero_right hsum1
        have h1' := congrArg (fun z : A => (c 1)⁻¹ • z) h0
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at h1'
        rw [h1', smul_neg, smul_smul]
        simp only [neg_mul, neg_smul]
      apply hxy
      rw [hx]
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hc0 : c 0 = 0 := by
      have h0 : c 0 • (1 : A) = 0 := by simpa [hc1] using hsum1
      have h1ne0 : (1 : A) ≠ 0 := by
        intro h10
        apply hxy
        have h0A : ∀ a : A, a = 0 := fun a => by simpa [h10] using (mul_one a).symm
        rw [h0A (x * y), h0A (y * x)]
      exact (smul_eq_zero.mp h0).resolve_right h1ne0
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hle := hli.fintype_card_le_finrank
  simpa using hle

end

theorem main : H1 → H2 → OMA.R_wpc_nakayama_conjecture_R1.H2 := by
  intro h1 h2 k A _ _ _ _ I _ _ _ _ d₀ d _ hnc hnz hninj hd0_inj hd0 hd
  by_cases hss : IsSemisimpleRing A
  · exact injective_self_of_isSemisimpleRing A
  · rcases hnc with ⟨x, y, hxy⟩
    have hdim3 : 3 ≤ Module.finrank k A := three_le_finrank_of_noncomm hxy
    rcases CharP.exists k with ⟨p, hp⟩
    rcases CharP.char_is_prime_or_zero k p with hp_prime | rfl
    · exact @h2 k A _ p hp hp_prime _ _ _ I _ _ _ _ d₀ d hdim3 hss ⟨x, y, hxy⟩
        hnz hninj hd0_inj hd0 hd
    · have _ : CharZero k := CharP.charP_to_charZero k
      exact h1 k A I d₀ d hdim3 hss ⟨x, y, hxy⟩ hnz hninj hd0_inj hd0 hd

end OMA.R_wpc_nakayama_conjecture_R1_H2_R1
