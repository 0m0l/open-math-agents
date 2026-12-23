import OMAStatements.S_mo_416886
import Mathlib
-- Credit: @pankajarm

namespace X213g

open OMA.S_mo_416886

theorem part1 (G : Type) [Group G] (K : Subgroup G) (V : Type) [MulAction G V] :
    ∃ Φ : AssocBundle G K V ≃ (G ⧸ K) × V,
      ∀ (g : G) (v : V),
        Φ (Quotient.mk (assocSetoid G K V) (g, v)) = (QuotientGroup.mk g, g • v) := by
  let F : AssocBundle G K V → (G ⧸ K) × V :=
    Quotient.lift (fun p : G × V => ((QuotientGroup.mk p.1 : G ⧸ K), p.1 • p.2)) (by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨k, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [QuotientGroup.eq]
        simp
      · rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one])
  have hF : ∀ g v, F (Quotient.mk (assocSetoid G K V) (g, v)) = (QuotientGroup.mk g, g • v) :=
    fun _ _ => rfl
  have hinj : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
    obtain ⟨g, v⟩ := p
    obtain ⟨g', v'⟩ := q
    rw [hF, hF]
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [QuotientGroup.eq] at h1
    apply Quotient.sound
    refine ⟨⟨g⁻¹ * g', h1⟩, ?_, ?_⟩
    · simp
    · simp only [mul_inv_rev, inv_inv]
      rw [mul_smul, h2, smul_smul]
      simp
  have hsurj : Function.Surjective F := by
    rintro ⟨x, w⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
    exact ⟨Quotient.mk _ (g, g⁻¹ • w), by rw [hF, smul_inv_smul]⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, hF⟩

theorem part2 (A : Type) [NormedRing A] [NormedAlgebra ℝ A] (g : Aˣ) (X Z₁ Z₂ : A) :
      HasDerivAt
        (fun t : ℝ => (g : A) * (1 + t • Z₁) * (X + t • Z₂) * (1 - t • Z₁) * ((g⁻¹ : Aˣ) : A))
        ((g : A) * (Z₁ * X - X * Z₁ + Z₂) * ((g⁻¹ : Aˣ) : A)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : A) + t • Z₁) Z₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z₁).const_add (1 : A)
  have h2 : HasDerivAt (fun t : ℝ => X + t • Z₂) Z₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z₂).const_add X
  have h3 : HasDerivAt (fun t : ℝ => (1 : A) - t • Z₁) (-Z₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z₁).const_sub (1 : A)
  have := ((((h1.const_mul (g : A)).mul h2).mul h3).mul_const ((g⁻¹ : Aˣ) : A))
  simp only [Pi.mul_apply, zero_smul, add_zero, sub_zero, mul_one] at this
  convert this using 1
  noncomm_ring

theorem part3 (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔨 : Submodule ℝ 𝔤) (Adg : 𝔤 ≃ₗ[ℝ] 𝔤)
    (X : 𝔤) :
      ∃ dpi : (𝔤 × 𝔤) →ₗ[ℝ] (𝔤 ⧸ 𝔨) × 𝔤,
        (∀ Z₁ Z₂ : 𝔤, dpi (Z₁, Z₂) = (Submodule.Quotient.mk Z₁, Adg (⁅Z₁, X⁆ + Z₂))) ∧
        Function.Surjective dpi ∧
        ∀ Z₁ Z₂ : 𝔤, dpi (Z₁, Z₂) = 0 ↔ Z₁ ∈ 𝔨 ∧ Z₂ = -⁅Z₁, X⁆ := by
  let dpi : (𝔤 × 𝔤) →ₗ[ℝ] (𝔤 ⧸ 𝔨) × 𝔤 :=
    { toFun := fun p => (Submodule.Quotient.mk p.1, Adg (⁅p.1, X⁆ + p.2))
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, add_lie, Submodule.Quotient.mk_add,
          Prod.mk_add_mk, ← map_add]
        congr 2
        abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, smul_lie, Submodule.Quotient.mk_smul,
          RingHom.id_apply, Prod.smul_mk, ← map_smul, smul_add] }
  refine ⟨dpi, fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨q, y⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective 𝔨 q
    refine ⟨(z, Adg.symm y - ⁅z, X⁆), ?_⟩
    show (Submodule.Quotient.mk z, Adg (⁅z, X⁆ + (Adg.symm y - ⁅z, X⁆))) = _
    simp
  · intro Z₁ Z₂
    show (Submodule.Quotient.mk Z₁, Adg (⁅Z₁, X⁆ + Z₂)) = (0 : (𝔤 ⧸ 𝔨) × 𝔤) ↔ _
    rw [Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, map_eq_zero_iff _ Adg.injective]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, eq_neg_of_add_eq_zero_right h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2]; abel⟩

end X213g

theorem OMA.solution : type_of% @OMA.S_mo_416886.main :=
  ⟨fun G _ K V _ => X213g.part1 G K V, fun A _ _ g X Z₁ Z₂ => X213g.part2 A g X Z₁ Z₂,
    fun 𝔤 _ _ 𝔨 Adg X => X213g.part3 𝔤 𝔨 Adg X⟩
