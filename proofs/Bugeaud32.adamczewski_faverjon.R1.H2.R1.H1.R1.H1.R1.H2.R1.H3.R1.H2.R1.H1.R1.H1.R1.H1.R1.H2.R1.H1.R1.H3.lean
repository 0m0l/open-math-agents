import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Leaf H3 (tensor algebra over a field). Each block ring embeds into one algebraically
closed field so that the chosen transcendence bases of the blocks map to distinct
variables. The resulting evaluation kills every single-block relation and is injective
on polynomials in the chosen variables.
-/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3

private abbrev K : Type := algebraicClosure ℚ ℂ

private noncomputable def blockRelations {ι : Type} {m : ι → ℕ} (v : ∀ i, Fin (m i) → ℂ) :
    Ideal (MvPolynomial (Σ i, Fin (m i)) K) :=
  Ideal.span {P | ∃ (i : ι) (U : MvPolynomial (Fin (m i)) K),
    P = MvPolynomial.rename (Sigma.mk i) U ∧ MvPolynomial.aeval (v i) U = 0}

private theorem block_embed {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (S : Type) [CommRing S] [IsDomain S] [Algebra K S]
    (B : Set S) (hB : IsTranscendenceBasis K ((↑) : B → S))
    (ρ : MvPolynomial B K →ₐ[K] Ω) (hρ : Function.Injective ρ) :
    ∃ σ : S →ₐ[K] Ω, ∀ b : B, σ b = ρ (MvPolynomial.X b) := by
  let R := Algebra.adjoin K (Set.range ((↑) : B → S))
  let e := hB.1.aevalEquiv
  let ρR : R →ₐ[K] Ω := ρ.comp e.symm.toAlgHom
  letI : Algebra R Ω := ρR.toRingHom.toAlgebra
  haveI : Algebra.IsAlgebraic R S := hB.isAlgebraic
  haveI : Module.IsTorsionFree R Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (hρ.comp e.symm.injective)
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  let σ0 : S →ₐ[R] Ω := IsAlgClosed.lift
  have hcomm : ∀ c : K, σ0.toRingHom (algebraMap K S c) = algebraMap K Ω c := by
    intro c
    have h1 : algebraMap K S c = algebraMap R S (algebraMap K R c) := rfl
    rw [h1]
    change σ0 (algebraMap R S (algebraMap K R c)) = _
    rw [σ0.commutes]
    exact ρR.commutes c
  refine ⟨{ σ0.toRingHom with commutes' := hcomm }, fun b => ?_⟩
  have hb : (b : S) = algebraMap R S ⟨b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ := rfl
  have he : e (MvPolynomial.X b) = ⟨b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ := by
    apply Subtype.ext
    have := hB.1.algebraMap_aevalEquiv (MvPolynomial.X b)
    rw [MvPolynomial.aeval_X] at this
    exact this
  change σ0 (b : S) = _
  rw [hb, σ0.commutes]
  change ρ (e.symm _) = _
  rw [← he, AlgEquiv.symm_apply_apply]

theorem tensor_block :
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (v : ∀ i, Fin (m i) → ℂ)
    (J : ∀ i, Set (Fin (m i))),
    (∀ i, AlgebraicIndependent K (fun j : J i => v i j)) →
    ∀ Q : MvPolynomial (Σ i, J i) K,
      MvPolynomial.rename (fun p : Σ i, J i => (⟨p.1, p.2.val⟩ : Σ i, Fin (m i))) Q ∈
        blockRelations v → Q = 0 := by
  classical
  intro ι _ m v J hJ Q hQ
  let S : ι → Subalgebra K ℂ := fun i => Algebra.adjoin K (Set.range (v i))
  let u : ∀ i, Fin (m i) → S i := fun i j => ⟨v i j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hu : ∀ i, AlgebraicIndependent K (fun j : J i => u i j) := fun i =>
    AlgebraicIndependent.of_comp (S i).val (hJ i)
  have hbasis : ∀ i, ∃ Bs : Set (S i), Set.range (fun j : J i => u i j) ⊆ Bs ∧
      IsTranscendenceBasis K ((↑) : Bs → S i) := by
    intro i
    have htop : Algebra.adjoin K (Set.range (u i)) = ⊤ := by
      have h := Algebra.adjoin_adjoin_coe_preimage (R := K) (s := Set.range (v i))
      convert h using 2
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, hj⟩; exact ⟨j, Subtype.ext hj⟩
    haveI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (u i))) (S i) :=
      ⟨fun x => by
        have hx : x ∈ Algebra.adjoin K (Set.range (u i)) := by rw [htop]; trivial
        exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin K (Set.range (u i)))⟩
    obtain ⟨Bs, h1, _, h3⟩ := exists_isTranscendenceBasis_between
      (R := K) (Set.range (fun j : J i => u i j)) (Set.range (u i))
      (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩) (hu i).to_subtype_range
    exact ⟨Bs, h1, h3⟩
  choose Bs hJB hTB using hbasis
  let P := MvPolynomial (Σ i, Bs i) K
  let Ω := AlgebraicClosure (FractionRing P)
  have hPΩ : Function.Injective (algebraMap P Ω) := by
    rw [IsScalarTower.algebraMap_eq P (FractionRing P) Ω]
    exact (algebraMap (FractionRing P) Ω).injective.comp (IsFractionRing.injective P _)
  let ρ : ∀ i, MvPolynomial (Bs i) K →ₐ[K] Ω := fun i =>
    (IsScalarTower.toAlgHom K P Ω).comp (MvPolynomial.rename (fun b : Bs i => (⟨i, b⟩ : Σ i, Bs i)))
  have hρ : ∀ i, Function.Injective (ρ i) := fun i =>
    hPΩ.comp (MvPolynomial.rename_injective _ (fun b b2 h => by simpa using h))
  choose σ hσ using fun i => block_embed (S i) (Bs i) (hTB i) (ρ i) (hρ i)
  let Ψ : MvPolynomial (Σ i, Fin (m i)) K →ₐ[K] Ω :=
    MvPolynomial.aeval (fun p => σ p.1 (u p.1 p.2))
  have hker : blockRelations v ≤ RingHom.ker Ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, U, rfl, hU⟩
    have hU' : MvPolynomial.aeval (u i) U = 0 := by
      apply Subtype.ext
      have := congrArg (fun f => f U) (MvPolynomial.comp_aeval (u i) (S i).val)
      simp only [AlgHom.comp_apply] at this
      rw [Subalgebra.coe_zero, ← Subalgebra.coe_val, this]
      exact hU
    change Ψ (MvPolynomial.rename (Sigma.mk i) U) = 0
    rw [MvPolynomial.aeval_rename]
    have := congrArg (fun f => f U) (MvPolynomial.comp_aeval (u i) (σ i))
    simp only [AlgHom.comp_apply] at this
    rw [show ((fun p : Σ i, Fin (m i) => σ p.1 (u p.1 p.2)) ∘ Sigma.mk i) =
      fun j => σ i (u i j) from rfl, ← this, hU', map_zero]
  have h0 : Ψ (MvPolynomial.rename (fun p : Σ i, J i => (⟨p.1, p.2.val⟩ : Σ i, Fin (m i))) Q) = 0 :=
    hker hQ
  let f : (Σ i, J i) → (Σ i, Bs i) :=
    Sigma.map id (fun i j => ⟨u i j, hJB i ⟨j, rfl⟩⟩)
  have hf : Function.Injective f :=
    Function.Injective.sigma_map Function.injective_id fun i => by
      intro j j' h
      exact (hu i).injective (congrArg Subtype.val h)
  rw [MvPolynomial.aeval_rename] at h0
  have h1 : (MvPolynomial.aeval
      ((fun p : Σ i, Fin (m i) => σ p.1 (u p.1 p.2)) ∘
        (fun p : Σ i, J i => (⟨p.1, p.2.val⟩ : Σ i, Fin (m i))))) Q =
      algebraMap P Ω (MvPolynomial.rename f Q) := by
    rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename f Q), MvPolynomial.aeval_rename]
    have := congrArg (fun g => g Q)
      (MvPolynomial.comp_aeval ((MvPolynomial.X : (Σ i, Bs i) → P) ∘ f) (IsScalarTower.toAlgHom K P Ω))
    simp only [AlgHom.comp_apply] at this
    erw [this]
    refine congrArg (fun g => MvPolynomial.aeval g Q) (funext fun p => ?_)
    have hs := hσ p.1 ⟨u p.1 p.2, hJB p.1 ⟨p.2, rfl⟩⟩
    simp only [ρ, AlgHom.comp_apply] at hs
    erw [MvPolynomial.rename_X] at hs
    exact hs
  rw [h1] at h0
  have h2 : MvPolynomial.rename f Q = 0 := hPΩ (by rw [h0, map_zero])
  exact MvPolynomial.rename_injective f hf (by rw [h2, map_zero])

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro ι _ m v J hJ Q hQ
  exact OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3.tensor_block ι m v J hJ Q hQ
