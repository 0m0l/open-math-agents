import OMAStatements.S_arxiv_2208_12072
import Mathlib

open OMA.S_arxiv_2208_12072

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12072.main := by
  classical
  intro K L V _ _ _ _ _ hdeg _ _ _ _ _ σ hσ B hHerm hND
  -- L/K is Galois of degree 2 with Gal(L/K) = {1, σ}
  have h1σ : (1 : L ≃ₐ[K] L) ≠ σ := fun h => hσ h.symm
  have hcard_le : Fintype.card (L ≃ₐ[K] L) ≤ 2 := by
    have := AlgEquiv.card_le (F := K) (K := L)
    rwa [hdeg] at this
  have hcard_ge : 2 ≤ Fintype.card (L ≃ₐ[K] L) := by
    have hsub : ({1, σ} : Finset (L ≃ₐ[K] L)) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ({1, σ} : Finset (L ≃ₐ[K] L)).card = 2 := Finset.card_pair h1σ
    calc 2 = ({1, σ} : Finset (L ≃ₐ[K] L)).card := h2.symm
      _ ≤ Finset.univ.card := Finset.card_le_card hsub
      _ = Fintype.card (L ≃ₐ[K] L) := rfl
  have hcard : Fintype.card (L ≃ₐ[K] L) = 2 := le_antisymm hcard_le hcard_ge
  have hncard_eq : Nat.card (L ≃ₐ[K] L) = 2 := by
    rw [Nat.card_eq_fintype_card]; exact hcard
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L (by rw [hncard_eq, hdeg])
  have huniv : (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, σ} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair h1σ, Finset.card_univ, hcard])).symm
  have htrace_eq : ∀ a : L, algebraMap K L (Algebra.trace K L a) = a + σ a := by
    intro a
    rw [trace_eq_sum_automorphisms, huniv, Finset.sum_pair h1σ]
    rfl
  have hσ_inv : ∀ a : L, σ (σ a) = a := by
    have hne : σ * σ = 1 := by
      have hmem : σ * σ ∈ ({1, σ} : Finset (L ≃ₐ[K] L)) := by
        rw [← huniv]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · exfalso
        have := congrArg (fun τ : L ≃ₐ[K] L => τ * σ⁻¹) h2
        simp at this
        exact hσ this
    intro a
    have := congrArg (fun τ : L ≃ₐ[K] L => τ a) hne
    simpa using this
  -- Pick λ ∈ L with tr_{L/K}(λ) = 1
  have htr_ne : Algebra.trace K L ≠ 0 := by
    intro hz
    have hnd := traceForm_nondegenerate K L
    have h1 := hnd.1 (1 : L) fun y => by
      simp [Algebra.traceForm_apply, hz]
    exact one_ne_zero h1
  have hex_lam : ∃ lam : L, Algebra.trace K L lam = 1 := by
    have : ∃ x : L, Algebra.trace K L x ≠ 0 := by
      by_contra h
      push Not at h
      exact htr_ne (LinearMap.ext h)
    rcases this with ⟨x, hx⟩
    refine ⟨(Algebra.trace K L x)⁻¹ • x, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  let lam : L := hex_lam.choose
  have hlam : Algebra.trace K L lam = 1 := hex_lam.choose_spec
  -- Define K-bilinear polar form P_K(x, y) = tr_{L/K}(B x y)
  let pol : LinearMap.BilinForm K V :=
    { toFun := fun x =>
        { toFun := fun y => Algebra.trace K L (B x y)
          map_add' := fun y₁ y₂ => by rw [map_add, map_add]
          map_smul' := fun c y => by
            have hσc : σ (algebraMap K L c) = algebraMap K L c := σ.commutes c
            have hsmul : B x (c • y) = algebraMap K L c * B x y := by
              rw [show c • y = algebraMap K L c • y from (algebraMap_smul L c y).symm,
                map_smulₛₗ]
              change σ (algebraMap K L c) * B x y = _
              rw [hσc]
            rw [hsmul, ← Algebra.smul_def, map_smul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ => by ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by
        ext y
        have hsmul : B (c • x) y = c • B x y := by
          rw [show c • x = algebraMap K L c • x from (algebraMap_smul L c x).symm,
            map_smul, LinearMap.smul_apply, smul_eq_mul, ← Algebra.smul_def]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, hsmul, map_smul, RingHom.id_apply,
          LinearMap.smul_apply] }
  -- Key identity: tr(λ * (B x y + B y x)) = tr(B x y)
  have htr_lam_sym : ∀ x y : V,
      Algebra.trace K L (lam * (B x y + B y x)) = Algebra.trace K L (B x y) := by
    intro x y
    have hadd : B x y + B y x = algebraMap K L (Algebra.trace K L (B x y)) := by
      rw [htrace_eq, hHerm x y]
    rw [hadd, mul_comm, ← Algebra.smul_def, map_smul, hlam, smul_eq_mul, mul_one]
  -- Define quadratic form r(x) = tr_{L/K}(λ * B x x)
  let r : QuadraticForm K V :=
    { toFun := fun x => Algebra.trace K L (lam * B x x)
      toFun_smul := fun c x => by
        have hσc : σ (algebraMap K L c) = algebraMap K L c := σ.commutes c
        have h1 : B (c • x) (c • x) = algebraMap K L (c * c) * B x x := by
          rw [show c • x = algebraMap K L c • x from (algebraMap_smul L c x).symm]
          rw [map_smulₛₗ (B (algebraMap K L c • x)) (algebraMap K L c) x]
          change σ (algebraMap K L c) * (B (algebraMap K L c • x) x) = _
          rw [map_smul, LinearMap.smul_apply, hσc, smul_eq_mul, map_mul]; ring
        rw [h1, show lam * (algebraMap K L (c * c) * B x x) =
            (c * c) • (lam * B x x) by rw [Algebra.smul_def]; ring,
          map_smul, smul_eq_mul]
      exists_companion' := ⟨pol, fun x y => by
        change Algebra.trace K L (lam * B (x + y) (x + y)) =
          Algebra.trace K L (lam * B x x) + Algebra.trace K L (lam * B y y) +
            Algebra.trace K L (B x y)
        have hexp : B (x + y) (x + y) = B x x + B y y + (B x y + B y x) := by
          simp only [map_add, LinearMap.add_apply]; abel
        rw [hexp, mul_add, mul_add, map_add, map_add, htr_lam_sym x y]⟩ }
  -- Identify r.polarBilin = pol
  have hpolar_eq : r.polarBilin = pol := by
    ext x y
    change QuadraticMap.polar r x y = Algebra.trace K L (B x y)
    simp only [QuadraticMap.polar]
    change Algebra.trace K L (lam * B (x + y) (x + y)) -
        Algebra.trace K L (lam * B x x) - Algebra.trace K L (lam * B y y) =
      Algebra.trace K L (B x y)
    have hexp : B (x + y) (x + y) = B x x + B y y + (B x y + B y x) := by
      simp only [map_add, LinearMap.add_apply]; abel
    rw [hexp, mul_add, mul_add, map_add, map_add, htr_lam_sym x y]
    ring
  -- Show r.polarBilin is left-separating
  have hsep : r.polarBilin.SeparatingLeft := by
    rw [hpolar_eq]
    intro x hx
    apply hND x
    intro y
    apply (traceForm_nondegenerate K L).1 (B x y)
    intro c
    have h0 := hx (σ c • y)
    change Algebra.trace K L (B x (σ c • y)) = 0 at h0
    have heq : B x (σ c • y) = c * B x y := by
      rw [map_smulₛₗ]
      change σ (σ c) * B x y = c * B x y
      rw [hσ_inv]
    rw [heq] at h0
    simpa [Algebra.traceForm_apply, mul_comm] using h0
  have hker : r.polarBilin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact hsep x fun y => by simp [hx]
  have hrad : r.radical = ⊥ :=
    le_bot_iff.mp (r.radical_le_ker_polarBilin.trans hker.le)
  refine ⟨r, hsep, hrad, ?_⟩
  intro g hgB hgdet
  refine ⟨?_, ?_⟩
  · intro x
    change Algebra.trace K L (lam * B (g x) (g x)) = Algebra.trace K L (lam * B x x)
    rw [hgB x x]
  · rw [LinearMap.det_restrictScalars, hgdet, map_one]
