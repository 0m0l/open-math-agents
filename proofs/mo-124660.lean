import OMAStatements.S_mo_124660

open OMA.S_mo_124660
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_124660.main := by
  intro k L _ _ _ _ _
  classical
  let G := L ≃ₐ[k] L
  let A := L ⊗[k] L
  let I : G → Ideal A := fun g => RingHom.ker (graphMap k L g)
  have eval_tmul (g : G) (a b : L) : graphMap k L g (a ⊗ₜ b) = a * g b := by
    rfl
  haveI hm (g : G) : (I g).IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro a
    exact ⟨a ⊗ₜ 1, by simp [eval_tmul]⟩
  have hi : Function.Injective I := by
    intro g h eq
    apply AlgEquiv.ext
    intro b
    have hb : (1 : L) ⊗ₜ b - (g b) ⊗ₜ (1 : L) ∈ I g := by
      change graphMap k L g _ = 0
      simp [eval_tmul]
    rw [eq] at hb
    change graphMap k L h _ = 0 at hb
    simp [eval_tmul, sub_eq_zero] at hb
    exact hb.symm
  have hc : Pairwise (fun g h : G => IsCoprime (I g) (I h)) :=
    fun g h ne => Ideal.isCoprime_of_isMaximal (hi.ne ne)
  let F : A →ₐ[k] (G → L) := AlgHom.pi (fun g => graphMap k L g)
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hc (fun g => x g ⊗ₜ (1 : L))
    refine ⟨r, funext fun g => ?_⟩
    have he := hr g
    change graphMap k L g (r - x g ⊗ₜ (1 : L)) = 0 at he
    change graphMap k L g r = x g
    simpa [eval_tmul, sub_eq_zero] using he
  have hd : Module.finrank k A = Module.finrank k (G → L) := by
    have hcard : Fintype.card G = Module.finrank k L :=
      Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank k L)
    change Module.finrank k (L ⊗[k] L) = Module.finrank k (G → L)
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, hcard, Nat.nsmul_eq_mul]
  have hf : Function.Bijective F :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
        (f := F.toLinearMap)).mpr hs, hs⟩
  let E := AlgEquiv.ofBijective F hf
  let e₁ : G ≃ PrimeSpectrum (G → L) :=
    (Equiv.sigmaUnique G (fun _ => PrimeSpectrum L)).symm.trans
      (Equiv.ofBijective _ (PrimeSpectrum.sigmaToPi_bijective (fun _ : G => L)))
  let e₂ : G ≃ PrimeSpectrum A :=
    e₁.trans (PrimeSpectrum.comapEquiv E.toRingEquiv.symm).toEquiv
  refine ⟨e₂.trans ((PrimeSpectrum.pointsEquivIrreducibleCloseds A).toEquiv.trans OrderDual.ofDual), ?_, isReduced_of_injective F hf.1⟩
  intro g
  change closure ({e₂ g} : Set (PrimeSpectrum A)) = _
  rw [PrimeSpectrum.closure_singleton]
  have he : (e₂ g).asIdeal = RingHom.ker (graphMap k L g) := by
    simp only [e₂, e₁, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      OrderIso.coe_toEquiv, Equiv.coe_ofBijective,
      PrimeSpectrum.comapEquiv_apply, RingEquiv.symm_symm, PrimeSpectrum.sigmaToPi_apply,
      PrimeSpectrum.comap_asIdeal]
    have hbot : (default : PrimeSpectrum L) = ⊥ := Subsingleton.elim _ _
    rw [hbot, PrimeSpectrum.asIdeal_bot]
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker, Submodule.mem_bot]
    rfl
  rw [he]
