import OMAStatements.S_mo_73352

open OMA.S_mo_73352

namespace OMA.P_mo_73352

universe u v w

section Helpers

variable {k : Type u} {G : Type v} {A : Type w}
  [Field k] [CommRing A] [Algebra k A]
  [Group G] [MulSemiringAction G A] [SMulCommClass G k A]

private def actionAlgHom (g : G) : A →ₐ[k] A where
  toFun a := g • a
  map_one' := smul_one g
  map_mul' a b := smul_mul' g a b
  map_zero' := smul_zero g
  map_add' a b := smul_add g a b
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

private lemma exists_fd_submodule_fin
    (hLF : IsLocallyFiniteAction k G A) {m : ℕ} (b : Fin m → A) :
    ∃ W : Submodule k A, Module.Finite k W ∧
      (∀ (g : G) (w : A), w ∈ W → g • w ∈ W) ∧ (∀ i : Fin m, b i ∈ W) := by
  choose Wi hWi_fin hWi_inv hWi_mem using fun i : Fin m => hLF (b i)
  let W : Submodule k A := ⨆ i : Fin m, Wi i
  refine ⟨W, ?_, ?_, fun i => Submodule.mem_iSup_of_mem i (hWi_mem i)⟩
  · have : ∀ i : Fin m, Module.Finite k (Wi i) := hWi_fin
    exact inferInstance
  · intro g w hw
    have hle : W ≤ W.comap (actionAlgHom (k := k) g).toLinearMap :=
      iSup_le fun i x hx => Submodule.mem_iSup_of_mem i (hWi_inv i g x hx)
    exact hle hw

private lemma comap_map_eq_self
    (hLF : IsLocallyFiniteAction k G A)
    (hGR : IsGeometricallyReductiveOn k G A)
    (p : PrimeSpectrum (FixedPoints.subalgebra k A G)) :
    (p.asIdeal.map (FixedPoints.subalgebra k A G).val.toRingHom).comap
      (FixedPoints.subalgebra k A G).val.toRingHom = p.asIdeal := by
  let AG := FixedPoints.subalgebra k A G
  let incl : AG →+* A := AG.val.toRingHom
  apply le_antisymm
  · intro h hh
    by_cases hh0 : h = 0
    · rw [hh0]; exact p.asIdeal.zero_mem
    have hmem : (h : A) ∈ Ideal.span (incl '' (p.asIdeal : Set AG)) := hh
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨c, hc_supp, hc_sum⟩ := hmem
    classical
    let s : Finset A := c.support
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have hcoeff_mem : ∀ i : Fin s.card, ∃ a : AG, a ∈ p.asIdeal ∧ (a : A) = (e i).1 := by
      intro i
      have hi : (e i).1 ∈ incl '' (p.asIdeal : Set AG) := hc_supp (Finset.mem_coe.mpr (e i).2)
      obtain ⟨a, ha, haeq⟩ := hi
      exact ⟨a, ha, haeq⟩
    choose a ha_mem ha_eq using hcoeff_mem
    let b : Fin s.card → A := fun i => c (e i).1
    have hh_eq : (h : A) = ∑ i : Fin s.card, (a i : A) * b i := by
      rw [← hc_sum, Finsupp.sum, ← Finset.sum_coe_sort s (fun x => c x • x)]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm, ha_eq i]
    obtain ⟨W, hW_fin, hW_inv, hW_mem⟩ := exists_fd_submodule_fin hLF b
    let m := s.card
    let φ : (Fin m → A) →ₗ[k] A :=
      { toFun := fun u => ∑ i : Fin m, (a i : A) * u i
        map_add' := fun u v => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u => by
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul_comm] }
    let Wm : Submodule k (Fin m → A) := Submodule.pi Set.univ fun _ => W
    let U : Submodule k (Fin m → A) := Wm ⊓ (Submodule.span k ({(h : A)} : Set A)).comap φ
    have hU_inv : ∀ (g : G) (u : Fin m → A), u ∈ U → (fun i => g • u i) ∈ U := by
      intro g u hu
      refine ⟨fun i _ => hW_inv g (u i) (hu.1 i trivial), ?_⟩
      change φ (fun i => g • u i) ∈ Submodule.span k ({(h : A)} : Set A)
      have hφ_eq : φ (fun i => g • u i) = g • φ u := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul', (a i).2 g]
      rw [hφ_eq]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu.2
      rw [← hr, smul_comm, h.2 g]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
    have hU_fin : Module.Finite k U := by
      have : Module.Finite k W := hW_fin
      have : Module.Finite k Wm := by
        let eWm : Wm ≃ₗ[k] (Fin m → W) :=
          { toFun := fun u i => ⟨u.1 i, u.2 i trivial⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun v => ⟨fun i => (v i).1, fun i _ => (v i).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Module.Finite.equiv eWm.symm
      let inclU : U →ₗ[k] Wm := Submodule.inclusion inf_le_left
      exact Module.Finite.of_injective inclU (Submodule.inclusion_injective inf_le_left)
    have hhA_ne : (h : A) ≠ 0 := fun h0 => hh0 (Subtype.ext h0)
    have hspan_uniq : ∀ u : U, ∃! r : k, r • (h : A) = φ u.1 := by
      intro u
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp u.2.2
      refine ⟨r, hr, fun r' hr' => ?_⟩
      have hsub : (r' - r) • (h : A) = 0 := by rw [sub_smul, hr', hr, sub_self]
      by_contra hne
      have hne0 : r' - r ≠ 0 := sub_ne_zero.mpr hne
      have h0 : (h : A) = 0 := by
        have := congrArg ((r' - r)⁻¹ • ·) hsub
        simpa [smul_smul, inv_mul_cancel₀ hne0] using this
      exact hhA_ne h0
    choose lam hlam_eq hlam_uniq using hspan_uniq
    let f : U →ₗ[k] k :=
      { toFun := lam
        map_add' := fun u v => by
          refine (hlam_uniq (u + v) (lam u + lam v) ?_).symm
          dsimp only
          rw [add_smul, hlam_eq u, hlam_eq v, ← map_add]
          rfl
        map_smul' := fun r u => by
          refine (hlam_uniq (r • u) (r * lam u) ?_).symm
          dsimp only
          rw [mul_smul, hlam_eq u, ← map_smul]
          rfl }
    have hf_inv : ∀ (g : G) (u : U), f (smulLinear U hU_inv g u) = f u := by
      intro g u
      refine (hlam_uniq (smulLinear U hU_inv g u) (lam u) ?_).symm
      change lam u • (h : A) = φ (fun i => g • u.1 i)
      have hφ_eq : φ (fun i => g • u.1 i) = g • φ u.1 := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul', (a i).2 g]
      rw [hφ_eq, ← hlam_eq u, smul_comm, h.2 g]
    have hf_ne : f ≠ 0 := by
      let bU : U := ⟨b, fun i _ => hW_mem i, by
        change φ b ∈ Submodule.span k ({(h : A)} : Set A)
        have hφb : φ b = (h : A) := hh_eq.symm
        rw [hφb]
        exact Submodule.subset_span (Set.mem_singleton _)⟩
      have hfb : f bU = 1 := by
        refine (hlam_uniq bU 1 ?_).symm
        dsimp only
        rw [one_smul]
        exact hh_eq
      intro hf0
      have : f bU = 0 := by rw [hf0]; rfl
      rw [hfb] at this
      exact one_ne_zero this
    obtain ⟨d, F, hd1, hF_deg, hF_inv, hF_eval⟩ := hGR m U hU_inv hU_fin f hf_inv hf_ne
    let ψ_lin : U →ₗ[k] MvPolynomial (Fin m) A :=
      { toFun := fun u => ∑ i : Fin m, MvPolynomial.C (u.1 i) * MvPolynomial.X i
        map_add' := fun u v => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          change MvPolynomial.C (u.1 i + v.1 i) * MvPolynomial.X i =
            MvPolynomial.C (u.1 i) * MvPolynomial.X i + MvPolynomial.C (v.1 i) * MvPolynomial.X i
          rw [map_add, add_mul]
        map_smul' := fun r u => by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change MvPolynomial.C (r • u.1 i) * MvPolynomial.X i =
            r • (MvPolynomial.C (u.1 i) * MvPolynomial.X i)
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
          rfl }
    let ψ : SymmetricAlgebra k U →ₐ[k] MvPolynomial (Fin m) A := SymmetricAlgebra.lift ψ_lin
    have hψ_hom : ∀ (n : ℕ) (x : SymmetricAlgebra k U),
        x ∈ (LinearMap.range (SymmetricAlgebra.ι k U)) ^ n →
        (ψ x).IsHomogeneous n := by
      intro n x hx
      refine Submodule.pow_induction_on_left' (M := LinearMap.range (SymmetricAlgebra.ι k U))
        (C := fun n x _ => (ψ x).IsHomogeneous n) ?_ ?_ ?_ hx
      · intro r
        rw [AlgHom.commutes]
        exact MvPolynomial.isHomogeneous_C _ (algebraMap k A r)
      · intro x y i _ _ hx' hy'
        rw [map_add]
        exact hx'.add hy'
      · rintro _ ⟨u, rfl⟩ i x _ hx'
        rw [map_mul]
        have hu1 : (ψ (SymmetricAlgebra.ι k U u)).IsHomogeneous 1 := by
          rw [show ψ (SymmetricAlgebra.ι k U u) = ψ_lin u from SymmetricAlgebra.lift_ι_apply ψ_lin u]
          exact MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ =>
            MvPolynomial.isHomogeneous_C_mul_X (u.1 j) j
        simpa [add_comm] using hu1.mul hx'
    have hψ_eval : ∀ (n : ℕ) (x : SymmetricAlgebra k U),
        x ∈ (LinearMap.range (SymmetricAlgebra.ι k U)) ^ n →
        MvPolynomial.eval (fun i => (a i : A)) (ψ x) =
          (SymmetricAlgebra.lift f x) • (h : A) ^ n := by
      intro n x hx
      refine Submodule.pow_induction_on_left' (M := LinearMap.range (SymmetricAlgebra.ι k U))
        (C := fun n x _ => MvPolynomial.eval (fun i => (a i : A)) (ψ x) =
          (SymmetricAlgebra.lift f x) • (h : A) ^ n) ?_ ?_ ?_ hx
      · intro r
        rw [AlgHom.commutes, AlgHom.commutes, pow_zero]
        change MvPolynomial.eval (fun i => (a i : A)) (MvPolynomial.C (algebraMap k A r)) =
          r • (1 : A)
        rw [MvPolynomial.eval_C, Algebra.algebraMap_eq_smul_one]
      · intro x y i _ _ hx' hy'
        rw [map_add, map_add, map_add, hx', hy', add_smul]
      · rintro _ ⟨u, rfl⟩ i x _ hx'
        rw [map_mul, map_mul, map_mul, hx']
        have hu : MvPolynomial.eval (fun j => (a j : A)) (ψ (SymmetricAlgebra.ι k U u)) =
            f u • (h : A) := by
          rw [show ψ (SymmetricAlgebra.ι k U u) = ψ_lin u from SymmetricAlgebra.lift_ι_apply ψ_lin u]
          simp only [ψ_lin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X]
          have hcomm : (∑ j : Fin m, u.1 j * (a j : A)) = φ u.1 := by
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hcomm, ← hlam_eq u]
          rfl
        have hlu : SymmetricAlgebra.lift f (SymmetricAlgebra.ι k U u) = f u :=
          SymmetricAlgebra.lift_ι_apply f u
        rw [hu, hlu, smul_mul_smul_comm, ← pow_succ']
    have hψ_equiv : ∀ g : G,
        (MvPolynomial.mapAlgHom (actionAlgHom (k := k) g)).comp ψ =
          ψ.comp (symAction U hU_inv g) := by
      intro g
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro u
      change (MvPolynomial.mapAlgHom (actionAlgHom (k := k) g))
          (ψ (SymmetricAlgebra.ι k U u)) =
        ψ (symAction U hU_inv g (SymmetricAlgebra.ι k U u))
      dsimp only [symAction, ψ]
      rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
        SymmetricAlgebra.lift_ι_apply]
      simp only [ψ_lin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.map_X]
      rfl
    have hcoeff_inv : ∀ (α : Fin m →₀ ℕ), (ψ F).coeff α ∈ AG := by
      intro α g
      have h1 := congrArg (fun P => MvPolynomial.coeff α P)
        (congrArg (fun φ' => φ' F) (hψ_equiv g))
      simp only [AlgHom.comp_apply, hF_inv g, MvPolynomial.mapAlgHom_apply,
        MvPolynomial.coeff_map] at h1
      exact h1
    let Q : MvPolynomial (Fin m) AG :=
      ∑ α ∈ (ψ F).support, MvPolynomial.monomial α ⟨(ψ F).coeff α, hcoeff_inv α⟩
    have hQ_eval_val : ((MvPolynomial.eval a Q : AG) : A) =
        MvPolynomial.eval (fun i => (a i : A)) (ψ F) := by
      have hmap : MvPolynomial.map incl Q = ψ F := by
        simp only [Q, map_sum, MvPolynomial.map_monomial]
        conv_rhs => rw [(ψ F).as_sum]
        rfl
      have h1 := MvPolynomial.eval_map incl (fun i => incl (a i)) Q
      rw [hmap] at h1
      have hval : ((MvPolynomial.eval a Q : AG) : A) =
          MvPolynomial.eval₂ incl (fun i => incl (a i)) Q := by
        change incl (MvPolynomial.eval₂ (RingHom.id AG) a Q) = _
        rw [MvPolynomial.hom_eval₂]
        simp only [RingHom.comp_id]
      exact hval.trans h1.symm
    have hQ_mem : MvPolynomial.eval a Q ∈ p.asIdeal := by
      simp only [Q, map_sum, MvPolynomial.eval_monomial]
      refine Ideal.sum_mem _ fun α hα => ?_
      have hdeg : α.degree = d := by
        by_contra hne
        have h0 := (hψ_hom d F hF_deg).coeff_eq_zero hne
        exact (MvPolynomial.mem_support_iff.mp hα) h0
      have hex_pos : ∃ i : Fin m, 0 < α i := by
        by_contra hnone
        push Not at hnone
        have hzero : α = 0 := by
          ext i
          exact Nat.eq_zero_of_le_zero (hnone i)
        rw [hzero] at hdeg
        simp [Finsupp.degree] at hdeg
        omega
      obtain ⟨i₀, hi₀⟩ := hex_pos
      have hprod_mem : (α.prod fun i e => a i ^ e) ∈ p.asIdeal := by
        rw [Finsupp.prod]
        have hi₀_supp : i₀ ∈ α.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₀)
        rw [← Finset.mul_prod_erase α.support (fun i => a i ^ α i) hi₀_supp]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (ha_mem i₀) (α i₀) hi₀)
      exact Ideal.mul_mem_left _ _ hprod_mem
    have hhd_mem : h ^ d ∈ p.asIdeal := by
      let c_val : k := SymmetricAlgebra.lift f F
      have hpow_eq : h ^ d = algebraMap k AG c_val⁻¹ * MvPolynomial.eval a Q := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hQ_eval_val, hψ_eval d F hF_deg]
        change (h : A) ^ d = algebraMap k A c_val⁻¹ * (c_val • (h : A) ^ d)
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hF_eval, one_smul]
      rw [hpow_eq]
      exact Ideal.mul_mem_left _ _ hQ_mem
    exact p.isPrime.mem_of_pow_mem d hhd_mem
  · exact Ideal.le_comap_map

end Helpers

end OMA.P_mo_73352

theorem OMA.solution : type_of% @OMA.S_mo_73352.main := by
  intro k G A _ _ _ _ _ _ hLF hGR p
  let AG := FixedPoints.subalgebra k A G
  let incl : AG →+* A := AG.val.toRingHom
  let pA : Ideal A := p.asIdeal.map incl
  let S : Submonoid A := p.asIdeal.primeCompl.map incl.toMonoidHom
  have hcomap := OMA.P_mo_73352.comap_map_eq_self hLF hGR p
  have hdisj : Disjoint (pA : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    rintro x hxp ⟨y, hy, rfl⟩
    have hyp : y ∈ p.asIdeal := by
      rw [← hcomap]
      exact hxp
    exact hy hyp
  obtain ⟨q, hq_prime, hq_le, hq_disj⟩ := Ideal.exists_le_prime_disjoint pA S hdisj
  refine ⟨⟨q, hq_prime⟩, ?_⟩
  apply PrimeSpectrum.ext
  apply le_antisymm
  · intro y hy
    by_contra hny
    have hyS : incl y ∈ (S : Set A) := ⟨y, hny, rfl⟩
    exact Set.disjoint_left.mp hq_disj hy hyS
  · exact Ideal.le_comap_of_map_le hq_le
