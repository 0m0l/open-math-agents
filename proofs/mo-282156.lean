import OMAStatements.S_mo_282156

noncomputable section

open Classical

namespace OMA.S_mo_282156_Proof

private abbrev P0 : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
private abbrev P1 : Ideal (Polynomial ℚ) := ⊥

private instance P0_isPrime : P0.IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X

private instance P1_isPrime : P1.IsPrime := Ideal.isPrime_bot

private abbrev A0 : Type := Localization.AtPrime P0
private abbrev A1 : Type := Localization.AtPrime P1

private def Asys : Bool → Type
  | false => A0
  | true => A1

private instance (b : Bool) : CommRing (Asys b) := by
  cases b <;> unfold Asys <;> infer_instance

private instance (b : Bool) : Algebra ℚ (Asys b) := by
  cases b <;> unfold Asys <;> infer_instance

private lemma smooth_poly : Algebra.Smooth ℚ (Polynomial ℚ) :=
  ⟨inferInstance, inferInstance⟩

private lemma hgeom (b : Bool) : OMA.S_mo_282156.IsGeometricLocal ℚ (Asys b) := by
  cases b
  · change OMA.S_mo_282156.IsGeometricLocal ℚ A0
    refine ⟨inferInstance, Polynomial ℚ, inferInstance, inferInstance,
      smooth_poly, inferInstance, P0, P0_isPrime, ⟨AlgEquiv.refl⟩⟩
  · change OMA.S_mo_282156.IsGeometricLocal ℚ A1
    refine ⟨inferInstance, Polynomial ℚ, inferInstance, inferInstance,
      smooth_poly, inferInstance, P1, P1_isPrime, ⟨AlgEquiv.refl⟩⟩

private def map01 : A0 →ₐ[ℚ] A1 :=
  IsLocalization.liftAlgHom (M := P0.primeCompl)
    (f := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) A1)
    (fun y => by
      have hy : (y : Polynomial ℚ) ∈ P1.primeCompl := by
        intro hmem
        have h0 : (y : Polynomial ℚ) = 0 := hmem
        exact y.2 (h0 ▸ P0.zero_mem)
      exact IsLocalization.map_units A1 ⟨(y : Polynomial ℚ), hy⟩)

private def phi : ∀ {l m : Bool}, l ≤ m → Asys l →ₐ[ℚ] Asys m
  | false, false, _ => AlgHom.id ℚ A0
  | false, true, _ => map01
  | true, true, _ => AlgHom.id ℚ A1
  | true, false, h => False.elim (by exact Bool.noConfusion (h rfl))

private lemma phi_id (l : Bool) : phi (le_refl l) = AlgHom.id ℚ (Asys l) := by
  cases l <;> rfl

private lemma phi_comp {l m p : Bool} (h1 : l ≤ m) (h2 : m ≤ p) :
    (phi h2).comp (phi h1) = phi (h1.trans h2) := by
  cases l <;> cases m <;> cases p
  · rfl
  · exact AlgHom.comp_id _
  · exact False.elim (Bool.noConfusion (h2 rfl))
  · exact AlgHom.id_comp _
  · exact False.elim (Bool.noConfusion (h1 rfl))
  · exact False.elim (Bool.noConfusion (h1 rfl))
  · exact False.elim (Bool.noConfusion (h2 rfl))
  · rfl

private def iota : ∀ l : Bool, Asys l →ₐ[ℚ] A1
  | false => map01
  | true => AlgHom.id ℚ A1

private lemma iota_comm {l m : Bool} (h : l ≤ m) :
    (iota m).comp (phi h) = iota l := by
  cases l <;> cases m
  · exact AlgHom.comp_id _
  · exact AlgHom.id_comp _
  · exact False.elim (Bool.noConfusion (h rfl))
  · rfl

private lemma hcolim (C : Type) [CommRing C] [Algebra ℚ C]
    (g : ∀ l : Bool, Asys l →ₐ[ℚ] C)
    (hg : ∀ {l m : Bool} (h : l ≤ m), (g m).comp (phi h) = g l) :
    ∃! (u : A1 →ₐ[ℚ] C), ∀ l : Bool, u.comp (iota l) = g l := by
  refine ⟨g true, ?_, ?_⟩
  · intro l
    cases l
    · exact hg (Bool.false_le true)
    · exact AlgHom.comp_id _
  · intro u hu
    have ht : u.comp (AlgHom.id ℚ A1) = g true := hu true
    rwa [AlgHom.comp_id] at ht

end OMA.S_mo_282156_Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282156.main) := by
  open Classical in
  intro hmain
  let x0 : OMA.S_mo_282156_Proof.A0 :=
    algebraMap (Polynomial ℚ) OMA.S_mo_282156_Proof.A0 Polynomial.X
  let f : Fin 1 → Polynomial (OMA.S_mo_282156_Proof.Asys false) :=
    fun _ => Polynomial.C x0
  have hf : ∀ (i : Fin 1) (k : ℚ),
      haveI : IsLocalRing (OMA.S_mo_282156_Proof.Asys false) :=
        (OMA.S_mo_282156_Proof.hgeom false).1
      Polynomial.eval (algebraMap ℚ (OMA.S_mo_282156_Proof.Asys false) k) (f i) ∈
        IsLocalRing.maximalIdeal (OMA.S_mo_282156_Proof.Asys false) := by
    intro i k
    change Polynomial.eval (algebraMap ℚ OMA.S_mo_282156_Proof.A0 k) (Polynomial.C x0) ∈
      IsLocalRing.maximalIdeal OMA.S_mo_282156_Proof.A0
    rw [Polynomial.eval_C]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      OMA.S_mo_282156_Proof.A0 OMA.S_mo_282156_Proof.P0 Polynomial.X).2
      (Ideal.subset_span (Set.mem_singleton Polynomial.X))
  obtain ⟨I, _hfg, hne, hI⟩ :=
    hmain ℚ Bool OMA.S_mo_282156_Proof.Asys OMA.S_mo_282156_Proof.hgeom
      OMA.S_mo_282156_Proof.phi OMA.S_mo_282156_Proof.phi_id OMA.S_mo_282156_Proof.phi_comp
      OMA.S_mo_282156_Proof.A1 OMA.S_mo_282156_Proof.iota OMA.S_mo_282156_Proof.iota_comm
      OMA.S_mo_282156_Proof.hcolim false 1 f hf
  have h1 : (1 : Polynomial OMA.S_mo_282156_Proof.A1) ∈ I := by
    apply hI 1
    intro k
    have hunit : IsUnit (OMA.S_mo_282156_Proof.iota false
        (Polynomial.eval (algebraMap ℚ (OMA.S_mo_282156_Proof.Asys false) k) (f 0))) := by
      change IsUnit (OMA.S_mo_282156_Proof.map01
        (Polynomial.eval (algebraMap ℚ OMA.S_mo_282156_Proof.A0 k) (Polynomial.C x0)))
      rw [Polynomial.eval_C]
      have hmap : OMA.S_mo_282156_Proof.map01 x0 =
          algebraMap (Polynomial ℚ) OMA.S_mo_282156_Proof.A1 Polynomial.X := by
        exact IsLocalization.lift_eq _ Polynomial.X
      rw [hmap]
      exact IsLocalization.map_units (M := OMA.S_mo_282156_Proof.P1.primeCompl)
        OMA.S_mo_282156_Proof.A1
        ⟨Polynomial.X, fun h => Polynomial.X_ne_zero h⟩
    have hmem : OMA.S_mo_282156_Proof.iota false
        (Polynomial.eval (algebraMap ℚ (OMA.S_mo_282156_Proof.Asys false) k) (f 0)) ∈
        Ideal.span (Set.range fun i : Fin 1 =>
          OMA.S_mo_282156_Proof.iota false
            (Polynomial.eval (algebraMap ℚ (OMA.S_mo_282156_Proof.Asys false) k) (f i))) :=
      Ideal.subset_span ⟨0, rfl⟩
    have htop : Ideal.span (Set.range fun i : Fin 1 =>
        OMA.S_mo_282156_Proof.iota false
          (Polynomial.eval (algebraMap ℚ (OMA.S_mo_282156_Proof.Asys false) k) (f i))) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ hmem hunit
    rw [htop]
    trivial
  exact hne (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
