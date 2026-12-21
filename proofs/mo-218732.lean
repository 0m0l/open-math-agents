import OMAStatements.S_mo_218732

open TensorProduct

private lemma exteriorPower_top_equiv_self {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (n : ℕ) (eB : M ≃ₗ[B] (Fin n → B)) :
    Nonempty ((⋀[B]^n (Module.Dual B M)) ≃ₗ[B] B) := by
  let bM := (Pi.basisFun B (Fin n)).map eB.symm
  let bExt := bM.dualBasis.exteriorPower n
  have : Subsingleton ↑(Set.powersetCard (Fin n) n) :=
    ⟨fun ⟨s, hs⟩ ⟨t, ht⟩ => Subtype.ext <| by
      have hs' : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, Fintype.card_fin])
      have ht' : t = Finset.univ := Finset.eq_univ_of_card t (by rw [ht, Fintype.card_fin])
      exact hs'.trans ht'.symm⟩
  exact ⟨bExt.repr.trans (Finsupp.uniqueLinearEquiv B B ⟨Finset.univ, Finset.card_fin n⟩)⟩

theorem OMA.solution : type_of% @OMA.S_mo_218732.main := by
  intro R T _ _ _ _ I n c
  dsimp only [OMA.S_mo_218732.NormalFrame]
  let B := T ⊗[R] (R ⧸ I)
  let J := I.map (Algebra.TensorProduct.includeRight.toRingHom : R →+* T ⊗[R] R)
  let e1 : J.Cotangent ≃ₗ[T] T ⊗[R] I.Cotangent := (I.tensorCotangentEquiv R T).symm
  let e2 : T ⊗[R] I.Cotangent ≃ₗ[T] T ⊗[R] (Fin n → R ⧸ I) :=
    LinearEquiv.baseChange R T I.Cotangent (Fin n → R ⧸ I) (c.restrictScalars R)
  let e3 : T ⊗[R] (Fin n → R ⧸ I) ≃ₗ[T] (Fin n → B) :=
    LinearEquiv.ofLinearMap
      (LinearMap.pi (fun i : Fin n => (LinearMap.proj (R := R) i).baseChange T))
      (∑ i : Fin n, ((LinearMap.single R (fun _ : Fin n => R ⧸ I) i).baseChange T).comp
        (LinearMap.proj (R := T) i))
      (LinearMap.ext fun g => funext fun j => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply,
          LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
        rw [Finset.sum_eq_single j]
        · induction g j using TensorProduct.induction_on with
          | zero => simp
          | tmul t q =>
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
            simp
          | add x y hx hy => simp [hx, hy]
        · intro i _ hi
          induction g i using TensorProduct.induction_on with
          | zero => simp
          | tmul t q =>
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
            simp [Pi.single_eq_of_ne (Ne.symm hi)]
          | add x y hx hy => simp [hx, hy]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      (TensorProduct.AlgebraTensorModule.ext fun t f => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
          LinearMap.pi_apply, LinearMap.proj_apply]
        have hterm : ∀ d : Fin n,
            ((LinearMap.single R (fun _ : Fin n => R ⧸ I) d).baseChange T)
              (((LinearMap.proj (R := R) d).baseChange T) (t ⊗ₜ[R] f)) =
            t ⊗ₜ[R] Pi.single d (f d) := fun d => by
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          rfl
        simp_rw [hterm, ← TensorProduct.tmul_sum]
        congr 1
        funext j
        simp [Finset.sum_apply, Pi.single_apply])
  let e : J.Cotangent ≃ₗ[T] (Fin n → B) := e1.trans (e2.trans e3)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro t x i
    change e3 (e2 (e1 (I.tensorCotangentHom R T (t ⊗ₜ[R] x)))) i = t ⊗ₜ[R] (c x i)
    have h1 : e1 (I.tensorCotangentHom R T (t ⊗ₜ[R] x)) = t ⊗ₜ[R] x :=
      (I.tensorCotangentEquiv R T).symm_apply_apply (t ⊗ₜ[R] x)
    rw [h1]
    simp only [e2, LinearEquiv.baseChange_tmul, LinearEquiv.restrictScalars_apply]
    change ((LinearMap.proj (R := R) i).baseChange T) (t ⊗ₜ[R] c x) = t ⊗ₜ[R] c x i
    rw [LinearMap.baseChange_tmul]
    rfl
  · let : Module B J.Cotangent := e.toAddEquiv.module B
    refine ⟨fun t b m => ?_⟩
    apply e.injective
    have hsmul : ∀ (b' : B) (m' : J.Cotangent), e (b' • m') = b' • e m' := fun b' m' => by
      change e.toAddEquiv (e.toAddEquiv.symm (b' • e.toAddEquiv m')) = b' • e m'
      exact e.toAddEquiv.apply_symm_apply _
    rw [hsmul, e.map_smul, hsmul, smul_assoc]
  · let : Module B J.Cotangent := e.toAddEquiv.module B
    let eB : J.Cotangent ≃ₗ[B] (Fin n → B) :=
      { e.toAddEquiv with
        map_smul' := fun b m => by
          change e.toAddEquiv (e.toAddEquiv.symm (b • e.toAddEquiv m)) = b • e m
          exact e.toAddEquiv.apply_symm_apply _ }
    exact exteriorPower_top_equiv_self n eB
