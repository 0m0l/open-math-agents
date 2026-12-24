import OMAStatements.S_mo_126926

open OMA.S_mo_126926
open scoped Classical TensorProduct Padic

private theorem rt_comp (ell : ℕ) [Fact ell.Prime]
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) :
    rationalTateMap ell (g.comp f) =
      (rationalTateMap ell g).comp (rationalTateMap ell f) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  rfl

private theorem rt_nsmul (ell : ℕ) [Fact ell.Prime]
    {A : Type*} [AddCommGroup A] (n : ℕ) :
    rationalTateMap ell (nsmulAddMonoidHom n : A →+ A) =
      (n : ℚ_[ell]) • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  change a ⊗ₜ[ℤ_[ell]] ((nsmulAddMonoidHom n).comp t) =
    (n : ℚ_[ell]) • (a ⊗ₜ[ℤ_[ell]] t)
  have h : (nsmulAddMonoidHom n).comp t = n • t := by
    ext x
    simp
  rw [h, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (TensorProduct.mk ℤ_[ell] ℚ_[ell] (TateModule ell A) a) n t

private theorem rt_bijective (ell : ℕ) [Fact ell.Prime]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) [Finite f.ker] :
    Function.Bijective (rationalTateMap ell f) := by
  let n := Nat.card f.ker
  have hn : n ≠ 0 := Nat.ne_of_gt Nat.card_pos
  have hc : (n : ℚ_[ell]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hk : f.ker ≤ (nsmulAddMonoidHom n : A →+ A).ker := by
    intro x hx
    change n • x = 0
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : f.ker)))
  let v : B →+ A := f.liftOfSurjective hf ⟨nsmulAddMonoidHom n, hk⟩
  have hv : v.comp f = nsmulAddMonoidHom n :=
    f.liftOfRightInverse_comp _ _ _
  have hv' : f.comp v = nsmulAddMonoidHom n := by
    ext y
    obtain ⟨x, rfl⟩ := hf y
    have h := DFunLike.congr_fun hv x
    change v (f x) = n • x at h
    change f (v (f x)) = n • f x
    rw [h, map_nsmul]
  have h₁ : (rationalTateMap ell v).comp (rationalTateMap ell f) =
      (n : ℚ_[ell]) • LinearMap.id := by
    rw [← rt_comp, hv, rt_nsmul]
  have h₂ : (rationalTateMap ell f).comp (rationalTateMap ell v) =
      (n : ℚ_[ell]) • LinearMap.id := by
    rw [← rt_comp, hv', rt_nsmul]
  constructor
  · intro x y h
    have hh := congrArg (rationalTateMap ell v) h
    change ((rationalTateMap ell v).comp (rationalTateMap ell f)) x =
      ((rationalTateMap ell v).comp (rationalTateMap ell f)) y at hh
    rw [h₁] at hh
    have hh' := congrArg (fun z => (n : ℚ_[ell])⁻¹ • z) hh
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, inv_smul_smul₀ hc] using hh'
  · intro y
    refine ⟨(n : ℚ_[ell])⁻¹ • rationalTateMap ell v y, ?_⟩
    rw [map_smul]
    change (n : ℚ_[ell])⁻¹ •
      ((rationalTateMap ell f).comp (rationalTateMap ell v)) y = y
    rw [h₂]
    exact inv_smul_smul₀ hc y

private theorem fixed_eq {k V W G : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : G → V →ₗ[k] V) (b : G → W →ₗ[k] W) (S : Set G)
    (e : V ≃ₗ[k] W) (h : ∀ g x, e (a g x) = b g (e x)) :
    fixedCodimension a S = fixedCodimension b S := by
  unfold fixedCodimension
  apply LinearEquiv.finrank_eq
  apply Submodule.Quotient.equiv _ _ e
  ext y
  rw [Submodule.mem_map]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩ g
    change b g (e x) = e x
    rw [← h, hx g]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    intro g
    apply e.injective
    change e (a g (e.symm y)) = e (e.symm y)
    rw [h, e.apply_symm_apply, hy g]

theorem OMA.solution : type_of% @OMA.S_mo_126926.main := by
  intro K _ _ E E' _ _ iso
  unfold OMA.S_mo_126926.conductor
  congr 1
  funext p
  congr 1
  unfold conductorExponent
  dsimp only
  obtain ⟨f, hf, hfin, heq, _⟩ := iso.points (AlgebraicClosure (p.adicCompletion K))
  letI := hfin
  letI : Fact (if ringChar (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = 2 then 3 else 2).Prime := ⟨by split; exact Nat.prime_three; exact Nat.prime_two⟩
  congr 1
  congr 1
  all_goals
    try (congr 1)
    try (funext w)
    norm_cast
    apply fixed_eq _ _ _ (LinearEquiv.ofBijective _ (rt_bijective _ f hf))
    intro g x
    change rationalTateMap _ f (rationalTateMap _ (pointAction E (g.restrictScalars K)) x) =
      rationalTateMap _ (pointAction E' (g.restrictScalars K)) (rationalTateMap _ f x)
    have h : f.comp (pointAction E (g.restrictScalars K)) =
        (pointAction E' (g.restrictScalars K)).comp f := AddMonoidHom.ext (heq _)
    exact DFunLike.congr_fun ((rt_comp _ _ _).symm.trans (congrArg (rationalTateMap _) h |>.trans
      (rt_comp _ _ _))) x
