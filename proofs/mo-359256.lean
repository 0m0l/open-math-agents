import OMAStatements.S_mo_359256

namespace OMA.S_mo_359256.Solution

section LieHelpers

variable {R T A V : Type*} [CommRing R]
  [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
  [LieRing V] [LieAlgebra R V]

private theorem inclusion_curvature
    (S : AtiyahSequence R T A V) (s : Connection S) (x y : T) :
    S.ι (curvature S s x y) = ⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆ :=
  Classical.choose_spec ((S.exact _).mp (by
    rw [map_sub, S.π.map_lie, s.2 x, s.2 y, s.2 ⁅x, y⁆, sub_self]))

private theorem inclusion_covariantDeriv
    (S : AtiyahSequence R T A V) (s : Connection S) (x : T) (v : V) :
    S.ι (covariantDeriv S s x v) = ⁅s.1 x, S.ι v⁆ :=
  Classical.choose_spec ((S.exact _).mp (by
    have h : S.π (S.ι v) = 0 := (S.exact _).mpr ⟨v, rfl⟩
    rw [S.π.map_lie, h, lie_zero]))

private theorem addForm_bijective (S : AtiyahSequence R T A V) (s₀ : Connection S) :
    Function.Bijective (addForm S s₀) := by
  constructor
  · intro P Q h
    apply LinearMap.ext
    intro x
    apply S.ι_injective
    have hx := congrArg (fun s : Connection S => s.1 x) h
    change s₀.1 x + S.ι (P x) = s₀.1 x + S.ι (Q x) at hx
    exact add_left_cancel hx
  · intro s
    let d := s.1 - s₀.1
    have hex (x : T) : ∃ v : V, S.ι v = d x :=
      (S.exact _).mp (by
        change S.π (s.1 x - s₀.1 x) = 0
        rw [map_sub, s.2 x, s₀.2 x, sub_self])
    let p (x : T) : V := Classical.choose (hex x)
    have hp (x : T) : S.ι (p x) = d x := Classical.choose_spec (hex x)
    let P : T →ₗ[R] V :=
      { toFun := p
        map_add' := fun x y => by
          apply S.ι_injective
          rw [map_add, hp, hp, hp, map_add]
        map_smul' := fun r x => by
          apply S.ι_injective
          rw [RingHom.id_apply, map_smul, hp, hp, map_smul] }
    refine ⟨P, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    change s₀.1 x + S.ι (p x) = s.1 x
    rw [hp]
    change s₀.1 x + (s.1 x - s₀.1 x) = s.1 x
    abel

private theorem integrable_iff_curvature (S : AtiyahSequence R T A V) (s : Connection S) :
    IsIntegrable S s ↔ ∀ x y : T, curvature S s x y = 0 := by
  constructor
  · intro h x y
    apply S.ι_injective
    rw [inclusion_curvature, map_zero, sub_eq_zero]
    exact h x y
  · intro h x y
    apply sub_eq_zero.mp
    rw [← inclusion_curvature S s x y, h x y, map_zero]

private theorem curvature_addForm
    (S : AtiyahSequence R T A V) (s₀ : Connection S) (hs₀ : IsIntegrable S s₀)
    (P : T →ₗ[R] V) (x y : T) :
    curvature S (addForm S s₀ P) x y =
      covariantDeriv S s₀ x (P y) - covariantDeriv S s₀ y (P x) -
        P ⁅x, y⁆ + ⁅P x, P y⁆ := by
  apply S.ι_injective
  rw [inclusion_curvature]
  simp only [map_add, map_sub, inclusion_covariantDeriv, S.ι.map_lie]
  change ⁅s₀.1 x + S.ι (P x), s₀.1 y + S.ι (P y)⁆ -
      (s₀.1 ⁅x, y⁆ + S.ι (P ⁅x, y⁆)) =
    ⁅s₀.1 x, S.ι (P y)⁆ - ⁅s₀.1 y, S.ι (P x)⁆ - S.ι (P ⁅x, y⁆) +
      ⁅S.ι (P x), S.ι (P y)⁆
  simp only [add_lie, lie_add, hs₀ x y]
  rw [← lie_skew (S.ι (P x)) (s₀.1 y)]
  abel

private theorem integrable_pullback
    (S : AtiyahSequence R T A V) (φ : GaugeAut S) (s : Connection S) :
    IsIntegrable S (pullbackConnection φ s) ↔ IsIntegrable S s := by
  have hp (x y : T) :
      ⁅(pullbackConnection φ s).1 x, (pullbackConnection φ s).1 y⁆ =
          (pullbackConnection φ s).1 ⁅x, y⁆ ↔
        ⁅s.1 x, s.1 y⁆ = s.1 ⁅x, y⁆ := by
    change ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ =
      φ.toEquiv.symm (s.1 ⁅x, y⁆) ↔ _
    rw [← LieEquiv.map_lie]
    exact φ.toEquiv.symm.injective.eq_iff
  exact ⟨fun h x y => (hp x y).mp (h x y), fun h x y => (hp x y).mpr (h x y)⟩

private theorem trivial_classification (D : LieDerivationAction R T V) :
    ∃ e : (T →ₗ[R] V) ≃ Connection (trivialAtiyahSequence D),
      ∀ (P : T →ₗ[R] V),
        (∀ x : T, (e P).1 x = (x, P x)) ∧
        (IsIntegrable (trivialAtiyahSequence D) (e P) ↔
          ∀ x y : T,
            D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ = 0) := by
  let s₀ : Connection (trivialAtiyahSequence D) :=
    ⟨{ toFun := fun x => (x, (0 : V))
       map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
       map_smul' := fun r _ => Prod.ext rfl (smul_zero r).symm },
     fun _ => rfl⟩
  let e := Equiv.ofBijective _ (addForm_bijective (trivialAtiyahSequence D) s₀)
  have he (P : T →ₗ[R] V) (x : T) : (e P).1 x = (x, P x) := by
    change ((x + 0, (0 : V) + P x) : T × V) = (x, P x)
    rw [add_zero, zero_add]
  refine ⟨e, fun P => ⟨he P, ?_⟩⟩
  have hpoint (x y : T) :
      ⁅(e P).1 x, (e P).1 y⁆ = (e P).1 ⁅x, y⁆ ↔
        D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ = 0 := by
    rw [he P x, he P y, he P ⁅x, y⁆]
    have hmove :
        D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ =
          (D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆) - P ⁅x, y⁆ := by
      abel
    rw [hmove, sub_eq_zero]
    change ((⁅x, y⁆, D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆) : T × V) =
      (⁅x, y⁆, P ⁅x, y⁆) ↔ _
    exact ⟨congrArg Prod.snd, fun h => by rw [h]⟩
  exact ⟨fun h x y => (hpoint x y).mp (h x y), fun h x y => (hpoint x y).mpr (h x y)⟩

end LieHelpers

section BundleHelpers

variable {Γ G : Type*} [Group Γ] [Group G]

private theorem torsor_bijective (P : FlatPrincipalBundle Γ G) (p : P.carrier) :
    Function.Bijective (P.rsmul p) := by
  constructor
  · intro g h hgh
    exact (P.rsmul_free_trans p (P.rsmul p h)).unique hgh rfl
  · intro q
    exact (P.rsmul_free_trans p q).exists

private noncomputable def torsorEquiv (P : FlatPrincipalBundle Γ G) (p : P.carrier) :
    G ≃ P.carrier :=
  Equiv.ofBijective (P.rsmul p) (torsor_bijective P p)

private noncomputable def holonomyAt (P : FlatPrincipalBundle Γ G) (p : P.carrier) :
    Γ →* G := by
  let h (γ : Γ) := (torsorEquiv P p).symm (P.lsmul γ p)
  have hh (γ : Γ) : P.rsmul p (h γ) = P.lsmul γ p :=
    (torsorEquiv P p).apply_symm_apply _
  exact
    { toFun := h
      map_one' := by
        apply (torsor_bijective P p).injective
        rw [hh, P.rsmul_one, P.lsmul_one]
      map_mul' := fun γ δ => by
        apply (torsor_bijective P p).injective
        rw [hh, ← P.rsmul_mul, hh, ← P.comm, hh, P.lsmul_mul] }

private theorem holonomyAt_spec (P : FlatPrincipalBundle Γ G) (p : P.carrier) (γ : Γ) :
    P.rsmul p (holonomyAt P p γ) = P.lsmul γ p :=
  (torsorEquiv P p).apply_symm_apply _

private abbrev bundleOfHom (f : Γ →* G) : FlatPrincipalBundle Γ G where
  carrier := G
  nonempty := ⟨1⟩
  rsmul p g := p * g
  rsmul_one := mul_one
  rsmul_mul := mul_assoc
  rsmul_free_trans p q :=
    ⟨p⁻¹ * q, mul_inv_cancel_left p q, fun g hg => by rw [← hg]; simp⟩
  lsmul γ p := f γ * p
  lsmul_one p := by simp
  lsmul_mul γ δ p := by simp [mul_assoc]
  comm γ p g := (mul_assoc _ _ _).symm

private theorem bundleOfHom_rel {f k : Γ →* G} :
    (flatBundleSetoid Γ G).r (bundleOfHom f) (bundleOfHom k) ↔
      (conjSetoid Γ G).r f k := by
  constructor
  · rintro ⟨e, hr, hl⟩
    change G ≃ G at e
    let a : G := e 1
    have ha (γ : Γ) : a * f γ = k γ * a := by
      calc
        a * f γ = e (1 * f γ) := (hr (1 : G) (f γ)).symm
        _ = e (f γ * 1) := by rw [one_mul, mul_one]
        _ = k γ * a := hl γ (1 : G)
    refine ⟨a⁻¹, fun γ => ?_⟩
    calc
      f γ = a⁻¹ * (a * f γ) := by simp
      _ = a⁻¹ * (k γ * a) := by rw [ha]
      _ = a⁻¹ * k γ * (a⁻¹)⁻¹ := by simp [mul_assoc]
  · rintro ⟨a, ha⟩
    let e : G ≃ G := Equiv.mulLeft a⁻¹
    refine ⟨e, fun p g => ?_, fun γ p => ?_⟩
    · change a⁻¹ * ((p : G) * g) = (a⁻¹ * (p : G)) * g
      exact (mul_assoc _ _ _).symm
    · change a⁻¹ * (f γ * (p : G)) = k γ * (a⁻¹ * (p : G))
      rw [ha γ]
      simp [mul_assoc]

private theorem holonomy_classification :
    Nonempty (Quotient (flatBundleSetoid Γ G) ≃ Quotient (conjSetoid Γ G)) := by
  let F : Quotient (conjSetoid Γ G) → Quotient (flatBundleSetoid Γ G) :=
    Quotient.lift (fun f => Quotient.mk _ (bundleOfHom f))
      (fun _ _ h => Quotient.sound (bundleOfHom_rel.mpr h))
  have hF : Function.Bijective F := by
    constructor
    · intro q r
      refine Quotient.inductionOn₂ q r fun f k h => ?_
      apply Quotient.sound
      apply bundleOfHom_rel.mp
      exact Quotient.exact h
    · intro q
      refine Quotient.inductionOn q fun P => ?_
      let p := Classical.choice P.nonempty
      refine ⟨Quotient.mk _ (holonomyAt P p), Quotient.sound ?_⟩
      refine ⟨torsorEquiv P p, fun g h => ?_, fun γ g => ?_⟩
      · change P.rsmul p ((g : G) * h) = P.rsmul (P.rsmul p g) h
        exact (P.rsmul_mul p g h).symm
      · change P.rsmul p (holonomyAt P p γ * (g : G)) = P.lsmul γ (P.rsmul p g)
        rw [← P.rsmul_mul, holonomyAt_spec, P.comm]
  exact ⟨(Equiv.ofBijective F hF).symm⟩

end BundleHelpers

end OMA.S_mo_359256.Solution

open OMA.S_mo_359256 OMA.S_mo_359256.Solution in
theorem OMA.solution : type_of% @OMA.S_mo_359256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R T A V _ _ _ _ _ _ _ S s₀
    exact addForm_bijective S s₀
  · intro R T A V _ _ _ _ _ _ _ S
    refine ⟨integrable_iff_curvature S, ?_, integrable_pullback S⟩
    intro s₀ hs₀ P
    refine ⟨curvature_addForm S s₀ hs₀ P, ?_⟩
    rw [integrable_iff_curvature]
    simp only [curvature_addForm S s₀ hs₀ P]
  · intro R T V _ _ _ _ _ D
    exact trivial_classification D
  · intro Γ G _ _
    exact holonomy_classification
