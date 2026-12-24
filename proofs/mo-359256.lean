import OMAStatements.S_mo_359256

open OMA.S_mo_359256

namespace OMA.P_mo_359256

section
variable {R T A V : Type*} [CommRing R]
  [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
  [LieRing V] [LieAlgebra R V] (S : AtiyahSequence R T A V)

theorem ibij (s : Connection S) : Function.Bijective (addForm S s) := by
  classical
  constructor
  · intro P Q h
    ext x
    apply S.ι_injective
    exact add_left_cancel (congrArg (fun t : Connection S => t.1 x) h)
  · intro t
    have hex (x : T) : ∃ v, S.ι v = t.1 x - s.1 x :=
      (S.exact _).mp (by rw [map_sub, t.2, s.2, sub_self])
    let w (x : T) := Classical.choose (hex x)
    have hv (x : T) : S.ι (w x) = t.1 x - s.1 x := Classical.choose_spec (hex x)
    let P : T →ₗ[R] V :=
      { toFun := w
        map_add' := fun x y => S.ι_injective (by
          change S.ι (w (x + y)) = S.ι (w x + w y)
          simp only [map_add, hv]
          abel)
        map_smul' := fun r x => S.ι_injective (by
          change S.ι (w (r • x)) = S.ι.toLinearMap (r • w x)
          rw [map_smul]
          change S.ι (w (r • x)) = r • S.ι (w x)
          simp only [hv, map_smul, smul_sub]) }
    refine ⟨P, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    change s.1 x + S.ι (w x) = t.1 x
    rw [hv]
    abel

theorem icurv (s : Connection S) (x y : T) :
    S.ι (curvature S s x y) = ⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆ := by
  exact Classical.choose_spec ((S.exact (⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆)).mp (by
    rw [map_sub, S.π.map_lie, s.2 x, s.2 y, s.2 ⁅x, y⁆, sub_self]))

theorem ideriv (s : Connection S) (x : T) (v : V) :
    S.ι (covariantDeriv S s x v) = ⁅s.1 x, S.ι v⁆ := by
  exact Classical.choose_spec ((S.exact ⁅s.1 x, S.ι v⁆).mp (by
    have h0 := (S.exact (S.ι v)).mpr ⟨v, rfl⟩
    rw [S.π.map_lie, h0, lie_zero]))

theorem iflat (s : Connection S) :
    IsIntegrable S s ↔ ∀ x y : T, curvature S s x y = 0 := by
  constructor
  · intro h x y
    apply S.ι_injective
    rw [icurv, map_zero, h x y, sub_self]
  · intro h x y
    have he := icurv S s x y
    rw [h, map_zero] at he
    exact sub_eq_zero.mp he.symm

theorem ishift (s : Connection S) (h : IsIntegrable S s) (P : T →ₗ[R] V) (x y : T) :
    curvature S (addForm S s P) x y =
      covariantDeriv S s x (P y) - covariantDeriv S s y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ := by
  apply S.ι_injective
  rw [icurv, map_add, map_sub, map_sub, ideriv, ideriv, S.ι.map_lie]
  change ⁅s.1 x + S.ι (P x), s.1 y + S.ι (P y)⁆ -
    (s.1 ⁅x, y⁆ + S.ι (P ⁅x, y⁆)) = _
  simp only [add_lie, lie_add, h x y]
  rw [← lie_skew (S.ι (P x)) (s.1 y)]
  abel

theorem igauge (φ : GaugeAut S) (s : Connection S) :
    IsIntegrable S (pullbackConnection φ s) ↔ IsIntegrable S s := by
  change (∀ x y : T, ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ =
    φ.toEquiv.symm (s.1 ⁅x, y⁆)) ↔ _
  simp only [← LieEquiv.map_lie]
  exact ⟨fun h x y => φ.toEquiv.symm.injective (h x y),
    fun h x y => congrArg φ.toEquiv.symm (h x y)⟩
end

section
variable {Γ G : Type*} [Group Γ] [Group G]

abbrev model (f : Γ →* G) : FlatPrincipalBundle Γ G where
  carrier := G
  nonempty := ⟨1⟩
  rsmul := (· * ·)
  rsmul_one := mul_one
  rsmul_mul := fun p g h => mul_assoc p g h
  rsmul_free_trans := fun p q =>
    ⟨p⁻¹ * q, by simp [← mul_assoc], fun y hy => by rw [← hy, inv_mul_cancel_left]⟩
  lsmul := fun γ p => f γ * p
  lsmul_one := fun p => by simp
  lsmul_mul := fun γ δ p => by rw [map_mul, mul_assoc]
  comm := fun γ p g => (mul_assoc _ _ _).symm

theorem model_rel (f g : Γ →* G) :
    (flatBundleSetoid Γ G).r (model f) (model g) ↔ (conjSetoid Γ G).r f g := by
  constructor
  · rintro ⟨e, hr, hl⟩
    refine ⟨(e 1 : G)⁻¹, fun γ => ?_⟩
    have h := (hr 1 (f γ)).symm.trans (by simpa [model] using hl γ 1)
    change e 1 * f γ = g γ * e 1 at h
    rw [inv_inv, mul_assoc, ← h, inv_mul_cancel_left]
  · rintro ⟨a, ha⟩
    refine ⟨⟨(a⁻¹ * ·), (a * ·), fun x => mul_inv_cancel_left a x,
      fun x => inv_mul_cancel_left a x⟩, fun p b => (mul_assoc _ _ _).symm, fun γ p => ?_⟩
    change a⁻¹ * (f γ * p) = g γ * (a⁻¹ * p)
    rw [ha γ]
    simp [mul_assoc]

theorem model_exists (P : FlatPrincipalBundle Γ G) :
    ∃ f : Γ →* G, (flatBundleSetoid Γ G).r (model f) P := by
  classical
  let p := Classical.choice P.nonempty
  let e : G ≃ P.carrier := Equiv.ofBijective (P.rsmul p) ⟨fun a b h =>
    let hex := P.rsmul_free_trans p (P.rsmul p b)
    ((Classical.choose_spec hex).2 a h).trans (((Classical.choose_spec hex).2 b rfl).symm),
    fun q => (P.rsmul_free_trans p q).exists⟩
  have he (g : G) : e g = P.rsmul p g := rfl
  let f : Γ →* G :=
    { toFun := fun γ => e.symm (P.lsmul γ p)
      map_one' := e.injective (by rw [e.apply_symm_apply, P.lsmul_one, he, P.rsmul_one])
      map_mul' := fun γ δ => e.injective (by
        have hs (a : Γ) : P.rsmul p (e.symm (P.lsmul a p)) = P.lsmul a p :=
          e.apply_symm_apply _
        rw [e.apply_symm_apply, P.lsmul_mul, he, ← P.rsmul_mul, hs, ← P.comm, hs]) }
  refine ⟨f, e, fun g h => (P.rsmul_mul p g h).symm, fun γ g => ?_⟩
  change P.rsmul p (f γ * g) = P.lsmul γ (P.rsmul p g)
  rw [P.comm, ← P.rsmul_mul]
  exact congrArg (fun q => P.rsmul q g) (e.apply_symm_apply _)
end
end OMA.P_mo_359256

open OMA.P_mo_359256

theorem OMA.solution : type_of% @OMA.S_mo_359256.main := by
  classical
  refine ⟨@ibij, ?_, ?_, ?_⟩
  · intro R T A V _ _ _ _ _ _ _ S
    refine ⟨iflat S, fun s h P => ⟨ishift S s h P, ?_⟩, igauge S⟩
    simp only [iflat, ishift S s h]
  · intro R T V _ _ _ _ _ D
    let s : Connection (trivialAtiyahSequence D) :=
      ⟨{ toFun := fun x => (x, 0)
         map_add' := fun _ _ => Prod.ext rfl (zero_add 0).symm
         map_smul' := fun r _ => Prod.ext rfl (smul_zero r).symm }, fun _ => rfl⟩
    let e := Equiv.ofBijective _ (ibij _ s)
    have he (P : T →ₗ[R] V) (x : T) : (e P).1 x = ((x, P x) : TrivialAtiyah D) := by
      change (x + 0, 0 + P x) = (x, P x)
      simp
    refine ⟨e, fun P => ⟨he P, ?_⟩⟩
    simp only [IsIntegrable, he]
    change (∀ x y : T, ((⁅x, y⁆, D.act x (P y) - D.act y (P x) + ⁅P x, P y⁆) : T × V) =
      (⁅x, y⁆, P ⁅x, y⁆)) ↔ _
    simp only [Prod.mk.injEq, true_and]
    exact forall_congr' fun x => forall_congr' fun y => by
      rw [← add_sub_right_comm (D.act x (P y) - D.act y (P x)) ⁅P x, P y⁆ (P ⁅x, y⁆), sub_eq_zero]
  · intro Γ G _ _
    let F := Quotient.map (model (Γ := Γ) (G := G)) (fun f g => (model_rel f g).mpr)
    refine ⟨(Equiv.ofBijective F ⟨?_, ?_⟩).symm⟩
    · intro a b
      induction a using Quotient.inductionOn with | h f =>
      induction b using Quotient.inductionOn with | h g =>
      intro h
      exact Quotient.sound ((model_rel f g).mp (Quotient.exact h))
    · intro a
      induction a using Quotient.inductionOn with | h P =>
      obtain ⟨f, hf⟩ := model_exists P
      exact ⟨Quotient.mk _ f, Quotient.sound hf⟩
