import OMAStatements.S_mo_154092
import Mathlib

private abbrev HasSyz (R : Type) [CommRing R] (d : ℕ) (M₀ K : Type)
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup K] [Module R K] : Prop :=
  ∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module R (M i))
    (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i))
    (_ : ∀ i, Module.Projective R (P i))
    (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc),
    Nonempty (M 0 ≃ₗ[R] M₀) ∧ Nonempty (M (Fin.last d) ≃ₗ[R] K) ∧
    ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ)

private lemma schanuel (R M P₁ P₂ : Type) [CommRing R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] M) (f₂ : P₂ →ₗ[R] M)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁)) := by
  let Z : Submodule R (P₁ × P₂) := LinearMap.ker (f₁.coprod (-f₂))
  let π₁ : Z →ₗ[R] P₁ := (LinearMap.fst R P₁ P₂).comp Z.subtype
  let π₂ : Z →ₗ[R] P₂ := (LinearMap.snd R P₁ P₂).comp Z.subtype
  have hπ₁_surj : Function.Surjective π₁ := fun p₁ => by
    obtain ⟨p₂, hp₂⟩ := hf₂ (f₁ p₁)
    refine ⟨⟨(p₁, p₂), ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change f₁ p₁ + -(f₂ p₂) = 0
    rw [hp₂, add_neg_cancel]
  have hπ₂_surj : Function.Surjective π₂ := fun p₂ => by
    obtain ⟨p₁, hp₁⟩ := hf₁ (f₂ p₂)
    refine ⟨⟨(p₁, p₂), ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change f₁ p₁ + -(f₂ p₂) = 0
    rw [hp₁, add_neg_cancel]
  obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property π₁ LinearMap.id hπ₁_surj
  obtain ⟨s₂, hs₂⟩ := Module.projective_lifting_property π₂ LinearMap.id hπ₂_surj
  have hker₁ : ∀ k : LinearMap.ker f₂, ((0 : P₁), k.val) ∈ Z := fun k => by
    rw [LinearMap.mem_ker]
    change f₁ 0 + -(f₂ k.val) = 0
    rw [map_zero, LinearMap.mem_ker.mp k.property, neg_zero, add_zero]
  have hker₂ : ∀ k : LinearMap.ker f₁, (k.val, (0 : P₂)) ∈ Z := fun k => by
    rw [LinearMap.mem_ker]
    change f₁ k.val + -(f₂ 0) = 0
    rw [LinearMap.mem_ker.mp k.property, map_zero, neg_zero, add_zero]
  let e₁ : Z ≃ₗ[R] (LinearMap.ker f₂ × P₁) :=
    { toFun := fun z =>
        (⟨z.val.2 - (s₁ z.val.1).val.2, by
          have hz : f₁ z.val.1 + -(f₂ z.val.2) = 0 := z.property
          have hsz : f₁ (s₁ z.val.1).val.1 + -(f₂ (s₁ z.val.1).val.2) = 0 := (s₁ z.val.1).property
          have hs1eq : (s₁ z.val.1).val.1 = z.val.1 := LinearMap.congr_fun hs₁ z.val.1
          rw [hs1eq] at hsz
          rw [LinearMap.mem_ker, map_sub]
          have h1 : f₂ z.val.2 = f₁ z.val.1 := eq_of_sub_eq_zero (by
            have : f₁ z.val.1 = f₂ z.val.2 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hz)
            rw [this, sub_self])
          have h2 : f₂ (s₁ z.val.1).val.2 = f₁ z.val.1 := eq_of_sub_eq_zero (by
            have : f₁ z.val.1 = f₂ (s₁ z.val.1).val.2 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsz)
            rw [this, sub_self])
          rw [h1, h2, sub_self]⟩, z.val.1)
      invFun := fun ⟨k, p₁⟩ => ⟨((0 : P₁), k.val), hker₁ k⟩ + s₁ p₁
      left_inv := fun z => by
        apply Subtype.ext; apply Prod.ext
        · have hs1eq : (s₁ z.val.1).val.1 = z.val.1 := LinearMap.congr_fun hs₁ z.val.1
          change 0 + (s₁ z.val.1).val.1 = z.val.1
          rw [zero_add, hs1eq]
        · change (z.val.2 - (s₁ z.val.1).val.2) + (s₁ z.val.1).val.2 = z.val.2
          exact sub_add_cancel _ _
      right_inv := fun ⟨k, p₁⟩ => by
        have hs1eq : (s₁ p₁).val.1 = p₁ := LinearMap.congr_fun hs₁ p₁
        apply Prod.ext
        · apply Subtype.ext
          change (k.val + (s₁ p₁).val.2) - (s₁ (0 + (s₁ p₁).val.1)).val.2 = k.val
          rw [zero_add, hs1eq, add_sub_cancel_right]
        · change 0 + (s₁ p₁).val.1 = p₁
          rw [zero_add, hs1eq]
      map_add' := fun z1 z2 => by
        apply Prod.ext
        · apply Subtype.ext
          change (z1.val.2 + z2.val.2) - (s₁ (z1.val.1 + z2.val.1)).val.2 =
            (z1.val.2 - (s₁ z1.val.1).val.2) + (z2.val.2 - (s₁ z2.val.1).val.2)
          rw [map_add, Submodule.coe_add]
          change (z1.val.2 + z2.val.2) - ((s₁ z1.val.1).val.2 + (s₁ z2.val.1).val.2) = _
          abel
        · rfl
      map_smul' := fun r z => by
        apply Prod.ext
        · apply Subtype.ext
          change r • z.val.2 - (s₁ (r • z.val.1)).val.2 = r • (z.val.2 - (s₁ z.val.1).val.2)
          rw [map_smul, SetLike.val_smul]
          change r • z.val.2 - r • (s₁ z.val.1).val.2 = _
          rw [smul_sub]
        · rfl }
  let e₂ : (LinearMap.ker f₁ × P₂) ≃ₗ[R] Z :=
    { toFun := fun ⟨k, p₂⟩ => ⟨(k.val, (0 : P₂)), hker₂ k⟩ + s₂ p₂
      invFun := fun z =>
        (⟨z.val.1 - (s₂ z.val.2).val.1, by
          have hz : f₁ z.val.1 + -(f₂ z.val.2) = 0 := z.property
          have hsz : f₁ (s₂ z.val.2).val.1 + -(f₂ (s₂ z.val.2).val.2) = 0 := (s₂ z.val.2).property
          have hs2eq : (s₂ z.val.2).val.2 = z.val.2 := LinearMap.congr_fun hs₂ z.val.2
          rw [hs2eq] at hsz
          rw [LinearMap.mem_ker, map_sub]
          have h1 : f₁ z.val.1 = f₂ z.val.2 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hz)
          have h2 : f₁ (s₂ z.val.2).val.1 = f₂ z.val.2 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsz)
          rw [h1, h2, sub_self]⟩, z.val.2)
      left_inv := fun ⟨k, p₂⟩ => by
        have hs2eq : (s₂ p₂).val.2 = p₂ := LinearMap.congr_fun hs₂ p₂
        apply Prod.ext
        · apply Subtype.ext
          change (k.val + (s₂ p₂).val.1) - (s₂ (0 + (s₂ p₂).val.2)).val.1 = k.val
          rw [zero_add, hs2eq, add_sub_cancel_right]
        · change 0 + (s₂ p₂).val.2 = p₂
          rw [zero_add, hs2eq]
      right_inv := fun z => by
        apply Subtype.ext; apply Prod.ext
        · change (z.val.1 - (s₂ z.val.2).val.1) + (s₂ z.val.2).val.1 = z.val.1
          exact sub_add_cancel _ _
        · have hs2eq : (s₂ z.val.2).val.2 = z.val.2 := LinearMap.congr_fun hs₂ z.val.2
          change 0 + (s₂ z.val.2).val.2 = z.val.2
          rw [zero_add, hs2eq]
      map_add' := fun ⟨k1, p1⟩ ⟨k2, p2⟩ => by
        apply Subtype.ext; apply Prod.ext
        · change (k1.val + k2.val) + (s₂ (p1 + p2)).val.1 = (k1.val + (s₂ p1).val.1) + (k2.val + (s₂ p2).val.1)
          rw [map_add, Submodule.coe_add]
          change (k1.val + k2.val) + ((s₂ p1).val.1 + (s₂ p2).val.1) = _
          abel
        · change 0 + (s₂ (p1 + p2)).val.2 = (0 + (s₂ p1).val.2) + (0 + (s₂ p2).val.2)
          rw [map_add, Submodule.coe_add]
          change 0 + ((s₂ p1).val.2 + (s₂ p2).val.2) = _
          abel
      map_smul' := fun r ⟨k, p⟩ => by
        apply Subtype.ext; apply Prod.ext
        · change r • k.val + (s₂ (r • p)).val.1 = r • (k.val + (s₂ p).val.1)
          rw [map_smul, SetLike.val_smul]
          change r • k.val + r • (s₂ p).val.1 = _
          rw [smul_add]
        · change 0 + (s₂ (r • p)).val.2 = r • (0 + (s₂ p).val.2)
          rw [map_smul, SetLike.val_smul]
          change 0 + r • (s₂ p).val.2 = _
          simp }
  exact ⟨e₂.trans e₁⟩

private lemma hasSyz_congr_left {R : Type} [CommRing R] {d : ℕ} {M₀ M₀' K : Type}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₀'] [Module R M₀']
    [AddCommGroup K] [Module R K] (e : M₀ ≃ₗ[R] M₀') (h : HasSyz R d M₀ K) :
    HasSyz R d M₀' K := by
  obtain ⟨M, iAM, iMM, P, iAP, iMP, iPP, f, ⟨e0⟩, ⟨eL⟩, hstep⟩ := h
  exact ⟨M, iAM, iMM, P, iAP, iMP, iPP, f, ⟨e0.trans e⟩, ⟨eL⟩, hstep⟩

private lemma hasSyz_prod_proj {R : Type} [CommRing R] {d : ℕ} {M₀ K Q : Type}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup K] [Module R K]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (h : HasSyz R (d + 1) M₀ K) :
    HasSyz R (d + 1) (M₀ × Q) K := by
  obtain ⟨M, iAM, iMM, P, iAP, iMP, iPP, f, ⟨e0⟩, ⟨eL⟩, hstep⟩ := h
  letI : AddCommGroup (P 0) := iAP 0
  letI : Module R (P 0) := iMP 0
  letI : Module.Projective R (P 0) := iPP 0
  let M' : Fin (d + 2) → Type := Fin.cases (M₀ × Q) (fun j => M j.succ)
  let iAM' : ∀ i, AddCommGroup (M' i) :=
    Fin.cases (motive := fun i => AddCommGroup (M' i))
      (inferInstance : AddCommGroup (M₀ × Q)) (fun j => iAM j.succ)
  let iMM' : ∀ i, Module R (M' i) :=
    Fin.cases (motive := fun i => Module R (M' i))
      (inferInstance : Module R (M₀ × Q)) (fun j => iMM j.succ)
  let P' : Fin (d + 1) → Type := Fin.cases (P 0 × Q) (fun j => P j.succ)
  let iAP' : ∀ i, AddCommGroup (P' i) :=
    Fin.cases (motive := fun i => AddCommGroup (P' i))
      (inferInstance : AddCommGroup (P 0 × Q)) (fun j => iAP j.succ)
  let iMP' : ∀ i, Module R (P' i) :=
    Fin.cases (motive := fun i => Module R (P' i))
      (inferInstance : Module R (P 0 × Q)) (fun j => iMP j.succ)
  let iPP' : ∀ i, @Module.Projective R _ (P' i)
      (@AddCommGroup.toAddCommMonoid _ (iAP' i)) (iMP' i) :=
    Fin.cases (motive := fun i => @Module.Projective R _ (P' i)
        (@AddCommGroup.toAddCommMonoid _ (iAP' i)) (iMP' i))
      (inferInstance : Module.Projective R (P 0 × Q)) (fun j => iPP j.succ)
  let e0' : M (0 : Fin (d + 1)).castSucc ≃ₗ[R] M₀ := e0
  let f0 : (P 0 × Q) →ₗ[R] (M₀ × Q) := (e0'.toLinearMap.comp (f 0)).prodMap LinearMap.id
  let f' : ∀ i : Fin (d + 1), @LinearMap R R _ _ (RingHom.id R) (P' i) (M' i.castSucc)
      (@AddCommGroup.toAddCommMonoid _ (iAP' i))
      (@AddCommGroup.toAddCommMonoid _ (iAM' i.castSucc))
      (iMP' i) (iMM' i.castSucc) :=
    Fin.cases (motive := fun i : Fin (d + 1) =>
        @LinearMap R R _ _ (RingHom.id R) (P' i) (M' i.castSucc)
          (@AddCommGroup.toAddCommMonoid _ (iAP' i))
          (@AddCommGroup.toAddCommMonoid _ (iAM' i.castSucc))
          (iMP' i) (iMM' i.castSucc))
      f0 (fun j => f j.succ)
  refine ⟨M', iAM', iMM', P', iAP', iMP', iPP', f', ⟨LinearEquiv.refl R (M₀ × Q)⟩, ⟨eL⟩, ?_⟩
  intro i
  refine Fin.cases ?_ ?_ i
  · obtain ⟨hsurj0, ⟨ek0⟩⟩ := hstep 0
    constructor
    · rintro ⟨m, q⟩
      obtain ⟨p, hp⟩ := hsurj0 (e0'.symm m)
      refine ⟨(p, q), ?_⟩
      change (e0' (f 0 p), q) = (m, q)
      rw [hp, e0'.apply_symm_apply]
    · let eK : LinearMap.ker f0 ≃ₗ[R] LinearMap.ker (f 0) :=
        { toFun := fun ⟨⟨p, q⟩, hpq⟩ => ⟨p, by
            rw [LinearMap.mem_ker]
            have h1 : e0' (f 0 p) = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hpq)
            exact e0'.injective (h1.trans (map_zero e0').symm)⟩
          invFun := fun ⟨p, hp⟩ => ⟨(p, 0), by
            rw [LinearMap.mem_ker]
            apply Prod.ext
            · change e0' (f 0 p) = 0
              exact (congrArg e0' (LinearMap.mem_ker.mp hp)).trans (map_zero e0')
            · rfl⟩
          left_inv := fun ⟨⟨p, q⟩, hpq⟩ => by
            apply Subtype.ext
            change (p, (0 : Q)) = (p, q)
            exact Prod.ext rfl (congrArg Prod.snd (LinearMap.mem_ker.mp hpq)).symm
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨eK.trans ek0⟩
  · intro j
    exact hstep j.succ

private lemma gen_schanuel (R : Type) [CommRing R] (d : ℕ) :
    ∀ (M₀ K₁ K₂ : Type) [AddCommGroup M₀] [Module R M₀]
      [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂],
      HasSyz R d M₀ K₁ → HasSyz R d M₀ K₂ →
      ∃ (Q₁ Q₂ : Type) (_ : AddCommGroup Q₁) (_ : Module R Q₁) (_ : Module.Projective R Q₁)
        (_ : AddCommGroup Q₂) (_ : Module R Q₂) (_ : Module.Projective R Q₂),
        Nonempty ((K₁ × Q₁) ≃ₗ[R] (K₂ × Q₂)) := by
  induction d with
  | zero =>
    intro M₀ K₁ K₂ _ _ _ _ _ _ h1 h2
    obtain ⟨M1, _, _, _, _, _, _, _, ⟨e10⟩, ⟨e1L⟩, _⟩ := h1
    obtain ⟨M2, _, _, _, _, _, _, _, ⟨e20⟩, ⟨e2L⟩, _⟩ := h2
    refine ⟨PUnit, PUnit, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_⟩
    exact ⟨LinearEquiv.prodCongr (e1L.symm.trans (e10.trans (e20.symm.trans e2L)))
      (LinearEquiv.refl R PUnit)⟩
  | succ k ih =>
    intro M₀ K₁ K₂ _ _ _ _ _ _ h1 h2
    obtain ⟨M1, iAM1, iMM1, P1, iAP1, iMP1, iPP1, f1, ⟨e10⟩, ⟨e1L⟩, hstep1⟩ := h1
    obtain ⟨M2, iAM2, iMM2, P2, iAP2, iMP2, iPP2, f2, ⟨e20⟩, ⟨e2L⟩, hstep2⟩ := h2
    obtain ⟨hsurj1, ⟨ek1⟩⟩ := hstep1 0
    obtain ⟨hsurj2, ⟨ek2⟩⟩ := hstep2 0
    let e10' : M1 (0 : Fin (k + 1)).castSucc ≃ₗ[R] M₀ := e10
    let e20' : M2 (0 : Fin (k + 1)).castSucc ≃ₗ[R] M₀ := e20
    let g1 : P1 0 →ₗ[R] M₀ := e10'.toLinearMap.comp (f1 0)
    let g2 : P2 0 →ₗ[R] M₀ := e20'.toLinearMap.comp (f2 0)
    have hsg1 : Function.Surjective g1 := e10'.surjective.comp hsurj1
    have hsg2 : Function.Surjective g2 := e20'.surjective.comp hsurj2
    obtain ⟨eSch⟩ := schanuel R M₀ (P1 0) (P2 0) g1 g2 hsg1 hsg2
    have hekg1 : LinearMap.ker g1 ≃ₗ[R] LinearMap.ker (f1 0) :=
      { toFun := fun ⟨p, hp⟩ => ⟨p, by
          rw [LinearMap.mem_ker]
          exact e10'.injective ((LinearMap.mem_ker.mp hp).trans (map_zero e10').symm)⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, by
          rw [LinearMap.mem_ker]
          exact (congrArg e10' (LinearMap.mem_ker.mp hp)).trans (map_zero e10')⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hekg2 : LinearMap.ker g2 ≃ₗ[R] LinearMap.ker (f2 0) :=
      { toFun := fun ⟨p, hp⟩ => ⟨p, by
          rw [LinearMap.mem_ker]
          exact e20'.injective ((LinearMap.mem_ker.mp hp).trans (map_zero e20').symm)⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, by
          rw [LinearMap.mem_ker]
          exact (congrArg e20' (LinearMap.mem_ker.mp hp)).trans (map_zero e20')⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htail1 : HasSyz R k (M1 (0 : Fin (k + 1)).succ) K₁ :=
      ⟨fun i => M1 i.succ, fun i => iAM1 i.succ, fun i => iMM1 i.succ,
       fun i => P1 i.succ, fun i => iAP1 i.succ, fun i => iMP1 i.succ, fun i => iPP1 i.succ,
       fun i => f1 i.succ, ⟨LinearEquiv.refl R _⟩, ⟨e1L⟩, fun i => hstep1 i.succ⟩
    have htail2 : HasSyz R k (M2 (0 : Fin (k + 1)).succ) K₂ :=
      ⟨fun i => M2 i.succ, fun i => iAM2 i.succ, fun i => iMM2 i.succ,
       fun i => P2 i.succ, fun i => iAP2 i.succ, fun i => iMP2 i.succ, fun i => iPP2 i.succ,
       fun i => f2 i.succ, ⟨LinearEquiv.refl R _⟩, ⟨e2L⟩, fun i => hstep2 i.succ⟩
    cases k with
    | zero =>
      obtain ⟨_, _, _, _, _, _, _, _, ⟨ea0⟩, ⟨eaL⟩, _⟩ := htail1
      obtain ⟨_, _, _, _, _, _, _, _, ⟨eb0⟩, ⟨ebL⟩, _⟩ := htail2
      refine ⟨P2 0, P1 0, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, ?_⟩
      let eL : (K₁ × P2 0) ≃ₗ[R] (LinearMap.ker g1 × P2 0) :=
        LinearEquiv.prodCongr (eaL.symm.trans (ea0.trans (ek1.symm.trans hekg1.symm)))
          (LinearEquiv.refl R _)
      let eR : (LinearMap.ker g2 × P1 0) ≃ₗ[R] (K₂ × P1 0) :=
        LinearEquiv.prodCongr (hekg2.trans (ek2.trans (eb0.symm.trans ebL)))
          (LinearEquiv.refl R _)
      exact ⟨eL.trans (eSch.trans eR)⟩
    | succ k' =>
      have h1' : HasSyz R (k' + 1) (LinearMap.ker g1 × P2 0) K₁ :=
        hasSyz_prod_proj (hasSyz_congr_left (ek1.symm.trans hekg1.symm) htail1)
      have h2' : HasSyz R (k' + 1) (LinearMap.ker g2 × P1 0) K₂ :=
        hasSyz_prod_proj (hasSyz_congr_left (ek2.symm.trans hekg2.symm) htail2)
      have h1'' : HasSyz R (k' + 1) (LinearMap.ker g2 × P1 0) K₁ :=
        hasSyz_congr_left eSch h1'
      exact ih (LinearMap.ker g2 × P1 0) K₁ K₂ h1'' h2'

private lemma proj_of_proj_prod {R K Q : Type} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]
    [Module.Projective R (K × Q)] : Module.Projective R K :=
  Module.Projective.of_split (LinearMap.inl R K Q) (LinearMap.fst R K Q) (by ext; rfl)

theorem OMA.solution : type_of% @OMA.S_mo_154092.main := by
  have hpart1 : ∀ (R : Type) [CommRing R] (d : ℕ) (M₀ K₁ K₂ : Type)
      [AddCommGroup M₀] [Module R M₀] [AddCommGroup K₁] [Module R K₁]
      [AddCommGroup K₂] [Module R K₂],
      HasSyz R d M₀ K₁ → HasSyz R d M₀ K₂ → Module.Projective R K₂ →
      Module.Projective R K₁ := by
    intro R _ d M₀ K₁ K₂ _ _ _ _ _ _ h1 h2 hP2
    obtain ⟨Q₁, Q₂, _, _, _, _, _, _, ⟨e⟩⟩ := gen_schanuel R d M₀ K₁ K₂ h1 h2
    have : Module.Projective R (K₁ × Q₁) := Module.Projective.of_equiv e.symm
    exact proj_of_proj_prod (Q := Q₁)
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part 2: Local Noetherian finite syzygy kernel is finite free!
    intro R _ _ _ d M₀ K₁ K₂ _ _ hfinM _ _ _ _ h1 h2 hP2
    obtain ⟨M, iAM, iMM, P, iAP, iMP, iPP, iFP, f, ⟨e0⟩, ⟨eL⟩, hstep⟩ := h1
    have hP1 : Module.Projective R K₁ :=
      hpart1 R d M₀ K₁ K₂ ⟨M, iAM, iMM, P, iAP, iMP, iPP, f, ⟨e0⟩, ⟨eL⟩, hstep⟩ h2 hP2
    have hfinK : Module.Finite R K₁ := by
      have hfin_all : ∀ (j : ℕ) (hj : j < d + 1), Module.Finite R (M ⟨j, hj⟩) := by
        intro j
        induction j with
        | zero =>
          intro hj
          exact Module.Finite.equiv e0.symm
        | succ k ih =>
          intro hj
          obtain ⟨_, ⟨ek⟩⟩ := hstep ⟨k, by omega⟩
          have : Module.Finite R (P ⟨k, by omega⟩) := iFP ⟨k, by omega⟩
          have : Module.Finite R (LinearMap.ker (f ⟨k, by omega⟩)) := inferInstance
          exact Module.Finite.equiv ek
      have := hfin_all d (Nat.lt_succ_self d)
      exact Module.Finite.equiv eL
    have := hP1
    have := hfinK
    exact ⟨Module.free_of_flat_of_isLocalRing, hfinK⟩
  · -- Part 3: Singular ring DualNumber k (k[x]/(x^2)) counterexample
    intro k _
    let : Algebra (DualNumber k) k := (TrivSqZeroExt.fstHom k k k).toRingHom.toAlgebra
    have hsmul : ∀ (r : DualNumber k) (x : k), r • x = r.fst * x := fun _ _ => rfl
    let fstLin : DualNumber k →ₗ[DualNumber k] k :=
      { toFun := fun r => r.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun r s => by simp [hsmul] }
    have hfst_surj : Function.Surjective fstLin := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
    let kerEquiv : LinearMap.ker fstLin ≃ₗ[DualNumber k] k :=
      { toFun := fun r => r.val.snd
        invFun := fun x => ⟨TrivSqZeroExt.inr x, rfl⟩
        left_inv := fun ⟨r, hr⟩ => by
          apply Subtype.ext; apply TrivSqZeroExt.ext
          · exact hr.symm
          · rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r s => by
          have hs : s.val.fst = 0 := s.property
          change (r * s.val).snd = r.fst * s.val.snd
          simp [hs] }
    have hnot_proj : ¬ Module.Projective (DualNumber k) k := by
      intro hproj
      obtain ⟨s, hs⟩ := Module.projective_lifting_property fstLin LinearMap.id hfst_surj
      have h1 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
      have h0 : (DualNumber.eps : DualNumber k) • (1 : k) = 0 := by
        rw [hsmul, DualNumber.fst_eps, zero_mul]
      have hmul : (DualNumber.eps : DualNumber k) * s 1 = 0 := by
        have := congrArg s h0
        rw [map_smul, map_zero] at this
        exact this
      have hsnd := congrArg TrivSqZeroExt.snd hmul
      rw [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, h1] at hsnd
      simp at hsnd
    have hproj_self : Module.Projective (DualNumber k) (DualNumber k) :=
      Module.Projective.of_lifting_property' (fun {M N} _ _ _ _ f g hf => by
        obtain ⟨m, hm⟩ := hf (g 1)
        refine ⟨LinearMap.toSpanSingleton (DualNumber k) M m, ?_⟩
        ext; change f ((1 : DualNumber k) • m) = g 1
        rw [one_smul, hm])
    refine ⟨?_, hnot_proj, ?_⟩
    · intro d
      refine ⟨fun _ => k, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => DualNumber k, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => inferInstance, fun _ => inferInstance,
        fun _ => fstLin, ⟨LinearEquiv.refl _ _⟩, ⟨LinearEquiv.refl _ _⟩,
        fun _ => ⟨hfst_surj, ⟨kerEquiv⟩⟩⟩
    · rintro ⟨d, K, iAK, iMK, iPK, hres⟩
      have hself : HasSyz (DualNumber k) d k k :=
        ⟨fun _ => k, fun _ => inferInstance, fun _ => inferInstance,
         fun _ => DualNumber k, fun _ => inferInstance, fun _ => inferInstance,
         fun _ => hproj_self, fun _ => fstLin,
         ⟨LinearEquiv.refl _ _⟩, ⟨LinearEquiv.refl _ _⟩,
         fun _ => ⟨hfst_surj, ⟨kerEquiv⟩⟩⟩
      exact hnot_proj (hpart1 (DualNumber k) d k k K hself hres iPK)
