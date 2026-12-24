import OMAStatements.S_mo_270941
import Mathlib.Tactic.Group

namespace OMA.S_mo_270941.Proof

variable {G Γ A V : Type} [Group G] [Group Γ] [CommGroup A] [AddCommGroup V]
variable (D : ReductiveGaloisData G Γ A V)

private def frame (γ : Γ) (g : G) : MulAut G := MulAut.conj g * D.actG γ

private theorem frame_apply (γ : Γ) (g x : G) :
    frame D γ g x = g * D.actG γ x * g⁻¹ := rfl

private theorem frame_mul (γ δ : Γ) (g h x : G) :
    frame D (γ * δ) (g * D.actG γ h) x = frame D γ g (frame D δ h x) := by
  simp only [frame_apply, map_mul, MulAut.coe_mul, Function.comp_apply, map_inv, mul_inv_rev]
  group

private theorem good_mul {γ δ : Γ} {g h : G}
    (hg : IsConjPair D γ g) (hh : IsConjPair D δ h) :
    IsConjPair D (γ * δ) (g * D.actG γ h) := by
  constructor
  · intro x
    change x ∈ D.B ↔ frame D (γ * δ) (g * D.actG γ h) x ∈ D.B
    rw [frame_mul]
    exact (hh.1 x).trans (hg.1 _)
  · intro x
    change x ∈ D.T ↔ frame D (γ * δ) (g * D.actG γ h) x ∈ D.T
    rw [frame_mul]
    exact (hh.2 x).trans (hg.2 _)

private noncomputable def restrictT {γ : Γ} {g : G} (hg : IsConjPair D γ g) :
    MulAut D.T :=
  MulEquiv.ofBijective
    ({ toFun := fun t => ⟨frame D γ g t, (hg.2 t).mp t.2⟩
       map_one' := Subtype.ext (map_one (frame D γ g))
       map_mul' := fun x y => Subtype.ext (map_mul (frame D γ g) x.val y.val) } : D.T →* D.T)
    ⟨fun _ _ h => Subtype.ext ((frame D γ g).injective (congrArg Subtype.val h)),
      fun t => by
        obtain ⟨x, hx⟩ := (frame D γ g).surjective t.val
        exact ⟨⟨x, (hg.2 x).mpr (by
          change frame D γ g x ∈ D.T
          rw [hx]
          exact t.2)⟩, Subtype.ext hx⟩⟩

private theorem restrict_val {γ : Γ} {g : G} (hg : IsConjPair D γ g) (t : D.T) :
    (restrictT D hg t).val = frame D γ g t := rfl

private theorem restrict_eq {γ : Γ} {g h : G}
    (hg : IsConjPair D γ g) (hh : IsConjPair D γ h) :
    restrictT D hg = restrictT D hh := by
  have hc (x : G) : h * g⁻¹ * frame D γ g x * (h * g⁻¹)⁻¹ = frame D γ h x := by
    simp only [frame_apply]
    group
  have hmem : h * g⁻¹ ∈ D.T := by
    apply D.N_B_inter_N_T_eq_T
    · intro b
      obtain ⟨x, rfl⟩ := (frame D γ g).surjective b
      rw [hc]
      exact (hg.1 x).symm.trans (hh.1 x)
    · intro t
      obtain ⟨x, rfl⟩ := (frame D γ g).surjective t
      rw [hc]
      exact (hg.2 x).symm.trans (hh.2 x)
  apply MulEquiv.ext
  intro t
  apply Subtype.ext
  rw [restrict_val, restrict_val, ← hc]
  have he := congrArg Subtype.val (D.T_comm ⟨h * g⁻¹, hmem⟩ (restrictT D hg t))
  change (h * g⁻¹) * frame D γ g t = frame D γ g t * (h * g⁻¹) at he
  rw [he, mul_inv_cancel_right]

private noncomputable def chosen (γ : Γ) : G := (D.borel_torus_conj γ).choose

private theorem chosen_good (γ : Γ) : IsConjPair D γ (chosen D γ) :=
  (D.borel_torus_conj γ).choose_spec

private noncomputable def tor : Γ →* MulAut D.T where
  toFun γ := restrictT D (chosen_good D γ)
  map_one' := by
    have hg : IsConjPair D 1 1 := by
      constructor <;> intro x <;> simp [map_one]
    rw [restrict_eq D (chosen_good D 1) hg]
    exact MulEquiv.ext fun t => Subtype.ext (by simp [restrict_val, frame_apply])
  map_mul' γ δ := by
    rw [restrict_eq D (chosen_good D (γ * δ)) (good_mul D (chosen_good D γ) (chosen_good D δ))]
    exact MulEquiv.ext fun t => Subtype.ext (by
      change (restrictT D (good_mul D (chosen_good D γ) (chosen_good D δ)) t).val =
        (restrictT D (chosen_good D γ) (restrictT D (chosen_good D δ) t)).val
      simp only [restrict_val, frame_mul])

private theorem tor_apply {γ : Γ} {g : G} (hg : IsConjPair D γ g) (t : D.T) :
    tor D γ t = ⟨frame D γ g t, (hg.2 t).mp t.2⟩ := by
  change restrictT D (chosen_good D γ) t = _
  rw [restrict_eq D (chosen_good D γ) hg]
  rfl

section Transport

variable {X Y : Type} [Group X] [Group Y]

private def move (e : MulAut X) (f : MulAut Y) (u : X →* Y) : X →* Y :=
  f.toMonoidHom.comp (u.comp (e⁻¹).toMonoidHom)

private theorem move_apply (e : MulAut X) (f : MulAut Y) (u : X →* Y) (x : X) :
    move e f u x = f (u (e⁻¹ x)) := rfl

private theorem move_one (u : X →* Y) : move 1 1 u = u :=
  MonoidHom.ext fun _ => rfl

private theorem move_mul (e e' : MulAut X) (f f' : MulAut Y) (u : X →* Y) :
    move (e * e') (f * f') u = move e f (move e' f' u) := by
  ext x
  simp only [move_apply, mul_inv_rev, MulAut.coe_mul, Function.comp_apply]

private def moveEquiv (e : MulAut X) (f : MulAut Y) : (X →* Y) ≃ (X →* Y) where
  toFun := move e f
  invFun := move e⁻¹ f⁻¹
  left_inv u := by rw [← move_mul, inv_mul_cancel, inv_mul_cancel, move_one]
  right_inv u := by rw [← move_mul, mul_inv_cancel, mul_inv_cancel, move_one]

end Transport

private def charAut (e : MulAut D.T) (f : MulAut A) : MulAut (CharGroup D) where
  toEquiv := moveEquiv e f
  map_mul' u v := MonoidHom.ext fun t => map_mul f (u (e⁻¹ t)) (v (e⁻¹ t))

private theorem cochar_ext {u v : CocharGroup D} (h : ∀ a, u.toHom a = v.toHom a) :
    u = v := by
  cases u with
  | mk u =>
    cases v with
    | mk v => exact congrArg CocharGroup.mk (MonoidHom.ext h)

private def cocharAut (e : MulAut A) (f : MulAut D.T) : MulAut (CocharGroup D) where
  toFun u := ⟨move e f u.toHom⟩
  invFun u := ⟨move e⁻¹ f⁻¹ u.toHom⟩
  left_inv u := by
    change CocharGroup.mk (move e⁻¹ f⁻¹ (move e f u.toHom)) = u
    rw [← move_mul, inv_mul_cancel, inv_mul_cancel, move_one]
  right_inv u := by
    change CocharGroup.mk (move e f (move e⁻¹ f⁻¹ u.toHom)) = u
    rw [← move_mul, mul_inv_cancel, mul_inv_cancel, move_one]
  map_mul' u v := cochar_ext D fun a => map_mul f (u.toHom (e⁻¹ a)) (v.toHom (e⁻¹ a))

private noncomputable def nu : Γ →* MulAut (CharGroup D) where
  toFun γ := charAut D (tor D γ) (D.actA γ)
  map_one' := by
    change charAut D (tor D 1) (D.actA 1) = 1
    rw [map_one, map_one]
    exact MulEquiv.ext move_one
  map_mul' γ δ := by
    rw [map_mul, map_mul]
    exact MulEquiv.ext fun u => move_mul _ _ _ _ u

private noncomputable def dual : Γ →* MulAut (CocharGroup D) where
  toFun γ := cocharAut D (D.actA γ) (tor D γ)
  map_one' := by
    change cocharAut D (D.actA 1) (tor D 1) = 1
    rw [map_one, map_one]
    exact MulEquiv.ext fun u => congrArg CocharGroup.mk (move_one u.toHom)
  map_mul' γ δ := by
    rw [map_mul, map_mul]
    exact MulEquiv.ext fun u => congrArg CocharGroup.mk (move_mul _ _ _ _ u.toHom)

private theorem nu_apply (γ : Γ) (u : CharGroup D) (t : D.T) :
    nu D γ u t = D.actA γ (u (tor D γ⁻¹ t)) := by
  change D.actA γ (u ((tor D γ)⁻¹ t)) = _
  rw [map_inv]

private theorem dual_apply (γ : Γ) (u : CocharGroup D) (a : A) :
    (dual D γ u).toHom a = tor D γ (u.toHom ((D.actA γ)⁻¹ a)) := rfl

private theorem mu_apply (γ : Γ) (u : CharGroup D) (t : D.T) :
    nu D γ⁻¹ u t = (D.actA γ)⁻¹ (u (tor D γ t)) := by
  rw [nu_apply, inv_inv, map_inv]

private theorem undo {M : Type} [Mul M] (f : Γ →* MulAut M) (γ : Γ) (x : M) :
    f γ⁻¹ (f γ x) = x := by
  rw [map_inv]
  exact (f γ).symm_apply_apply x

private theorem invariant {M : Type} [Mul M] (f : Γ →* MulAut M) (P : M → Prop)
    (forward : ∀ γ x, P x → P (f γ x)) (γ : Γ) (x : M) : P (f γ x) ↔ P x := by
  refine ⟨fun h => ?_, forward γ x⟩
  simpa only [undo] using forward γ⁻¹ (f γ x) h

private theorem pair_invariant (γ : Γ) (χ : CharGroup D) (u : CocharGroup D) (n : ℤ) :
    HasPairing D (nu D γ χ) (dual D γ u) n ↔ HasPairing D χ u n := by
  have he (a : A) :
      nu D γ χ ((dual D γ u).toHom (D.actA γ a)) = D.actA γ (χ (u.toHom a)) := by
    rw [dual_apply, nu_apply]
    have ha : (D.actA γ)⁻¹ (D.actA γ a) = a := (D.actA γ).symm_apply_apply a
    rw [ha, undo]
  constructor
  · intro h a
    apply (D.actA γ).injective
    rw [map_zpow, ← he]
    exact h _
  · intro h a
    obtain ⟨b, rfl⟩ := (D.actA γ).surjective a
    rw [he, h b, map_zpow]

private theorem weight_move (γ : Γ) (g : G) (hg : IsConjPair D γ g)
    (χ : CharGroup D) (v : V) (hv : IsWeightVec D χ v) :
    IsWeightVec D (nu D γ χ) (D.ad g (D.actV γ v)) := by
  intro t
  obtain ⟨x, rfl⟩ := (tor D γ).surjective t
  have he : (tor D γ x).val * g = g * D.actG γ x.val := by
    rw [tor_apply D hg]
    change (g * D.actG γ x.val * g⁻¹) * g = _
    group
  calc
    D.ad (tor D γ x).val (D.ad g (D.actV γ v)) =
        D.ad g (D.actV γ (D.ad x.val v)) := by
          rw [← D.ad_mul, D.actV_ad, ← D.ad_mul, he]
    _ = D.smulV (D.actA γ (χ x)) (D.ad g (D.actV γ v)) := by
      rw [hv x, D.actV_smul, D.ad_smul]
    _ = _ := by rw [nu_apply, undo]

private theorem nonzero_move (γ : Γ) (g : G) {v : V} (hv : v ≠ 0) :
    D.ad g (D.actV γ v) ≠ 0 := by
  intro h
  apply hv
  apply (D.actV γ).injective
  apply (D.ad g).injective
  simpa only [map_zero] using h

private theorem root_forward (γ : Γ) (χ : CharGroup D) (h : IsRoot D χ) :
    IsRoot D (nu D γ χ) := by
  obtain ⟨hne, v, hv, hw⟩ := h
  refine ⟨fun e => hne ((nu D γ).injective (e.trans (map_one (nu D γ)).symm)), ?_⟩
  obtain ⟨g, hg⟩ := D.borel_torus_conj γ
  exact ⟨_, nonzero_move D γ g hv, weight_move D γ g hg χ v hw⟩

private theorem pos_forward (γ : Γ) (χ : CharGroup D) (h : IsPosRoot D χ) :
    IsPosRoot D (nu D γ χ) := by
  obtain ⟨hr, v, hv, hb, hw⟩ := h
  obtain ⟨g, hg⟩ := D.borel_torus_conj γ
  exact ⟨root_forward D γ χ hr, _, nonzero_move D γ g hv,
    (D.VB_preserved γ g hg.1 v).mp hb, weight_move D γ g hg χ v hw⟩

private theorem simple_forward (γ : Γ) (χ : CharGroup D) (h : IsSimpleRoot D χ) :
    IsSimpleRoot D (nu D γ χ) := by
  refine ⟨pos_forward D γ χ h.1, ?_⟩
  intro β δ hb hd he
  obtain ⟨b, rfl⟩ := (nu D γ).surjective β
  obtain ⟨d, rfl⟩ := (nu D γ).surjective δ
  exact h.2 b d ((invariant (nu D) _ (pos_forward D) γ b).mp hb)
    ((invariant (nu D) _ (pos_forward D) γ d).mp hd)
    ((nu D γ).injective (he.trans (map_mul (nu D γ) b d).symm))

private theorem coroot_forward (γ : Γ) (α : CharGroup D) (u : CocharGroup D)
    (h : IsCorootOf D α u) : IsCorootOf D (nu D γ α) (dual D γ u) := by
  refine ⟨root_forward D γ α h.1, (pair_invariant D γ α u 2).mpr h.2.1, ?_⟩
  intro β hb n hn
  obtain ⟨b, rfl⟩ := (nu D γ).surjective β
  have hr := h.2.2 b ((invariant (nu D) _ (root_forward D) γ b).mp hb) n
    ((pair_invariant D γ b u n).mp hn)
  simpa only [map_mul, map_zpow] using root_forward D γ _ hr

private theorem coroot_invariant (γ : Γ) (α : CharGroup D) (u : CocharGroup D) :
    IsCorootOf D α u ↔ IsCorootOf D (nu D γ α) (dual D γ u) := by
  refine ⟨coroot_forward D γ α u, fun h => ?_⟩
  simpa only [undo] using coroot_forward D γ⁻¹ _ _ h

private theorem simple_coroot_forward (γ : Γ) (u : CocharGroup D)
    (h : IsSimpleCoroot D u) : IsSimpleCoroot D (dual D γ u) := by
  obtain ⟨α, hs, hc⟩ := h
  exact ⟨nu D γ α, simple_forward D γ α hs, coroot_forward D γ α u hc⟩

end OMA.S_mo_270941.Proof

open OMA.S_mo_270941 OMA.S_mo_270941.Proof

theorem OMA.solution : type_of% @OMA.S_mo_270941.main := by
  intro G Γ A V _ _ _ _ D
  refine ⟨fun γ => nu D γ⁻¹, nu D, dual D, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro γ g hg χ t
      simp only [mu_apply, tor_apply D hg, frame_apply]
    · intro γ g hg χ t
      simp only [nu_apply, tor_apply D hg, frame_apply]
    · intro γ g hg u a
      simp only [dual_apply, tor_apply D hg, frame_apply]
    · intro μ' h
      funext γ
      apply MulEquiv.ext
      intro χ
      apply MonoidHom.ext
      intro t
      obtain ⟨g, hg⟩ := D.borel_torus_conj γ
      rw [h γ g hg χ t, mu_apply, tor_apply D hg]
      rfl
  · refine ⟨⟨by simp only [inv_one, map_one], ?_⟩, ?_, ?_, pair_invariant D⟩
    · intro γ₁ γ₂
      simp only [mul_inv_rev, map_mul]
    · intro γ
      exact ⟨by simp only [inv_inv], by simp only [map_inv, inv_inv]⟩
    · intro γ χ u n
      have h := pair_invariant D γ (nu D γ⁻¹ χ) u n
      have he : nu D γ (nu D γ⁻¹ χ) = χ := by
        simpa only [inv_inv] using undo (nu D) γ⁻¹ χ
      rw [he] at h
      exact h.symm
  · intro γ
    refine ⟨invariant (nu D) _ (root_forward D) γ⁻¹,
      invariant (nu D) _ (root_forward D) γ,
      invariant (nu D) _ (pos_forward D) γ⁻¹,
      invariant (nu D) _ (pos_forward D) γ,
      invariant (nu D) _ (simple_forward D) γ⁻¹,
      invariant (nu D) _ (simple_forward D) γ,
      coroot_invariant D γ, ?_,
      invariant (dual D) _ (simple_coroot_forward D) γ⟩
    intro α u
    simpa only [map_inv] using coroot_invariant D γ⁻¹ α u
