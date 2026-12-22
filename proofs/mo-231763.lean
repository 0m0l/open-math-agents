import OMAStatements.S_mo_231763

open OMA.S_mo_231763

namespace OMA_mo_231763

/-! ## Section 0: Basic AbGroup, Mod, and KVec Helpers -/

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg a

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h1 := A.zero_add (A.neg A.zero)
  have h2 := ab_add_right_neg A A.zero
  exact h1.symm.trans h2

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [ab_add_right_neg]
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a),
      ab_add_right_neg, A.add_zero, ab_add_right_neg]

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  apply ab_add_left_cancel A (a := A.neg a)
  rw [ab_add_right_neg, A.add_left_neg]

private theorem ab_hom_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := f.map_zero

private theorem mod_act_zero {A : Ring} (M : Mod A) (r : A.Carrier) :
    M.act r M.zero = M.zero :=
  ((ModHom.zero M M).map_act r M.zero).symm

private theorem mod_zero_act {A : Ring} (M : Mod A) (m : M.Carrier) :
    M.act A.zero m = M.zero := by
  have h1 : M.act A.zero m = M.add (M.act A.zero m) (M.act A.zero m) := by
    rw [← M.add_act, A.zero_add]
  apply ab_add_left_cancel M.toAbGroup (a := M.act A.zero m)
  rw [M.add_zero]; exact h1.symm

private theorem mod_neg_act {A : Ring} (M : Mod A) (r : A.Carrier) (m : M.Carrier) :
    M.act (A.neg r) m = M.neg (M.act r m) := by
  apply ab_add_left_cancel M.toAbGroup (a := M.act r m)
  rw [← M.add_act, ab_add_right_neg, mod_zero_act, ab_add_right_neg]

private theorem mod_act_neg {A : Ring} (M : Mod A) (r : A.Carrier) (m : M.Carrier) :
    M.act r (M.neg m) = M.neg (M.act r m) := by
  apply ab_add_left_cancel M.toAbGroup (a := M.act r m)
  rw [← M.act_add, ab_add_right_neg, mod_act_zero, ab_add_right_neg]

private theorem kvec_smul_zero {K : KField} (V : KVec K) (c : K.Carrier) :
    V.smul c V.zero = V.zero := by
  have h1 : V.smul c V.zero = V.add (V.smul c V.zero) (V.smul c V.zero) := by
    rw [← V.smul_add, V.zero_add]
  apply ab_add_left_cancel V.toAbGroup (a := V.smul c V.zero)
  rw [V.add_zero]; exact h1.symm

private theorem kvec_zero_smul {K : KField} (V : KVec K) (v : V.Carrier) :
    V.smul K.zero v = V.zero := by
  have h1 : V.smul K.zero v = V.add (V.smul K.zero v) (V.smul K.zero v) := by
    rw [← V.add_smul, K.zero_add]
  apply ab_add_left_cancel V.toAbGroup (a := V.smul K.zero v)
  rw [V.add_zero]; exact h1.symm

private theorem kvec_neg_smul {K : KField} (V : KVec K) (c : K.Carrier) (v : V.Carrier) :
    V.smul (K.neg c) v = V.neg (V.smul c v) := by
  apply ab_add_left_cancel V.toAbGroup (a := V.smul c v)
  rw [← V.add_smul, ab_add_right_neg, kvec_zero_smul, ab_add_right_neg]

private theorem kvec_smul_neg {K : KField} (V : KVec K) (c : K.Carrier) (v : V.Carrier) :
    V.smul c (V.neg v) = V.neg (V.smul c v) := by
  apply ab_add_left_cancel V.toAbGroup (a := V.smul c v)
  rw [← V.smul_add, ab_add_right_neg, kvec_smul_zero, ab_add_right_neg]

private theorem modHom_ext {A : Ring} {M N : Mod A} {f g : ModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk fa fma =>
  cases g with | mk ga gma =>
  cases fa with | mk ff fz fa' fn =>
  cases ga with | mk gf gz ga' gn =>
  have hf : ff = gf := funext h
  subst hf; rfl

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk ff fz fa fn =>
  cases g with | mk gf gz ga gn =>
  have hf : ff = gf := funext h
  subst hf; rfl

private theorem kTensorPure_zero_left {K : KField} (V W : KVec K) (w : W.Carrier) :
    kTensorPure V.zero w = (KTensorAb K V W).zero := by
  let U := KTensorAb K V W
  have h1 : kTensorPure V.zero w = U.add (kTensorPure V.zero w) (kTensorPure V.zero w) := by
    have hr := Quot.sound (AbCong.rel (KBilinRel.add_left V.zero V.zero w))
    rw [V.zero_add] at hr; exact hr
  apply ab_add_left_cancel U (a := kTensorPure V.zero w)
  rw [U.add_zero]; exact h1.symm

private theorem kTensorPure_zero_right {K : KField} (V W : KVec K) (v : V.Carrier) :
    kTensorPure v W.zero = (KTensorAb K V W).zero := by
  let U := KTensorAb K V W
  have h1 : kTensorPure v W.zero = U.add (kTensorPure v W.zero) (kTensorPure v W.zero) := by
    have hr := Quot.sound (AbCong.rel (KBilinRel.add_right v W.zero W.zero))
    rw [W.zero_add] at hr; exact hr
  apply ab_add_left_cancel U (a := kTensorPure v W.zero)
  rw [U.add_zero]; exact h1.symm

/-! ## Section 1: Part 1 & Part 2 — StableCat, TStructure, FunLe0 -/

private theorem part1_leNeg1_iff (C : StableCat) (t : TStructure C) (Y : C.Obj) :
    t.leNeg1 Y ↔ ∀ X, t.ge0 X → ∀ f : C.Hom X Y, f = C.zero X Y := by
  constructor
  · intro hY X hX f; exact t.orth X Y hX hY f
  · intro hY
    rcases t.trunc Y with ⟨t₀, f₀, u, v, w, ht₀, hf₀, hdist⟩
    have hu : u = C.zero t₀ Y := hY t₀ ht₀ u
    have hcomp : C.comp (C.id Y) u = C.zero t₀ Y := by rw [hu, C.comp_zero_right]
    rcases C.hom_contra_exact hdist (C.id Y) hcomp with ⟨r, hr⟩
    have hret : IsCatRetract C (C.shift Y) (C.shift f₀) :=
      ⟨C.shiftMap v, C.shiftMap r, by rw [← C.shiftMap_comp, hr, C.shiftMap_id]⟩
    exact t.le0_retract (C.shift Y) (C.shift f₀) hret hf₀

private theorem part1_ge0_iff (C : StableCat) (t : TStructure C) (X : C.Obj) :
    t.ge0 X ↔ ∀ Y, t.leNeg1 Y → ∀ f : C.Hom X Y, f = C.zero X Y := by
  constructor
  · intro hX Y hY f; exact t.orth X Y hX hY f
  · intro hX
    rcases t.trunc X with ⟨t₀, f₀, u, v, w, ht₀, hf₀, hdist⟩
    have hv : v = C.zero X f₀ := hX f₀ hf₀ v
    have hcomp : C.comp v (C.id X) = C.zero X f₀ := by rw [hv, C.comp_zero_left]
    rcases C.hom_cov_exact hdist (C.id X) hcomp with ⟨s, hs⟩
    exact t.ge0_retract X t₀ ⟨s, u, hs⟩ ht₀

private theorem part1_unique (C : StableCat) (t t' : TStructure C)
    (hge : ∀ X, t.ge0 X ↔ t'.ge0 X) (Y : C.Obj) : t.le0 Y ↔ t'.le0 Y := by
  have hsh : C.shift (C.shiftInv Y) = Y := C.shift_inv Y
  rw [← hsh]
  change t.leNeg1 (C.shiftInv Y) ↔ t'.leNeg1 (C.shiftInv Y)
  rw [part1_leNeg1_iff C t, part1_leNeg1_iff C t']
  constructor
  · intro h X hX f; exact h X ((hge X).mpr hX) f
  · intro h X hX f; exact h X ((hge X).mp hX) f

private theorem part2_main (C D : StableCat) (tC : TStructure C) (tD : TStructure D) :
    (∀ F : ExactContraFunctor C D, FunLe0 tC tD F →
      ∀ X, tC.ge0 X → tD.le0 (D.shiftInv (F.obj X))) ∧
    (∀ (F₁ F F₂ : ExactContraFunctor C D),
      FunLe0 tC tD F₁ → FunLe0 tC tD F₂ →
      (∀ X, ∃ u v w, D.DistTriangle (F₁.obj X) (F.obj X) (F₂.obj X) u v w) →
      FunLe0 tC tD F) ∧
    (∀ (F : ExactContraFunctor C D), FunLe0 tC tD F →
      ∀ (X : C.Obj) (Y : D.Obj), tC.ge0 X → tD.ge0 Y →
      ∀ f : D.Hom (D.shift Y) (F.obj X), f = D.zero (D.shift Y) (F.obj X)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF X hX; exact tD.le0_shiftInv (F.obj X) (hF X hX)
  · intro F₁ F F₂ hF₁ hF₂ htri X hX
    rw [← D.shift_inv (F.obj X)]
    change tD.leNeg1 (D.shiftInv (F.obj X))
    rw [part1_leNeg1_iff D tD]
    intro W hW g
    rcases htri X with ⟨u, v, w, hdist⟩
    rcases D.dist_shiftInv hdist with ⟨w', hdist'⟩
    have hF₂' : tD.leNeg1 (D.shiftInv (F₂.obj X)) := by
      change tD.le0 (D.shift (D.shiftInv (F₂.obj X)))
      rw [D.shift_inv]; exact hF₂ X hX
    have hF₁' : tD.leNeg1 (D.shiftInv (F₁.obj X)) := by
      change tD.le0 (D.shift (D.shiftInv (F₁.obj X)))
      rw [D.shift_inv]; exact hF₁ X hX
    have hvg : D.comp (D.shiftInvMap v) g = D.zero W (D.shiftInv (F₂.obj X)) :=
      tD.orth W (D.shiftInv (F₂.obj X)) hW hF₂' (D.comp (D.shiftInvMap v) g)
    rcases D.hom_cov_exact hdist' g hvg with ⟨h, hh⟩
    have hh0 : h = D.zero W (D.shiftInv (F₁.obj X)) :=
      tD.orth W (D.shiftInv (F₁.obj X)) hW hF₁' h
    rw [← hh, hh0, D.comp_zero_right]
  · intro F hF X Y hX hY f
    apply D.shiftInvMap_inj
    rw [D.shiftInvMap_zero]
    have hY' : tD.ge0 (D.shiftInv (D.shift Y)) := by rw [D.inv_shift]; exact hY
    have hF' : tD.leNeg1 (D.shiftInv (F.obj X)) := by
      change tD.le0 (D.shift (D.shiftInv (F.obj X)))
      rw [D.shift_inv]; exact hF X hX
    exact tD.orth _ _ hY' hF' (D.shiftInvMap f)

/-! ## Section 2: Part 3 — General Torsion Pair Generation & Tensor Torsion Pairs -/

private def SubMod {A : Ring} (M : Mod A) (P : M.Carrier → Prop)
    (h0 : P M.zero)
    (hadd : ∀ x y, P x → P y → P (M.add x y))
    (hneg : ∀ x, P x → P (M.neg x))
    (hact : ∀ r x, P x → P (M.act r x)) : Mod A where
  Carrier := { x : M.Carrier // P x }
  zero := ⟨M.zero, h0⟩
  add := fun a b => ⟨M.add a.1 b.1, hadd a.1 b.1 a.2 b.2⟩
  neg := fun a => ⟨M.neg a.1, hneg a.1 a.2⟩
  add_assoc := fun a b c => Subtype.ext (M.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (M.zero_add a.1)
  add_zero := fun a => Subtype.ext (M.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (M.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (M.add_comm a.1 b.1)
  act := fun r a => ⟨M.act r a.1, hact r a.1 a.2⟩
  act_add := fun r a b => Subtype.ext (M.act_add r a.1 b.1)
  add_act := fun r s a => Subtype.ext (M.add_act r s a.1)
  mul_act := fun r s a => Subtype.ext (M.mul_act r s a.1)
  one_act := fun a => Subtype.ext (M.one_act a.1)

private def QuotMod {A : Ring} (M : Mod A) (P : M.Carrier → Prop)
    (h0 : P M.zero)
    (hadd : ∀ x y, P x → P y → P (M.add x y))
    (hneg : ∀ x, P x → P (M.neg x))
    (hact : ∀ r x, P x → P (M.act r x)) : Mod A where
  toAbGroup := AbQuot M.toAbGroup (fun x y => P (M.add x (M.neg y)))
  act := fun r => Quot.lift (fun x => Quot.mk _ (M.act r x)) (by
    intro x y h
    induction h with
    | rel hxy =>
      apply Quot.sound; apply AbCong.rel
      rw [← mod_act_neg, ← M.act_add]
      exact hact r _ hxy
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 =>
      change Quot.mk _ (M.act r (M.add _ _)) = Quot.mk _ (M.act r (M.add _ _))
      rw [M.act_add, M.act_add]
      change (AbQuot M.toAbGroup _).add (Quot.mk _ _) (Quot.mk _ _) = _
      rw [ih1, ih2]
    | neg_congr _ ih =>
      change Quot.mk _ (M.act r (M.neg _)) = Quot.mk _ (M.act r (M.neg _))
      rw [mod_act_neg, mod_act_neg]
      exact congrArg (AbQuot M.toAbGroup _).neg ih)
  act_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) (M.act_add r x y)
  add_act := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.add_act r s x)
  mul_act := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.mul_act r s x)
  one_act := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (M.one_act x)

private theorem quotMod_eq_iff {A : Ring} (M : Mod A) (P : M.Carrier → Prop)
    (h0 : P M.zero)
    (hadd : ∀ x y, P x → P y → P (M.add x y))
    (hneg : ∀ x, P x → P (M.neg x))
    (hact : ∀ r x, P x → P (M.act r x))
    (x y : M.Carrier) :
    (Quot.mk (AbCong M.toAbGroup (fun a b => P (M.add a (M.neg b)))) x =
     Quot.mk (AbCong M.toAbGroup (fun a b => P (M.add a (M.neg b)))) y) ↔
    P (M.add x (M.neg y)) := by
  constructor
  · intro h
    let Q := QuotMod M P h0 hadd hneg hact
    let rel := fun a b => P (M.add a (M.neg b))
    have hrefl : ∀ a, rel a a := fun a => by dsimp only [rel]; rw [ab_add_right_neg]; exact h0
    have hsymm : ∀ a b, rel a b → rel b a := fun a b hab => by
      dsimp only [rel] at hab ⊢
      have heq : M.add b (M.neg a) = M.neg (M.add a (M.neg b)) := by
        rw [ab_neg_add, ab_neg_neg, M.add_comm]
      rw [heq]; exact hneg _ hab
    have htrans : ∀ a b c, rel a b → rel b c → rel a c := fun a b c hab hbc => by
      dsimp only [rel] at hab hbc ⊢
      have heq : M.add a (M.neg c) = M.add (M.add a (M.neg b)) (M.add b (M.neg c)) := by
        rw [M.add_assoc, ← M.add_assoc (M.neg b), M.add_left_neg, M.zero_add]
      rw [heq]; exact hadd _ _ hab hbc
    have hcong : ∀ a b, AbCong M.toAbGroup rel a b → rel a b := fun a b hab => by
      induction hab with
      | rel r => exact r
      | refl a => exact hrefl a
      | symm _ ih => exact hsymm _ _ ih
      | trans _ _ ih1 ih2 => exact htrans _ _ _ ih1 ih2
      | @add_congr x₁ x₂ y₁ y₂ _ _ ih1 ih2 =>
        dsimp only [rel] at ih1 ih2 ⊢
        have heq : M.add (M.add x₁ y₁) (M.neg (M.add x₂ y₂)) =
            M.add (M.add x₁ (M.neg x₂)) (M.add y₁ (M.neg y₂)) := by
          rw [ab_neg_add, M.add_assoc, ← M.add_assoc y₁ (M.neg x₂), M.add_comm y₁ (M.neg x₂),
              M.add_assoc (M.neg x₂), ← M.add_assoc]
        rw [heq]; exact hadd _ _ ih1 ih2
      | @neg_congr x₁ x₂ _ ih =>
        dsimp only [rel] at ih ⊢
        have heq : M.add (M.neg x₁) (M.neg (M.neg x₂)) = M.neg (M.add x₁ (M.neg x₂)) := by
          rw [ab_neg_add, ab_neg_neg]
        rw [heq]; exact hneg _ ih
    let hpred : Q.Carrier → Prop :=
      Quot.lift (fun z => rel x z) (fun a b hab => propext ⟨fun hxa => htrans x a b hxa (hcong a b hab),
        fun hxb => htrans x b a hxb (hsymm a b (hcong a b hab))⟩)
    have hx : hpred (Quot.mk _ x) := hrefl x
    rw [h] at hx
    exact hx
  · intro h; exact Quot.sound (AbCong.rel h)

private def quotModLift {A : Ring} {M N : Mod A} (P : M.Carrier → Prop)
    (h0 : P M.zero)
    (hadd : ∀ x y, P x → P y → P (M.add x y))
    (hneg : ∀ x, P x → P (M.neg x))
    (hact : ∀ r x, P x → P (M.act r x))
    (f : ModHom M N) (hf : ∀ x, P x → f.toFun x = N.zero) :
    ModHom (QuotMod M P h0 hadd hneg hact) N where
  toAbHom := abQuotLift f.toAbHom (fun x y hxy => by
    have h1 := hf (M.add x (M.neg y)) hxy
    rw [f.map_add, f.map_neg] at h1
    apply ab_add_left_cancel N.toAbGroup (a := N.neg (f.toFun y))
    rw [N.add_comm _ (f.toFun x), h1, N.add_left_neg])
  map_act := fun r a => by
    induction a using Quot.ind with | _ x =>
    exact f.map_act r x

private def ProdMod {A : Ring} (M N : Mod A) : Mod A where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add := fun a b => (M.add a.1 b.1, N.add a.2 b.2)
  neg := fun a => (M.neg a.1, N.neg a.2)
  add_assoc := fun a b c => Prod.ext (M.add_assoc a.1 b.1 c.1) (N.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (M.zero_add a.1) (N.zero_add a.2)
  add_zero := fun a => Prod.ext (M.add_zero a.1) (N.add_zero a.2)
  add_left_neg := fun a => Prod.ext (M.add_left_neg a.1) (N.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (M.add_comm a.1 b.1) (N.add_comm a.2 b.2)
  act := fun r a => (M.act r a.1, N.act r a.2)
  act_add := fun r a b => Prod.ext (M.act_add r a.1 b.1) (N.act_add r a.2 b.2)
  add_act := fun r s a => Prod.ext (M.add_act r s a.1) (N.add_act r s a.2)
  mul_act := fun r s a => Prod.ext (M.mul_act r s a.1) (N.mul_act r s a.2)
  one_act := fun a => Prod.ext (M.one_act a.1) (N.one_act a.2)

private theorem orthRight_ext_closed {A : Ring} (S : Mod A → Prop)
    {L E N : Mod A} (i : ModHom L E) (p : ModHom E N) (hses : IsModShortExact i p)
    (hL : OrthRight S L) (hN : OrthRight S N) : OrthRight S E := by
  intro X hX f
  have hpf : ModHom.comp p f = ModHom.zero X N := hN X hX (ModHom.comp p f)
  apply modHom_ext; intro x
  have hpx : p.toFun (f.toFun x) = N.zero := congrArg (fun h => h.toFun x) hpf
  -- lift f to L via hses
  let liftFun : X.Carrier → L.Carrier := fun u =>
    Classical.choose ((hses.2.2 (f.toFun u)).mp (congrArg (fun h => h.toFun u) hpf))
  have hlift : ∀ u, i.toFun (liftFun u) = f.toFun u := fun u =>
    Classical.choose_spec ((hses.2.2 (f.toFun u)).mp (congrArg (fun h => h.toFun u) hpf))
  let g : ModHom X L :=
    { toFun := liftFun
      map_zero := hses.1 _ _ (by rw [hlift, f.map_zero, i.map_zero])
      map_add := fun a b => hses.1 _ _ (by rw [hlift, i.map_add, hlift, hlift, f.map_add])
      map_neg := fun a => hses.1 _ _ (by rw [hlift, i.map_neg, hlift, f.map_neg])
      map_act := fun r a => hses.1 _ _ (by rw [hlift, i.map_act, hlift, f.map_act]) }
  have hg : g = ModHom.zero X L := hL X hX g
  have hgx : liftFun x = L.zero := congrArg (fun h => h.toFun x) hg
  rw [← hlift x, hgx, i.map_zero]; rfl

private theorem torsionPair_gen (A : Ring) (S : Mod A → Prop) :
    ∃ p : TorsionPair A, p.T = OrthLeft (OrthRight S) ∧ p.F = OrthRight S := by
  let F := OrthRight S
  let T := OrthLeft F
  refine ⟨{
    T := T
    F := F
    orth := fun X Y hX hY f => hX Y hY f
    max_T := fun X hX => hX
    max_F := fun Y hY X hX f =>
      hY X (fun Z hZ g => hZ X hX g) f
    ses := fun M => by
      let P : M.Carrier → Prop := fun m => ∀ (Y : Mod A), F Y → ∀ g : ModHom M Y, g.toFun m = Y.zero
      have h0 : P M.zero := fun Y _ g => g.map_zero
      have hadd : ∀ x y, P x → P y → P (M.add x y) := fun x y hx hy Y hY g => by
        rw [g.map_add, hx Y hY g, hy Y hY g, Y.zero_add]
      have hneg : ∀ x, P x → P (M.neg x) := fun x hx Y hY g => by
        rw [g.map_neg, hx Y hY g, ab_neg_zero]
      have hact : ∀ r x, P x → P (M.act r x) := fun r x hx Y hY g => by
        rw [g.map_act, hx Y hY g, mod_act_zero]
      let t := SubMod M P h0 hadd hneg hact
      let q := QuotMod M P h0 hadd hneg hact
      let i : ModHom t M :=
        { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl,
          map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
      let pr : ModHom M q :=
        { toFun := Quot.mk _, map_zero := rfl, map_add := fun _ _ => rfl,
          map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
      have hses : IsModShortExact i pr := by
        refine ⟨fun a b hab => Subtype.ext hab, fun y => ?_, fun m => ?_⟩
        · induction y using Quot.ind with | _ m => exact ⟨m, rfl⟩
        · constructor
          · intro hm
            have hpm : P (M.add m (M.neg M.zero)) := (quotMod_eq_iff M P h0 hadd hneg hact m M.zero).mp hm
            rw [ab_neg_zero, M.add_zero] at hpm
            exact ⟨⟨m, hpm⟩, rfl⟩
          · rintro ⟨⟨a, ha⟩, rfl⟩
            exact (quotMod_eq_iff M P h0 hadd hneg hact a M.zero).mpr (by rw [ab_neg_zero, M.add_zero]; exact ha)
      have hqF : F q := by
        intro X hX f
        apply modHom_ext; intro x
        rcases hses.2.1 (f.toFun x) with ⟨m, hm⟩
        change f.toFun x = q.zero
        rw [← hm]
        apply (quotMod_eq_iff M P h0 hadd hneg hact m M.zero).mpr
        rw [ab_neg_zero, M.add_zero]
        intro Y hY g
        let gbar : ModHom q Y := quotModLift P h0 hadd hneg hact g (fun a ha => ha Y hY g)
        have hcomp : ModHom.comp gbar f = ModHom.zero X Y := hY X hX (ModHom.comp gbar f)
        have hx0 := congrArg (fun h => h.toFun x) hcomp
        change gbar.toFun (f.toFun x) = Y.zero at hx0
        rw [← hm] at hx0
        exact hx0
      have htT : T t := by
        intro Y hY h
        -- Pushout E = (M × Y) / {(a.1, -h a) | a ∈ t}
        let R : (ProdMod M Y).Carrier → Prop := fun p => ∃ a : t.Carrier, p.1 = a.1 ∧ p.2 = Y.neg (h.toFun a)
        have hR0 : R (ProdMod M Y).zero := ⟨t.zero, rfl, by rw [h.map_zero, ab_neg_zero]; rfl⟩
        have hRadd : ∀ x y, R x → R y → R ((ProdMod M Y).add x y) := by
          rintro x y ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩
          refine ⟨t.add a b, ?_, ?_⟩
          · change M.add x.1 y.1 = M.add a.1 b.1; rw [ha1, hb1]
          · change Y.add x.2 y.2 = Y.neg (h.toFun (t.add a b))
            rw [ha2, hb2, h.map_add, ab_neg_add]
        have hRneg : ∀ x, R x → R ((ProdMod M Y).neg x) := by
          rintro x ⟨a, ha1, ha2⟩
          refine ⟨t.neg a, ?_, ?_⟩
          · change M.neg x.1 = M.neg a.1; rw [ha1]
          · change Y.neg x.2 = Y.neg (h.toFun (t.neg a))
            rw [ha2, h.map_neg]
        have hRact : ∀ r x, R x → R ((ProdMod M Y).act r x) := by
          rintro r x ⟨a, ha1, ha2⟩
          refine ⟨t.act r a, ?_, ?_⟩
          · change M.act r x.1 = M.act r a.1; rw [ha1]
          · change Y.act r x.2 = Y.neg (h.toFun (t.act r a))
            rw [ha2, h.map_act, mod_act_neg]
        let E := QuotMod (ProdMod M Y) R hR0 hRadd hRneg hRact
        let jY : ModHom Y E :=
          { toFun := fun y => Quot.mk _ (M.zero, y)
            map_zero := rfl
            map_add := fun y₁ y₂ => congrArg (Quot.mk _) (Prod.ext (M.zero_add M.zero).symm rfl)
            map_neg := fun y => congrArg (Quot.mk _) (Prod.ext (ab_neg_zero M.toAbGroup).symm rfl)
            map_act := fun r y => congrArg (Quot.mk _) (Prod.ext (mod_act_zero M r).symm rfl) }
        let pE : ModHom E q :=
          quotModLift R hR0 hRadd hRneg hRact
            { toFun := fun p => pr.toFun p.1
              map_zero := rfl, map_add := fun _ _ => rfl,
              map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
            (fun p hp => by
              rcases hp with ⟨a, ha1, _⟩
              change pr.toFun p.1 = q.zero
              rw [ha1]
              exact (hses.2.2 a.1).mpr ⟨a, rfl⟩)
        have hsesE : IsModShortExact jY pE := by
          refine ⟨fun y₁ y₂ hy => ?_, fun y => ?_, fun e => ?_⟩
          · have hR := (quotMod_eq_iff (ProdMod M Y) R hR0 hRadd hRneg hRact (M.zero, y₁) (M.zero, y₂)).mp hy
            rcases hR with ⟨a, ha1, ha2⟩
            change M.add M.zero (M.neg M.zero) = a.1 at ha1
            rw [ab_neg_zero, M.zero_add] at ha1
            have ha0 : a = t.zero := Subtype.ext ha1.symm
            change Y.add y₁ (Y.neg y₂) = Y.neg (h.toFun a) at ha2
            rw [ha0, h.map_zero, ab_neg_zero] at ha2
            apply ab_add_left_cancel Y.toAbGroup (a := Y.neg y₂)
            rw [Y.add_comm _ y₁, ha2, Y.add_left_neg]
          · rcases hses.2.1 y with ⟨m, hm⟩
            exact ⟨Quot.mk _ (m, Y.zero), hm⟩
          · induction e using Quot.ind with | _ p =>
            constructor
            · intro hp
              rcases (hses.2.2 p.1).mp hp with ⟨a, ha⟩
              refine ⟨Y.add p.2 (h.toFun a), ?_⟩
              apply (quotMod_eq_iff (ProdMod M Y) R hR0 hRadd hRneg hRact (M.zero, Y.add p.2 (h.toFun a)) p).mpr
              refine ⟨t.neg a, ?_, ?_⟩
              · change M.add M.zero (M.neg p.1) = M.neg a.1; rw [M.zero_add]; exact congrArg M.neg ha.symm
              · change Y.add (Y.add p.2 (h.toFun a)) (Y.neg p.2) = Y.neg (h.toFun (t.neg a))
                rw [Y.add_comm p.2, Y.add_assoc, ab_add_right_neg, Y.add_zero, h.map_neg, ab_neg_neg]
            · rintro ⟨y, hy⟩
              rw [← hy]; rfl
        have hEF : F E := orthRight_ext_closed S jY pE hsesE hY hqF
        let qM : ModHom M E :=
          { toFun := fun m => Quot.mk _ (m, Y.zero)
            map_zero := rfl
            map_add := fun m₁ m₂ => congrArg (Quot.mk _) (Prod.ext rfl (Y.zero_add Y.zero).symm)
            map_neg := fun m => congrArg (Quot.mk _) (Prod.ext rfl (ab_neg_zero Y.toAbGroup).symm)
            map_act := fun r m => congrArg (Quot.mk _) (Prod.ext rfl (mod_act_zero Y r).symm) }
        apply modHom_ext; intro a
        have hqa : qM.toFun a.1 = E.zero := a.2 E hEF qM
        have hjeq : jY.toFun (h.toFun a) = qM.toFun a.1 := by
          apply (quotMod_eq_iff (ProdMod M Y) R hR0 hRadd hRneg hRact (M.zero, h.toFun a) (a.1, Y.zero)).mpr
          refine ⟨t.neg a, ?_, ?_⟩
          · change M.add M.zero (M.neg a.1) = M.neg a.1; rw [M.zero_add]
          · change Y.add (h.toFun a) (Y.neg Y.zero) = Y.neg (h.toFun (t.neg a))
            rw [ab_neg_zero, Y.add_zero, h.map_neg, ab_neg_neg]
        exact hsesE.1 (h.toFun a) Y.zero (hjeq.trans (hqa.trans jY.map_zero.symm))
      exact ⟨t, q, i, pr, htT, hqF, hses⟩ }, rfl, rfl⟩

/-! ### K-Vector Space Linear Functional Separation (for `X ⊗_K Y → X' ⊗_K Y'`) -/

private structure KSubspace {K : KField} (V : KVec K) where
  mem : V.Carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (V.add x y)
  smul_mem : ∀ c {x}, mem x → mem (V.smul c x)

private structure KLinMap {K : KField} (V W : KVec K) extends AbHom V.toAbGroup W.toAbGroup where
  map_smul : ∀ c v, toFun (V.smul c v) = W.smul c (toFun v)

private structure PartialLinFunc {K : KField} (V : KVec K) where
  sub : KSubspace V
  fn : ∀ v, sub.mem v → K.Carrier
  fn_zero : fn V.zero sub.zero_mem = K.zero
  fn_add : ∀ x hx y hy, fn (V.add x y) (sub.add_mem hx hy) = K.add (fn x hx) (fn y hy)
  fn_smul : ∀ c x hx, fn (V.smul c x) (sub.smul_mem c hx) = K.mul c (fn x hx)

private theorem zorn_lub {α : Type} (le : α → α → Prop)
    (hrefl : ∀ x, le x x)
    (htrans : ∀ x y z, le x y → le y z → le x z)
    (hanti : ∀ x y, le x y → le y x → x = y)
    (hlub : ∀ C : α → Prop, (∀ x y, C x → C y → le x y ∨ le y x) →
      ∃ u, (∀ x, C x → le x u) ∧ (∀ b, (∀ x, C x → le x b) → le u b)) :
    ∃ m, ∀ x, le m x → x = m :=
  Classical.byContradiction fun hno => by
  have hstrict : ∀ x, ∃ y, le x y ∧ ¬ le y x := fun x =>
    Classical.byContradiction fun h =>
      hno ⟨x, fun y hxy => hanti y x (Classical.byContradiction fun hyx => h ⟨y, hxy, hyx⟩) hxy⟩
  let step : α → α := fun x => Classical.choose (hstrict x)
  have hstep : ∀ x, le x (step x) ∧ ¬ le (step x) x := fun x => Classical.choose_spec (hstrict x)
  let lub : (α → Prop) → α := fun C =>
    @dite _ (∀ x y, C x → C y → le x y ∨ le y x) (Classical.propDecidable _)
      (fun h => Classical.choose (hlub C h))
      (fun _ => Classical.choose (hlub (fun _ => False) (fun _ _ h => False.elim h)))
  have hlub_spec : ∀ C (hC : ∀ x y, C x → C y → le x y ∨ le y x),
      (∀ x, C x → le x (lub C)) ∧ (∀ b, (∀ x, C x → le x b) → le (lub C) b) := fun C hC => by
    dsimp only [lub]; rw [dif_pos hC]; exact Classical.choose_spec (hlub C hC)
  let IsClosed (T : α → Prop) : Prop :=
    (∀ x, T x → T (step x)) ∧
    (∀ C, (∀ x, C x → T x) → (∀ x y, C x → C y → le x y ∨ le y x) → T (lub C))
  let M : α → Prop := fun x => ∀ T, IsClosed T → T x
  have hM_closed : IsClosed M :=
    ⟨fun x hx T hT => hT.1 x (hx T hT),
     fun C hC hch T hT => hT.2 C (fun x hx => hC x hx T hT) hch⟩
  let N : α → Prop := fun a => M a ∧ ∀ x, M x → le x a → x = a ∨ le (step x) a
  have hSa_sub : ∀ a, N a → ∀ x, M x → le x a ∨ le (step a) x := by
    intro a ha x hx
    have hclosed : IsClosed (fun y => M y ∧ (le y a ∨ le (step a) y)) := by
      refine ⟨fun y ⟨hyM, hy⟩ => ⟨hM_closed.1 y hyM, ?_⟩, fun C hC hch => ⟨hM_closed.2 C (fun y hy => (hC y hy).1) hch, ?_⟩⟩
      · rcases hy with hya | hay
        · rcases ha.2 y hyM hya with rfl | hsy
          · exact Or.inr (hrefl _)
          · exact Or.inl hsy
        · exact Or.inr (htrans _ _ _ hay (hstep y).1)
      · by_cases hall : ∀ y, C y → le y a
        · exact Or.inl ((hlub_spec C hch).2 a hall)
        · have hex : ∃ y, C y ∧ ¬ le y a :=
            Classical.byContradiction fun h => hall (fun y hy => Classical.byContradiction fun hna => h ⟨y, hy, hna⟩)
          rcases hex with ⟨y, hyC, hna⟩
          rcases (hC y hyC).2 with hya | hay
          · exact absurd hya hna
          · exact Or.inr (htrans _ _ _ hay ((hlub_spec C hch).1 y hyC))
    exact (hx _ hclosed).2
  have hN_closed : IsClosed N := by
    refine ⟨fun a ha => ⟨hM_closed.1 a ha.1, fun x hxM hx => ?_⟩,
            fun C hC hch => ⟨hM_closed.2 C (fun a ha => (hC a ha).1) hch, fun x hxM hx => ?_⟩⟩
    · rcases hSa_sub a ha x hxM with hxa | hax
      · rcases ha.2 x hxM hxa with rfl | hsx
        · exact Or.inr (hrefl _)
        · exact Or.inr (htrans _ _ _ hsx (hstep a).1)
      · exact Or.inl (hanti x (step a) hx hax)
    · by_cases hall : ∀ a, C a → le a x
      · exact Or.inl (hanti x (lub C) hx ((hlub_spec C hch).2 x hall))
      · have hex : ∃ a, C a ∧ ¬ le a x :=
          Classical.byContradiction fun h => hall (fun a ha => Classical.byContradiction fun hna => h ⟨a, ha, hna⟩)
        rcases hex with ⟨a, haC, hna⟩
        rcases hSa_sub a (hC a haC) x hxM with hxa | hax
        · rcases (hC a haC).2 x hxM hxa with rfl | hsx
          · exact absurd (hrefl x) hna
          · exact Or.inr (htrans _ _ _ hsx ((hlub_spec C hch).1 a haC))
        · exact absurd (htrans _ _ _ (hstep a).1 hax) hna
  have hM_chain : ∀ x y, M x → M y → le x y ∨ le y x := fun x y hx hy => by
    rcases hSa_sub y (hy N hN_closed) x hx with hxy | hyx
    · exact Or.inl hxy
    · exact Or.inr (htrans _ _ _ (hstep y).1 hyx)
  let m := lub M
  have hmM : M m := hM_closed.2 M (fun _ h => h) hM_chain
  have hsmM : M (step m) := hM_closed.1 m hmM
  exact (hstep m).2 ((hlub_spec M hM_chain).1 (step m) hsmM)

private theorem kvec_complement {K : KField} (V : KVec K) (S : KSubspace V) :
    ∃ π : KLinMap V V,
      (∀ v, S.mem (π.toFun v)) ∧
      (∀ v, S.mem v → π.toFun v = v) := by
  let DisjSub := { W : KSubspace V // ∀ v, S.mem v → W.mem v → v = V.zero }
  let le : DisjSub → DisjSub → Prop := fun W₁ W₂ => ∀ v, W₁.1.mem v → W₂.1.mem v
  have hrefl : ∀ W, le W W := fun _ _ h => h
  have htrans : ∀ W₁ W₂ W₃, le W₁ W₂ → le W₂ W₃ → le W₁ W₃ := fun _ _ _ h12 h23 v hv => h23 v (h12 v hv)
  have hanti : ∀ W₁ W₂, le W₁ W₂ → le W₂ W₁ → W₁ = W₂ := by
    rintro ⟨⟨m1, z1, a1, s1⟩, d1⟩ ⟨⟨m2, z2, a2, s2⟩, d2⟩ h12 h21
    have hm : m1 = m2 := funext fun v => propext ⟨h12 v, h21 v⟩
    subst hm; rfl
  have hlub : ∀ C : DisjSub → Prop, (∀ W₁ W₂, C W₁ → C W₂ → le W₁ W₂ ∨ le W₂ W₁) →
      ∃ U, (∀ W, C W → le W U) ∧ (∀ B, (∀ W, C W → le W B) → le U B) := by
    intro C hch
    let Umem : V.Carrier → Prop := fun v => v = V.zero ∨ ∃ W, C W ∧ W.1.mem v
    let U : DisjSub :=
      ⟨{ mem := Umem
         zero_mem := Or.inl rfl
         add_mem := fun {x y} hx hy => by
           rcases hx with rfl | ⟨W₁, hW₁, hx₁⟩
           · rw [V.zero_add]; exact hy
           · rcases hy with rfl | ⟨W₂, hW₂, hy₂⟩
             · rw [V.add_zero]; exact Or.inr ⟨W₁, hW₁, hx₁⟩
             · rcases hch W₁ W₂ hW₁ hW₂ with h12 | h21
               · exact Or.inr ⟨W₂, hW₂, W₂.1.add_mem (h12 x hx₁) hy₂⟩
               · exact Or.inr ⟨W₁, hW₁, W₁.1.add_mem hx₁ (h21 y hy₂)⟩
         smul_mem := fun c {x} hx => by
           rcases hx with rfl | ⟨W, hW, hxW⟩
           · rw [kvec_smul_zero]; exact Or.inl rfl
           · exact Or.inr ⟨W, hW, W.1.smul_mem c hxW⟩ },
       fun v hS hU => by
         rcases hU with rfl | ⟨W, _, hvW⟩
         · rfl
         · exact W.2 v hS hvW⟩
    refine ⟨U, fun W hW v hv => Or.inr ⟨W, hW, hv⟩, fun B hB v hv => ?_⟩
    rcases hv with rfl | ⟨W, hW, hvW⟩
    · exact B.1.zero_mem
    · exact hB W hW v hvW
  rcases zorn_lub le hrefl htrans hanti hlub with ⟨W, hWmax⟩
  have hdecomp : ∀ v : V.Carrier, ∃ s w, S.mem s ∧ W.1.mem w ∧ v = V.add s w := fun v =>
    Classical.byContradiction fun hno => by
    let W'mem : V.Carrier → Prop := fun x => ∃ w c, W.1.mem w ∧ x = V.add w (V.smul c v)
    have hW'disj : ∀ x, S.mem x → W'mem x → x = V.zero := by
      rintro x hxS ⟨w, c, hwW, rfl⟩
      by_cases hc : c = K.zero
      · subst hc; rw [kvec_zero_smul, V.add_zero] at hxS ⊢
        exact W.2 w hxS hwW
      · exfalso
        have hv : v = V.add (V.smul (K.inv c) (V.add w (V.smul c v))) (V.smul (K.neg (K.inv c)) w) := by
          rw [V.smul_add, ← V.mul_smul, K.mul_comm (K.inv c) c, K.mul_inv_cancel c hc, V.one_smul,
              V.add_comm (V.smul (K.inv c) w) v, V.add_assoc, ← V.add_smul, ab_add_right_neg,
              kvec_zero_smul, V.add_zero]
        exact hno ⟨V.smul (K.inv c) (V.add w (V.smul c v)), V.smul (K.neg (K.inv c)) w,
          S.smul_mem _ hxS, W.1.smul_mem _ hwW, hv⟩
    let W' : DisjSub :=
      ⟨{ mem := W'mem
         zero_mem := ⟨V.zero, K.zero, W.1.zero_mem, by rw [kvec_zero_smul, V.zero_add]⟩
         add_mem := fun {x y} hx hy => by
           rcases hx with ⟨w₁, c₁, hw₁, rfl⟩
           rcases hy with ⟨w₂, c₂, hw₂, rfl⟩
           refine ⟨V.add w₁ w₂, K.add c₁ c₂, W.1.add_mem hw₁ hw₂, ?_⟩
           rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul c₁ v), V.add_comm (V.smul c₁ v) w₂,
               V.add_assoc w₂, ← V.add_assoc]
         smul_mem := fun c {x} hx => by
           rcases hx with ⟨w, d, hw, rfl⟩
           refine ⟨V.smul c w, K.mul c d, W.1.smul_mem c hw, ?_⟩
           rw [V.smul_add, ← V.mul_smul] },
       hW'disj⟩
    have hle : le W W' := fun w hw => ⟨w, K.zero, hw, by rw [kvec_zero_smul, V.add_zero]⟩
    have heq : W' = W := hWmax W' hle
    have hvW' : W'.1.mem v := ⟨V.zero, K.one, W.1.zero_mem, by rw [V.one_smul, V.zero_add]⟩
    rw [heq] at hvW'
    exact hno ⟨V.zero, v, S.zero_mem, hvW', (V.zero_add v).symm⟩
  have huniq : ∀ s₁ w₁ s₂ w₂, S.mem s₁ → W.1.mem w₁ → S.mem s₂ → W.1.mem w₂ →
      V.add s₁ w₁ = V.add s₂ w₂ → s₁ = s₂ := by
    intro s₁ w₁ s₂ w₂ hs₁ hw₁ hs₂ hw₂ heq
    have hdiff : V.add s₁ (V.neg s₂) = V.add w₂ (V.neg w₁) := by
      apply ab_add_left_cancel V.toAbGroup (a := s₂)
      rw [V.add_comm s₂, V.add_assoc, V.add_left_neg, V.add_zero]
      apply ab_add_left_cancel V.toAbGroup (a := w₁)
      rw [V.add_comm w₁ s₁, heq, V.add_comm w₁, V.add_assoc s₂, V.add_assoc w₂, V.add_left_neg, V.add_zero]
    have hSdiff : S.mem (V.add s₁ (V.neg s₂)) := by
      have hneg : V.neg s₂ = V.smul (K.neg K.one) s₂ := by rw [kvec_neg_smul, V.one_smul]
      rw [hneg]; exact S.add_mem hs₁ (S.smul_mem _ hs₂)
    have hWdiff : W.1.mem (V.add s₁ (V.neg s₂)) := by
      rw [hdiff]
      have hneg : V.neg w₁ = V.smul (K.neg K.one) w₁ := by rw [kvec_neg_smul, V.one_smul]
      rw [hneg]; exact W.1.add_mem hw₂ (W.1.smul_mem _ hw₁)
    have h0 := W.2 _ hSdiff hWdiff
    apply ab_add_left_cancel V.toAbGroup (a := V.neg s₂)
    rw [V.add_comm _ s₁, h0, V.add_left_neg]
  let πFun : V.Carrier → V.Carrier := fun v => Classical.choose (hdecomp v)
  have hπ_spec : ∀ v, ∃ w, S.mem (πFun v) ∧ W.1.mem w ∧ v = V.add (πFun v) w := fun v =>
    Classical.choose_spec (hdecomp v)
  refine ⟨{
    toFun := πFun
    map_zero := by
      rcases hπ_spec V.zero with ⟨w, hs, hw, heq⟩
      exact huniq _ _ V.zero V.zero hs hw S.zero_mem W.1.zero_mem (heq.symm.trans (V.zero_add V.zero).symm)
    map_add := fun x y => by
      rcases hπ_spec x with ⟨wx, hsx, hwx, hx⟩
      rcases hπ_spec y with ⟨wy, hsy, hwy, hy⟩
      rcases hπ_spec (V.add x y) with ⟨wxy, hsxy, hwxy, hxy⟩
      apply huniq _ _ _ _ hsxy hwxy (S.add_mem hsx hsy) (W.1.add_mem hwx hwy)
      calc V.add (πFun (V.add x y)) wxy
          = V.add x y := hxy.symm
        _ = V.add (V.add (πFun x) wx) (V.add (πFun y) wy) := (congrArg (fun a => V.add a y) hx).trans (congrArg (V.add _) hy)
        _ = V.add (V.add (πFun x) (πFun y)) (V.add wx wy) := by
            rw [V.add_assoc, ← V.add_assoc wx, V.add_comm wx (πFun y), V.add_assoc (πFun y), ← V.add_assoc]
    map_neg := fun x => by
      rcases hπ_spec x with ⟨wx, hsx, hwx, hx⟩
      rcases hπ_spec (V.neg x) with ⟨wnx, hsnx, hwnx, hnx⟩
      have hnsx : S.mem (V.neg (πFun x)) := by
        have h : V.neg (πFun x) = V.smul (K.neg K.one) (πFun x) := by rw [kvec_neg_smul, V.one_smul]
        rw [h]; exact S.smul_mem _ hsx
      have hnwx : W.1.mem (V.neg wx) := by
        have h : V.neg wx = V.smul (K.neg K.one) wx := by rw [kvec_neg_smul, V.one_smul]
        rw [h]; exact W.1.smul_mem _ hwx
      apply huniq _ _ _ _ hsnx hwnx hnsx hnwx
      exact hnx.symm.trans ((congrArg V.neg hx).trans (ab_neg_add V.toAbGroup (πFun x) wx))
    map_smul := fun c x => by
      rcases hπ_spec x with ⟨wx, hsx, hwx, hx⟩
      rcases hπ_spec (V.smul c x) with ⟨wcx, hscx, hwcx, hcx⟩
      apply huniq _ _ _ _ hscx hwcx (S.smul_mem c hsx) (W.1.smul_mem c hwx)
      exact hcx.symm.trans ((congrArg (V.smul c) hx).trans (V.smul_add c (πFun x) wx)) },
    fun v => (hπ_spec v).choose_spec.1,
    fun v hv => by
      rcases hπ_spec v with ⟨w, hs, hw, heq⟩
      exact huniq _ _ v V.zero hs hw hv W.1.zero_mem (heq.symm.trans (V.add_zero v).symm)⟩

private theorem kvec_functional_of_ne_zero {K : KField} (V : KVec K) (v0 : V.Carrier) (hv0 : v0 ≠ V.zero) :
    ∃ φ : KLinMap V K.toKAlg.toKVec, φ.toFun v0 = K.one := by
  let S : KSubspace V :=
    { mem := fun v => ∃ c : K.Carrier, v = V.smul c v0
      zero_mem := ⟨K.zero, (kvec_zero_smul V v0).symm⟩
      add_mem := fun {_ _} hx hy => by
        rcases hx with ⟨c₁, rfl⟩; rcases hy with ⟨c₂, rfl⟩
        exact ⟨K.add c₁ c₂, (V.add_smul c₁ c₂ v0).symm⟩
      smul_mem := fun c {_} hx => by
        rcases hx with ⟨d, rfl⟩
        exact ⟨K.mul c d, (V.mul_smul c d v0).symm⟩ }
  rcases kvec_complement V S with ⟨π, hπS, hπid⟩
  have huniq_c : ∀ c₁ c₂, V.smul c₁ v0 = V.smul c₂ v0 → c₁ = c₂ := fun c₁ c₂ h =>
    Classical.byContradiction fun hne => by
    have hdiff : K.add c₁ (K.neg c₂) ≠ K.zero := by
      intro hz; apply hne
      apply ab_add_left_cancel K.toAbGroup (a := K.neg c₂)
      rw [K.add_comm _ c₁, hz, K.add_left_neg]
    have h0 : V.smul (K.add c₁ (K.neg c₂)) v0 = V.zero := by
      rw [V.add_smul, kvec_neg_smul, h, ab_add_right_neg]
    have h1 := congrArg (V.smul (K.inv (K.add c₁ (K.neg c₂)))) h0
    rw [← V.mul_smul, K.mul_comm (K.inv _), K.mul_inv_cancel _ hdiff, V.one_smul, kvec_smul_zero] at h1
    exact hv0 h1
  let φFun : V.Carrier → K.Carrier := fun v => Classical.choose (hπS v)
  have hφ : ∀ v, π.toFun v = V.smul (φFun v) v0 := fun v => Classical.choose_spec (hπS v)
  refine ⟨{
    toFun := φFun
    map_zero := huniq_c _ _ (by rw [← hφ, π.map_zero]; exact (kvec_zero_smul V v0).symm)
    map_add := fun x y => huniq_c _ _ (by
      rw [← hφ, π.map_add, hφ, hφ]
      exact (V.add_smul (φFun x) (φFun y) v0).symm)
    map_neg := fun x => huniq_c _ _ (by
      rw [← hφ, π.map_neg, hφ]
      exact (kvec_neg_smul V (φFun x) v0).symm)
    map_smul := fun c x => huniq_c _ _ (by
      rw [← hφ, π.map_smul, hφ]
      exact (V.mul_smul c (φFun x) v0).symm) },
    huniq_c _ _ (by rw [← hφ, hπid v0 ⟨K.one, (V.one_smul v0).symm⟩, V.one_smul])⟩

private def kTensorContractRight {K : KField} (V W : KVec K) (φ : KLinMap W K.toKAlg.toKVec) :
    AbHom (KTensorAb K V W) V.toAbGroup :=
  kTensorLift (fun v w => V.smul (φ.toFun w) v)
    (fun v₁ v₂ w => V.smul_add (φ.toFun w) v₁ v₂)
    (fun v w₁ w₂ => by
      rw [φ.map_add]
      let c₁ : K.Carrier := φ.toFun w₁
      let c₂ : K.Carrier := φ.toFun w₂
      change V.smul (K.add c₁ c₂) v = V.add (V.smul c₁ v) (V.smul c₂ v)
      exact V.add_smul c₁ c₂ v)
    (fun c v w => by
      rw [φ.map_smul]
      let c' : K.Carrier := φ.toFun w
      change V.smul c' (V.smul c v) = V.smul (K.mul c c') v
      rw [← V.mul_smul, K.mul_comm c' c])

private def evalListTensor {K : KField} (V W : KVec K) : List (V.Carrier × W.Carrier) → (KTensorAb K V W).Carrier
  | [] => (KTensorAb K V W).zero
  | (v, w) :: t => (KTensorAb K V W).add (kTensorPure v w) (evalListTensor V W t)

private theorem kTensor_exists_list {K : KField} (V W : KVec K) (z : (KTensorAb K V W).Carrier) :
    ∃ l : List (V.Carrier × W.Carrier), z = evalListTensor V W l := by
  induction z using Quot.ind with | _ t =>
  induction t using Quot.ind with | _ ft =>
  induction ft with
  | of p => exact ⟨[p], ((KTensorAb K V W).add_zero _).symm⟩
  | zero => exact ⟨[], rfl⟩
  | add a b iha ihb =>
    rcases iha with ⟨la, hla⟩; rcases ihb with ⟨lb, hlb⟩
    refine ⟨la ++ lb, ?_⟩
    have happ : ∀ l₁ l₂, evalListTensor V W (l₁ ++ l₂) =
        (KTensorAb K V W).add (evalListTensor V W l₁) (evalListTensor V W l₂) := by
      intro l₁ l₂; induction l₁ with
      | nil => exact ((KTensorAb K V W).zero_add _).symm
      | cons p t ih =>
        change (KTensorAb K V W).add (kTensorPure p.1 p.2) (evalListTensor V W (t ++ l₂)) =
               (KTensorAb K V W).add ((KTensorAb K V W).add (kTensorPure p.1 p.2) (evalListTensor V W t)) (evalListTensor V W l₂)
        rw [ih, (KTensorAb K V W).add_assoc]
    rw [happ, ← hla, ← hlb]
  | neg a iha =>
    rcases iha with ⟨la, hla⟩
    refine ⟨la.map (fun p => (V.neg p.1, p.2)), ?_⟩
    have hneg_pure : ∀ v w, (KTensorAb K V W).neg (kTensorPure v w) = kTensorPure (V.neg v) w := fun v w => by
      apply ab_add_left_cancel (KTensorAb K V W) (a := kTensorPure v w)
      rw [ab_add_right_neg]
      have hr : kTensorPure (V.add v (V.neg v)) w = (KTensorAb K V W).add (kTensorPure v w) (kTensorPure (V.neg v) w) :=
        Quot.sound (AbCong.rel (KBilinRel.add_left v (V.neg v) w))
      rw [ab_add_right_neg, kTensorPure_zero_left] at hr
      exact hr
    have hmap : ∀ l, evalListTensor V W (l.map (fun p => (V.neg p.1, p.2))) =
        (KTensorAb K V W).neg (evalListTensor V W l) := by
      intro l; induction l with
      | nil => exact (ab_neg_zero (KTensorAb K V W)).symm
      | cons p t ih =>
        change (KTensorAb K V W).add (kTensorPure (V.neg p.1) p.2) (evalListTensor V W (t.map (fun p => (V.neg p.1, p.2)))) =
               (KTensorAb K V W).neg ((KTensorAb K V W).add (kTensorPure p.1 p.2) (evalListTensor V W t))
        rw [ih, ← hneg_pure, ← ab_neg_add]
    rw [hmap, ← hla]

private theorem kTensor_eq_zero_of_all_func {K : KField} (V W : KVec K) (z : (KTensorAb K V W).Carrier)
    (h : ∀ φ : KLinMap W K.toKAlg.toKVec, (kTensorContractRight V W φ).toFun z = V.zero) :
    z = (KTensorAb K V W).zero := by
  have haux : ∀ (n : Nat) (l : List (V.Carrier × W.Carrier)), l.length = n →
      (∀ φ : KLinMap W K.toKAlg.toKVec, (kTensorContractRight V W φ).toFun (evalListTensor V W l) = V.zero) →
      evalListTensor V W l = (KTensorAb K V W).zero := by
    intro n; induction n with
    | zero =>
      intro l hl _; cases l with | nil => rfl | cons _ _ => cases hl
    | succ n ih =>
      intro l hl hφ
      cases l with
      | nil => cases hl
      | cons p t =>
        rcases p with ⟨v0, w0⟩
        by_cases hw0 : w0 = W.zero
        · subst hw0
          have heq : evalListTensor V W ((v0, W.zero) :: t) = evalListTensor V W t := by
            change (KTensorAb K V W).add (kTensorPure v0 W.zero) (evalListTensor V W t) = evalListTensor V W t
            rw [kTensorPure_zero_right, (KTensorAb K V W).zero_add]
          rw [heq] at hφ ⊢
          exact ih t (by simp at hl; exact hl) hφ
        · rcases kvec_functional_of_ne_zero W w0 hw0 with ⟨ψ, hψ⟩
          let t' := t.map (fun q => (q.1, W.add q.2 (W.neg (W.smul (ψ.toFun q.2) w0))))
          have hdecomp : evalListTensor V W ((v0, w0) :: t) =
              (KTensorAb K V W).add
                (kTensorPure ((kTensorContractRight V W ψ).toFun (evalListTensor V W ((v0, w0) :: t))) w0)
                (evalListTensor V W t') := by
            have hstep : ∀ l : List (V.Carrier × W.Carrier),
                evalListTensor V W l =
                (KTensorAb K V W).add
                  (kTensorPure ((kTensorContractRight V W ψ).toFun (evalListTensor V W l)) w0)
                  (evalListTensor V W (l.map (fun q => (q.1, W.add q.2 (W.neg (W.smul (ψ.toFun q.2) w0)))))) := by
              intro l; induction l with
              | nil =>
                change (KTensorAb K V W).zero = (KTensorAb K V W).add (kTensorPure ((kTensorContractRight V W ψ).toFun (KTensorAb K V W).zero) w0) (KTensorAb K V W).zero
                rw [(kTensorContractRight V W ψ).map_zero, kTensorPure_zero_left, (KTensorAb K V W).zero_add]
              | cons q r ihr =>
                let U := KTensorAb K V W
                let c : K.Carrier := ψ.toFun q.2
                change U.add (kTensorPure q.1 q.2) (evalListTensor V W r) =
                  U.add (kTensorPure ((kTensorContractRight V W ψ).toFun (U.add (kTensorPure q.1 q.2) (evalListTensor V W r))) w0)
                    (U.add (kTensorPure q.1 (W.add q.2 (W.neg (W.smul c w0))))
                      (evalListTensor V W (r.map (fun q => (q.1, W.add q.2 (W.neg (W.smul (ψ.toFun q.2) w0)))))))
                rw [(kTensorContractRight V W ψ).map_add]
                have hq : kTensorPure q.1 q.2 =
                    U.add (kTensorPure (V.smul c q.1) w0)
                      (kTensorPure q.1 (W.add q.2 (W.neg (W.smul c w0)))) := by
                  have hsmul : kTensorPure (V.smul c q.1) w0 = kTensorPure q.1 (W.smul c w0) :=
                    Quot.sound (AbCong.rel (KBilinRel.smul_mid c q.1 w0))
                  rw [hsmul]
                  have hadd : kTensorPure q.1 (W.add (W.smul c w0) (W.add q.2 (W.neg (W.smul c w0)))) =
                      U.add (kTensorPure q.1 (W.smul c w0)) (kTensorPure q.1 (W.add q.2 (W.neg (W.smul c w0)))) :=
                    Quot.sound (AbCong.rel (KBilinRel.add_right q.1 (W.smul c w0) (W.add q.2 (W.neg (W.smul c w0)))))
                  have hw : W.add (W.smul c w0) (W.add q.2 (W.neg (W.smul c w0))) = q.2 := by
                    rw [W.add_comm q.2, ← W.add_assoc, ab_add_right_neg, W.zero_add]
                  rw [hw] at hadd; exact hadd
                have hadd_left : kTensorPure (V.add ((kTensorContractRight V W ψ).toFun (kTensorPure q.1 q.2))
                    ((kTensorContractRight V W ψ).toFun (evalListTensor V W r))) w0 =
                    U.add (kTensorPure ((kTensorContractRight V W ψ).toFun (kTensorPure q.1 q.2)) w0)
                      (kTensorPure ((kTensorContractRight V W ψ).toFun (evalListTensor V W r)) w0) :=
                  Quot.sound (AbCong.rel (KBilinRel.add_left
                    ((kTensorContractRight V W ψ).toFun (kTensorPure q.1 q.2))
                    ((kTensorContractRight V W ψ).toFun (evalListTensor V W r)) w0))
                rw [hadd_left]
                have hrearr : ∀ a b c d : U.Carrier, U.add (U.add a b) (U.add c d) = U.add (U.add a c) (U.add b d) := by
                  intro a b c d
                  rw [U.add_assoc, ← U.add_assoc b c d, U.add_comm b c, U.add_assoc c b d, ← U.add_assoc]
                have hlhs : U.add (kTensorPure q.1 q.2) (evalListTensor V W r) =
                    U.add (U.add (kTensorPure (V.smul c q.1) w0) (kTensorPure q.1 (W.add q.2 (W.neg (W.smul c w0)))))
                      (U.add (kTensorPure ((kTensorContractRight V W ψ).toFun (evalListTensor V W r)) w0)
                        (evalListTensor V W (r.map (fun q => (q.1, W.add q.2 (W.neg (W.smul (ψ.toFun q.2) w0))))))) :=
                  (congrArg (fun a => U.add a (evalListTensor V W r)) hq).trans (congrArg (U.add _) ihr)
                exact hlhs.trans (hrearr _ _ _ _)
            have h0 := hstep ((v0, w0) :: t)
            have hw0_zero : W.add w0 (W.neg (W.smul (ψ.toFun w0) w0)) = W.zero := by
              rw [hψ, W.one_smul, ab_add_right_neg]
            have htail : evalListTensor V W (List.map (fun q => (q.1, W.add q.2 (W.neg (W.smul (ψ.toFun q.2) w0)))) ((v0, w0) :: t)) =
                evalListTensor V W t' := by
              change (KTensorAb K V W).add (kTensorPure v0 (W.add w0 (W.neg (W.smul (ψ.toFun w0) w0)))) (evalListTensor V W t') = _
              rw [hw0_zero, kTensorPure_zero_right, (KTensorAb K V W).zero_add]
            rw [htail] at h0
            exact h0
          rw [hdecomp, hφ ψ, kTensorPure_zero_left, (KTensorAb K V W).zero_add]
          apply ih t' (by simp [t'] at hl ⊢; exact hl)
          intro φ
          have h1 := hφ φ
          rw [hdecomp, hφ ψ, kTensorPure_zero_left, (KTensorAb K V W).zero_add] at h1
          exact h1
  rcases kTensor_exists_list V W z with ⟨l, rfl⟩
  exact haux l.length l rfl h

private theorem pureTensor_orth {K : KField} {R S : KAlg K}
    (pR : TorsionPair R.toRing) (pS : TorsionPair S.toRing)
    (X X' : Mod R.toRing) (Y Y' : Mod S.toRing)
    (hX : pR.T X) (hY : pS.T Y) (hX' : pR.F X') (hY' : pS.F Y')
    (f : ModHom (ModTensor K X Y) (ModTensor K X' Y')) :
    f = ModHom.zero (ModTensor K X Y) (ModTensor K X' Y') := by
  apply modHom_ext
  intro z
  change f.toFun z = (ModTensor K X' Y').zero
  exact (kTensor_eq_of_pure f.toAbHom (ModHom.zero (ModTensor K X Y) (ModTensor K X' Y')).toAbHom
    (fun x y => by
      apply kTensor_eq_zero_of_all_func X'.toKVec Y'.toKVec
      intro φ
      -- Construct R-module hom X → X' via x ↦ (id ⊗ φ)(f (x ⊗ y))
      let g : ModHom X X' :=
        { toFun := fun x' => (kTensorContractRight X'.toKVec Y'.toKVec φ).toFun (f.toFun (kTensorPure x' y))
          map_zero := by rw [kTensorPure_zero_left, f.map_zero, (kTensorContractRight _ _ _).map_zero]
          map_add := fun x₁ x₂ => by
            have hadd : @kTensorPure K X.toKVec Y.toKVec (X.add x₁ x₂) y =
                (ModTensor K X Y).add (@kTensorPure K X.toKVec Y.toKVec x₁ y) (@kTensorPure K X.toKVec Y.toKVec x₂ y) :=
              Quot.sound (AbCong.rel (@KBilinRel.add_left K X.toKVec Y.toKVec x₁ x₂ y))
            rw [hadd, f.map_add, (kTensorContractRight _ _ _).map_add]
          map_neg := fun x' => by
            have hneg : @kTensorPure K X.toKVec Y.toKVec (X.neg x') y = (ModTensor K X Y).neg (@kTensorPure K X.toKVec Y.toKVec x' y) := by
              apply ab_add_left_cancel (ModTensor K X Y).toAbGroup (a := @kTensorPure K X.toKVec Y.toKVec x' y)
              rw [ab_add_right_neg]
              have hr : @kTensorPure K X.toKVec Y.toKVec (X.add x' (X.neg x')) y =
                  (ModTensor K X Y).add (@kTensorPure K X.toKVec Y.toKVec x' y) (@kTensorPure K X.toKVec Y.toKVec (X.neg x') y) :=
                Quot.sound (AbCong.rel (@KBilinRel.add_left K X.toKVec Y.toKVec x' (X.neg x') y))
              rw [ab_add_right_neg, kTensorPure_zero_left] at hr; exact hr.symm
            rw [hneg, f.map_neg, (kTensorContractRight _ _ _).map_neg]
          map_act := fun r x' => by
            let r1 : (AlgTensor K R S).toRing.Carrier := @kTensorPure K R.toKVec S.toKVec r S.one
            have hact : @kTensorPure K X.toKVec Y.toKVec (X.act r x') y =
                (ModTensor K X Y).act r1 (@kTensorPure K X.toKVec Y.toKVec x' y) := by
              change @kTensorPure K X.toKVec Y.toKVec (X.act r x') y =
                     @kTensorPure K X.toKVec Y.toKVec (X.act r x') (Y.act S.one y)
              rw [Y.one_act]
            rw [hact, f.map_act]
            -- Show (id ⊗ φ)((r ⊗ 1) · u) = r · (id ⊗ φ)(u) for all u ∈ X' ⊗ Y'
            let U := ModTensor K X' Y'
            let L : AbHom U.toAbGroup X'.toAbGroup :=
              { toFun := fun u => (kTensorContractRight X'.toKVec Y'.toKVec φ).toFun (U.act r1 u)
                map_zero := by rw [mod_act_zero, (kTensorContractRight _ _ _).map_zero]
                map_add := fun u₁ u₂ => by rw [U.act_add, (kTensorContractRight _ _ _).map_add]
                map_neg := fun u => by rw [mod_act_neg, (kTensorContractRight _ _ _).map_neg] }
            let R' : AbHom U.toAbGroup X'.toAbGroup :=
              { toFun := fun u => X'.act r ((kTensorContractRight X'.toKVec Y'.toKVec φ).toFun u)
                map_zero := by rw [(kTensorContractRight _ _ _).map_zero, mod_act_zero]
                map_add := fun u₁ u₂ => by rw [(kTensorContractRight _ _ _).map_add, X'.act_add]
                map_neg := fun u => by rw [(kTensorContractRight _ _ _).map_neg, mod_act_neg] }
            exact (kTensor_eq_of_pure L R' (fun x'' y'' => by
              let c : K.Carrier := φ.toFun y''
              change X'.act (R.smul (φ.toFun (Y'.act S.one y'')) R.one) (X'.act r x'') =
                     X'.act r (X'.act (R.smul c R.one) x'')
              rw [Y'.one_act]
              change X'.act (R.smul c R.one) (X'.act r x'') = X'.act r (X'.act (R.smul c R.one) x'')
              rw [← X'.mul_act, ← X'.mul_act, R.smul_mul_left, R.one_mul, R.smul_mul_right, R.mul_one])).down _ }
      have hg0 : g = ModHom.zero X X' := pR.orth X X' hX hX' g
      exact congrArg (fun h => h.toFun x) hg0)).down z

private theorem part3_tensor (K : KField) (R S : KAlg K)
    (pR : TorsionPair R.toRing) (pS : TorsionPair S.toRing) :
    (∃ pMin : TorsionPair (AlgTensor K R S).toRing,
      pMin.T = TensorTorsMin pR pS ∧ pMin.F = TensorFreeMax pR pS ∧
      ∀ X Y, pR.T X → pS.T Y → pMin.T (ModTensor K X Y)) ∧
    (∃ pMax : TorsionPair (AlgTensor K R S).toRing,
      pMax.T = TensorTorsMax pR pS ∧ pMax.F = TensorFreeMin pR pS ∧
      ∀ X Y, pR.F X → pS.F Y → pMax.F (ModTensor K X Y)) ∧
    (∀ M, TensorTorsMin pR pS M → TensorTorsMax pR pS M) ∧
    (∀ M, TensorFreeMin pR pS M → TensorFreeMax pR pS M) := by
  have hmin : ∃ pMin : TorsionPair (AlgTensor K R S).toRing,
      pMin.T = TensorTorsMin pR pS ∧ pMin.F = TensorFreeMax pR pS ∧
      ∀ X Y, pR.T X → pS.T Y → pMin.T (ModTensor K X Y) := by
    rcases torsionPair_gen (AlgTensor K R S).toRing (PureTensorClass K pR.T pS.T) with ⟨pMin, hT, hF⟩
    refine ⟨pMin, hT, hF, fun X Y hX hY => ?_⟩
    rw [hT]; intro Z hZ f
    exact hZ (ModTensor K X Y) ⟨X, Y, hX, hY, rfl⟩ f
  have hmax : ∃ pMax : TorsionPair (AlgTensor K R S).toRing,
      pMax.T = TensorTorsMax pR pS ∧ pMax.F = TensorFreeMin pR pS ∧
      ∀ X Y, pR.F X → pS.F Y → pMax.F (ModTensor K X Y) := by
    rcases torsionPair_gen (AlgTensor K R S).toRing (TensorTorsMax pR pS) with ⟨pMax, hT, hF⟩
    have hT_eq : pMax.T = TensorTorsMax pR pS := by
      rw [hT]; funext M; apply propext; constructor
      · intro hM Z hZ f
        exact hM Z (fun W hW g => hW Z hZ g) f
      · intro hM Z hZ f
        exact hZ M hM f
    refine ⟨pMax, hT_eq, hF, fun X Y hX hY => ?_⟩
    rw [hF]; intro Z hZ f
    exact hZ (ModTensor K X Y) ⟨X, Y, hX, hY, rfl⟩ f
  have hsub : ∀ Z, PureTensorClass K pR.T pS.T Z → TensorTorsMax pR pS Z := by
    rintro Z ⟨X, Y, hX, hY, rfl⟩ W ⟨X', Y', hX', hY', rfl⟩ f
    exact pureTensor_orth pR pS X X' Y Y' hX hY hX' hY' f
  have hF_sub : ∀ M, TensorFreeMin pR pS M → TensorFreeMax pR pS M := by
    intro M hM Z hZ f
    exact hM Z (hsub Z hZ) f
  have hT_sub : ∀ M, TensorTorsMin pR pS M → TensorTorsMax pR pS M := by
    intro M hM Z hZ f
    have hZF : TensorFreeMax pR pS Z := hF_sub Z (fun W hW g => hW Z hZ g)
    exact hM Z hZF f
  exact ⟨hmin, hmax, hT_sub, hF_sub⟩

/-! ## Section 3: Part 4 — Strict Non-Uniqueness on `ProdAlg F2Field` -/

private def F2LeftMod : Mod (ProdAlg F2Field).toRing where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  act := fun r x => Bool.and r.1 x
  act_add := fun r a b => by cases r with | mk r1 _ => cases r1 <;> cases a <;> cases b <;> rfl
  add_act := fun r s a => by cases r with | mk r1 _ => cases s with | mk s1 _ => cases r1 <;> cases s1 <;> cases a <;> rfl
  mul_act := fun r s a => by cases r with | mk r1 _ => cases s with | mk s1 _ => cases r1 <;> cases s1 <;> cases a <;> rfl
  one_act := fun a => by cases a <;> rfl

private def F2RightMod : Mod (ProdAlg F2Field).toRing where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  act := fun r x => Bool.and r.2 x
  act_add := fun r a b => by cases r with | mk _ r2 => cases r2 <;> cases a <;> cases b <;> rfl
  add_act := fun r s a => by cases r with | mk _ r2 => cases s with | mk _ s2 => cases r2 <;> cases s2 <;> cases a <;> rfl
  mul_act := fun r s a => by cases r with | mk _ r2 => cases s with | mk _ s2 => cases r2 <;> cases s2 <;> cases a <;> rfl
  one_act := fun a => by cases a <;> rfl

private theorem part4_main :
    ∃ pSplit : TorsionPair (ProdAlg F2Field).toRing,
      pSplit.T = splitT ∧ pSplit.F = splitF ∧
      (∃ M, pSplit.T M ∧ ¬ IsZeroMod M) ∧
      (∃ N, pSplit.F N ∧ ¬ IsZeroMod N) ∧
      (∃ Z : Mod (AlgTensor F2Field (ProdAlg F2Field) (ProdAlg F2Field)).toRing,
        TensorTorsMax pSplit pSplit Z ∧
        TensorFreeMax pSplit pSplit Z ∧
        ¬ TensorTorsMin pSplit pSplit Z) := by
  let e1 : (ProdAlg F2Field).Carrier := (true, false)
  let e2 : (ProdAlg F2Field).Carrier := (false, true)
  have he_sum : (ProdAlg F2Field).add e1 e2 = (ProdAlg F2Field).one := rfl
  have he12 : (ProdAlg F2Field).mul e1 e2 = (ProdAlg F2Field).zero := rfl
  have he21 : (ProdAlg F2Field).mul e2 e1 = (ProdAlg F2Field).zero := rfl
  have he11 : (ProdAlg F2Field).mul e1 e1 = e1 := rfl
  have he22 : (ProdAlg F2Field).mul e2 e2 = e2 := rfl
  let pSplit : TorsionPair (ProdAlg F2Field).toRing :=
    { T := splitT
      F := splitF
      orth := fun X Y hX hY f => by
        apply modHom_ext; intro x
        have h1 : x = X.add (X.act e1 x) (X.act e2 x) := by
          rw [← X.add_act, he_sum, X.one_act]
        rw [h1, f.map_add, f.map_act, hY (f.toFun x), hX x, f.map_zero, Y.zero_add]; rfl
      max_T := fun X hX m => by
        let subF := SubMod X (fun x => X.act e1 x = X.zero)
          (mod_act_zero X _)
          (fun x y hx hy => by rw [X.act_add, hx, hy, X.zero_add])
          (fun x hx => by rw [mod_act_neg, hx, ab_neg_zero])
          (fun r x hx => by
            rw [← X.mul_act]
            have hcomm : (ProdAlg F2Field).mul e1 r = (ProdAlg F2Field).mul r e1 := by
              cases r with | mk a b => cases a <;> cases b <;> rfl
            rw [hcomm, X.mul_act, hx, mod_act_zero])
        have hsubF : splitF subF := fun x => Subtype.ext x.2
        let projF : ModHom X subF :=
          { toFun := fun x => ⟨X.act e2 x, by dsimp only []; rw [← X.mul_act, he12, mod_zero_act]⟩
            map_zero := Subtype.ext (mod_act_zero X _)
            map_add := fun x y => Subtype.ext (X.act_add _ x y)
            map_neg := fun x => Subtype.ext (mod_act_neg X _ x)
            map_act := fun r x => Subtype.ext (by
              change X.act e2 (X.act r x) = X.act r (X.act e2 x)
              rw [← X.mul_act, ← X.mul_act]
              have hcomm : (ProdAlg F2Field).mul e2 r = (ProdAlg F2Field).mul r e2 := by
                cases r with | mk a b => cases a <;> cases b <;> rfl
              rw [hcomm]) }
        have h0 := hX subF hsubF projF
        exact congrArg (fun h => (h.toFun m).1) h0
      max_F := fun Y hY m => by
        let subT := SubMod Y (fun y => Y.act e2 y = Y.zero)
          (mod_act_zero Y _)
          (fun x y hx hy => by rw [Y.act_add, hx, hy, Y.zero_add])
          (fun x hx => by rw [mod_act_neg, hx, ab_neg_zero])
          (fun r x hx => by
            rw [← Y.mul_act]
            have hcomm : (ProdAlg F2Field).mul e2 r = (ProdAlg F2Field).mul r e2 := by
              cases r with | mk a b => cases a <;> cases b <;> rfl
            rw [hcomm, Y.mul_act, hx, mod_act_zero])
        have hsubT : splitT subT := fun y => Subtype.ext y.2
        let inclT : ModHom subT Y :=
          { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl,
            map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
        have h0 := hY subT hsubT inclT
        have h1 : Y.act e2 (Y.act e1 m) = Y.zero := by
          rw [← Y.mul_act, he21, mod_zero_act]
        exact congrArg (fun h => h.toFun ⟨Y.act e1 m, h1⟩) h0
      ses := fun M => by
        let t := SubMod M (fun x => M.act e2 x = M.zero)
          (mod_act_zero M _)
          (fun x y hx hy => by rw [M.act_add, hx, hy, M.zero_add])
          (fun x hx => by rw [mod_act_neg, hx, ab_neg_zero])
          (fun r x hx => by
            rw [← M.mul_act]
            have hcomm : (ProdAlg F2Field).mul e2 r = (ProdAlg F2Field).mul r e2 := by
              cases r with | mk a b => cases a <;> cases b <;> rfl
            rw [hcomm, M.mul_act, hx, mod_act_zero])
        let f := SubMod M (fun x => M.act e1 x = M.zero)
          (mod_act_zero M _)
          (fun x y hx hy => by rw [M.act_add, hx, hy, M.zero_add])
          (fun x hx => by rw [mod_act_neg, hx, ab_neg_zero])
          (fun r x hx => by
            rw [← M.mul_act]
            have hcomm : (ProdAlg F2Field).mul e1 r = (ProdAlg F2Field).mul r e1 := by
              cases r with | mk a b => cases a <;> cases b <;> rfl
            rw [hcomm, M.mul_act, hx, mod_act_zero])
        let i : ModHom t M :=
          { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl,
            map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
        let p : ModHom M f :=
          { toFun := fun x => ⟨M.act e2 x, by dsimp only []; rw [← M.mul_act, he12, mod_zero_act]⟩
            map_zero := Subtype.ext (mod_act_zero M _)
            map_add := fun x y => Subtype.ext (M.act_add _ x y)
            map_neg := fun x => Subtype.ext (mod_act_neg M _ x)
            map_act := fun r x => Subtype.ext (by
              change M.act e2 (M.act r x) = M.act r (M.act e2 x)
              rw [← M.mul_act, ← M.mul_act]
              have hcomm : (ProdAlg F2Field).mul e2 r = (ProdAlg F2Field).mul r e2 := by
                cases r with | mk a b => cases a <;> cases b <;> rfl
              rw [hcomm]) }
        refine ⟨t, f, i, p, fun x => Subtype.ext x.2, fun x => Subtype.ext x.2,
          fun a b hab => Subtype.ext hab,
          fun y => ⟨y.1, Subtype.ext (by
            have h1 : y.1 = M.add (M.act e1 y.1) (M.act e2 y.1) := by
              rw [← M.add_act, he_sum, M.one_act]
            rw [y.2, M.zero_add] at h1; exact h1.symm)⟩,
          fun m => ⟨fun hm => ⟨⟨m, congrArg Subtype.val hm⟩, rfl⟩,
            fun ⟨⟨a, ha⟩, hm⟩ => Subtype.ext (by rw [← hm]; exact ha)⟩⟩ }
  refine ⟨pSplit, rfl, rfl,
    ⟨F2LeftMod, fun _ => rfl, fun h => Bool.noConfusion (h true)⟩,
    ⟨F2RightMod, fun _ => rfl, fun h => Bool.noConfusion (h true)⟩, ?_⟩
  let Z := ModTensor F2Field F2LeftMod F2RightMod
  let e12 : (AlgTensor F2Field (ProdAlg F2Field) (ProdAlg F2Field)).Carrier :=
    @kTensorPure F2Field (ProdAlg F2Field).toKVec (ProdAlg F2Field).toKVec e1 e2
  have hZ_act : ∀ z : Z.Carrier, Z.act e12 z = z := fun z =>
    (kTensor_eq_of_pure
      { toFun := fun u => Z.act e12 u
        map_zero := mod_act_zero Z e12
        map_add := Z.act_add e12
        map_neg := fun u => mod_act_neg Z e12 u }
      (ModHom.id Z).toAbHom
      (fun a b => by
        change @kTensorPure F2Field F2LeftMod.toKVec F2RightMod.toKVec (Bool.and true a) (Bool.and true b) =
               @kTensorPure F2Field F2LeftMod.toKVec F2RightMod.toKVec a b
        cases a <;> cases b <;> rfl)).down z
  have hZ_torsMax : TensorTorsMax pSplit pSplit Z := by
    rintro W ⟨X', Y', hX', hY', rfl⟩ f
    apply modHom_ext; intro z
    rw [← hZ_act z, f.map_act]
    exact (kTensor_eq_of_pure
      { toFun := fun u => (ModTensor F2Field X' Y').act e12 u
        map_zero := mod_act_zero (ModTensor F2Field X' Y') e12
        map_add := (ModTensor F2Field X' Y').act_add e12
        map_neg := fun u => mod_act_neg (ModTensor F2Field X' Y') e12 u }
      (ModHom.zero (ModTensor F2Field X' Y') (ModTensor F2Field X' Y')).toAbHom
      (fun x' y' => by
        change @kTensorPure F2Field X'.toKVec Y'.toKVec (X'.act e1 x') (Y'.act e2 y') =
               (ModTensor F2Field X' Y').zero
        rw [hX' x', kTensorPure_zero_left])).down (f.toFun z)
  have hZ_freeMax : TensorFreeMax pSplit pSplit Z := by
    rintro W ⟨X, Y, hX, hY, rfl⟩ f
    apply modHom_ext; intro w
    have hw : (ModTensor F2Field X Y).act e12 w = (ModTensor F2Field X Y).zero :=
      (kTensor_eq_of_pure
        { toFun := fun u => (ModTensor F2Field X Y).act e12 u
          map_zero := mod_act_zero (ModTensor F2Field X Y) e12
          map_add := (ModTensor F2Field X Y).act_add e12
          map_neg := fun u => mod_act_neg (ModTensor F2Field X Y) e12 u }
        (ModHom.zero (ModTensor F2Field X Y) (ModTensor F2Field X Y)).toAbHom
        (fun x y => by
          change @kTensorPure F2Field X.toKVec Y.toKVec (X.act e1 x) (Y.act e2 y) =
                 (ModTensor F2Field X Y).zero
          rw [hY y, kTensorPure_zero_right])).down w
    rw [← hZ_act (f.toFun w), ← f.map_act, hw, f.map_zero]; rfl
  have hZ_not_min : ¬ TensorTorsMin pSplit pSplit Z := by
    intro hmin
    have hid0 : ModHom.id Z = ModHom.zero Z Z := hmin Z hZ_freeMax (ModHom.id Z)
    have htr0 : @kTensorPure F2Field F2LeftMod.toKVec F2RightMod.toKVec true true = Z.zero :=
      congrArg (fun h => h.toFun (@kTensorPure F2Field F2LeftMod.toKVec F2RightMod.toKVec true true)) hid0
    let ev : AbHom Z.toAbGroup F2Field.toAbGroup :=
      kTensorLift (fun a b => Bool.and a b)
        (fun a₁ a₂ b => by cases a₁ <;> cases a₂ <;> cases b <;> rfl)
        (fun a b₁ b₂ => by cases a <;> cases b₁ <;> cases b₂ <;> rfl)
        (fun c a b => by cases c <;> cases a <;> cases b <;> rfl)
    have h1 := congrArg ev.toFun htr0
    exact Bool.noConfusion h1
  exact ⟨Z, hZ_torsMax, hZ_freeMax, hZ_not_min⟩

/-! ## Section 4: Part 5 — HRS Tilt & `chainTensor` Connectivity / Coconnectivity -/

private theorem zHomology_eq_zero_iff {A : Ring} (C : ZChainCx A) (n : Int) (z : (ZCycles C n).Carrier) :
    (Quot.mk (AbCong (ZCycles C n).toAbGroup (ZBoundaryRel C n)) z = (ZHomology C n).zero) ↔
    ∃ w : (C.obj (n + 1)).Carrier,
      z.1 = Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) ((C.d (n + 1)).toFun w) := by
  have hcast_zero : Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) (C.obj (n + 1 - 1)).zero = (C.obj n).zero := by
    have h : ∀ (m : Int) (hm : m = n), Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) (C.obj m).zero = (C.obj n).zero := by
      intro m hm; subst hm; rfl
    exact h (n + 1 - 1) (by omega)
  have hcast_add : ∀ a b,
      Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) ((C.obj (n + 1 - 1)).add a b) =
      (C.obj n).add
        (Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) a)
        (Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) b) := by
    have h : ∀ (m : Int) (hm : m = n) (a b : (C.obj m).Carrier),
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) ((C.obj m).add a b) =
        (C.obj n).add (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) a)
          (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) b) := by
      intro m hm a b; subst hm; rfl
    exact h (n + 1 - 1) (by omega)
  have hcast_neg : ∀ a,
      Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) ((C.obj (n + 1 - 1)).neg a) =
      (C.obj n).neg (Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 - 1 = n)) a) := by
    have h : ∀ (m : Int) (hm : m = n) (a : (C.obj m).Carrier),
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) ((C.obj m).neg a) =
        (C.obj n).neg (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) a) := by
      intro m hm a; subst hm; rfl
    exact h (n + 1 - 1) (by omega)
  constructor
  · intro h
    have hrefl : ∀ a, ZBoundaryRel C n a a := fun a =>
      ⟨(C.obj (n + 1)).zero, by rw [(C.d (n + 1)).map_zero, hcast_zero, (C.obj n).add_zero]⟩
    have hsymm : ∀ a b, ZBoundaryRel C n a b → ZBoundaryRel C n b a := by
      rintro a b ⟨w, hw⟩
      refine ⟨(C.obj (n + 1)).neg w, ?_⟩
      rw [(C.d (n + 1)).map_neg, hcast_neg, hw, (C.obj n).add_assoc, ab_add_right_neg, (C.obj n).add_zero]
    have htrans : ∀ a b c, ZBoundaryRel C n a b → ZBoundaryRel C n b c → ZBoundaryRel C n a c := by
      rintro a b c ⟨w1, hw1⟩ ⟨w2, hw2⟩
      refine ⟨(C.obj (n + 1)).add w2 w1, ?_⟩
      rw [(C.d (n + 1)).map_add, hcast_add, hw1, hw2, (C.obj n).add_assoc]
    have hcong : ∀ a b, AbCong (ZCycles C n).toAbGroup (ZBoundaryRel C n) a b → ZBoundaryRel C n a b := by
      intro a b hab
      induction hab with
      | rel r => exact r
      | refl a => exact hrefl a
      | symm _ ih => exact hsymm _ _ ih
      | trans _ _ ih1 ih2 => exact htrans _ _ _ ih1 ih2
      | add_congr _ _ ih1 ih2 =>
        rcases ih1 with ⟨w1, hw1⟩; rcases ih2 with ⟨w2, hw2⟩
        refine ⟨(C.obj (n + 1)).add w1 w2, ?_⟩
        change (C.obj n).add _ _ = (C.obj n).add ((C.obj n).add _ _) _
        rw [(C.d (n + 1)).map_add, hcast_add, hw1, hw2, (C.obj n).add_assoc,
            ← (C.obj n).add_assoc (Eq.mp _ ((C.d (n + 1)).toFun w1)),
            (C.obj n).add_comm (Eq.mp _ ((C.d (n + 1)).toFun w1)),
            (C.obj n).add_assoc _ (Eq.mp _ ((C.d (n + 1)).toFun w1)), ← (C.obj n).add_assoc]
      | neg_congr _ ih =>
        rcases ih with ⟨w, hw⟩
        refine ⟨(C.obj (n + 1)).neg w, ?_⟩
        change (C.obj n).neg _ = (C.obj n).add ((C.obj n).neg _) _
        rw [(C.d (n + 1)).map_neg, hcast_neg, hw, ab_neg_add]
    let hpred : (ZHomology C n).Carrier → Prop :=
      Quot.lift (fun u => ZBoundaryRel C n z u)
        (fun a b hab => propext ⟨fun hza => htrans z a b hza (hcong a b hab),
          fun hzb => htrans z b a hzb (hsymm a b (hcong a b hab))⟩)
    have hz : hpred (Quot.mk _ z) := hrefl z
    rw [h] at hz
    rcases hz with ⟨w, hw⟩
    exact ⟨w, hw.trans ((C.obj n).zero_add _)⟩
  · rintro ⟨w, hw⟩
    apply Quot.sound; apply AbCong.rel
    exact ⟨w, hw.trans ((C.obj n).zero_add _).symm⟩

private def ZeroMod (A : Ring) : Mod A where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  act := fun _ _ => PUnit.unit
  act_add := fun _ _ _ => rfl
  add_act := fun _ _ _ => rfl
  mul_act := fun _ _ _ => rfl
  one_act := fun _ => rfl

private theorem torsion_zero_mem {A : Ring} (p : TorsionPair A) (M : Mod A) (hM : IsZeroMod M) :
    p.T M ∧ p.F M := by
  constructor
  · apply p.max_T; intro Y _ f; apply modHom_ext; intro x; rw [hM x, f.map_zero]; rfl
  · apply p.max_F; intro X _ f; apply modHom_ext; intro x; exact hM (f.toFun x)

private theorem torsion_iso_closed {A : Ring} (p : TorsionPair A) {M N : Mod A}
    (f : ModHom M N) (g : ModHom N M)
    (hfg : ∀ y, f.toFun (g.toFun y) = y) (hgf : ∀ x, g.toFun (f.toFun x) = x) :
    (p.T M ↔ p.T N) ∧ (p.F M ↔ p.F N) := by
  constructor
  · constructor
    · intro hM; apply p.max_T; intro Y hY h
      have h0 : ModHom.comp h f = ModHom.zero M Y := p.orth M Y hM hY (ModHom.comp h f)
      apply modHom_ext; intro y
      have hy := congrArg (fun k => k.toFun (g.toFun y)) h0
      change h.toFun (f.toFun (g.toFun y)) = Y.zero at hy
      rw [hfg y] at hy; exact hy
    · intro hN; apply p.max_T; intro Y hY h
      have h0 : ModHom.comp h g = ModHom.zero N Y := p.orth N Y hN hY (ModHom.comp h g)
      apply modHom_ext; intro x
      have hx := congrArg (fun k => k.toFun (f.toFun x)) h0
      change h.toFun (g.toFun (f.toFun x)) = Y.zero at hx
      rw [hgf x] at hx; exact hx
  · constructor
    · intro hM; apply p.max_F; intro X hX h
      have h0 : ModHom.comp g h = ModHom.zero X M := p.orth X M hX hM (ModHom.comp g h)
      apply modHom_ext; intro x
      have hx := congrArg (fun k => f.toFun (k.toFun x)) h0
      change f.toFun (g.toFun (h.toFun x)) = f.toFun M.zero at hx
      rw [hfg, f.map_zero] at hx; exact hx
    · intro hN; apply p.max_F; intro X hX h
      have h0 : ModHom.comp f h = ModHom.zero X N := p.orth X N hX hN (ModHom.comp f h)
      apply modHom_ext; intro x
      have hx := congrArg (fun k => g.toFun (k.toFun x)) h0
      change g.toFun (f.toFun (h.toFun x)) = g.toFun N.zero at hx
      rw [hgf, g.map_zero] at hx; exact hx

private theorem torsion_of_bij {A : Ring} (p : TorsionPair A) {M N : Mod A}
    (f : ModHom M N)
    (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) :
    (p.T M ↔ p.T N) ∧ (p.F M ↔ p.F N) := by
  let gFun : N.Carrier → M.Carrier := fun y => Classical.choose (hsurj y)
  have hfg : ∀ y, f.toFun (gFun y) = y := fun y => Classical.choose_spec (hsurj y)
  have hgf : ∀ x, gFun (f.toFun x) = x := fun x => hinj _ _ (hfg (f.toFun x))
  let g : ModHom N M :=
    { toFun := gFun
      map_zero := hinj _ _ (by rw [hfg, f.map_zero])
      map_add := fun a b => hinj _ _ (by rw [hfg, f.map_add, hfg, hfg])
      map_neg := fun a => hinj _ _ (by rw [hfg, f.map_neg, hfg])
      map_act := fun r a => hinj _ _ (by rw [hfg, f.map_act, hfg]) }
  exact torsion_iso_closed p f g hfg hgf

private theorem part5_hrs_tilt (A : Ring) (p : TorsionPair A) :
    (∀ C, HRSTiltGe0 p C → HRSTiltGe0 p (shiftZCx C)) ∧
    (∀ C, HRSTiltLeNeg1 p C → HRSTiltLeNeg1 p (shiftInvZCx C)) ∧
    (∀ C, ∃ (C₁ C₂ : ZChainCx A) (i : ZChainHom C₁ C) (q : ZChainHom C C₂),
      HRSTiltGe0 p C₁ ∧ HRSTiltLeNeg1 p C₂ ∧ IsZChainShortExact i q) := by
  have hshift_zero : ∀ (C : ZChainCx A) (n : Int),
      IsZeroMod (ZHomology C (n - 1)) → IsZeroMod (ZHomology (shiftZCx C) n) := by
    intro C n hzero x
    induction x using Quot.ind with | _ z =>
    apply (zHomology_eq_zero_iff (shiftZCx C) n z).mpr
    have hz_cyc : (C.d (n - 1)).toFun z.1 = (C.obj (n - 1 - 1)).zero := by
      have h1 := z.2
      change (C.obj (n - 1 - 1)).neg ((C.d (n - 1)).toFun z.1) = (C.obj (n - 1 - 1)).zero at h1
      have h2 := congrArg (C.obj (n - 1 - 1)).neg h1
      rw [ab_neg_neg, ab_neg_zero] at h2; exact h2
    have h0 := (zHomology_eq_zero_iff C (n - 1) ⟨z.1, hz_cyc⟩).mp (hzero (Quot.mk _ ⟨z.1, hz_cyc⟩))
    rcases h0 with ⟨w, hw⟩
    have heq1 : n - 1 + 1 = n + 1 - 1 := by omega
    refine ⟨(C.obj (n + 1 - 1)).neg (Eq.mp (congrArg (fun k => (C.obj k).Carrier) heq1) w), ?_⟩
    have hgen : ∀ (a b : Int) (hab : a = b) (hb1 : b - 1 = n - 1) (ha1 : a - 1 = n - 1) (u : (C.obj a).Carrier),
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) hb1)
          ((C.obj (b - 1)).neg ((C.d b).toFun ((C.obj b).neg (Eq.mp (congrArg (fun k => (C.obj k).Carrier) hab) u)))) =
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) ha1) ((C.d a).toFun u) := by
      intro a b hab hb1 ha1 u; subst hab
      rw [(C.d a).map_neg, ab_neg_neg]; rfl
    exact hw.trans (hgen (n - 1 + 1) (n + 1 - 1) heq1 (by omega) (by omega) w).symm
  have hshiftInv_zero : ∀ (C : ZChainCx A) (n : Int),
      IsZeroMod (ZHomology C (n + 1)) → IsZeroMod (ZHomology (shiftInvZCx C) n) := by
    intro C n hzero x
    induction x using Quot.ind with | _ z =>
    apply (zHomology_eq_zero_iff (shiftInvZCx C) n z).mpr
    have hz_cyc : (C.d (n + 1)).toFun z.1 = (C.obj (n + 1 - 1)).zero := by
      have h1 := z.2
      dsimp only [shiftInvZCx, ModHom.comp] at h1
      have hgen : ∀ (m : Int) (hm : m = n - 1 + 1) (u : (C.obj m).Carrier),
          (modCastHom C.obj hm).toFun ((C.obj m).neg u) = (C.obj (n - 1 + 1)).zero →
          u = (C.obj m).zero := by
        intro m hm u hu; subst hm
        dsimp only [modCastHom, ModHom.id] at hu
        have h2 := congrArg (C.obj (n - 1 + 1)).neg hu
        rw [ab_neg_neg, ab_neg_zero] at h2; exact h2
      exact hgen (n + 1 - 1) (by omega) ((C.d (n + 1)).toFun z.1) h1
    have h0 := (zHomology_eq_zero_iff C (n + 1) ⟨z.1, hz_cyc⟩).mp (hzero (Quot.mk _ ⟨z.1, hz_cyc⟩))
    rcases h0 with ⟨w, hw⟩
    refine ⟨(C.obj (n + 1 + 1)).neg w, ?_⟩
    have hgen : ∀ (a b c : Int) (hab : a = b) (hbc : b = c) (hac : a = c) (u : (C.obj a).Carrier),
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) hbc) ((modCastHom C.obj hab).toFun ((C.obj a).neg u)) =
        Eq.mp (congrArg (fun k => (C.obj k).Carrier) hac) ((C.obj a).neg u) := by
      intro a b c hab hbc hac u; subst hab; subst hbc; rfl
    have hstep := hgen (n + 1 + 1 - 1) (n + 1 - 1 + 1) (n + 1) (by omega) (by omega) (by omega)
      ((C.d (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg w))
    have hneg : (C.obj (n + 1 + 1 - 1)).neg ((C.d (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg w)) =
        (C.d (n + 1 + 1)).toFun w := by rw [(C.d (n + 1 + 1)).map_neg, ab_neg_neg]
    exact hw.trans ((congrArg (Eq.mp (congrArg (fun k => (C.obj k).Carrier) (by omega : n + 1 + 1 - 1 = n + 1))) hneg.symm).trans hstep.symm)
  refine ⟨?_, ?_, ?_⟩
  · intro C ⟨hconn, _⟩
    refine ⟨fun n hn => hshift_zero C n (hconn (n - 1) (by omega)), ?_⟩
    exact (torsion_zero_mem p _ (hshift_zero C 0 (hconn (0 - 1) (by omega)))).1
  · intro C ⟨hcoconn, _⟩
    refine ⟨fun n hn => hshiftInv_zero C n (hcoconn (n + 1) (by omega)), ?_⟩
    exact (torsion_zero_mem p _ (hshiftInv_zero C 0 (hcoconn (0 + 1) (by omega)))).2
  · intro C
    rcases p.ses (ZHomology C 0) with ⟨t, f, it, pf, htT, hfF, hses0⟩
    -- K₀ ⊆ C.obj 0: cycles whose homology class lies in im(it)
    let K0Pred : (C.obj 0).Carrier → Prop := fun x =>
      ∃ (hx : (C.d 0).toFun x = (C.obj (0 - 1)).zero),
        pf.toFun (Quot.mk _ ⟨x, hx⟩) = f.zero
    have hK0_0 : K0Pred (C.obj 0).zero :=
      ⟨(C.d 0).map_zero, pf.map_zero⟩
    have hK0_add : ∀ x y, K0Pred x → K0Pred y → K0Pred ((C.obj 0).add x y) := by
      rintro x y ⟨hx, hpx⟩ ⟨hy, hpy⟩
      let qx : (ZHomology C 0).Carrier := Quot.mk _ (⟨x, hx⟩ : (ZCycles C 0).Carrier)
      let qy : (ZHomology C 0).Carrier := Quot.mk _ (⟨y, hy⟩ : (ZCycles C 0).Carrier)
      refine ⟨by rw [(C.d 0).map_add, hx, hy, (C.obj (0 - 1)).zero_add], ?_⟩
      exact (pf.map_add qx qy).trans (by rw [hpx, hpy, f.zero_add])
    have hK0_neg : ∀ x, K0Pred x → K0Pred ((C.obj 0).neg x) := by
      rintro x ⟨hx, hpx⟩
      let qx : (ZHomology C 0).Carrier := Quot.mk _ (⟨x, hx⟩ : (ZCycles C 0).Carrier)
      refine ⟨by rw [(C.d 0).map_neg, hx, ab_neg_zero], ?_⟩
      exact (pf.map_neg qx).trans (by rw [hpx, ab_neg_zero])
    have hK0_act : ∀ r x, K0Pred x → K0Pred ((C.obj 0).act r x) := by
      rintro r x ⟨hx, hpx⟩
      let qx : (ZHomology C 0).Carrier := Quot.mk _ (⟨x, hx⟩ : (ZCycles C 0).Carrier)
      refine ⟨by rw [(C.d 0).map_act, hx, mod_act_zero], ?_⟩
      exact (pf.map_act r qx).trans (by rw [hpx, mod_act_zero])
    let K0 := SubMod (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act
    let Q0 := QuotMod (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act
    let modEqHom : ∀ {M N : Mod A}, M = N → ModHom M N := fun h => h ▸ ModHom.id _
    let C1Obj : Int → Mod A := fun n =>
      if n > 0 then C.obj n else if n = 0 then K0 else ZeroMod A
    let C2Obj : Int → Mod A := fun n =>
      if n > 0 then ZeroMod A else if n = 0 then Q0 else C.obj n
    have hbdry_K0 : ∀ x : (C.obj 1).Carrier, K0Pred ((C.d 1).toFun x) := fun x => by
      have hcyc : (C.d 0).toFun ((C.d 1).toFun x) = (C.obj (0 - 1)).zero := C.d_sq 1 x
      refine ⟨hcyc, ?_⟩
      have h0 : Quot.mk (AbCong (ZCycles C 0).toAbGroup (ZBoundaryRel C 0)) ⟨(C.d 1).toFun x, hcyc⟩ =
          (ZHomology C 0).zero :=
        (zHomology_eq_zero_iff C 0 ⟨(C.d 1).toFun x, hcyc⟩).mpr ⟨x, rfl⟩
      rw [h0, pf.map_zero]
    let d1ToK0 : ModHom (C.obj 1) K0 :=
      { toFun := fun x => ⟨(C.d 1).toFun x, hbdry_K0 x⟩
        map_zero := Subtype.ext (C.d 1).map_zero
        map_add := fun a b => Subtype.ext ((C.d 1).map_add a b)
        map_neg := fun a => Subtype.ext ((C.d 1).map_neg a)
        map_act := fun r a => Subtype.ext ((C.d 1).map_act r a) }
    let d0FromQ0 : ModHom Q0 (C.obj (0 - 1)) :=
      quotModLift K0Pred hK0_0 hK0_add hK0_neg hK0_act (C.d 0) (fun x hx => hx.1)
    let C1 : ZChainCx A :=
      { obj := C1Obj
        d := fun n =>
          if h1 : n > 1 then
            ModHom.comp (modEqHom (show C.obj (n - 1) = C1Obj (n - 1) by dsimp only [C1Obj]; rw [if_pos (by omega)]))
              (ModHom.comp (C.d n) (modEqHom (show C1Obj n = C.obj n by dsimp only [C1Obj]; rw [if_pos (by omega)])))
          else if h2 : n = 1 then
            ModHom.comp (modEqHom (show K0 = C1Obj (n - 1) by subst h2; rfl))
              (ModHom.comp d1ToK0 (modEqHom (show C1Obj n = C.obj 1 by subst h2; rfl)))
          else ModHom.zero (C1Obj n) (C1Obj (n - 1))
        d_sq := fun n x => by
          by_cases h1 : n > 2
          · have ha : n > 1 := by omega
            have hb : n - 1 > 1 := by omega
            rw [dif_pos ha, dif_pos hb]
            have hgen : ∀ (M₁ M₂ : Mod A) (h12 : M₁ = M₂) (h21 : M₂ = M₁) (u : M₁.Carrier),
                (modEqHom h21).toFun ((modEqHom h12).toFun u) = u := by
              intro M₁ M₂ h12 h21 u; subst h12; rfl
            dsimp only [ModHom.comp]
            rw [hgen (C.obj (n - 1)) (C1Obj (n - 1)), C.d_sq n]
            exact (modEqHom _).map_zero
          · by_cases h2 : n = 2
            · subst h2; dsimp only [C1Obj, ModHom.comp, d1ToK0]
              exact Subtype.ext (C.d_sq 2 x)
            · by_cases h3 : n = 1
              · subst h3; rfl
              · have h1' : ¬ (n > 1) := by omega
                rw [dif_neg h1', dif_neg h3]
                exact AbHom.map_zero _ }
    let C2 : ZChainCx A :=
      { obj := C2Obj
        d := fun n =>
          if h1 : n < 0 then
            ModHom.comp (modEqHom (show C.obj (n - 1) = C2Obj (n - 1) by dsimp only [C2Obj]; rw [if_neg (by omega), if_neg (by omega)]))
              (ModHom.comp (C.d n) (modEqHom (show C2Obj n = C.obj n by dsimp only [C2Obj]; rw [if_neg (by omega), if_neg (by omega)])))
          else if h2 : n = 0 then
            ModHom.comp (modEqHom (show C.obj (0 - 1) = C2Obj (n - 1) by subst h2; rfl))
              (ModHom.comp d0FromQ0 (modEqHom (show C2Obj n = Q0 by subst h2; rfl)))
          else ModHom.zero (C2Obj n) (C2Obj (n - 1))
        d_sq := fun n x => by
          by_cases h1 : n < 0
          · have h2 : n - 1 < 0 := by omega
            rw [dif_pos h1, dif_pos h2]
            have hgen : ∀ (M₁ M₂ : Mod A) (h12 : M₁ = M₂) (h21 : M₂ = M₁) (u : M₁.Carrier),
                (modEqHom h21).toFun ((modEqHom h12).toFun u) = u := by
              intro M₁ M₂ h12 h21 u; subst h12; rfl
            dsimp only [ModHom.comp]
            rw [hgen (C.obj (n - 1)) (C2Obj (n - 1)), C.d_sq n]
            exact (modEqHom _).map_zero
          · by_cases h2 : n = 0
            · subst h2
              dsimp only [C2Obj, ModHom.comp, d0FromQ0]
              induction x using Quot.ind with | _ u => exact C.d_sq 0 u
            · rw [dif_neg h1, dif_neg h2]
              exact AbHom.map_zero _ }
    let inclK0 : ModHom K0 (C.obj 0) :=
      { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl,
        map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
    let projQ0 : ModHom (C.obj 0) Q0 :=
      { toFun := Quot.mk _, map_zero := rfl, map_add := fun _ _ => rfl,
        map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
    let iHom : ZChainHom C1 C :=
      { app := fun n =>
          if h1 : n > 0 then modEqHom (show C1Obj n = C.obj n by dsimp only [C1Obj]; rw [if_pos h1])
          else if h2 : n = 0 then
            ModHom.comp (modEqHom (show C.obj 0 = C.obj n by subst h2; rfl))
              (ModHom.comp inclK0 (modEqHom (show C1Obj n = K0 by subst h2; rfl)))
          else ModHom.zero (C1Obj n) (C.obj n)
        comm := fun n x => by
          by_cases h1 : n > 1
          · have ha : n > 0 := by omega
            have hb : n - 1 > 0 := by omega
            dsimp only [C1]
            rw [dif_pos h1, dif_pos ha, dif_pos hb]
            have hgen : ∀ (M₁ M₂ : Mod A) (h12 : M₁ = M₂) (h21 : M₂ = M₁) (u : M₁.Carrier),
                (modEqHom h21).toFun ((modEqHom h12).toFun u) = u := by
              intro M₁ M₂ h12 h21 u; subst h12; rfl
            exact hgen (C.obj (n - 1)) (C1Obj (n - 1)) _ _ _
          · by_cases h2 : n = 1
            · subst h2; rfl
            · by_cases h3 : n = 0
              · subst h3; exact x.2.1.symm
              · have ha : ¬ (n > 0) := by omega
                have hb : ¬ (n - 1 > 0) := by omega
                have hc : ¬ (n - 1 = 0) := by omega
                dsimp only [C1]
                rw [dif_neg h1, dif_neg h2, dif_neg ha, dif_neg h3, dif_neg hb, dif_neg hc]
                exact (C.d n).map_zero.symm }
    let qHom : ZChainHom C C2 :=
      { app := fun n =>
          if h1 : n > 0 then ModHom.zero (C.obj n) (C2Obj n)
          else if h2 : n = 0 then
            ModHom.comp (modEqHom (show Q0 = C2Obj n by subst h2; rfl))
              (ModHom.comp projQ0 (modEqHom (show C.obj n = C.obj 0 by subst h2; rfl)))
          else modEqHom (show C.obj n = C2Obj n by dsimp only [C2Obj]; rw [if_neg h1, if_neg h2])
        comm := fun n x => by
          by_cases h1 : n < 0
          · have ha : ¬ (n > 0) := by omega
            have hb : ¬ (n = 0) := by omega
            have hc : ¬ (n - 1 > 0) := by omega
            have hd : ¬ (n - 1 = 0) := by omega
            dsimp only [C2]
            rw [dif_pos h1, dif_neg ha, dif_neg hb, dif_neg hc, dif_neg hd]
            have hgen : ∀ (M₁ M₂ : Mod A) (h12 : M₁ = M₂) (h21 : M₂ = M₁) (u : M₁.Carrier),
                (modEqHom h21).toFun ((modEqHom h12).toFun u) = u := by
              intro M₁ M₂ h12 h21 u; subst h12; rfl
            dsimp only [ModHom.comp]
            rw [hgen (C.obj n) (C2Obj n) _ _ x]
          · by_cases h2 : n = 0
            · subst h2; rfl
            · by_cases h3 : n = 1
              · subst h3
                dsimp only [C2, C2Obj, ModHom.comp, projQ0]
                exact (quotMod_eq_iff (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act ((C.d 1).toFun x) (C.obj 0).zero).mpr
                  (by rw [ab_neg_zero, (C.obj 0).add_zero]; exact hbdry_K0 x)
              · have ha : n > 0 := by omega
                have hb : n - 1 > 0 := by omega
                dsimp only [C2]
                rw [dif_neg h1, dif_neg h2, dif_pos ha, dif_pos hb]; rfl }
    have hmodEq_bij : ∀ {M N : Mod A} (h : M = N),
        (∀ x y, (modEqHom h).toFun x = (modEqHom h).toFun y → x = y) ∧
        (∀ y, ∃ x, (modEqHom h).toFun x = y) := by
      intro M N h; subst h; exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    have hzero_eq : ∀ {M : Mod A} (h : M = ZeroMod A) (x : M.Carrier), x = M.zero := by
      intro M h x; subst h; rfl
    have hses : IsZChainShortExact iHom qHom := fun n => by
      by_cases h1 : n > 0
      · dsimp only [iHom, qHom, C1, C2]
        rw [dif_pos h1, dif_pos h1]
        have hbij := hmodEq_bij (show C1Obj n = C.obj n by dsimp only [C1Obj]; rw [if_pos h1])
        have hz : C2Obj n = ZeroMod A := by dsimp only [C2Obj]; rw [if_pos h1]
        exact ⟨hbij.1, fun y => ⟨(C.obj n).zero, (hzero_eq hz y).symm⟩,
               fun x => ⟨fun _ => hbij.2 x, fun _ => rfl⟩⟩
      · by_cases h2 : n = 0
        · subst h2
          dsimp only [iHom, qHom, C1, C2, C1Obj, C2Obj, ModHom.comp, inclK0, projQ0]
          refine ⟨fun a b hab => Subtype.ext hab, fun y => ?_, fun x => ?_⟩
          · induction y using Quot.ind with | _ m => exact ⟨m, rfl⟩
          · constructor
            · intro hx
              have hP := (quotMod_eq_iff (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act x (C.obj 0).zero).mp hx
              rw [ab_neg_zero, (C.obj 0).add_zero] at hP
              exact ⟨⟨x, hP⟩, rfl⟩
            · rintro ⟨⟨a, ha⟩, rfl⟩
              exact (quotMod_eq_iff (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act a (C.obj 0).zero).mpr
                (by rw [ab_neg_zero, (C.obj 0).add_zero]; exact ha)
        · dsimp only [iHom, qHom, C1, C2]
          rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          have hbij := hmodEq_bij (show C.obj n = C2Obj n by dsimp only [C2Obj]; rw [if_neg h1, if_neg h2])
          have hz : C1Obj n = ZeroMod A := by dsimp only [C1Obj]; rw [if_neg h1, if_neg h2]
          exact ⟨fun a b _ => (hzero_eq hz a).trans (hzero_eq hz b).symm,
                 hbij.2,
                 fun x => ⟨fun hx => ⟨(C1Obj n).zero, (hbij.1 x (C.obj n).zero (hx.trans (modEqHom _).map_zero.symm)).symm⟩,
                           fun ⟨_, hx⟩ => by rw [← hx]; exact (modEqHom _).map_zero⟩⟩
    have hC1 : HRSTiltGe0 p C1 := by
      refine ⟨fun n hn => ?_, ?_⟩
      · intro x; induction x using Quot.ind with | _ z =>
        have h1 : ¬ (n > 0) := by omega
        have h2 : ¬ (n = 0) := by omega
        apply (zHomology_eq_zero_iff C1 n z).mpr
        refine ⟨(C1.obj (n + 1)).zero, ?_⟩
        have hz : C1Obj n = ZeroMod A := by dsimp only [C1Obj]; rw [if_neg h1, if_neg h2]
        exact (hzero_eq hz z.1).trans (hzero_eq hz _).symm
      · -- ZHomology C1 0 ≅ t
        let toT : ModHom (ZHomology C1 0) t :=
          { toFun := Quot.lift (fun z => Classical.choose ((hses0.2.2 (Quot.mk _ ⟨z.1.1, z.1.2.1⟩)).mp z.1.2.2)) (by
              intro z₁ z₂ h
              have hcl : Quot.mk (AbCong (ZCycles C 0).toAbGroup (ZBoundaryRel C 0)) ⟨z₁.1.1, z₁.1.2.1⟩ =
                         Quot.mk (AbCong (ZCycles C 0).toAbGroup (ZBoundaryRel C 0)) ⟨z₂.1.1, z₂.1.2.1⟩ := by
                induction h with
                | rel hr =>
                  rcases hr with ⟨w, hw⟩
                  apply Quot.sound; apply AbCong.rel
                  exact ⟨w, congrArg Subtype.val hw⟩
                | refl _ => rfl
                | symm _ ih => exact ih.symm
                | trans _ _ ih1 ih2 => exact ih1.trans ih2
                | add_congr _ _ ih1 ih2 =>
                  exact (congrArg (fun a => (ZHomology C 0).add a _) ih1).trans (congrArg ((ZHomology C 0).add _) ih2)
                | neg_congr _ ih =>
                  exact congrArg (ZHomology C 0).neg ih
              apply hses0.1
              rw [Classical.choose_spec ((hses0.2.2 _).mp z₁.1.2.2),
                  Classical.choose_spec ((hses0.2.2 _).mp z₂.1.2.2), hcl])
            map_zero := hses0.1 _ _ ((Classical.choose_spec ((hses0.2.2 _).mp (ZCycles C1 0).zero.1.2.2)).trans it.map_zero.symm)
            map_add := fun a b => by
              induction a using Quot.ind with | _ z₁ =>
              induction b using Quot.ind with | _ z₂ =>
              apply hses0.1
              have h1 := Classical.choose_spec ((hses0.2.2 _).mp z₁.1.2.2)
              have h2 := Classical.choose_spec ((hses0.2.2 _).mp z₂.1.2.2)
              have h12 := Classical.choose_spec ((hses0.2.2 _).mp ((ZCycles C1 0).add z₁ z₂).1.2.2)
              exact h12.trans ((congrArg (fun u => (ZHomology C 0).add u _) h1.symm).trans
                ((congrArg ((ZHomology C 0).add _) h2.symm).trans (it.map_add _ _).symm))
            map_neg := fun a => by
              induction a using Quot.ind with | _ z =>
              apply hses0.1
              have h1 := Classical.choose_spec ((hses0.2.2 _).mp z.1.2.2)
              have hn := Classical.choose_spec ((hses0.2.2 _).mp ((ZCycles C1 0).neg z).1.2.2)
              exact hn.trans ((congrArg (ZHomology C 0).neg h1.symm).trans (it.map_neg _).symm)
            map_act := fun r a => by
              induction a using Quot.ind with | _ z =>
              apply hses0.1
              have h1 := Classical.choose_spec ((hses0.2.2 _).mp z.1.2.2)
              have hr := Classical.choose_spec ((hses0.2.2 _).mp ((ZCycles C1 0).act r z).1.2.2)
              exact hr.trans ((congrArg ((ZHomology C 0).act r) h1.symm).trans (it.map_act r _).symm) }
        refine (torsion_of_bij p toT ?_ ?_).1.mpr htT
        · intro x y hxy
          have hdiff : toT.toFun ((ZHomology C1 0).add x ((ZHomology C1 0).neg y)) = t.zero := by
            rw [toT.map_add, toT.map_neg, hxy, ab_add_right_neg]
          have h0 : (ZHomology C1 0).add x ((ZHomology C1 0).neg y) = (ZHomology C1 0).zero := by
            generalize (ZHomology C1 0).add x ((ZHomology C1 0).neg y) = d at hdiff ⊢
            induction d using Quot.ind with | _ z =>
            apply (zHomology_eq_zero_iff C1 0 z).mpr
            have hit0 : Quot.mk (AbCong (ZCycles C 0).toAbGroup (ZBoundaryRel C 0)) ⟨z.1.1, z.1.2.1⟩ =
                (ZHomology C 0).zero := by
              have h1 := Classical.choose_spec ((hses0.2.2 (Quot.mk _ ⟨z.1.1, z.1.2.1⟩)).mp z.1.2.2)
              change it.toFun (toT.toFun (Quot.mk _ z)) = _ at h1
              rw [hdiff, it.map_zero] at h1; exact h1.symm
            rcases (zHomology_eq_zero_iff C 0 ⟨z.1.1, z.1.2.1⟩).mp hit0 with ⟨w, hw⟩
            exact ⟨w, Subtype.ext hw⟩
          apply ab_add_left_cancel (ZHomology C1 0).toAbGroup (a := (ZHomology C1 0).neg y)
          rw [(ZHomology C1 0).add_comm _ x, h0, (ZHomology C1 0).add_left_neg]
        · intro u
          have hex : ∃ z : (ZCycles C 0).Carrier, Quot.mk _ z = it.toFun u := by
            generalize it.toFun u = q0; induction q0 using Quot.ind with | _ z => exact ⟨z, rfl⟩
          rcases hex with ⟨⟨zv, hzv⟩, hz⟩
          have hpf0 : pf.toFun (Quot.mk _ (⟨zv, hzv⟩ : (ZCycles C 0).Carrier)) = f.zero := by
            rw [hz]; exact (hses0.2.2 (it.toFun u)).mpr ⟨u, rfl⟩
          refine ⟨Quot.mk _ ⟨⟨zv, hzv, hpf0⟩, rfl⟩, ?_⟩
          apply hses0.1
          exact (Classical.choose_spec ((hses0.2.2 _).mp hpf0)).trans hz
    have hC2 : HRSTiltLeNeg1 p C2 := by
      refine ⟨fun n hn => ?_, ?_⟩
      · intro x; induction x using Quot.ind with | _ z =>
        apply (zHomology_eq_zero_iff C2 n z).mpr
        refine ⟨(C2.obj (n + 1)).zero, ?_⟩
        have hz : C2Obj n = ZeroMod A := by dsimp only [C2Obj]; rw [if_pos hn]
        exact (hzero_eq hz z.1).trans (hzero_eq hz _).symm
      · -- ZHomology C2 0 ≅ f
        have hpf_indep : ∀ (x₁ x₂ : (C.obj 0).Carrier)
            (h₁ : (C.d 0).toFun x₁ = (C.obj (0 - 1)).zero)
            (h₂ : (C.d 0).toFun x₂ = (C.obj (0 - 1)).zero),
            (Quot.mk (AbCong (C.obj 0).toAbGroup (fun a b => K0Pred ((C.obj 0).add a ((C.obj 0).neg b)))) x₁ =
             Quot.mk (AbCong (C.obj 0).toAbGroup (fun a b => K0Pred ((C.obj 0).add a ((C.obj 0).neg b)))) x₂) →
            pf.toFun (Quot.mk _ (⟨x₁, h₁⟩ : (ZCycles C 0).Carrier)) =
            pf.toFun (Quot.mk _ (⟨x₂, h₂⟩ : (ZCycles C 0).Carrier)) := by
          intro x₁ x₂ h₁ h₂ hq
          have hP := (quotMod_eq_iff (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act x₁ x₂).mp hq
          let q₁ : (ZHomology C 0).Carrier := Quot.mk _ (⟨x₁, h₁⟩ : (ZCycles C 0).Carrier)
          let q₂ : (ZHomology C 0).Carrier := Quot.mk _ (⟨x₂, h₂⟩ : (ZCycles C 0).Carrier)
          have hdiff : pf.toFun ((ZHomology C 0).add q₁ ((ZHomology C 0).neg q₂)) = f.zero := hP.2
          rw [pf.map_add, pf.map_neg] at hdiff
          apply ab_add_left_cancel f.toAbGroup (a := f.neg (pf.toFun q₂))
          rw [f.add_comm _ (pf.toFun q₁), hdiff, f.add_left_neg]
        have hq_surj : ∀ q : Q0.Carrier, ∃ x : (C.obj 0).Carrier,
            Quot.mk (AbCong (C.obj 0).toAbGroup (fun a b => K0Pred ((C.obj 0).add a ((C.obj 0).neg b)))) x = q := fun q => by
          induction q using Quot.ind with | _ x => exact ⟨x, rfl⟩
        let toFCycFun : (ZCycles C2 0).Carrier → f.Carrier := fun z =>
          let x := Classical.choose (hq_surj z.1)
          have hx : Quot.mk _ x = z.1 := Classical.choose_spec (hq_surj z.1)
          have hcyc : (C.d 0).toFun x = (C.obj (0 - 1)).zero := by
            have hz := z.2; rw [← hx] at hz; exact hz
          pf.toFun (Quot.mk _ (⟨x, hcyc⟩ : (ZCycles C 0).Carrier))
        have htoFCyc_mk : ∀ (x : (C.obj 0).Carrier) (hcyc : (C.d 0).toFun x = (C.obj (0 - 1)).zero),
            toFCycFun ⟨Quot.mk _ x, hcyc⟩ = pf.toFun (Quot.mk _ (⟨x, hcyc⟩ : (ZCycles C 0).Carrier)) := fun x hcyc => by
          dsimp only [toFCycFun]
          exact hpf_indep _ x _ hcyc (Classical.choose_spec (hq_surj (Quot.mk _ x)))
        let toFCyc : ModHom (ZCycles C2 0) f :=
          { toFun := toFCycFun
            map_zero := by
              have h := htoFCyc_mk (C.obj 0).zero (C.d 0).map_zero
              exact h.trans pf.map_zero
            map_add := fun z₁ z₂ => by
              cases z₁ with | mk q₁ hq₁ =>
              cases z₂ with | mk q₂ hq₂ =>
              induction q₁ using Quot.ind with | _ x₁ =>
              induction q₂ using Quot.ind with | _ x₂ =>
              change toFCycFun ⟨Quot.mk _ ((C.obj 0).add x₁ x₂), _⟩ = _
              rw [htoFCyc_mk, htoFCyc_mk, htoFCyc_mk]
              exact pf.map_add (Quot.mk _ (⟨x₁, hq₁⟩ : (ZCycles C 0).Carrier)) (Quot.mk _ (⟨x₂, hq₂⟩ : (ZCycles C 0).Carrier))
            map_neg := fun z => by
              cases z with | mk q hq =>
              induction q using Quot.ind with | _ x =>
              change toFCycFun ⟨Quot.mk _ ((C.obj 0).neg x), _⟩ = _
              rw [htoFCyc_mk, htoFCyc_mk]
              exact pf.map_neg (Quot.mk _ (⟨x, hq⟩ : (ZCycles C 0).Carrier))
            map_act := fun r z => by
              cases z with | mk q hq =>
              induction q using Quot.ind with | _ x =>
              change toFCycFun ⟨Quot.mk _ ((C.obj 0).act r x), _⟩ = _
              rw [htoFCyc_mk, htoFCyc_mk]
              exact pf.map_act r (Quot.mk _ (⟨x, hq⟩ : (ZCycles C 0).Carrier)) }
        let toF : ModHom (ZHomology C2 0) f :=
          { toAbHom := abQuotLift toFCyc.toAbHom (fun z₁ z₂ hr => by
              rcases hr with ⟨w, hw⟩
              have hzero : z₁ = z₂ := Subtype.ext (hw.trans ((C2.obj 0).add_zero z₂.1))
              rw [hzero])
            map_act := fun r a => by
              induction a using Quot.ind with | _ z =>
              exact toFCyc.map_act r z }
        refine (torsion_of_bij p toF ?_ ?_).2.mpr hfF
        · intro x y hxy
          have hdiff : toF.toFun ((ZHomology C2 0).add x ((ZHomology C2 0).neg y)) = f.zero := by
            rw [toF.map_add, toF.map_neg, hxy, ab_add_right_neg]
          have h0 : (ZHomology C2 0).add x ((ZHomology C2 0).neg y) = (ZHomology C2 0).zero := by
            generalize (ZHomology C2 0).add x ((ZHomology C2 0).neg y) = d at hdiff ⊢
            induction d using Quot.ind with | _ z =>
            cases z with | mk q hq =>
            induction q using Quot.ind with | _ u =>
            have hpu : pf.toFun (Quot.mk _ ⟨u, hq⟩) = f.zero := by
              have h1 := htoFCyc_mk u hq; rw [← h1]; exact hdiff
            have hq0 : Quot.mk (AbCong (C.obj 0).toAbGroup (fun a b => K0Pred ((C.obj 0).add a ((C.obj 0).neg b)))) u =
                Q0.zero :=
              (quotMod_eq_iff (C.obj 0) K0Pred hK0_0 hK0_add hK0_neg hK0_act u (C.obj 0).zero).mpr
                (by rw [ab_neg_zero, (C.obj 0).add_zero]; exact ⟨hq, hpu⟩)
            have hz0 : (⟨Quot.mk _ u, hq⟩ : (ZCycles C2 0).Carrier) = (ZCycles C2 0).zero := Subtype.ext hq0
            exact congrArg (Quot.mk _) hz0
          apply ab_add_left_cancel (ZHomology C2 0).toAbGroup (a := (ZHomology C2 0).neg y)
          rw [(ZHomology C2 0).add_comm _ x, h0, (ZHomology C2 0).add_left_neg]
        · intro y
          rcases hses0.2.1 y with ⟨q0, hq0⟩
          have hex : ∃ z : (ZCycles C 0).Carrier, Quot.mk _ z = q0 := by
            induction q0 using Quot.ind with | _ z => exact ⟨z, rfl⟩
          rcases hex with ⟨⟨zv, hzv⟩, hz⟩
          refine ⟨Quot.mk _ ⟨Quot.mk _ zv, hzv⟩, ?_⟩
          change toFCycFun ⟨Quot.mk _ zv, hzv⟩ = y
          rw [htoFCyc_mk, hz, hq0]
    exact ⟨C1, C2, iHom, qHom, hC1, hC2, hses⟩

/-! ### Part 5b: `chainTensor` Connectivity & Coconnectivity via Contracting Homotopies -/

private theorem zchain_contracting_homotopy_neg {K : KField} {R : KAlg K}
    (C : ZChainCx R.toRing) (hconn : IsConnective C) :
    ∃ h : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj (p + 1)).toKVec,
      ∀ (p : Int) (hp : p < 0) (x : (C.obj p).Carrier),
        (C.obj p).add
          ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((h p).toFun x)))
          ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((h (p - 1)).toFun ((C.d p).toFun x))) = x := by
  -- For each p, choose a K-linear projection π_p onto Z_p(C) = ker(d_p)
  have hpi_ex : ∀ p : Int, ∃ π : KLinMap (C.obj p).toKVec (C.obj p).toKVec,
      (∀ x, (C.d p).toFun (π.toFun x) = (C.obj (p - 1)).zero) ∧
      (∀ x, (C.d p).toFun x = (C.obj (p - 1)).zero → π.toFun x = x) := fun p => by
    let Zp : KSubspace (C.obj p).toKVec :=
      { mem := fun x => (C.d p).toFun x = (C.obj (p - 1)).zero
        zero_mem := (C.d p).map_zero
        add_mem := fun {x y} hx hy => by rw [(C.d p).map_add, hx, hy, (C.obj (p - 1)).zero_add]
        smul_mem := fun c {x} hx => by
          change (C.d p).toFun ((C.obj p).act (R.smul c R.one) x) = _
          rw [(C.d p).map_act, hx, mod_act_zero] }
    exact kvec_complement (C.obj p).toKVec Zp
  let π : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj p).toKVec := fun p => Classical.choose (hpi_ex p)
  have hπ_cyc : ∀ p x, (C.d p).toFun ((π p).toFun x) = (C.obj (p - 1)).zero :=
    fun p => (Classical.choose_spec (hpi_ex p)).1
  have hπ_id : ∀ p x, (C.d p).toFun x = (C.obj (p - 1)).zero → (π p).toFun x = x :=
    fun p => (Classical.choose_spec (hpi_ex p)).2
  -- For p < 0, every z ∈ Z_p has a unique w ∈ ker(π_{p+1}) with cast(d_{p+1} w) = z
  have hsec_ex : ∀ (p : Int) (hp : p < 0) (z : (C.obj p).Carrier) (hz : (C.d p).toFun z = (C.obj (p - 1)).zero),
      ∃ w : (C.obj (p + 1)).Carrier, (π (p + 1)).toFun w = (C.obj (p + 1)).zero ∧
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = z := by
    intro p hp z hz
    rcases (zHomology_eq_zero_iff C p ⟨z, hz⟩).mp (hconn p hp (Quot.mk _ ⟨z, hz⟩)) with ⟨w₀, hw₀⟩
    let w := (C.obj (p + 1)).add w₀ ((C.obj (p + 1)).neg ((π (p + 1)).toFun w₀))
    refine ⟨w, ?_, ?_⟩
    · rw [(π (p + 1)).map_add, (π (p + 1)).map_neg, hπ_id (p + 1) _ (hπ_cyc (p + 1) w₀), ab_add_right_neg]
    · rw [(C.d (p + 1)).map_add, (C.d (p + 1)).map_neg, hπ_cyc (p + 1) w₀, ab_neg_zero,
          (C.obj (p + 1 - 1)).add_zero]
      have hmp : ∀ (m : Int) (hm : m = p) (u : (C.obj m).Carrier),
          (modCastHom C.obj hm).toFun u = Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) u := by
        intro m hm u; subst hm; rfl
      exact (hmp (p + 1 - 1) (by omega) _).trans hw₀.symm
  have hsec_uniq : ∀ (p : Int) (w₁ w₂ : (C.obj (p + 1)).Carrier),
      (π (p + 1)).toFun w₁ = (C.obj (p + 1)).zero →
      (π (p + 1)).toFun w₂ = (C.obj (p + 1)).zero →
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w₁) =
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w₂) →
      w₁ = w₂ := by
    intro p w₁ w₂ h1 h2 hd
    let d := (C.obj (p + 1)).add w₁ ((C.obj (p + 1)).neg w₂)
    have hcast_inj : ∀ (a b : (C.obj (p + 1 - 1)).Carrier),
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun a =
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun b → a = b := by
      have hgen : ∀ (m : Int) (hm : m = p) (a b : (C.obj m).Carrier),
          (modCastHom C.obj hm).toFun a = (modCastHom C.obj hm).toFun b → a = b := by
        intro m hm a b hab; subst hm; exact hab
      exact hgen (p + 1 - 1) (by omega)
    have hdc : (C.d (p + 1)).toFun d = (C.obj (p + 1 - 1)).zero := by
      rw [(C.d (p + 1)).map_add, (C.d (p + 1)).map_neg, hcast_inj _ _ hd, ab_add_right_neg]
    have hpd : (π (p + 1)).toFun d = d := hπ_id (p + 1) d hdc
    have hpd0 : (π (p + 1)).toFun d = (C.obj (p + 1)).zero := by
      rw [(π (p + 1)).map_add, (π (p + 1)).map_neg, h1, h2, ab_neg_zero, (C.obj (p + 1)).zero_add]
    have hd0 : d = (C.obj (p + 1)).zero := hpd.symm.trans hpd0
    apply ab_add_left_cancel (C.obj (p + 1)).toAbGroup (a := (C.obj (p + 1)).neg w₂)
    rw [(C.obj (p + 1)).add_comm _ w₁]
    exact hd0.trans ((C.obj (p + 1)).add_left_neg w₂).symm
  let hFun : ∀ p : Int, (C.obj p).Carrier → (C.obj (p + 1)).Carrier := fun p x =>
    if hp : p < 0 then Classical.choose (hsec_ex p hp ((π p).toFun x) (hπ_cyc p x))
    else (C.obj (p + 1)).zero
  have hh_spec : ∀ (p : Int) (hp : p < 0) (x : (C.obj p).Carrier),
      (π (p + 1)).toFun (hFun p x) = (C.obj (p + 1)).zero ∧
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun (hFun p x)) = (π p).toFun x := by
    intro p hp x; dsimp only [hFun]; rw [dif_pos hp]; exact Classical.choose_spec (hsec_ex p hp ((π p).toFun x) (hπ_cyc p x))
  let hMap : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj (p + 1)).toKVec := fun p =>
    if hp : p < 0 then
      { toFun := hFun p
        map_zero := hsec_uniq p _ _ (hh_spec p hp _).1 (π (p + 1)).map_zero (by
          rw [(hh_spec p hp _).2, (π p).map_zero, (C.d (p + 1)).map_zero, (modCastHom _ _).map_zero])
        map_add := fun a b => hsec_uniq p _ _ (hh_spec p hp _).1
          (by rw [(π (p + 1)).map_add, (hh_spec p hp a).1, (hh_spec p hp b).1, (C.obj (p + 1)).zero_add])
          (by rw [(hh_spec p hp _).2, (π p).map_add, (C.d (p + 1)).map_add, (modCastHom _ _).map_add,
                  (hh_spec p hp a).2, (hh_spec p hp b).2])
        map_neg := fun a => hsec_uniq p _ _ (hh_spec p hp _).1
          (by rw [(π (p + 1)).map_neg, (hh_spec p hp a).1, ab_neg_zero])
          (by rw [(hh_spec p hp _).2, (π p).map_neg, (C.d (p + 1)).map_neg, (modCastHom _ _).map_neg,
                  (hh_spec p hp a).2])
        map_smul := fun c a => hsec_uniq p _ _ (hh_spec p hp _).1
          (by rw [(π (p + 1)).map_smul, (hh_spec p hp a).1, kvec_smul_zero])
          (by rw [(hh_spec p hp _).2, (π p).map_smul]
              change (C.obj p).act (R.smul c R.one) ((π p).toFun a) = _
              rw [← (hh_spec p hp a).2, ← (modCastHom _ _).map_act, ← (C.d (p + 1)).map_act]) }
    else
      { toFun := fun _ => (C.obj (p + 1)).zero
        map_zero := rfl
        map_add := fun _ _ => ((C.obj (p + 1)).zero_add _).symm
        map_neg := fun _ => (ab_neg_zero _).symm
        map_smul := fun c _ => (kvec_smul_zero (C.obj (p + 1)).toKVec c).symm }
  refine ⟨hMap, fun p hp x => ?_⟩
  have hp1 : p - 1 < 0 := by omega
  have h1 : (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((hMap p).toFun x)) = (π p).toFun x := by
    dsimp only [hMap]; rw [dif_pos hp]; exact (hh_spec p hp x).2
  have h2 : (modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((hMap (p - 1)).toFun ((C.d p).toFun x)) =
      (C.obj p).add x ((C.obj p).neg ((π p).toFun x)) := by
    have hgen : ∀ (q : Int) (hq : q = p) (w : (C.obj q).Carrier) (hw : (π q).toFun w = (C.obj q).zero)
        (hd : (modCastHom C.obj (by omega : q - 1 = p - 1)).toFun ((C.d q).toFun w) = (C.d p).toFun x),
        (modCastHom C.obj hq).toFun w = (C.obj p).add x ((C.obj p).neg ((π p).toFun x)) := by
      intro q hq w hw hd; subst hq
      dsimp only [modCastHom, ModHom.id] at hd
      have hdiff_d : (C.d q).toFun ((C.obj q).add w ((C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((π q).toFun x))))) =
          (C.obj (q - 1)).zero := by
        rw [(C.d q).map_add, (C.d q).map_neg, (C.d q).map_add, (C.d q).map_neg, hπ_cyc q x, ab_neg_zero,
            (C.obj (q - 1)).add_zero, hd, ab_add_right_neg]
      have hpi_diff : (π q).toFun ((C.obj q).add w ((C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((π q).toFun x))))) =
          (C.obj q).zero := by
        rw [(π q).map_add, (π q).map_neg, (π q).map_add, (π q).map_neg, hπ_id q _ (hπ_cyc q x),
            ab_add_right_neg, ab_neg_zero, hw, (C.obj q).zero_add]
      have h0 : (C.obj q).add w ((C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((π q).toFun x)))) = (C.obj q).zero :=
        (hπ_id q _ hdiff_d).symm.trans hpi_diff
      dsimp only [modCastHom, ModHom.id]
      apply ab_add_left_cancel (C.obj q).toAbGroup (a := (C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((π q).toFun x))))
      rw [(C.obj q).add_comm _ w, h0, (C.obj q).add_left_neg]
    refine hgen (p - 1 + 1) (by omega) ((hMap (p - 1)).toFun ((C.d p).toFun x)) ?_ ?_
    · dsimp only [hMap]; rw [dif_pos hp1]; exact (hh_spec (p - 1) hp1 _).1
    · dsimp only [hMap]; rw [dif_pos hp1]
      exact (hh_spec (p - 1) hp1 _).2.trans (hπ_id (p - 1) ((C.d p).toFun x) (C.d_sq p x))
  rw [h1, h2, (C.obj p).add_comm ((π p).toFun x), (C.obj p).add_assoc, (C.obj p).add_left_neg, (C.obj p).add_zero]

private theorem zchain_contracting_homotopy_pos {K : KField} {R : KAlg K}
    (C : ZChainCx R.toRing) (hcoconn : IsCoconnective C) :
    ∃ h : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj (p + 1)).toKVec,
      ∀ (p : Int) (hp : 0 < p) (x : (C.obj p).Carrier),
        (C.obj p).add
          ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((h p).toFun x)))
          ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((h (p - 1)).toFun ((C.d p).toFun x))) = x := by
  -- For each p, choose a K-linear projection π_p onto B_p(C) = im(d_{p+1})
  have hpi_ex : ∀ p : Int, ∃ π : KLinMap (C.obj p).toKVec (C.obj p).toKVec,
      (∀ x, ∃ w : (C.obj (p + 1)).Carrier,
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = π.toFun x) ∧
      (∀ x, (∃ w : (C.obj (p + 1)).Carrier,
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = x) → π.toFun x = x) := fun p => by
    let Bp : KSubspace (C.obj p).toKVec :=
      { mem := fun x => ∃ w : (C.obj (p + 1)).Carrier,
          (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = x
        zero_mem := ⟨(C.obj (p + 1)).zero, by rw [(C.d (p + 1)).map_zero, (modCastHom _ _).map_zero]⟩
        add_mem := fun {x y} hx hy => by
          rcases hx with ⟨w1, rfl⟩; rcases hy with ⟨w2, rfl⟩
          exact ⟨(C.obj (p + 1)).add w1 w2, by rw [(C.d (p + 1)).map_add, (modCastHom _ _).map_add]⟩
        smul_mem := fun c {x} hx => by
          rcases hx with ⟨w, rfl⟩
          exact ⟨(C.obj (p + 1)).act (R.smul c R.one) w, by rw [(C.d (p + 1)).map_act, (modCastHom _ _).map_act]⟩ }
    exact kvec_complement (C.obj p).toKVec Bp
  let πB : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj p).toKVec := fun p => Classical.choose (hpi_ex p)
  have hπB_mem : ∀ p x, ∃ w : (C.obj (p + 1)).Carrier,
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = (πB p).toFun x :=
    fun p => (Classical.choose_spec (hpi_ex p)).1
  have hπB_id : ∀ p x, (∃ w : (C.obj (p + 1)).Carrier,
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = x) → (πB p).toFun x = x :=
    fun p => (Classical.choose_spec (hpi_ex p)).2
  -- Also for each p, choose a K-linear projection πZ_p onto Z_p(C) = ker(d_p)
  have hpiZ_ex : ∀ p : Int, ∃ π : KLinMap (C.obj p).toKVec (C.obj p).toKVec,
      (∀ x, (C.d p).toFun (π.toFun x) = (C.obj (p - 1)).zero) ∧
      (∀ x, (C.d p).toFun x = (C.obj (p - 1)).zero → π.toFun x = x) := fun p => by
    let Zp : KSubspace (C.obj p).toKVec :=
      { mem := fun x => (C.d p).toFun x = (C.obj (p - 1)).zero
        zero_mem := (C.d p).map_zero
        add_mem := fun {x y} hx hy => by rw [(C.d p).map_add, hx, hy, (C.obj (p - 1)).zero_add]
        smul_mem := fun c {x} hx => by
          change (C.d p).toFun ((C.obj p).act (R.smul c R.one) x) = _
          rw [(C.d p).map_act, hx, mod_act_zero] }
    exact kvec_complement (C.obj p).toKVec Zp
  let πZ : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj p).toKVec := fun p => Classical.choose (hpiZ_ex p)
  have hπZ_cyc : ∀ p x, (C.d p).toFun ((πZ p).toFun x) = (C.obj (p - 1)).zero :=
    fun p => (Classical.choose_spec (hpiZ_ex p)).1
  have hπZ_id : ∀ p x, (C.d p).toFun x = (C.obj (p - 1)).zero → (πZ p).toFun x = x :=
    fun p => (Classical.choose_spec (hpiZ_ex p)).2
  -- For p > 0, Z_p = B_p; for p = 0, use πB 0; for p < 0, use 0
  let target : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj p).toKVec := fun p =>
    if 0 < p then πZ p else πB p
  have hsec_ex : ∀ (p : Int) (x : (C.obj p).Carrier),
      ∃ w : (C.obj (p + 1)).Carrier, (πZ (p + 1)).toFun w = (C.obj (p + 1)).zero ∧
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w) = (target p).toFun x := by
    intro p x
    have hmem : ∃ w₀ : (C.obj (p + 1)).Carrier,
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w₀) = (target p).toFun x := by
      dsimp only [target]
      by_cases hp : 0 < p
      · rw [if_pos hp]
        rcases (zHomology_eq_zero_iff C p ⟨(πZ p).toFun x, hπZ_cyc p x⟩).mp
          (hcoconn p hp (Quot.mk _ ⟨(πZ p).toFun x, hπZ_cyc p x⟩)) with ⟨w₀, hw₀⟩
        have hmp : ∀ (m : Int) (hm : m = p) (u : (C.obj m).Carrier),
            (modCastHom C.obj hm).toFun u = Eq.mp (congrArg (fun k => (C.obj k).Carrier) hm) u := by
          intro m hm u; subst hm; rfl
        exact ⟨w₀, (hmp (p + 1 - 1) (by omega) _).trans hw₀.symm⟩
      · rw [if_neg hp]; exact hπB_mem p x
    rcases hmem with ⟨w₀, hw₀⟩
    let w := (C.obj (p + 1)).add w₀ ((C.obj (p + 1)).neg ((πZ (p + 1)).toFun w₀))
    refine ⟨w, ?_, ?_⟩
    · rw [(πZ (p + 1)).map_add, (πZ (p + 1)).map_neg, hπZ_id (p + 1) _ (hπZ_cyc (p + 1) w₀), ab_add_right_neg]
    · rw [(C.d (p + 1)).map_add, (C.d (p + 1)).map_neg, hπZ_cyc (p + 1) w₀, ab_neg_zero,
          (C.obj (p + 1 - 1)).add_zero]
      exact hw₀
  have hsec_uniq : ∀ (p : Int) (w₁ w₂ : (C.obj (p + 1)).Carrier),
      (πZ (p + 1)).toFun w₁ = (C.obj (p + 1)).zero →
      (πZ (p + 1)).toFun w₂ = (C.obj (p + 1)).zero →
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w₁) =
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun w₂) →
      w₁ = w₂ := by
    intro p w₁ w₂ h1 h2 hd
    let d := (C.obj (p + 1)).add w₁ ((C.obj (p + 1)).neg w₂)
    have hcast_inj : ∀ (a b : (C.obj (p + 1 - 1)).Carrier),
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun a =
        (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun b → a = b := by
      have hgen : ∀ (m : Int) (hm : m = p) (a b : (C.obj m).Carrier),
          (modCastHom C.obj hm).toFun a = (modCastHom C.obj hm).toFun b → a = b := by
        intro m hm a b hab; subst hm; exact hab
      exact hgen (p + 1 - 1) (by omega)
    have hdc : (C.d (p + 1)).toFun d = (C.obj (p + 1 - 1)).zero := by
      rw [(C.d (p + 1)).map_add, (C.d (p + 1)).map_neg, hcast_inj _ _ hd, ab_add_right_neg]
    have hpd : (πZ (p + 1)).toFun d = d := hπZ_id (p + 1) d hdc
    have hpd0 : (πZ (p + 1)).toFun d = (C.obj (p + 1)).zero := by
      rw [(πZ (p + 1)).map_add, (πZ (p + 1)).map_neg, h1, h2, ab_neg_zero, (C.obj (p + 1)).zero_add]
    have hd0 : d = (C.obj (p + 1)).zero := hpd.symm.trans hpd0
    apply ab_add_left_cancel (C.obj (p + 1)).toAbGroup (a := (C.obj (p + 1)).neg w₂)
    rw [(C.obj (p + 1)).add_comm _ w₁]
    exact hd0.trans ((C.obj (p + 1)).add_left_neg w₂).symm
  let hFun : ∀ p : Int, (C.obj p).Carrier → (C.obj (p + 1)).Carrier := fun p x =>
    Classical.choose (hsec_ex p x)
  have hh_spec : ∀ (p : Int) (x : (C.obj p).Carrier),
      (πZ (p + 1)).toFun (hFun p x) = (C.obj (p + 1)).zero ∧
      (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun (hFun p x)) = (target p).toFun x :=
    fun p x => Classical.choose_spec (hsec_ex p x)
  let hMap : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj (p + 1)).toKVec := fun p =>
    { toFun := hFun p
      map_zero := hsec_uniq p _ _ (hh_spec p _).1 (πZ (p + 1)).map_zero (by
        rw [(hh_spec p _).2, (target p).map_zero, (C.d (p + 1)).map_zero, (modCastHom _ _).map_zero])
      map_add := fun a b => hsec_uniq p _ _ (hh_spec p _).1
        (by rw [(πZ (p + 1)).map_add, (hh_spec p a).1, (hh_spec p b).1, (C.obj (p + 1)).zero_add])
        (by rw [(hh_spec p _).2, (target p).map_add, (C.d (p + 1)).map_add, (modCastHom _ _).map_add,
                (hh_spec p a).2, (hh_spec p b).2])
      map_neg := fun a => hsec_uniq p _ _ (hh_spec p _).1
        (by rw [(πZ (p + 1)).map_neg, (hh_spec p a).1, ab_neg_zero])
        (by rw [(hh_spec p _).2, (target p).map_neg, (C.d (p + 1)).map_neg, (modCastHom _ _).map_neg,
                (hh_spec p a).2])
      map_smul := fun c a => hsec_uniq p _ _ (hh_spec p _).1
        (by rw [(πZ (p + 1)).map_smul, (hh_spec p a).1, kvec_smul_zero])
        (by rw [(hh_spec p _).2, (target p).map_smul]
            change (C.obj p).act (R.smul c R.one) ((target p).toFun a) = _
            rw [← (hh_spec p a).2, ← (modCastHom _ _).map_act, ← (C.d (p + 1)).map_act]) }
  refine ⟨hMap, fun p hp x => ?_⟩
  have h1 : (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((hMap p).toFun x)) = (πZ p).toFun x := by
    have h := (hh_spec p x).2
    dsimp only [target] at h; rw [if_pos hp] at h; exact h
  have h2 : (modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((hMap (p - 1)).toFun ((C.d p).toFun x)) =
      (C.obj p).add x ((C.obj p).neg ((πZ p).toFun x)) := by
    have hgen : ∀ (q : Int) (hq : q = p) (w : (C.obj q).Carrier) (hw : (πZ q).toFun w = (C.obj q).zero)
        (hd : (modCastHom C.obj (by omega : q - 1 = p - 1)).toFun ((C.d q).toFun w) = (C.d p).toFun x),
        (modCastHom C.obj hq).toFun w = (C.obj p).add x ((C.obj p).neg ((πZ p).toFun x)) := by
      intro q hq w hw hd; subst hq
      dsimp only [modCastHom, ModHom.id] at hd
      have hdiff_d : (C.d q).toFun ((C.obj q).add w ((C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((πZ q).toFun x))))) =
          (C.obj (q - 1)).zero := by
        rw [(C.d q).map_add, (C.d q).map_neg, (C.d q).map_add, (C.d q).map_neg, hπZ_cyc q x, ab_neg_zero,
            (C.obj (q - 1)).add_zero, hd, ab_add_right_neg]
      have hpi_diff : (πZ q).toFun ((C.obj q).add w ((C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((πZ q).toFun x))))) =
          (C.obj q).zero := by
        rw [(πZ q).map_add, (πZ q).map_neg, (πZ q).map_add, (πZ q).map_neg, hπZ_id q _ (hπZ_cyc q x),
            ab_add_right_neg, ab_neg_zero, hw, (C.obj q).zero_add]
      have h0 : (C.obj q).add w ((C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((πZ q).toFun x)))) = (C.obj q).zero :=
        (hπZ_id q _ hdiff_d).symm.trans hpi_diff
      dsimp only [modCastHom, ModHom.id]
      apply ab_add_left_cancel (C.obj q).toAbGroup (a := (C.obj q).neg ((C.obj q).add x ((C.obj q).neg ((πZ q).toFun x))))
      rw [(C.obj q).add_comm _ w, h0, (C.obj q).add_left_neg]
    apply hgen (p - 1 + 1) (by omega) ((hMap (p - 1)).toFun ((C.d p).toFun x)) (hh_spec (p - 1) _).1
    have htar : (target (p - 1)).toFun ((C.d p).toFun x) = (C.d p).toFun x := by
      dsimp only [target]
      by_cases hp1 : 0 < p - 1
      · rw [if_pos hp1]; exact hπZ_id (p - 1) ((C.d p).toFun x) (C.d_sq p x)
      · rw [if_neg hp1]
        apply hπB_id (p - 1) ((C.d p).toFun x)
        refine ⟨(modCastHom C.obj (by omega : p = p - 1 + 1)).toFun x, ?_⟩
        have hcast : ∀ (a b : Int) (hab : a = b) (hb : b - 1 = p - 1) (ha : a - 1 = p - 1) (u : (C.obj a).Carrier),
            (modCastHom C.obj hb).toFun ((C.d b).toFun ((modCastHom C.obj hab).toFun u)) =
            (modCastHom C.obj ha).toFun ((C.d a).toFun u) := by
          intro a b hab hb ha u; subst hab; rfl
        exact hcast p (p - 1 + 1) (by omega) (by omega) rfl x
    exact (hh_spec (p - 1) _).2.trans htar
  rw [h1, h2, (C.obj p).add_comm ((πZ p).toFun x), (C.obj p).add_assoc, (C.obj p).add_left_neg, (C.obj p).add_zero]

private theorem chainTensor_homotopy_vanish {K : KField} {R S : KAlg K}
    (C : ZChainCx R.toRing) (D : ZChainCx S.toRing)
    (n : Int) (P : Int → Prop)
    (hC : ∀ p : Int, KLinMap (C.obj p).toKVec (C.obj (p + 1)).toKVec)
    (hC_id : ∀ (p : Int) (hp : P p) (x : (C.obj p).Carrier),
      (C.obj p).add
        ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((hC p).toFun x)))
        ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((hC (p - 1)).toFun ((C.d p).toFun x))) = x)
    (hD : ∀ q : Int, KLinMap (D.obj q).toKVec (D.obj (q + 1)).toKVec)
    (hD_id : ∀ (p : Int) (hp : ¬ P p) (y : (D.obj (n - p)).Carrier),
      (D.obj (n - p)).add
        ((modCastHom D.obj (by omega : n - p + 1 - 1 = n - p)).toFun ((D.d (n - p + 1)).toFun ((hD (n - p)).toFun y)))
        ((modCastHom D.obj (by omega : n - p - 1 + 1 = n - p)).toFun ((hD (n - p - 1)).toFun ((D.d (n - p)).toFun y))) = y) :
    IsZeroMod (ZHomology (chainTensor C D) n) := by
  -- Helper: K-linear map on C_p ⊗ D_q
  let kTenMap := fun {V₁ V₂ W₁ W₂ : KVec K} (f : KLinMap V₁ V₂) (g : KLinMap W₁ W₂) =>
    kTensorMap f.toAbHom g.toAbHom f.map_smul g.map_smul
  let idK := fun (V : KVec K) =>
    ({ toFun := id, map_zero := rfl, map_add := fun _ _ => rfl,
       map_neg := fun _ => rfl, map_smul := fun _ _ => rfl } : KLinMap V V)
  let castK := fun {T : KAlg K} (F : Int → Mod T.toRing) {i j : Int} (h : i = j) =>
    ({ toFun := (modCastHom F h).toFun
       map_zero := (modCastHom F h).map_zero
       map_add := (modCastHom F h).map_add
       map_neg := (modCastHom F h).map_neg
       map_smul := fun c x => by subst h; rfl } : KLinMap (F i).toKVec (F j).toKVec)
  -- Define H_C : (C ⊗ D)_n → (C ⊗ D)_{n+1} by (H_C z)_p = (hC_{p-1} ⊗ cast) (z_{p-1})
  let HC_comp : ∀ (k p : Int), AbHom (ModTensor K (C.obj (p - 1)) (D.obj (k - (p - 1)))).toAbGroup
      (ModTensor K (C.obj p) (D.obj (k + 1 - p))).toAbGroup := fun k p =>
    kTenMap
      { toFun := fun x => (modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((hC (p - 1)).toFun x)
        map_zero := by rw [(hC (p - 1)).map_zero, (modCastHom _ _).map_zero]
        map_add := fun a b => by rw [(hC (p - 1)).map_add, (modCastHom _ _).map_add]
        map_neg := fun a => by rw [(hC (p - 1)).map_neg, (modCastHom _ _).map_neg]
        map_smul := fun c a => by rw [(hC (p - 1)).map_smul]; exact (castK C.obj (by omega)).map_smul c _ }
      (castK D.obj (by omega : k - (p - 1) = k + 1 - p))
  let HC : ∀ k : Int, ((chainTensor C D).obj k).Carrier → ((chainTensor C D).obj (k + 1)).Carrier := fun k z =>
    ⟨fun p => (HC_comp k p).toFun (z.1 (p - 1)), by
      rcases z.2 with ⟨M, hM⟩
      refine ⟨M + 1, fun p hp => ?_⟩
      have hp' : (M : Int) < p - 1 ∨ p - 1 < -(M : Int) := by omega
      exact (congrArg (HC_comp k p).toFun (hM (p - 1) hp')).trans (HC_comp k p).map_zero⟩
  -- Define H_D : (C ⊗ D)_n → (C ⊗ D)_{n+1} by (H_D z)_p = (-1)^p (id ⊗ cast ∘ hD_{n-p}) (z_p)
  let HD_comp : ∀ (k p : Int), AbHom (ModTensor K (C.obj p) (D.obj (k - p))).toAbGroup
      (ModTensor K (C.obj p) (D.obj (k + 1 - p))).toAbGroup := fun k p =>
    kTenMap (idK (C.obj p).toKVec)
      { toFun := fun y => (modCastHom D.obj (by omega : k - p + 1 = k + 1 - p)).toFun ((hD (k - p)).toFun y)
        map_zero := by rw [(hD (k - p)).map_zero, (modCastHom _ _).map_zero]
        map_add := fun a b => by rw [(hD (k - p)).map_add, (modCastHom _ _).map_add]
        map_neg := fun a => by rw [(hD (k - p)).map_neg, (modCastHom _ _).map_neg]
        map_smul := fun c a => by rw [(hD (k - p)).map_smul]; exact (castK D.obj (by omega)).map_smul c _ }
  let HD : ∀ k : Int, ((chainTensor C D).obj k).Carrier → ((chainTensor C D).obj (k + 1)).Carrier := fun k z =>
    ⟨fun p => applySign (ModTensor K (C.obj p) (D.obj (k + 1 - p))) p ((HD_comp k p).toFun (z.1 p)), by
      rcases z.2 with ⟨M, hM⟩
      refine ⟨M, fun p hp => ?_⟩
      dsimp only []
      rw [congrArg (HD_comp k p).toFun (hM p hp), (HD_comp k p).map_zero]
      dsimp only [applySign]; cases signEven p with
      | true => rfl
      | false => exact ab_neg_zero (ModTensor K (C.obj p) (D.obj (k + 1 - p))).toAbGroup⟩
  -- Key homotopy formula for HC on a cycle z in degree n:
  -- For any p with P p, (cast (d_{n+1} (HC n z)))_p = z_p!
  have hHC_eq : ∀ (z : (ZCycles (chainTensor C D) n).Carrier) (p : Int), P p →
      ((modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun
        (((chainTensor C D).d (n + 1)).toFun (HC n z.1))).1 p = z.1.1 p := by
    intro z p hp
    -- Since z is a cycle, (d_n z)_p = 0 and (d_n z)_{p-1} = 0
    have hz_d : ∀ q : Int,
        (ModTensor K (C.obj q) (D.obj (n - 1 - q))).add
          ((chainTensorDiffLeft C D n q).toFun (z.1.1 (q + 1)))
          (applySign _ q ((chainTensorDiffRight C D n q).toFun (z.1.1 q))) =
        (ModTensor K (C.obj q) (D.obj (n - 1 - q))).zero := fun q =>
      congrArg (fun u => u.1 q) z.2
    -- Apply HC_comp (n - 1) p to (hz_d (p - 1)) and add to (cast (d_{n+1} (HC n z)))_p
    have hcast_p : ∀ (m : Int) (hm : m = n) (u : ((chainTensor C D).obj m).Carrier),
        ((modCastHom (chainTensor C D).obj hm).toFun u).1 p =
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) hm).toFun (u.1 p) := by
      intro m hm u; subst hm; rfl
    rw [hcast_p (n + 1 - 1) (by omega)]
    -- Now both sides are in ModTensor K (C.obj p) (D.obj (n - p))
    -- Wait: let's add 0 = (HC_comp (n-1) p) (d_n z)_{p-1} (cast to n - p)!
    let U := ModTensor K (C.obj p) (D.obj (n - p))
    have h0 : (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
        ((HC_comp (n - 1) p).toFun
          ((ModTensor K (C.obj (p - 1)) (D.obj (n - 1 - (p - 1)))).add
            ((chainTensorDiffLeft C D n (p - 1)).toFun (z.1.1 (p - 1 + 1)))
            (applySign _ (p - 1) ((chainTensorDiffRight C D n (p - 1)).toFun (z.1.1 (p - 1)))))) = U.zero := by
      rw [hz_d (p - 1), (HC_comp (n - 1) p).map_zero, (modCastHom _ _).map_zero]
    rw [← U.add_zero ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun _), ← h0]
    -- Expand both terms and cancel cross terms by sign flip!
    have hsign_flip : signEven p = !signEven (p - 1) := by
      dsimp only [signEven]
      have hmod : p % 2 = if (p - 1) % 2 = 0 then 1 else 0 := by omega
      rw [hmod]; by_cases h : (p - 1) % 2 = 0 <;> simp [h]
    have hsign_map : ∀ {A : Ring} {M₁ M₂ : Mod A} (g : AbHom M₁.toAbGroup M₂.toAbGroup) (q : Int) (u : M₁.Carrier),
        g.toFun (applySign M₁ q u) = applySign M₂ q (g.toFun u) := fun g q u => by
      dsimp only [applySign]; cases signEven q with | true => rfl | false => exact g.map_neg u
    have hsign_cancel : ∀ u : U.Carrier, U.add (applySign U p u) (applySign U (p - 1) u) = U.zero := fun u => by
      dsimp only [applySign]; rw [hsign_flip]
      cases signEven (p - 1) with
      | true => exact U.add_left_neg u
      | false => rw [U.add_comm]; exact U.add_left_neg u
    have hcast_d : ∀ (a b c : Int) (hab : a = b) (hbc : b = c) (hac : a = c) (u : (ModTensor K (C.obj p) (D.obj a)).Carrier),
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj k)) hbc).toFun
          ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj k)) hab).toFun u) =
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj k)) hac).toFun u := by
      intro a b c hab hbc hac u; subst hab; subst hbc; rfl
    have hcast_tensor : ∀ (a b : Int) (hab : a = b) (c : (C.obj p).Carrier) (d : (D.obj a).Carrier),
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj k)) hab).toFun (@kTensorPure K (C.obj p).toKVec (D.obj a).toKVec c d) =
        @kTensorPure K (C.obj p).toKVec (D.obj b).toKVec c ((modCastHom D.obj hab).toFun d) := by
      intro a b hab c d; subst hab; rfl
    have hcast_obj : ∀ (m : Int) (hm : m = n) (c : (C.obj p).Carrier) (d : (D.obj (m - p)).Carrier),
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) hm).toFun (@kTensorPure K (C.obj p).toKVec (D.obj (m - p)).toKVec c d) =
        @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c ((modCastHom D.obj (by omega : m - p = n - p)).toFun d) := by
      intro m hm c d; subst hm; rfl
    have hcast_D2 : ∀ (a b c : Int) (hab : a = b) (hbc : b = c) (hac : a = c) (d : (D.obj a).Carrier),
        (modCastHom D.obj hbc).toFun ((modCastHom D.obj hab).toFun d) = (modCastHom D.obj hac).toFun d := by
      intro a b c hab hbc hac d; subst hab; subst hbc; rfl
    -- Expand both additions using map_add
    dsimp only [chainTensor, HC]
    rw [(modCastHom _ _).map_add, (HC_comp (n - 1) p).map_add, (modCastHom _ _).map_add]
    have hdiag : U.add
        ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
          ((chainTensorDiffLeft C D (n + 1) p).toFun ((HC_comp n (p + 1)).toFun (z.1.1 (p + 1 - 1)))))
        ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
          ((HC_comp (n - 1) p).toFun ((chainTensorDiffLeft C D n (p - 1)).toFun (z.1.1 (p - 1 + 1))))) = z.1.1 p := by
      have hz_eq1 : (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) (by omega : p + 1 - 1 = p)).toFun (z.1.1 (p + 1 - 1)) = z.1.1 p := by
        have h : ∀ (q : Int) (hq : q = p), (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) hq).toFun (z.1.1 q) = z.1.1 p := by
          intro q hq; subst hq; rfl
        exact h (p + 1 - 1) (by omega)
      have hz_eq2 : (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) (by omega : p - 1 + 1 = p)).toFun (z.1.1 (p - 1 + 1)) = z.1.1 p := by
        have h : ∀ (q : Int) (hq : q = p), (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) hq).toFun (z.1.1 q) = z.1.1 p := by
          intro q hq; subst hq; rfl
        exact h (p - 1 + 1) (by omega)
      -- Rewrite z.1.1 (p + 1 - 1) and z.1.1 (p - 1 + 1) via casts from z.1.1 p
      let L1 : AbHom U.toAbGroup U.toAbGroup :=
        AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toAbHom
          (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom
            (AbHom.comp (HC_comp n (p + 1))
              (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) (by omega : p = p + 1 - 1)).toAbHom))
      let L2 : AbHom U.toAbGroup U.toAbGroup :=
        AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toAbHom
          (AbHom.comp (HC_comp (n - 1) p)
            (AbHom.comp (chainTensorDiffLeft C D n (p - 1)).toAbHom
              (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) (by omega : p = p - 1 + 1)).toAbHom))
      let Lsum : AbHom U.toAbGroup U.toAbGroup :=
        { toFun := fun u => U.add (L1.toFun u) (L2.toFun u)
          map_zero := by rw [L1.map_zero, L2.map_zero, U.zero_add]
          map_add := fun a b => by
            rw [L1.map_add, L2.map_add, U.add_assoc, ← U.add_assoc (L1.toFun b), U.add_comm (L1.toFun b) (L2.toFun a),
                U.add_assoc (L2.toFun a), ← U.add_assoc]
          map_neg := fun a => by rw [L1.map_neg, L2.map_neg, ab_neg_add] }
      have hcast_back : ∀ (q : Int) (hq : q = p) (hq' : p = q),
          (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) hq').toFun (z.1.1 p) = z.1.1 q := by
        intro q hq hq'; subst hq; rfl
      rw [← hcast_back (p + 1 - 1) (by omega) (by omega), ← hcast_back (p - 1 + 1) (by omega) (by omega)]
      exact (kTensor_eq_of_pure Lsum (ModHom.id U).toAbHom (fun c d => by
        dsimp only [Lsum, L1, L2, AbHom.comp, HC_comp, kTenMap]
        have h1 : ∀ (q : Int) (hq : p = q) (c' : (C.obj p).Carrier) (d' : (D.obj (n - p)).Carrier),
            (modCastHom (fun k => ModTensor K (C.obj k) (D.obj (n - k))) hq).toFun (@kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c' d') =
            @kTensorPure K (C.obj q).toKVec (D.obj (n - q)).toKVec
              ((modCastHom C.obj hq).toFun c') ((modCastHom D.obj (by omega : n - p = n - q)).toFun d') := by
          intro q hq c' d'; subst hq; rfl
        rw [h1 (p + 1 - 1) (by omega), h1 (p - 1 + 1) (by omega)]
        -- Reduce both sides to pure tensors on (C.obj p) ⊗ (D.obj (n - p))
        have hc1 : (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun
            ((C.d (p + 1)).toFun ((modCastHom C.obj (by omega : p + 1 - 1 + 1 = p + 1)).toFun
              ((hC (p + 1 - 1)).toFun ((modCastHom C.obj (by omega : p = p + 1 - 1)).toFun c)))) =
            (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((hC p).toFun c)) := by
          have hg : ∀ (q : Int) (hq : p = q) (hq1 : q + 1 = p + 1),
              (modCastHom C.obj hq1).toFun ((hC q).toFun ((modCastHom C.obj hq).toFun c)) = (hC p).toFun c := by
            intro q hq hq1; subst hq; rfl
          rw [hg (p + 1 - 1) (by omega) (by omega)]
        have hc2 : (modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun
            ((hC (p - 1)).toFun ((modCastHom C.obj (by omega : p - 1 + 1 - 1 = p - 1)).toFun
              ((C.d (p - 1 + 1)).toFun ((modCastHom C.obj (by omega : p = p - 1 + 1)).toFun c)))) =
            (modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((hC (p - 1)).toFun ((C.d p).toFun c)) := by
          have hg : ∀ (q : Int) (hq : p = q) (hq1 : q - 1 = p - 1),
              (modCastHom C.obj hq1).toFun ((C.d q).toFun ((modCastHom C.obj hq).toFun c)) = (C.d p).toFun c := by
            intro q hq hq1; subst hq; rfl
          rw [hg (p - 1 + 1) (by omega) (by omega)]
        have hd1 : (modCastHom D.obj (by omega : n + 1 - 1 - p = n - p)).toFun
            ((modCastHom D.obj (by omega : n + 1 - (p + 1) = n + 1 - 1 - p)).toFun
              ((modCastHom D.obj (by omega : n - (p + 1 - 1) = n + 1 - (p + 1))).toFun
                ((modCastHom D.obj (by omega : n - p = n - (p + 1 - 1))).toFun d))) = d := by
          rw [hcast_D2 _ _ _ (by omega) (by omega) (by omega),
              hcast_D2 _ _ _ (by omega) (by omega) (by omega),
              hcast_D2 _ _ _ (by omega) (by omega) rfl]; rfl
        have hd2 : (modCastHom D.obj (by omega : n - 1 + 1 - p = n - p)).toFun
            ((modCastHom D.obj (by omega : n - 1 - (p - 1) = n - 1 + 1 - p)).toFun
              ((modCastHom D.obj (by omega : n - (p - 1 + 1) = n - 1 - (p - 1))).toFun
                ((modCastHom D.obj (by omega : n - p = n - (p - 1 + 1))).toFun d))) = d := by
          rw [hcast_D2 _ _ _ (by omega) (by omega) (by omega),
              hcast_D2 _ _ _ (by omega) (by omega) (by omega),
              hcast_D2 _ _ _ (by omega) (by omega) rfl]; rfl
        change U.add
          ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
            (@kTensorPure K (C.obj p).toKVec (D.obj (n + 1 - 1 - p)).toKVec _ _))
          ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
            (@kTensorPure K (C.obj p).toKVec (D.obj (n - 1 + 1 - p)).toKVec _ _)) =
          @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d
        rw [hcast_obj (n + 1 - 1) (by omega), hcast_obj (n - 1 + 1) (by omega)]
        dsimp only [ModHom.comp, castK]
        rw [hc1, hc2, hd1, hd2]
        have hadd := Quot.sound (AbCong.rel (@KBilinRel.add_left K (C.obj p).toKVec (D.obj (n - p)).toKVec
          ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun ((hC p).toFun c)))
          ((modCastHom C.obj (by omega : p - 1 + 1 = p)).toFun ((hC (p - 1)).toFun ((C.d p).toFun c))) d))
        rw [hC_id p hp c] at hadd
        exact hadd.symm)).down (z.1.1 p)
    have hcross : U.add
        ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
          (applySign _ p ((chainTensorDiffRight C D (n + 1) p).toFun ((HC_comp n p).toFun (z.1.1 (p - 1))))))
        ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
          ((HC_comp (n - 1) p).toFun (applySign _ (p - 1) ((chainTensorDiffRight C D n (p - 1)).toFun (z.1.1 (p - 1)))))) = U.zero := by
      rw [hsign_map (modCastHom _ _).toAbHom, hsign_map (HC_comp (n - 1) p), hsign_map (modCastHom _ _).toAbHom]
      have heq_cross :
          (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
            ((chainTensorDiffRight C D (n + 1) p).toFun ((HC_comp n p).toFun (z.1.1 (p - 1)))) =
          (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
            ((HC_comp (n - 1) p).toFun ((chainTensorDiffRight C D n (p - 1)).toFun (z.1.1 (p - 1)))) :=
        (kTensor_eq_of_pure
          (AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toAbHom
            (AbHom.comp (chainTensorDiffRight C D (n + 1) p).toAbHom (HC_comp n p)))
          (AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toAbHom
            (AbHom.comp (HC_comp (n - 1) p) (chainTensorDiffRight C D n (p - 1)).toAbHom))
          (fun c d => by
            change (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
              (@kTensorPure K (C.obj p).toKVec (D.obj (n + 1 - 1 - p)).toKVec _ _) =
              (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
              (@kTensorPure K (C.obj p).toKVec (D.obj (n - 1 + 1 - p)).toKVec _ _)
            rw [hcast_obj (n + 1 - 1) (by omega), hcast_obj (n - 1 + 1) (by omega)]
            dsimp only [ModHom.comp, castK]
            congr 1
            have hd_eq : ∀ (a b c e : Int) (hab : a = b) (hbc : b - 1 = c) (hae : a - 1 = e) (hec : e = c) (u : (D.obj a).Carrier),
                (modCastHom D.obj hbc).toFun ((D.d b).toFun ((modCastHom D.obj hab).toFun u)) =
                (modCastHom D.obj hec).toFun ((modCastHom D.obj hae).toFun ((D.d a).toFun u)) := by
              intro a b c e hab hbc hae hec u; subst hab; subst hae; subst hec; rfl
            rw [hcast_D2 _ _ _ (by omega) (by omega) (by omega),
                hcast_D2 _ _ _ (by omega) (by omega) (by omega)]
            exact hd_eq (n - (p - 1)) (n + 1 - p) (n - p) (n - 1 - (p - 1)) (by omega) (by omega) (by omega) (by omega) d)).down (z.1.1 (p - 1))
      rw [heq_cross, hsign_cancel]
    have hrearr : ∀ a b c d : U.Carrier, U.add (U.add a b) (U.add c d) = U.add (U.add a c) (U.add b d) := by
      intro a b c d
      rw [U.add_assoc, ← U.add_assoc b c d, U.add_comm b c, U.add_assoc c b d, ← U.add_assoc]
    exact (hrearr _ _ _ _).trans (by rw [hdiag, hcross, U.add_zero])
  -- Similarly for HD on any cycle z' in degree n:
  -- For ¬ P p: (cast (d_{n+1} (HD n z')))_p = z'_p;
  -- For P p (when z'_p = 0): (cast (d_{n+1} (HD n z')))_p = 0!
  have hHD_gen : ∀ (z' : (ZCycles (chainTensor C D) n).Carrier) (p : Int),
      (¬ P p → ((modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun
        (((chainTensor C D).d (n + 1)).toFun (HD n z'.1))).1 p = z'.1.1 p) ∧
      (z'.1.1 p = (ModTensor K (C.obj p) (D.obj (n - p))).zero →
        ((modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun
        (((chainTensor C D).d (n + 1)).toFun (HD n z'.1))).1 p = (ModTensor K (C.obj p) (D.obj (n - p))).zero) := by
    intro z' p
    have hz'_d : (ModTensor K (C.obj p) (D.obj (n - 1 - p))).add
        ((chainTensorDiffLeft C D n p).toFun (z'.1.1 (p + 1)))
        (applySign _ p ((chainTensorDiffRight C D n p).toFun (z'.1.1 p))) =
      (ModTensor K (C.obj p) (D.obj (n - 1 - p))).zero :=
      congrArg (fun u => u.1 p) z'.2
    have hcast_p : ∀ (m : Int) (hm : m = n) (u : ((chainTensor C D).obj m).Carrier),
        ((modCastHom (chainTensor C D).obj hm).toFun u).1 p =
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) hm).toFun (u.1 p) := by
      intro m hm u; subst hm; rfl
    let U := ModTensor K (C.obj p) (D.obj (n - p))
    have hsign_flip : signEven (p + 1) = !signEven p := by
      dsimp only [signEven]
      have hmod : (p + 1) % 2 = if p % 2 = 0 then 1 else 0 := by omega
      rw [hmod]; by_cases h : p % 2 = 0 <;> simp [h]
    have hsign_map : ∀ {A : Ring} {M₁ M₂ : Mod A} (g : AbHom M₁.toAbGroup M₂.toAbGroup) (q : Int) (u : M₁.Carrier),
        g.toFun (applySign M₁ q u) = applySign M₂ q (g.toFun u) := fun g q u => by
      dsimp only [applySign]; cases signEven q with | true => rfl | false => exact g.map_neg u
    have hsign_sq : ∀ (q : Int) (u : U.Carrier), applySign U q (applySign U q u) = u := fun q u => by
      dsimp only [applySign]; cases signEven q with | true => rfl | false => exact ab_neg_neg U.toAbGroup u
    have hsign_cancel : ∀ u : U.Carrier, U.add (applySign U (p + 1) u) (applySign U p u) = U.zero := fun u => by
      dsimp only [applySign]; rw [hsign_flip]
      cases signEven p with
      | true => exact U.add_left_neg u
      | false => rw [U.add_comm]; exact U.add_left_neg u
    have hcast_obj : ∀ (m : Int) (hm : m = n) (c : (C.obj p).Carrier) (d : (D.obj (m - p)).Carrier),
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) hm).toFun (@kTensorPure K (C.obj p).toKVec (D.obj (m - p)).toKVec c d) =
        @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c ((modCastHom D.obj (by omega : m - p = n - p)).toFun d) := by
      intro m hm c d; subst hm; rfl
    have hcast_D2 : ∀ (a b c : Int) (hab : a = b) (hbc : b = c) (hac : a = c) (d : (D.obj a).Carrier),
        (modCastHom D.obj hbc).toFun ((modCastHom D.obj hab).toFun d) = (modCastHom D.obj hac).toFun d := by
      intro a b c hab hbc hac d; subst hab; subst hbc; rfl
    have h0 : (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
        (applySign _ p ((HD_comp (n - 1) p).toFun
          ((ModTensor K (C.obj p) (D.obj (n - 1 - p))).add
            ((chainTensorDiffLeft C D n p).toFun (z'.1.1 (p + 1)))
            (applySign _ p ((chainTensorDiffRight C D n p).toFun (z'.1.1 p)))))) = U.zero := by
      rw [hz'_d, (HD_comp (n - 1) p).map_zero]
      dsimp only [applySign]; cases signEven p with
      | true => exact (modCastHom _ _).map_zero
      | false => exact (congrArg (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
          (ab_neg_zero (ModTensor K (C.obj p) (D.obj (n - 1 + 1 - p))).toAbGroup)).trans (modCastHom _ _).map_zero
    have hcross_eq :
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
          ((chainTensorDiffLeft C D (n + 1) p).toFun ((HD_comp n (p + 1)).toFun (z'.1.1 (p + 1)))) =
        (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
          ((HD_comp (n - 1) p).toFun ((chainTensorDiffLeft C D n p).toFun (z'.1.1 (p + 1)))) :=
      (kTensor_eq_of_pure
        (AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toAbHom
          (AbHom.comp (chainTensorDiffLeft C D (n + 1) p).toAbHom (HD_comp n (p + 1))))
        (AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toAbHom
          (AbHom.comp (HD_comp (n - 1) p) (chainTensorDiffLeft C D n p).toAbHom))
        (fun c d => by
          change (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
            (@kTensorPure K (C.obj p).toKVec (D.obj (n + 1 - 1 - p)).toKVec _ _) =
            (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
            (@kTensorPure K (C.obj p).toKVec (D.obj (n - 1 + 1 - p)).toKVec _ _)
          rw [hcast_obj (n + 1 - 1) (by omega), hcast_obj (n - 1 + 1) (by omega)]
          congr 1
          have hh_eq : ∀ (a b c : Int) (hab : a = b) (hbc : b + 1 = c) (hac : a + 1 = c) (u : (D.obj a).Carrier),
              (modCastHom D.obj hac).toFun ((hD a).toFun u) =
              (modCastHom D.obj hbc).toFun ((hD b).toFun ((modCastHom D.obj hab).toFun u)) := by
            intro a b c hab hbc hac u; subst hab; rfl
          dsimp only [ModHom.comp]
          rw [hcast_D2 _ _ _ (by omega) (by omega) (by omega),
              hcast_D2 _ _ _ (by omega) (by omega) (by omega),
              hcast_D2 _ _ _ (by omega) (by omega) (by omega)]
          exact hh_eq (n - (p + 1)) (n - 1 - p) (n - p) (by omega) (by omega) (by omega) d)).down (z'.1.1 (p + 1))
    constructor
    · intro hnp
      rw [hcast_p (n + 1 - 1) (by omega),
          ← U.add_zero ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun _), ← h0]
      change U.add
        ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
          ((ModTensor K (C.obj p) (D.obj (n + 1 - 1 - p))).add
            ((chainTensorDiffLeft C D (n + 1) p).toFun (applySign _ (p + 1) ((HD_comp n (p + 1)).toFun (z'.1.1 (p + 1)))))
            (applySign _ p ((chainTensorDiffRight C D (n + 1) p).toFun (applySign _ p ((HD_comp n p).toFun (z'.1.1 p)))))))
        _ = z'.1.1 p
      rw [(modCastHom _ _).map_add, (HD_comp (n - 1) p).map_add]
      have hsign_add : ∀ (q : Int) (a b : (ModTensor K (C.obj p) (D.obj (n - 1 + 1 - p))).Carrier),
          applySign _ q ((ModTensor K (C.obj p) (D.obj (n - 1 + 1 - p))).add a b) =
          (ModTensor K (C.obj p) (D.obj (n - 1 + 1 - p))).add (applySign _ q a) (applySign _ q b) := fun q a b => by
        dsimp only [applySign]; cases signEven q with | true => rfl | false => exact ab_neg_add _ a b
      rw [hsign_add, (modCastHom _ _).map_add]
      rw [hsign_map (chainTensorDiffLeft C D (n + 1) p).toAbHom, hsign_map (modCastHom _ _).toAbHom,
          hsign_map (chainTensorDiffRight C D (n + 1) p).toAbHom, hsign_map (modCastHom _ _).toAbHom,
          hsign_map (modCastHom _ _).toAbHom, hsign_map (modCastHom _ _).toAbHom,
          hsign_map (HD_comp (n - 1) p), hsign_map (modCastHom _ _).toAbHom, hsign_map (modCastHom _ _).toAbHom]
      rw [hsign_sq p, hsign_sq p, hcross_eq]
      have hdiagD : U.add
          ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
            ((chainTensorDiffRight C D (n + 1) p).toFun ((HD_comp n p).toFun (z'.1.1 p))))
          ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
            ((HD_comp (n - 1) p).toFun ((chainTensorDiffRight C D n p).toFun (z'.1.1 p)))) = z'.1.1 p := by
        let R1 : AbHom U.toAbGroup U.toAbGroup :=
          AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toAbHom
            (AbHom.comp (chainTensorDiffRight C D (n + 1) p).toAbHom (HD_comp n p))
        let R2 : AbHom U.toAbGroup U.toAbGroup :=
          AbHom.comp (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toAbHom
            (AbHom.comp (HD_comp (n - 1) p) (chainTensorDiffRight C D n p).toAbHom)
        let Rsum : AbHom U.toAbGroup U.toAbGroup :=
          { toFun := fun u => U.add (R1.toFun u) (R2.toFun u)
            map_zero := by rw [R1.map_zero, R2.map_zero, U.zero_add]
            map_add := fun a b => by
              rw [R1.map_add, R2.map_add, U.add_assoc, ← U.add_assoc (R1.toFun b), U.add_comm (R1.toFun b) (R2.toFun a),
                  U.add_assoc (R2.toFun a), ← U.add_assoc]
            map_neg := fun a => by rw [R1.map_neg, R2.map_neg, ab_neg_add] }
        exact (kTensor_eq_of_pure Rsum (ModHom.id U).toAbHom (fun c d => by
          change U.add
            ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
              (@kTensorPure K (C.obj p).toKVec (D.obj (n + 1 - 1 - p)).toKVec c _))
            ((modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n - 1 + 1 = n)).toFun
              (@kTensorPure K (C.obj p).toKVec (D.obj (n - 1 + 1 - p)).toKVec c _)) =
            @kTensorPure K (C.obj p).toKVec (D.obj (n - p)).toKVec c d
          rw [hcast_obj (n + 1 - 1) (by omega), hcast_obj (n - 1 + 1) (by omega)]
          have hd1 : (modCastHom D.obj (by omega : n + 1 - 1 - p = n - p)).toFun
              ((modCastHom D.obj (by omega : n + 1 - p - 1 = n + 1 - 1 - p)).toFun
                ((D.d (n + 1 - p)).toFun ((modCastHom D.obj (by omega : n - p + 1 = n + 1 - p)).toFun ((hD (n - p)).toFun d)))) =
              (modCastHom D.obj (by omega : n - p + 1 - 1 = n - p)).toFun ((D.d (n - p + 1)).toFun ((hD (n - p)).toFun d)) := by
            have hg : ∀ (a b : Int) (hab : a = b) (hb : b - 1 = n - p) (ha : a - 1 = n - p) (u : (D.obj a).Carrier),
                (modCastHom D.obj hb).toFun ((D.d b).toFun ((modCastHom D.obj hab).toFun u)) =
                (modCastHom D.obj ha).toFun ((D.d a).toFun u) := by
              intro a b hab hb ha u; subst hab; rfl
            rw [hcast_D2 _ _ _ (by omega) (by omega) (by omega)]
            exact hg (n - p + 1) (n + 1 - p) (by omega) (by omega) (by omega) ((hD (n - p)).toFun d)
          have hd2 : (modCastHom D.obj (by omega : n - 1 + 1 - p = n - p)).toFun
              ((modCastHom D.obj (by omega : n - 1 - p + 1 = n - 1 + 1 - p)).toFun
                ((hD (n - 1 - p)).toFun ((modCastHom D.obj (by omega : n - p - 1 = n - 1 - p)).toFun ((D.d (n - p)).toFun d)))) =
              (modCastHom D.obj (by omega : n - p - 1 + 1 = n - p)).toFun ((hD (n - p - 1)).toFun ((D.d (n - p)).toFun d)) := by
            have hg : ∀ (a b : Int) (hab : a = b) (hb : b + 1 = n - p) (ha : a + 1 = n - p) (u : (D.obj a).Carrier),
                (modCastHom D.obj hb).toFun ((hD b).toFun ((modCastHom D.obj hab).toFun u)) =
                (modCastHom D.obj ha).toFun ((hD a).toFun u) := by
              intro a b hab hb ha u; subst hab; rfl
            rw [hcast_D2 _ _ _ (by omega) (by omega) (by omega)]
            exact hg (n - p - 1) (n - 1 - p) (by omega) (by omega) (by omega) ((D.d (n - p)).toFun d)
          dsimp only [ModHom.comp, idK]
          rw [hd1, hd2]
          have hadd := Quot.sound (AbCong.rel (@KBilinRel.add_right K (C.obj p).toKVec (D.obj (n - p)).toKVec c
            ((modCastHom D.obj (by omega : n - p + 1 - 1 = n - p)).toFun ((D.d (n - p + 1)).toFun ((hD (n - p)).toFun d)))
            ((modCastHom D.obj (by omega : n - p - 1 + 1 = n - p)).toFun ((hD (n - p - 1)).toFun ((D.d (n - p)).toFun d)))))
          rw [hD_id p hnp d] at hadd; exact hadd.symm)).down (z'.1.1 p)
      have hrearr : ∀ a b c d : U.Carrier, U.add (U.add a b) (U.add c d) = U.add (U.add a c) (U.add b d) := by
        intro a b c d
        rw [U.add_assoc, ← U.add_assoc b c d, U.add_comm b c, U.add_assoc c b d, ← U.add_assoc]
      exact (hrearr _ _ _ _).trans (by rw [hsign_cancel, U.zero_add, hdiagD])
    · intro hz'p
      rw [hcast_p (n + 1 - 1) (by omega)]
      change (modCastHom (fun k => ModTensor K (C.obj p) (D.obj (k - p))) (by omega : n + 1 - 1 = n)).toFun
        ((ModTensor K (C.obj p) (D.obj (n + 1 - 1 - p))).add
          ((chainTensorDiffLeft C D (n + 1) p).toFun (applySign _ (p + 1) ((HD_comp n (p + 1)).toFun (z'.1.1 (p + 1)))))
          (applySign _ p ((chainTensorDiffRight C D (n + 1) p).toFun (applySign _ p ((HD_comp n p).toFun (z'.1.1 p)))))) = _
      rw [(modCastHom _ _).map_add]
      rw [hz'p, (HD_comp n p).map_zero]
      have hsign0 : ∀ (M : Mod (AlgTensor K R S).toRing) (q : Int), applySign M q M.zero = M.zero := fun M q => by
        dsimp only [applySign]; cases signEven q with | true => rfl | false => exact ab_neg_zero M.toAbGroup
      rw [hsign0, (chainTensorDiffRight C D (n + 1) p).map_zero, hsign0, (modCastHom _ _).map_zero, U.add_zero]
      rw [hsign_map (chainTensorDiffLeft C D (n + 1) p).toAbHom, hsign_map (modCastHom _ _).toAbHom, hcross_eq]
      rw [hz'p, (chainTensorDiffRight C D n p).map_zero, hsign0, (ModTensor K (C.obj p) (D.obj (n - 1 - p))).add_zero] at hz'_d
      rw [hz'_d, (HD_comp (n - 1) p).map_zero, (modCastHom _ _).map_zero, hsign0]
  -- Combine HC and HD!
  intro x
  induction x using Quot.ind with | _ z =>
  apply (zHomology_eq_zero_iff (chainTensor C D) n z).mpr
  let dHC := (modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun
    (((chainTensor C D).d (n + 1)).toFun (HC n z.1))
  let z'val := ((chainTensor C D).obj n).add z.1 (((chainTensor C D).obj n).neg dHC)
  have hz'_cyc : ((chainTensor C D).d n).toFun z'val = ((chainTensor C D).obj (n - 1)).zero := by
    rw [((chainTensor C D).d n).map_add, ((chainTensor C D).d n).map_neg, z.2]
    have hd_dHC : ((chainTensor C D).d n).toFun dHC = ((chainTensor C D).obj (n - 1)).zero := by
      have hgen : ∀ (m : Int) (hm : m = n) (u : ((chainTensor C D).obj (n + 1)).Carrier),
          ((chainTensor C D).d n).toFun ((modCastHom (chainTensor C D).obj hm).toFun
            ((modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = m)).toFun (((chainTensor C D).d (n + 1)).toFun u))) =
          ((chainTensor C D).obj (n - 1)).zero := by
        intro m hm u; subst hm
        have hsq := (chainTensor C D).d_sq (m + 1) u
        have hcast : ∀ (a b : Int) (hab : a = b) (ha : a - 1 = m - 1) (hb : b - 1 = m - 1) (v : ((chainTensor C D).obj a).Carrier),
            (modCastHom (chainTensor C D).obj hb).toFun (((chainTensor C D).d b).toFun ((modCastHom (chainTensor C D).obj hab).toFun v)) =
            (modCastHom (chainTensor C D).obj ha).toFun (((chainTensor C D).d a).toFun v) := by
          intro a b hab ha hb v; subst hab; rfl
        have h1 := hcast (m + 1 - 1) m (by omega) (by omega) rfl (((chainTensor C D).d (m + 1)).toFun u)
        rw [hsq, (modCastHom _ _).map_zero] at h1; exact h1
      exact hgen (n + 1 - 1) (by omega) (HC n z.1)
    rw [hd_dHC, ab_neg_zero, ((chainTensor C D).obj (n - 1)).zero_add]
  let z' : (ZCycles (chainTensor C D) n).Carrier := ⟨z'val, hz'_cyc⟩
  refine ⟨((chainTensor C D).obj (n + 1)).add (HC n z.1) (HD n z'.1), ?_⟩
  rw [((chainTensor C D).d (n + 1)).map_add]
  have hcast_add : ∀ a b,
      (modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun (((chainTensor C D).obj (n + 1 - 1)).add a b) =
      ((chainTensor C D).obj n).add
        ((modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun a)
        ((modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).toFun b) :=
    (modCastHom (chainTensor C D).obj (by omega : n + 1 - 1 = n)).map_add
  have hmp : ∀ (m : Int) (hm : m = n) (u : ((chainTensor C D).obj m).Carrier),
      Eq.mp (congrArg (fun k => ((chainTensor C D).obj k).Carrier) hm) u = (modCastHom (chainTensor C D).obj hm).toFun u := by
    intro m hm u; subst hm; rfl
  rw [hmp (n + 1 - 1) (by omega), hcast_add]
  apply Subtype.ext; funext p
  by_cases hp : P p
  · have hz'p : z'.1.1 p = (ModTensor K (C.obj p) (D.obj (n - p))).zero := by
      change (ModTensor K (C.obj p) (D.obj (n - p))).add (z.1.1 p)
        ((ModTensor K (C.obj p) (D.obj (n - p))).neg (dHC.1 p)) = _
      rw [hHC_eq z p hp, ab_add_right_neg]
    change z.1.1 p = (ModTensor K (C.obj p) (D.obj (n - p))).add (dHC.1 p) _
    rw [(hHD_gen z' p).2 hz'p, (ModTensor K (C.obj p) (D.obj (n - p))).add_zero, hHC_eq z p hp]
  · change z.1.1 p = (ModTensor K (C.obj p) (D.obj (n - p))).add (dHC.1 p) _
    rw [(hHD_gen z' p).1 hp]
    change z.1.1 p = (ModTensor K (C.obj p) (D.obj (n - p))).add (dHC.1 p)
      ((ModTensor K (C.obj p) (D.obj (n - p))).add (z.1.1 p)
        ((ModTensor K (C.obj p) (D.obj (n - p))).neg (dHC.1 p)))
    let U := ModTensor K (C.obj p) (D.obj (n - p))
    rw [U.add_comm (z.1.1 p), ← U.add_assoc, ab_add_right_neg, U.zero_add]

private theorem part5_chainTensor (K : KField) (R S : KAlg K)
    (C : ZChainCx R.toRing) (D : ZChainCx S.toRing) :
    (IsConnective C → IsConnective D → IsConnective (chainTensor C D)) ∧
    (IsCoconnective C → IsCoconnective D → IsCoconnective (chainTensor C D)) := by
  constructor
  · intro hC hD n hn
    rcases zchain_contracting_homotopy_neg C hC with ⟨hC_map, hC_id⟩
    rcases zchain_contracting_homotopy_neg D hD with ⟨hD_map, hD_id⟩
    exact chainTensor_homotopy_vanish C D n (fun p => p < 0) hC_map hC_id hD_map
      (fun p hp => hD_id (n - p) (by omega))
  · intro hC hD n hn
    rcases zchain_contracting_homotopy_pos C hC with ⟨hC_map, hC_id⟩
    rcases zchain_contracting_homotopy_pos D hD with ⟨hD_map, hD_id⟩
    exact chainTensor_homotopy_vanish C D n (fun p => 0 < p) hC_map hC_id hD_map
      (fun p hp => hD_id (n - p) (by omega))

/-! ### Part 5c: Concrete Witness over `F2Field` -/

private def F2RegMod : Mod F2Field.toKAlg.toRing where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  act := Bool.and
  act_add := fun r a b => by cases r <;> cases a <;> cases b <;> rfl
  add_act := fun r s a => by cases r <;> cases s <;> cases a <;> rfl
  mul_act := fun r s a => by cases r <;> cases s <;> cases a <;> rfl
  one_act := fun a => by cases a <;> rfl

private def degComplex (k : Int) : ZChainCx F2Field.toKAlg.toRing where
  obj := fun n => if n = k then F2RegMod else ZeroMod F2Field.toKAlg.toRing
  d := fun _ => ModHom.zero _ _
  d_sq := fun _ _ => rfl

private theorem part5_witness :
    ∃ (C D : ZChainCx F2Field.toKAlg.toRing),
      IsConnective C ∧ IsStrictlyCoconnective D ∧
      IsConnective (chainTensor C D) ∧ IsCoconnective (chainTensor C D) ∧
      ¬ IsZeroMod (ZHomology (chainTensor C D) 0) := by
  let C := degComplex 1
  let D := degComplex (-1)
  have hzero_eq : ∀ {M : Mod F2Field.toKAlg.toRing}, M = ZeroMod F2Field.toKAlg.toRing →
      ∀ x : M.Carrier, x = M.zero := by intro M h x; subst h; rfl
  have hzero_at : ∀ (k n : Int), n ≠ k → IsZeroMod (ZHomology (degComplex k) n) := by
    intro k n hne x
    induction x using Quot.ind with | _ z =>
    apply (zHomology_eq_zero_iff (degComplex k) n z).mpr
    refine ⟨((degComplex k).obj (n + 1)).zero, ?_⟩
    have hz : (degComplex k).obj n = ZeroMod F2Field.toKAlg.toRing := by
      dsimp only [degComplex]; rw [if_neg hne]
    exact (hzero_eq hz z.1).trans (hzero_eq hz _).symm
  have hC : IsConnective C := fun n hn => hzero_at 1 n (by omega)
  have hD : IsStrictlyCoconnective D := fun n hn => hzero_at (-1) n (by omega)
  have hCD_zero : ∀ n : Int, n ≠ 0 → IsZeroMod (ZHomology (chainTensor C D) n) := by
    intro n hn x
    induction x using Quot.ind with | _ z =>
    apply (zHomology_eq_zero_iff (chainTensor C D) n z).mpr
    refine ⟨((chainTensor C D).obj (n + 1)).zero, ?_⟩
    rw [((chainTensor C D).d (n + 1)).map_zero]
    have hcast0 : Eq.mp (congrArg (fun k => ((chainTensor C D).obj k).Carrier) (by omega : n + 1 - 1 = n))
        ((chainTensor C D).obj (n + 1 - 1)).zero = ((chainTensor C D).obj n).zero := by
      have h : ∀ (m : Int) (hm : m = n), Eq.mp (congrArg (fun k => ((chainTensor C D).obj k).Carrier) hm)
          ((chainTensor C D).obj m).zero = ((chainTensor C D).obj n).zero := by intro m hm; subst hm; rfl
      exact h (n + 1 - 1) (by omega)
    rw [hcast0]
    apply Subtype.ext; funext p
    by_cases hp : p = 1
    · have hq : n - p ≠ -1 := by omega
      let T := ModTensor F2Field (C.obj p) (D.obj (n - p))
      exact (kTensor_eq_of_pure (ModHom.id T).toAbHom (ModHom.zero T T).toAbHom (fun a b => by
        have hb : b = (D.obj (n - p)).zero :=
          hzero_eq (show D.obj (n - p) = ZeroMod F2Field.toKAlg.toRing by dsimp only [D, degComplex]; rw [if_neg hq]) b
        rw [hb]; exact kTensorPure_zero_right (C.obj p).toKVec (D.obj (n - p)).toKVec a)).down (z.1.1 p)
    · let T := ModTensor F2Field (C.obj p) (D.obj (n - p))
      exact (kTensor_eq_of_pure (ModHom.id T).toAbHom (ModHom.zero T T).toAbHom (fun a b => by
        have ha : a = (C.obj p).zero :=
          hzero_eq (show C.obj p = ZeroMod F2Field.toKAlg.toRing by dsimp only [C, degComplex]; rw [if_neg hp]) a
        rw [ha]; exact kTensorPure_zero_left (C.obj p).toKVec (D.obj (n - p)).toKVec b)).down (z.1.1 p)
  have hCD_nz : ¬ IsZeroMod (ZHomology (chainTensor C D) 0) := by
    intro h0
    let zFun : ∀ p : Int, (ModTensor F2Field (C.obj p) (D.obj (0 - p))).Carrier := fun p =>
      if hp : p = 1 then
        Eq.mpr (congrArg (fun k => (ModTensor F2Field (C.obj k) (D.obj (0 - k))).Carrier) hp)
          (@kTensorPure F2Field (C.obj 1).toKVec (D.obj (0 - 1)).toKVec true true)
      else (ModTensor F2Field (C.obj p) (D.obj (0 - p))).zero
    let zObj : ((chainTensor C D).obj 0).Carrier := ⟨zFun, ⟨2, fun p hp => by
      have hne : p ≠ 1 := by omega
      dsimp only [zFun]; rw [dif_neg hne]⟩⟩
    have hdiff_zero : ∀ (k p : Int) (u : (ModTensor F2Field (C.obj (p + 1)) (D.obj (k - (p + 1)))).Carrier)
        (v : (ModTensor F2Field (C.obj p) (D.obj (k - p))).Carrier),
        (chainTensorDiffLeft C D k p).toFun u = (ModTensor F2Field (C.obj p) (D.obj (k - 1 - p))).zero ∧
        (chainTensorDiffRight C D k p).toFun v = (ModTensor F2Field (C.obj p) (D.obj (k - 1 - p))).zero := by
      intro k p u v
      let U := ModTensor F2Field (C.obj p) (D.obj (k - 1 - p))
      constructor
      · exact (kTensor_eq_of_pure (chainTensorDiffLeft C D k p).toAbHom
          (ModHom.zero (ModTensor F2Field (C.obj (p + 1)) (D.obj (k - (p + 1)))) U).toAbHom
          (fun a b => by
            have h0 : (modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun a) = (C.obj p).zero :=
              (modCastHom C.obj (by omega : p + 1 - 1 = p)).map_zero
            change @kTensorPure F2Field (C.obj p).toKVec (D.obj (k - 1 - p)).toKVec
              ((modCastHom C.obj (by omega : p + 1 - 1 = p)).toFun ((C.d (p + 1)).toFun a)) _ = U.zero
            rw [h0]; exact kTensorPure_zero_left _ _ _)).down u
      · exact (kTensor_eq_of_pure (chainTensorDiffRight C D k p).toAbHom
          (ModHom.zero (ModTensor F2Field (C.obj p) (D.obj (k - p))) U).toAbHom
          (fun a b => by
            have h0 : (modCastHom D.obj (by omega : k - p - 1 = k - 1 - p)).toFun ((D.d (k - p)).toFun b) = (D.obj (k - 1 - p)).zero :=
              (modCastHom D.obj (by omega : k - p - 1 = k - 1 - p)).map_zero
            change @kTensorPure F2Field (C.obj p).toKVec (D.obj (k - 1 - p)).toKVec a
              ((modCastHom D.obj (by omega : k - p - 1 = k - 1 - p)).toFun ((D.d (k - p)).toFun b)) = U.zero
            rw [h0]; exact kTensorPure_zero_right _ _ _)).down v
    have hz_cyc : ((chainTensor C D).d 0).toFun zObj = ((chainTensor C D).obj (0 - 1)).zero := by
      apply Subtype.ext; funext p
      have ⟨hL, hR⟩ := hdiff_zero 0 p (zObj.1 (p + 1)) (zObj.1 p)
      let U := ModTensor F2Field (C.obj p) (D.obj (0 - 1 - p))
      have hsign0 : applySign U p U.zero = U.zero := by
        dsimp only [applySign]; cases signEven p with | true => rfl | false => exact ab_neg_zero U.toAbGroup
      change U.add ((chainTensorDiffLeft C D 0 p).toFun (zObj.1 (p + 1)))
        (applySign U p ((chainTensorDiffRight C D 0 p).toFun (zObj.1 p))) = U.zero
      rw [hL, hR, hsign0, U.zero_add]
    rcases (zHomology_eq_zero_iff (chainTensor C D) 0 ⟨zObj, hz_cyc⟩).mp (h0 (Quot.mk _ ⟨zObj, hz_cyc⟩)) with ⟨w, hw⟩
    have hdw0 : ((chainTensor C D).d (0 + 1)).toFun w = ((chainTensor C D).obj (0 + 1 - 1)).zero := by
      apply Subtype.ext; funext p
      have ⟨hL, hR⟩ := hdiff_zero (0 + 1) p (w.1 (p + 1)) (w.1 p)
      let U := ModTensor F2Field (C.obj p) (D.obj (0 + 1 - 1 - p))
      have hsign0 : applySign U p U.zero = U.zero := by
        dsimp only [applySign]; cases signEven p with | true => rfl | false => exact ab_neg_zero U.toAbGroup
      change U.add ((chainTensorDiffLeft C D (0 + 1) p).toFun (w.1 (p + 1)))
        (applySign U p ((chainTensorDiffRight C D (0 + 1) p).toFun (w.1 p))) = U.zero
      rw [hL, hR, hsign0, U.zero_add]
    rw [hdw0] at hw
    have hz1 : zObj.1 1 = (ModTensor F2Field (C.obj 1) (D.obj (0 - 1))).zero := congrArg (fun u => u.1 1) hw
    dsimp only [zObj, zFun] at hz1
    let ev : AbHom (ModTensor F2Field (C.obj 1) (D.obj (0 - 1))).toAbGroup F2Field.toAbGroup :=
      kTensorLift (fun a b => Bool.and a b)
        (fun a₁ a₂ b => by cases a₁ <;> cases a₂ <;> cases b <;> rfl)
        (fun a b₁ b₂ => by cases a <;> cases b₁ <;> cases b₂ <;> rfl)
        (fun c a b => by cases c <;> cases a <;> cases b <;> rfl)
    have h1 := congrArg ev.toFun hz1
    exact Bool.noConfusion h1
  exact ⟨C, D, hC, hD, fun n hn => hCD_zero n (by omega), fun n hn => hCD_zero n (by omega), hCD_nz⟩

end OMA_mo_231763

theorem OMA.solution : type_of% @OMA.S_mo_231763.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C t
    exact ⟨OMA_mo_231763.part1_leNeg1_iff C t,
           OMA_mo_231763.part1_ge0_iff C t,
           OMA_mo_231763.part1_unique C t⟩
  · exact OMA_mo_231763.part2_main
  · exact ⟨OMA_mo_231763.torsionPair_gen, OMA_mo_231763.part3_tensor⟩
  · exact OMA_mo_231763.part4_main
  · exact ⟨OMA_mo_231763.part5_hrs_tilt,
           OMA_mo_231763.part5_chainTensor,
           OMA_mo_231763.part5_witness⟩

