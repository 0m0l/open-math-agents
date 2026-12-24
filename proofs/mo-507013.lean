import OMAStatements.S_mo_507013
import Mathlib.Tactic.Abel

open OMA.S_mo_507013

namespace OMA.P_mo_507013

instance instZ (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance instAd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance instN (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_eq (A : AbGroup) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem neg_eq (A : AbGroup) (a : A.Carrier) : A.neg a = -a := rfl
theorem zero_eq (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl

theorem tf_add {A B : AbGroup} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
theorem tf_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (-a) = -f.toFun a := f.map_neg a
theorem tf_zero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := f.map_zero

theorem hom_ext {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  (abHom_ext h).down

def Bij {A B : AbGroup} (f : AbHom A B) : Prop :=
  (∀ a b, f.toFun a = f.toFun b → a = b) ∧ (∀ b, ∃ a, f.toFun a = b)

theorem bij_of_iso {A B : AbGroup} {f : AbHom A B} (h : IsAbIso f) : Bij f := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨fun a b hab => ?_, fun b => ⟨g.toFun b, ?_⟩⟩
  · have e1 : g.toFun (f.toFun a) = a := congrArg (fun k => AbHom.toFun k a) h1
    have e2 : g.toFun (f.toFun b) = b := congrArg (fun k => AbHom.toFun k b) h1
    rw [← e1, ← e2, hab]
  · exact congrArg (fun k => AbHom.toFun k b) h2

theorem iso_of_bij {A B : AbGroup} {f : AbHom A B} (h : Bij f) : IsAbIso f := by
  obtain ⟨hi, hs⟩ := h
  let g : B.Carrier → A.Carrier := fun b => Classical.choose (hs b)
  have hg : ∀ b, f.toFun (g b) = b := fun b => Classical.choose_spec (hs b)
  refine ⟨⟨g, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply hi; rw [hg, f.map_zero]
  · intro x y; apply hi; rw [f.map_add, hg, hg, hg]
  · intro x; apply hi; rw [f.map_neg, hg, hg]
  · apply hom_ext; intro a; apply hi; exact hg _
  · apply hom_ext; intro b; exact hg b

theorem bij_comp {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C} (hf : Bij f) (hg : Bij g) :
    Bij (AbHom.comp g f) := by
  refine ⟨fun a b h => hf.1 _ _ (hg.1 _ _ h), fun c => ?_⟩
  obtain ⟨b, rfl⟩ := hg.2 c
  obtain ⟨a, rfl⟩ := hf.2 b
  exact ⟨a, rfl⟩

theorem abIso_symm {A B : AbGroup} : AbIso A B → AbIso B A := fun ⟨_, g, h1, h2⟩ => ⟨g, _, h2, h1⟩

theorem abIso_trans {A B C : AbGroup} : AbIso A B → AbIso B C → AbIso A C := fun ⟨f, hf⟩ ⟨g, hg⟩ =>
  ⟨AbHom.comp g f, iso_of_bij (bij_comp (bij_of_iso hf) (bij_of_iso hg))⟩

theorem bij_of_square {A B C D : AbGroup} {f : AbHom A B} {a : AbHom B D} {c : AbHom A C}
    {b : AbHom C D} (hsq : ∀ x, a.toFun (f.toFun x) = b.toFun (c.toFun x))
    (ha : Bij a) (hb : Bij b) (hc : Bij c) : Bij f := by
  refine ⟨fun x y h => ?_, fun w => ?_⟩
  · apply hc.1; apply hb.1; rw [← hsq, ← hsq, h]
  · obtain ⟨u, hu⟩ := hb.2 (a.toFun w)
    obtain ⟨x, rfl⟩ := hc.2 u
    exact ⟨x, ha.1 _ _ (by rw [hsq, hu])⟩

/-! colimits -/

theorem colimRel_refl (D : DirSystem) (p : Σ i : D.Idx, (D.obj i).Carrier) : ColimRel D p p :=
  ⟨p.1, D.le_refl _, D.le_refl _, rfl⟩

theorem colimRel_symm {D : DirSystem} {p q : Σ i : D.Idx, (D.obj i).Carrier} :
    ColimRel D p q → ColimRel D q p := fun ⟨k, h1, h2, h⟩ => ⟨k, h2, h1, h.symm⟩

theorem colimRel_trans {D : DirSystem} {p q r : Σ i : D.Idx, (D.obj i).Carrier} :
    ColimRel D p q → ColimRel D q r → ColimRel D p r := by
  rintro ⟨k1, h1, h2, e1⟩ ⟨k2, h3, h4, e2⟩
  refine ⟨D.join k1 k2, D.le_trans h1 (D.le_join_left k1 k2),
    D.le_trans h4 (D.le_join_right k1 k2), ?_⟩
  rw [D.map_comp h1 (D.le_join_left k1 k2), D.map_comp h4 (D.le_join_right k1 k2), e1, ← e2,
    ← D.map_comp h2 (D.le_join_left k1 k2), ← D.map_comp h3 (D.le_join_right k1 k2)]

theorem colim_exact {D : DirSystem} {p q : Σ i : D.Idx, (D.obj i).Carrier}
    (h : (Quot.mk (ColimRel D) p : (Colim D).Carrier) = Quot.mk _ q) : ColimRel D p q := by
  let F : Quot (ColimRel D) → Prop := Quot.lift (fun r => ColimRel D p r)
    (fun a b hab => propext ⟨fun h1 => colimRel_trans h1 hab,
      fun h2 => colimRel_trans h2 (colimRel_symm hab)⟩)
  exact (congrArg F h).mp (colimRel_refl D p)

theorem colimIn_map (D : DirSystem) {i j : D.Idx} (h : D.le i j) (a : (D.obj i).Carrier) :
    (colimIn D j).toFun ((D.map h).toFun a) = (colimIn D i).toFun a :=
  Quot.sound ⟨j, D.le_refl _, h, D.map_id _ _⟩

theorem colim_surj (D : DirSystem) (a : (Colim D).Carrier) :
    ∃ i, ∃ t : (D.obj i).Carrier, (colimIn D i).toFun t = a := by
  induction a using Quot.ind with
  | _ p => exact ⟨p.1, p.2, rfl⟩

def colimLift (D : DirSystem) {B : AbGroup} (ψ : ∀ i, AbHom (D.obj i) B)
    (hψ : ∀ {i j} (h : D.le i j) (a : (D.obj i).Carrier), (ψ j).toFun ((D.map h).toFun a) = (ψ i).toFun a) :
    AbHom (Colim D) B where
  toFun := Quot.lift (fun p => (ψ p.1).toFun p.2) (by
    rintro p q ⟨k, h1, h2, e⟩
    show (ψ p.1).toFun p.2 = (ψ q.1).toFun q.2
    rw [← hψ h1, ← hψ h2, e])
  map_zero := (ψ D.i0).map_zero
  map_add := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    show (ψ (D.join p.1 q.1)).toFun ((D.obj _).add _ _) = B.add _ _
    rw [(ψ _).map_add, hψ, hψ]
  map_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    exact (ψ p.1).map_neg p.2

/-! stalks -/

theorem stalk_surj {X : TopSpace} (P : PSh X) (x : X.Pt) (a : (stalk P x).Carrier) :
    ∃ U, ∃ hU : X.mem x U, ∃ t, (stalkIn P x U hU).toFun t = a := by
  induction a using Quot.ind with
  | _ p => exact ⟨p.1.1, p.1.2, p.2, rfl⟩

theorem germ_eq {X : TopSpace} {P : PSh X} {x : X.Pt} {U V : X.Open} {hU : X.mem x U}
    {hV : X.mem x V} {s : (P.sec U).Carrier} {t : (P.sec V).Carrier}
    (h : (stalkIn P x U hU).toFun s = (stalkIn P x V hV).toFun t) :
    ∃ (W : X.Open) (_ : X.mem x W) (h1 : X.le W U) (h2 : X.le W V),
      (P.res h1).toFun s = (P.res h2).toFun t := by
  obtain ⟨⟨W, hW⟩, h1, h2, e⟩ := colim_exact h
  exact ⟨W, hW, h1, h2, e⟩

theorem germ_res {X : TopSpace} (P : PSh X) {U V : X.Open} (hVU : X.le V U)
    (x : X.Pt) (hU : X.mem x U) (hV : X.mem x V) (t : (P.sec U).Carrier) :
    (stalkIn P x U hU).toFun t = (stalkIn P x V hV).toFun ((P.res hVU).toFun t) :=
  (stalkIn_res P hVU x hV t).down

/-! Part 1 -/

theorem part1_sheaf {X : TopSpace} (P : PSh X) : IsSheaf (sheafify P) := by
  intro U ι V hVU hcov
  refine ⟨?_, ?_⟩
  · intro s1 s2 h
    apply Subtype.ext
    funext x hx
    obtain ⟨i, hi⟩ := hcov x hx
    exact congrArg (fun (s : SheafifySec P (V i)) => s.1 x hi) (h i)
  · intro fam hcompat
    let idx : ∀ x, X.mem x U → ι := fun x hx => Classical.choose (hcov x hx)
    have hidx : ∀ x hx, X.mem x (V (idx x hx)) := fun x hx => Classical.choose_spec (hcov x hx)
    have hpt : ∀ i j y (hi : X.mem y (V i)) (hj : X.mem y (V j)),
        (fam i).1 y hi = (fam j).1 y hj := by
      intro i j y hi hj
      exact congrArg (fun (s : SheafifySec P (X.inter (V i) (V j))) =>
        s.1 y ((X.mem_inter y (V i) (V j)).2 ⟨hi, hj⟩)) (hcompat i j)
    refine ⟨⟨fun x hx => (fam (idx x hx)).1 x (hidx x hx), ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨W, hWV, hxW, t, ht⟩ := (fam (idx x hx)).2 x (hidx x hx)
      refine ⟨W, fun y hy => hVU _ y (hWV y hy), hxW, t, ?_⟩
      intro y hyW
      exact (hpt _ (idx x hx) y _ (hWV y hyW)).trans (ht y hyW)
    · intro i
      apply Subtype.ext
      funext y hy
      exact hpt _ _ _ _ _

theorem part1_stalk_bij {X : TopSpace} (P : PSh X) (x : X.Pt) :
    Bij (stalkMap (sheafifyUnit P) x) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨U, hU, s, rfl⟩ := stalk_surj P x a
    obtain ⟨V, hV, t, rfl⟩ := stalk_surj P x b
    have hab' : (stalkIn (sheafify P) x U hU).toFun (((sheafifyUnit P).app U).toFun s) =
        (stalkIn (sheafify P) x V hV).toFun (((sheafifyUnit P).app V).toFun t) := hab
    obtain ⟨W, hW, h1, h2, e⟩ := germ_eq hab'
    exact congrArg (fun (r : SheafifySec P W) => r.1 x hW) e
  · intro b
    obtain ⟨U, hU, s, rfl⟩ := stalk_surj (sheafify P) x b
    obtain ⟨V, hVU, hxV, t, ht⟩ := s.2 x hU
    refine ⟨(stalkIn P x V hxV).toFun t, ?_⟩
    show (stalkIn (sheafify P) x V hxV).toFun (((sheafifyUnit P).app V).toFun t) =
      (stalkIn (sheafify P) x U hU).toFun s
    apply Quot.sound
    refine ⟨⟨V, hxV⟩, fun _ h => h, hVU, ?_⟩
    apply Subtype.ext
    funext y hy
    exact (ht y hy).symm

theorem sheafifyMap_bij {X : TopSpace} {P Q : PSh X} (f : PShHom P Q)
    (hf : ∀ x, Bij (stalkMap f x)) (U : X.Open) : Bij ((sheafifyMap f).app U) := by
  refine ⟨?_, ?_⟩
  · intro s1 s2 h
    apply Subtype.ext
    funext x hx
    apply (hf x).1
    exact congrArg (fun (r : SheafifySec Q U) => r.1 x hx) h
  · intro s
    let g : ∀ x, X.mem x U → (stalk P x).Carrier :=
      fun x hx => Classical.choose ((hf x).2 (s.1 x hx))
    have hg : ∀ x hx, (stalkMap f x).toFun (g x hx) = s.1 x hx :=
      fun x hx => Classical.choose_spec ((hf x).2 (s.1 x hx))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨V, hVU, hxV, u, hu⟩ := s.2 x hx
      obtain ⟨c, hc⟩ := (hf x).2 ((stalkIn Q x V hxV).toFun u)
      obtain ⟨W, hW, t, rfl⟩ := stalk_surj P x c
      have hc' : (stalkIn Q x W hW).toFun ((f.app W).toFun t) = (stalkIn Q x V hxV).toFun u := hc
      obtain ⟨Z, hZ, hZW, hZV, e⟩ := germ_eq hc'
      refine ⟨Z, fun y hy => hVU y (hZV y hy), hZ, (P.res hZW).toFun t, ?_⟩
      intro y hyZ
      apply (hf y).1
      rw [hg]
      show s.1 y _ = (stalkIn Q y Z hyZ).toFun ((f.app Z).toFun ((P.res hZW).toFun t))
      rw [hu y (hZV y hyZ), ← f.nat hZW t, e]
      exact germ_res Q hZV y _ hyZ u
    · apply Subtype.ext
      funext x hx
      exact hg x hx

/-! Part 2 -/

theorem G_iso (G : AbFunctor) {A B : AbGroup} {f : AbHom A B} (hf : IsAbIso f) :
    IsAbIso (G.map f) := by
  obtain ⟨g, h1, h2⟩ := hf
  refine ⟨G.map g, hom_ext (fun x => ?_), hom_ext (fun x => ?_)⟩
  · show (G.map g).toFun ((G.map f).toFun x) = x
    rw [← G.map_comp, h1, G.map_id]
  · show (G.map f).toFun ((G.map g).toFun x) = x
    rw [← G.map_comp, h2, G.map_id]

theorem preExt_square (G : AbFunctor) {X : TopSpace} {P Q : PSh X} (f : PShHom P Q) (x : X.Pt)
    (a : (stalk (preExt G P) x).Carrier) :
    (colimComp G (nbhdDirSystem Q x)).toFun ((stalkMap (preExtMap G f) x).toFun a) =
    (G.map (stalkMap f x)).toFun ((colimComp G (nbhdDirSystem P x)).toFun a) := by
  obtain ⟨U, hU, e, rfl⟩ := stalk_surj _ x a
  show (G.map (colimIn (nbhdDirSystem Q x) ⟨U, hU⟩)).toFun ((G.map (f.app U)).toFun e) =
    (G.map (stalkMap f x)).toFun ((G.map (colimIn (nbhdDirSystem P x) ⟨U, hU⟩)).toFun e)
  have hc : AbHom.comp (colimIn (nbhdDirSystem Q x) ⟨U, hU⟩) (f.app U) =
      AbHom.comp (stalkMap f x) (colimIn (nbhdDirSystem P x) ⟨U, hU⟩) := hom_ext (fun _ => rfl)
  exact (G.map_comp _ _ e).symm.trans ((congrArg (fun k => (G.map k).toFun e) hc).trans
    (G.map_comp _ _ e))

theorem preExt_stalk_bij (G : AbFunctor) (hG : PreservesFilteredColims G) {X : TopSpace}
    {P Q : PSh X} (f : PShHom P Q) (hf : ∀ x, IsAbIso (stalkMap f x)) (x : X.Pt) :
    Bij (stalkMap (preExtMap G f) x) :=
  bij_of_square (preExt_square G f x) (bij_of_iso (hG _)) (bij_of_iso (G_iso G (hf x)))
    (bij_of_iso (hG _))

theorem part2 (G : AbFunctor) (hG : PreservesFilteredColims G) {X : TopSpace} (P : PSh X) :
    (∀ x : X.Pt, AbIso (stalk (shExt G P) x) (G.obj (stalk P x))) ∧
    IsPShIso (sheafifyComp G P) := by
  refine ⟨fun x => ?_, fun U => ?_⟩
  · exact abIso_trans (abIso_symm ⟨_, iso_of_bij (part1_stalk_bij (preExt G P) x)⟩)
      ⟨colimComp G (nbhdDirSystem P x), hG _⟩
  · exact iso_of_bij (sheafifyMap_bij _
      (preExt_stalk_bij G hG _ (fun x => iso_of_bij (part1_stalk_bij P x))) U)

/-! Homology infrastructure -/

def IsCyc (C : ChainCx) : (n : Nat) → (C.obj n).Carrier → Prop
  | 0, _ => True
  | k + 1, c => (C.d k).toFun c = 0

def mkCyc (C : ChainCx) : (n : Nat) → (c : (C.obj n).Carrier) → IsCyc C n c → (Cycles C n).Carrier
  | 0, c, _ => c
  | _ + 1, c, h => ⟨c, h⟩

theorem incl_mkCyc (C : ChainCx) : ∀ n c h, (cycleIncl C n).toFun (mkCyc C n c h) = c
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem isCyc_incl (C : ChainCx) : ∀ n (z : (Cycles C n).Carrier), IsCyc C n ((cycleIncl C n).toFun z)
  | 0, _ => trivial
  | _ + 1, z => z.2

theorem mkCyc_incl (C : ChainCx) : ∀ n z h, mkCyc C n ((cycleIncl C n).toFun z) h = z
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem incl_inj (C : ChainCx) : ∀ n (z z' : (Cycles C n).Carrier),
    (cycleIncl C n).toFun z = (cycleIncl C n).toFun z' → z = z'
  | 0, _, _, h => h
  | _ + 1, _, _, h => Subtype.ext h

def hcl (C : ChainCx) (n : Nat) (c : (C.obj n).Carrier) (h : IsCyc C n c) : (Homology C n).Carrier :=
  Quot.mk _ (mkCyc C n c h)

theorem hcl_congr {C : ChainCx} {n : Nat} {c c' : (C.obj n).Carrier} (e : c = c') {h : IsCyc C n c}
    {h' : IsCyc C n c'} : hcl C n c h = hcl C n c' h' := by subst e; rfl

theorem hcl_surj (C : ChainCx) (n : Nat) (a : (Homology C n).Carrier) :
    ∃ c h, hcl C n c h = a := by
  induction a using Quot.ind with
  | _ z => exact ⟨_, isCyc_incl C n z, congrArg (Quot.mk _) (mkCyc_incl C n z _)⟩

theorem bnd_of_cong (C : ChainCx) (n : Nat) {z1 z2 : (Cycles C n).Carrier}
    (h : AbCong (Cycles C n) (BoundaryRel C n) z1 z2) :
    ∃ w, (cycleIncl C n).toFun z1 = (cycleIncl C n).toFun z2 + (C.d n).toFun w := by
  induction h with
  | rel hr => exact hr
  | refl x => exact ⟨0, by rw [tf_zero, add_zero]⟩
  | symm _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨-w, by rw [hw, tf_neg]; abel⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1, hw1⟩ := ih1
    obtain ⟨w2, hw2⟩ := ih2
    exact ⟨w1 + w2, by rw [hw1, hw2, tf_add]; abel⟩
  | add_congr _ _ ih1 ih2 =>
    obtain ⟨w1, hw1⟩ := ih1
    obtain ⟨w2, hw2⟩ := ih2
    refine ⟨w1 + w2, ?_⟩
    rw [(cycleIncl C n).map_add, (cycleIncl C n).map_add, add_eq, add_eq, hw1, hw2, tf_add]
    abel
  | neg_congr _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨-w, ?_⟩
    rw [(cycleIncl C n).map_neg, (cycleIncl C n).map_neg, neg_eq, neg_eq, hw, tf_neg]
    abel

theorem hcl_eq {C : ChainCx} {n : Nat} {c c' : (C.obj n).Carrier} {h : IsCyc C n c}
    {h' : IsCyc C n c'} (e : hcl C n c h = hcl C n c' h') : ∃ w, c = c' + (C.d n).toFun w := by
  let F : (Homology C n).Carrier → Prop := Quot.lift
    (fun z => ∃ w, c = (cycleIncl C n).toFun z + (C.d n).toFun w)
    (fun z1 z2 hz => by
      obtain ⟨u, hu⟩ := bnd_of_cong C n hz
      apply propext
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨u + w, by rw [hw, hu, tf_add]; abel⟩
      · rintro ⟨w, hw⟩
        exact ⟨w + -u, by rw [hw, hu, tf_add, tf_neg]; abel⟩)
  have h0 : F (hcl C n c h) :=
    show ∃ w, c = (cycleIncl C n).toFun (mkCyc C n c h) + (C.d n).toFun w from
      ⟨0, by rw [incl_mkCyc, tf_zero, add_zero]⟩
  have h1 : ∃ w, c = (cycleIncl C n).toFun (mkCyc C n c' h') + (C.d n).toFun w :=
    (congrArg F e).mp h0
  obtain ⟨w, hw⟩ := h1
  exact ⟨w, by rw [hw, incl_mkCyc]⟩

theorem hcl_eq_of {C : ChainCx} {n : Nat} {c c' : (C.obj n).Carrier} {h : IsCyc C n c}
    {h' : IsCyc C n c'} (w : (C.obj (n + 1)).Carrier) (hw : c = c' + (C.d n).toFun w) :
    hcl C n c h = hcl C n c' h' :=
  Quot.sound (AbCong.rel ⟨w, by rw [incl_mkCyc, incl_mkCyc]; exact hw⟩)

structure ChainMap (C D : ChainCx) where
  φ : ∀ n, AbHom (C.obj n) (D.obj n)
  comm : ∀ n a, (D.d n).toFun ((φ (n + 1)).toFun a) = (φ n).toFun ((C.d n).toFun a)

theorem cm_cyc {C D : ChainCx} (F : ChainMap C D) :
    ∀ n c, IsCyc C n c → IsCyc D n ((F.φ n).toFun c)
  | 0, _, _ => trivial
  | k + 1, c, h => by
    have h' : (C.d k).toFun c = 0 := h
    show (D.d k).toFun ((F.φ (k + 1)).toFun c) = 0
    rw [F.comm k c, h']
    exact tf_zero _

theorem cm_cyc_back {C D : ChainCx} (F : ChainMap C D) (hF : ∀ n, Bij (F.φ n)) :
    ∀ n c, IsCyc D n ((F.φ n).toFun c) → IsCyc C n c
  | 0, _, _ => trivial
  | k + 1, c, h => by
    have h' : (D.d k).toFun ((F.φ (k + 1)).toFun c) = 0 := h
    rw [F.comm k c] at h'
    show (C.d k).toFun c = 0
    exact (hF k).1 _ _ (h'.trans (tf_zero _).symm)

def cycHom {C D : ChainCx} (F : ChainMap C D) (n : Nat) : AbHom (Cycles C n) (Cycles D n) where
  toFun z := mkCyc D n ((F.φ n).toFun ((cycleIncl C n).toFun z)) (cm_cyc F n _ (isCyc_incl C n z))
  map_zero := incl_inj D n _ _ (by
    rw [incl_mkCyc, (cycleIncl C n).map_zero, (F.φ n).map_zero, (cycleIncl D n).map_zero])
  map_add := fun x y => incl_inj D n _ _ (by
    rw [incl_mkCyc, (cycleIncl D n).map_add, incl_mkCyc, incl_mkCyc, (cycleIncl C n).map_add,
      (F.φ n).map_add])
  map_neg := fun x => incl_inj D n _ _ (by
    rw [incl_mkCyc, (cycleIncl D n).map_neg, incl_mkCyc, (cycleIncl C n).map_neg,
      (F.φ n).map_neg])

def homMap {C D : ChainCx} (F : ChainMap C D) (n : Nat) : AbHom (Homology C n) (Homology D n) :=
  abQuotLift (AbHom.comp (abQuotMk _ _) (cycHom F n)) (by
    intro z1 z2 hz
    obtain ⟨w, hw⟩ := hz
    apply Quot.sound
    apply AbCong.rel
    refine ⟨(F.φ (n + 1)).toFun w, ?_⟩
    show (cycleIncl D n).toFun (mkCyc D n _ _) =
      (D.obj n).add ((cycleIncl D n).toFun (mkCyc D n _ _)) _
    rw [incl_mkCyc, incl_mkCyc, hw, (F.φ n).map_add, F.comm])

theorem homMap_hcl {C D : ChainCx} (F : ChainMap C D) (n : Nat) (c : (C.obj n).Carrier)
    (h : IsCyc C n c) : (homMap F n).toFun (hcl C n c h) = hcl D n ((F.φ n).toFun c) (cm_cyc F n c h) :=
  show hcl D n ((F.φ n).toFun ((cycleIncl C n).toFun (mkCyc C n c h))) _ = _ from
    hcl_congr (by rw [incl_mkCyc])

theorem homMap_bij {C D : ChainCx} (F : ChainMap C D) (hF : ∀ n, Bij (F.φ n)) (n : Nat) :
    Bij (homMap F n) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hcl_surj C n a
    obtain ⟨c', hc', rfl⟩ := hcl_surj C n b
    rw [homMap_hcl, homMap_hcl] at hab
    obtain ⟨w, hw⟩ := hcl_eq hab
    obtain ⟨w', rfl⟩ := (hF (n + 1)).2 w
    rw [F.comm, ← tf_add] at hw
    exact hcl_eq_of w' ((hF n).1 _ _ hw)
  · obtain ⟨c, hc, rfl⟩ := hcl_surj D n b
    obtain ⟨c0, rfl⟩ := (hF n).2 c
    exact ⟨hcl C n c0 (cm_cyc_back F hF n c0 hc), by rw [homMap_hcl]⟩

/-! stalks of homology -/

theorem res_res {X : TopSpace} (P : PSh X) {U V W : X.Open} (hVU : X.le V U) (hWV : X.le W V)
    (hWU : X.le W U) (t : (P.sec U).Carrier) :
    (P.res hWV).toFun ((P.res hVU).toFun t) = (P.res hWU).toFun t :=
  (P.res_comp hVU hWV t).symm

theorem isCyc_res {X : TopSpace} (C : PShChainCx X) {U V : X.Open} (h : X.le V U) :
    ∀ n (c : ((C.obj n).sec U).Carrier), IsCyc (C.eval U) n c →
      IsCyc (C.eval V) n (((C.obj n).res h).toFun c)
  | 0, _, _ => trivial
  | k + 1, c, hc => by
    have hc' : ((C.d k).app U).toFun c = 0 := hc
    show ((C.d k).app V).toFun (((C.obj (k + 1)).res h).toFun c) = 0
    rw [← (C.d k).nat h c, hc']
    exact tf_zero _

theorem hres {X : TopSpace} (C : PShChainCx X) {U V : X.Open} (h : X.le V U) :
    ∀ n c hc, ((homologyPSh C n).res h).toFun (hcl (C.eval U) n c hc) =
      hcl (C.eval V) n (((C.obj n).res h).toFun c) (isCyc_res C h n c hc)
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

def germCM {X : TopSpace} (C : PShChainCx X) (x : X.Pt) (U : X.Open) (hU : X.mem x U) :
    ChainMap (C.eval U) (stalkCx C x) where
  φ n := stalkIn (C.obj n) x U hU
  comm _ _ := rfl

def stalkHom {X : TopSpace} (C : PShChainCx X) (x : X.Pt) (n : Nat) :
    AbHom (stalk (homologyPSh C n) x) (Homology (stalkCx C x) n) :=
  colimLift (nbhdDirSystem (homologyPSh C n) x) (fun U => homMap (germCM C x U.1 U.2) n)
    (fun {U V} h a => by
      obtain ⟨c, hc, rfl⟩ := hcl_surj _ n a
      have e1 := hres C h n c hc
      show (homMap (germCM C x V.1 V.2) n).toFun (((homologyPSh C n).res h).toFun (hcl _ n c hc)) = _
      rw [e1]
      exact (homMap_hcl _ n _ _).trans ((hcl_congr (germ_res (C.obj n) h x U.2 V.2 c).symm).trans
        (homMap_hcl _ n c hc).symm))

theorem hcl_surj' {X : TopSpace} (C : PShChainCx X) (U : X.Open) (n : Nat)
    (a : (Homology (C.eval U) n).Carrier) :
    ∃ (c : ((C.obj n).sec U).Carrier) (h : IsCyc (C.eval U) n c), hcl (C.eval U) n c h = a :=
  hcl_surj _ n a

theorem cyc_germ {X : TopSpace} (C : PShChainCx X) (x : X.Pt) (U : X.Open) (hU : X.mem x U) :
    ∀ n (t : ((C.obj n).sec U).Carrier),
      IsCyc (stalkCx C x) n ((stalkIn (C.obj n) x U hU).toFun t) →
      ∃ W, ∃ hW : X.mem x W, ∃ hWU : X.le W U, IsCyc (C.eval W) n (((C.obj n).res hWU).toFun t)
  | 0, _, _ => ⟨U, hU, fun _ h => h, trivial⟩
  | k + 1, t, hc => by
    have hc' : (stalkIn (C.obj k) x U hU).toFun (((C.d k).app U).toFun t) =
        (stalkIn (C.obj k) x X.top (X.mem_top x)).toFun 0 := hc
    obtain ⟨W, hW, h1, h2, e⟩ := germ_eq hc'
    refine ⟨W, hW, h1, ?_⟩
    show ((C.d k).app W).toFun (((C.obj (k + 1)).res h1).toFun t) = 0
    rw [← (C.d k).nat h1 t, e]
    exact tf_zero _

theorem stalkHom_bij {X : TopSpace} (C : PShChainCx X) (x : X.Pt) (n : Nat) :
    Bij (stalkHom C x n) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨U, hU, ha, rfl⟩ := stalk_surj _ x a
    obtain ⟨V, hV, hb, rfl⟩ := stalk_surj _ x b
    obtain ⟨c, hc, rfl⟩ := hcl_surj' C U n ha
    obtain ⟨c', hc', rfl⟩ := hcl_surj' C V n hb
    have hab' : hcl (stalkCx C x) n ((stalkIn (C.obj n) x U hU).toFun c)
        (cm_cyc (germCM C x U hU) n c hc) =
        hcl (stalkCx C x) n ((stalkIn (C.obj n) x V hV).toFun c')
        (cm_cyc (germCM C x V hV) n c' hc') :=
      (homMap_hcl (germCM C x U hU) n c hc).symm.trans
        (hab.trans (homMap_hcl (germCM C x V hV) n c' hc'))
    obtain ⟨w, hw⟩ := hcl_eq hab'
    obtain ⟨Z, hZ, u, rfl⟩ := stalk_surj _ x w
    have hVZV : X.le (X.inter V Z) V := fun y hy => ((X.mem_inter y V Z).1 hy).1
    have hVZZ : X.le (X.inter V Z) Z := fun y hy => ((X.mem_inter y V Z).1 hy).2
    have hxVZ : X.mem x (X.inter V Z) := (X.mem_inter x V Z).2 ⟨hV, hZ⟩
    have hw' : (stalkIn (C.obj n) x U hU).toFun c =
        (stalkIn (C.obj n) x (X.inter V Z) hxVZ).toFun (((C.obj n).res hVZV).toFun c' +
          ((C.obj n).res hVZZ).toFun (((C.d n).app Z).toFun u)) := by
      have e1 := germ_res (C.obj n) hVZV x hV hxVZ c'
      have e2 := germ_res (C.obj n) hVZZ x hZ hxVZ (((C.d n).app Z).toFun u)
      rw [hw, tf_add]
      show (stalkIn _ x V hV).toFun c' + (stalkIn _ x Z hZ).toFun (((C.d n).app Z).toFun u) = _
      rw [e1, e2]
    obtain ⟨W, hW, hWU, hWVZ, e⟩ := germ_eq hw'
    have hWV : X.le W V := fun p hp => hVZV p (hWVZ p hp)
    have hWZ : X.le W Z := fun p hp => hVZZ p (hWVZ p hp)
    have key : ((C.obj n).res hWU).toFun c = ((C.obj n).res hWV).toFun c' +
        ((C.d n).app W).toFun (((C.obj (n + 1)).res hWZ).toFun u) := by
      rw [e, tf_add, res_res (C.obj n) hVZV hWVZ hWV, res_res (C.obj n) hVZZ hWVZ hWZ, (C.d n).nat hWZ u]
    have hcleq : hcl (C.eval W) n (((C.obj n).res hWU).toFun c) (isCyc_res C hWU n c hc) =
        hcl (C.eval W) n (((C.obj n).res hWV).toFun c') (isCyc_res C hWV n c' hc') :=
      hcl_eq_of _ key
    exact (germ_res (homologyPSh C n) hWU x hU hW _).trans
      ((congrArg (stalkIn (homologyPSh C n) x W hW).toFun
        ((hres C hWU n c hc).trans (hcleq.trans (hres C hWV n c' hc').symm))).trans
        (germ_res (homologyPSh C n) hWV x hV hW _).symm)
  · obtain ⟨c, hc, rfl⟩ := hcl_surj _ n b
    obtain ⟨U, hU, t, rfl⟩ := stalk_surj _ x c
    obtain ⟨W, hW, hWU, hcyc⟩ := cyc_germ C x U hU n t hc
    refine ⟨(stalkIn (homologyPSh C n) x W hW).toFun (hcl (C.eval W) n _ hcyc), ?_⟩
    exact (homMap_hcl (germCM C x W hW) n _ hcyc).trans
      (hcl_congr (germ_res (C.obj n) hWU x hU hW t).symm)

def colimCM (G : AbFunctor) {X : TopSpace} (Q : PShChainCx X) (x : X.Pt) :
    ChainMap (stalkCx (preExtCx G Q) x) (G.mapCx (stalkCx Q x)) where
  φ n := colimComp G (nbhdDirSystem (Q.obj n) x)
  comm n a := (preExt_square G (Q.d n) x a).symm

theorem part3 (G : AbFunctor) (hG : PreservesFilteredColims G) {X : TopSpace} (P : PSh X)
    (n : Nat) :
    IsPShIso (sheafifyComp G ((preFreeRes P).obj n)) ∧
    (∀ x : X.Pt,
      AbIso (stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x)
        (Homology (G.mapCx (stalkCx (preFreeRes P) x)) n)) := by
  refine ⟨(part2 G hG _).2, fun x => ?_⟩
  exact abIso_trans (abIso_symm ⟨_, iso_of_bij (part1_stalk_bij _ x)⟩)
    (abIso_trans ⟨_, iso_of_bij (stalkHom_bij _ x n)⟩
      ⟨_, iso_of_bij (homMap_bij (colimCM G (preFreeRes P) x) (fun _ => bij_of_iso (hG _)) n)⟩)

/-! Part 4 -/

abbrev TD (M : AbGroup) (D : DirSystem) : DirSystem := (tensorFunctor M).mapDirSystem D

def tensGen (M : AbGroup) (D : DirSystem) (m : M.Carrier) :
    (Colim D).Carrier → (Colim (TD M D)).Carrier :=
  Quot.lift (fun p => (colimIn (TD M D) p.1).toFun (tensorPure m p.2)) (by
    rintro p q ⟨k, h1, h2, e⟩
    apply Quot.sound
    refine ⟨k, h1, h2, ?_⟩
    show tensorPure m ((D.map h1).toFun p.2) = tensorPure m ((D.map h2).toFun q.2)
    rw [e])

def tensInv (M : AbGroup) (D : DirSystem) : AbHom (TensorAb M (Colim D)) (Colim (TD M D)) :=
  abQuotLift (freeAbLift (fun p => tensGen M D p.1 p.2)) (by
    intro x y h
    cases h with
    | add_left m1 m2 q =>
      induction q using Quot.ind with
      | _ p =>
        exact (congrArg (colimIn (TD M D) p.1).toFun
          (Quot.sound (AbCong.rel (BilinRel.add_left m1 m2 p.2)))).trans
          ((colimIn (TD M D) p.1).map_add (tensorPure m1 p.2) (tensorPure m2 p.2))
    | add_right m q1 q2 =>
      induction q1 using Quot.ind with
      | _ p =>
        induction q2 using Quot.ind with
        | _ r =>
          exact (congrArg (colimIn (TD M D) (D.join p.1 r.1)).toFun
            (Quot.sound (AbCong.rel (BilinRel.add_right m _ _)))).trans
            (((colimIn (TD M D) (D.join p.1 r.1)).map_add
              (tensorPure m ((D.map (D.le_join_left p.1 r.1)).toFun p.2))
              (tensorPure m ((D.map (D.le_join_right p.1 r.1)).toFun r.2))).trans
              (congr (congrArg (Colim (TD M D)).add
                (colimIn_map (TD M D) (D.le_join_left p.1 r.1) (tensorPure m p.2)))
                (colimIn_map (TD M D) (D.le_join_right p.1 r.1) (tensorPure m r.2)))))

theorem tensor_pfc (M : AbGroup) : PreservesFilteredColims (tensorFunctor M) := by
  intro D
  refine ⟨tensInv M D, hom_ext (fun a => ?_), hom_ext (fun a => ?_)⟩
  · induction a using Quot.ind with
    | _ p =>
      exact (abHom_eq_of_tensor (AbHom.comp (tensInv M D) (tensorMapRight M (colimIn D p.1)))
        (colimIn (TD M D) p.1) (fun m b => rfl)).down p.2
  · exact (abHom_eq_of_tensor (AbHom.comp (colimComp (tensorFunctor M) D) (tensInv M D))
      (AbHom.id _) (fun m q => by
        induction q using Quot.ind with
        | _ p => rfl)).down a

def prodHom {A B A' B' : AbGroup} (f : AbHom A B) (g : AbHom A' B') :
    AbHom (ProdAb A A') (ProdAb B B') where
  toFun p := (f.toFun p.1, g.toFun p.2)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add x y := Prod.ext (f.map_add _ _) (g.map_add _ _)
  map_neg x := Prod.ext (f.map_neg _) (g.map_neg _)

theorem prodHom_bij {A B A' B' : AbGroup} {f : AbHom A B} {g : AbHom A' B'} (hf : Bij f)
    (hg : Bij g) : Bij (prodHom f g) := by
  refine ⟨fun a b h => Prod.ext (hf.1 _ _ (congrArg Prod.fst h)) (hg.1 _ _ (congrArg Prod.snd h)),
    fun b => ?_⟩
  obtain ⟨a1, h1⟩ := hf.2 b.1
  obtain ⟨a2, h2⟩ := hg.2 b.2
  exact ⟨(a1, a2), Prod.ext h1 h2⟩

theorem tm_germ_res {X : TopSpace} (P : PSh X) (M : AbGroup) {U V : X.Open} (h : X.le V U)
    (x : X.Pt) (hU : X.mem x U) (hV : X.mem x V) (t : (TensorAb M (P.sec U)).Carrier) :
    (tensorMapRight M (stalkIn P x V hV)).toFun ((tensorMapRight M (P.res h)).toFun t) =
    (tensorMapRight M (stalkIn P x U hU)).toFun t :=
  (abHom_eq_of_tensor (AbHom.comp (tensorMapRight M (stalkIn P x V hV)) (tensorMapRight M (P.res h)))
    (tensorMapRight M (stalkIn P x U hU))
    (fun m a => congrArg (tensorPure m) (germ_res P h x hU hV a).symm)).down t

theorem tm_res_res {X : TopSpace} (P : PSh X) (M : AbGroup) {U V W : X.Open} (hVU : X.le V U)
    (hWV : X.le W V) (hWU : X.le W U) (t : (TensorAb M (P.sec U)).Carrier) :
    (tensorMapRight M (P.res hWV)).toFun ((tensorMapRight M (P.res hVU)).toFun t) =
    (tensorMapRight M (P.res hWU)).toFun t :=
  (abHom_eq_of_tensor (AbHom.comp (tensorMapRight M (P.res hWV)) (tensorMapRight M (P.res hVU)))
    (tensorMapRight M (P.res hWU))
    (fun m a => congrArg (tensorPure m) (res_res P hVU hWV hWU a))).down t

def kap (R : TwoTermFreeRes) {X : TopSpace} (C : ZPShChainCx X) (n : Int) (x : X.Pt) :
    AbHom (stalk ((preLTensorZCx R C).obj n) x)
      (ProdAb (TensorAb (FreeAb R.I0) (stalk (C.obj n) x))
        (TensorAb (FreeAb R.I1) (stalk (C.obj (n - 1)) x))) :=
  colimLift _ (fun U => prodHom (tensorMapRight _ (stalkIn (C.obj n) x U.1 U.2))
      (tensorMapRight _ (stalkIn (C.obj (n - 1)) x U.1 U.2)))
    (fun {U V} h p => Prod.ext (tm_germ_res (C.obj n) _ h x U.2 V.2 p.1)
      (tm_germ_res (C.obj (n - 1)) _ h x U.2 V.2 p.2))

theorem kap_bij (R : TwoTermFreeRes) {X : TopSpace} (C : ZPShChainCx X) (n : Int) (x : X.Pt) :
    Bij (kap R C n x) := by
  have b0 := bij_of_iso (tensor_pfc (FreeAb R.I0) (nbhdDirSystem (C.obj n) x))
  have b1 := bij_of_iso (tensor_pfc (FreeAb R.I1) (nbhdDirSystem (C.obj (n - 1)) x))
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨U, hU, p, rfl⟩ := stalk_surj _ x a
    obtain ⟨V, hV, q, rfl⟩ := stalk_surj _ x b
    have e0 : (Quot.mk _ ⟨⟨U, hU⟩, p.1⟩ :
        (Colim (TD (FreeAb R.I0) (nbhdDirSystem (C.obj n) x))).Carrier) =
        Quot.mk _ ⟨⟨V, hV⟩, q.1⟩ := b0.1 _ _ (congrArg Prod.fst hab)
    have e1 : (Quot.mk _ ⟨⟨U, hU⟩, p.2⟩ :
        (Colim (TD (FreeAb R.I1) (nbhdDirSystem (C.obj (n - 1)) x))).Carrier) =
        Quot.mk _ ⟨⟨V, hV⟩, q.2⟩ := b1.1 _ _ (congrArg Prod.snd hab)
    obtain ⟨⟨W0, hW0⟩, h01, h02, f0⟩ := colim_exact e0
    obtain ⟨⟨W1, hW1⟩, h11, h12, f1⟩ := colim_exact e1
    have hWW0 : X.le (X.inter W0 W1) W0 := fun y hy => ((X.mem_inter y W0 W1).1 hy).1
    have hWW1 : X.le (X.inter W0 W1) W1 := fun y hy => ((X.mem_inter y W0 W1).1 hy).2
    have hW : X.mem x (X.inter W0 W1) := (X.mem_inter x W0 W1).2 ⟨hW0, hW1⟩
    have hWU : X.le (X.inter W0 W1) U := fun y hy => h01 y (hWW0 y hy)
    have hWV : X.le (X.inter W0 W1) V := fun y hy => h02 y (hWW0 y hy)
    apply Quot.sound
    refine ⟨⟨X.inter W0 W1, hW⟩, hWU, hWV, Prod.ext ?_ ?_⟩
    · exact (tm_res_res (C.obj n) _ h01 hWW0 hWU p.1).symm.trans
        ((congrArg (tensorMapRight _ ((C.obj n).res hWW0)).toFun f0).trans
          (tm_res_res (C.obj n) _ h02 hWW0 hWV q.1))
    · exact (tm_res_res (C.obj (n - 1)) _ h11 hWW1 (fun y hy => h11 y (hWW1 y hy)) p.2).symm.trans
        ((congrArg (tensorMapRight _ ((C.obj (n - 1)).res hWW1)).toFun f1).trans
          (tm_res_res (C.obj (n - 1)) _ h12 hWW1 (fun y hy => h12 y (hWW1 y hy)) q.2))
  · obtain ⟨y0, hy0⟩ := b0.2 b.1
    obtain ⟨y1, hy1⟩ := b1.2 b.2
    obtain ⟨U, a0, rfl⟩ := colim_surj _ y0
    obtain ⟨V, a1, rfl⟩ := colim_surj _ y1
    have hWU : X.le (X.inter U.1 V.1) U.1 := fun y hy => ((X.mem_inter y U.1 V.1).1 hy).1
    have hWV : X.le (X.inter U.1 V.1) V.1 := fun y hy => ((X.mem_inter y U.1 V.1).1 hy).2
    have hW : X.mem x (X.inter U.1 V.1) := (X.mem_inter x U.1 V.1).2 ⟨U.2, V.2⟩
    let a0' : (TensorAb (FreeAb R.I0) ((C.obj n).sec U.1)).Carrier := a0
    let a1' : (TensorAb (FreeAb R.I1) ((C.obj (n - 1)).sec V.1)).Carrier := a1
    let p : (((preLTensorZCx R C).obj n).sec (X.inter U.1 V.1)).Carrier :=
      ((tensorMapRight _ ((C.obj n).res hWU)).toFun a0',
        (tensorMapRight _ ((C.obj (n - 1)).res hWV)).toFun a1')
    refine ⟨(stalkIn _ x _ hW).toFun p, Prod.ext ?_ ?_⟩
    · exact (tm_germ_res (C.obj n) _ hWU x U.2 hW a0').trans hy0
    · exact (tm_germ_res (C.obj (n - 1)) _ hWV x V.2 hW a1').trans hy1

theorem lt_bij (R : TwoTermFreeRes) {X : TopSpace} (C : ZPShChainCx X) (n : Int)
    (τ : PShHom ((preLTensorZCx R C).obj n) ((preLTensorZCx R (sheafifyZCx C)).obj n))
    (hτ : ∀ U p, (τ.app U).toFun p =
      ((tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)).toFun p.1,
       (tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)).toFun p.2))
    (x : X.Pt) : Bij (stalkMap τ x) := by
  refine bij_of_square (a := kap R (sheafifyZCx C) n x)
    (b := prodHom (tensorMapRight _ (stalkMap (sheafifyUnit (C.obj n)) x))
      (tensorMapRight _ (stalkMap (sheafifyUnit (C.obj (n - 1))) x)))
    (c := kap R C n x) ?_ (kap_bij R _ n x)
    (prodHom_bij (bij_of_iso (G_iso (tensorFunctor _) (iso_of_bij (part1_stalk_bij _ x))))
      (bij_of_iso (G_iso (tensorFunctor _) (iso_of_bij (part1_stalk_bij _ x)))))
    (kap_bij R C n x)
  intro a
  obtain ⟨U, hU, p, rfl⟩ := stalk_surj _ x a
  have e := hτ U p
  show (prodHom (tensorMapRight (FreeAb R.I0) (stalkIn (sheafify (C.obj n)) x U hU))
    (tensorMapRight (FreeAb R.I1) (stalkIn (sheafify (C.obj (n - 1))) x U hU))).toFun
      ((τ.app U).toFun p) = _
  rw [e]
  refine Prod.ext ?_ ?_
  · exact (abHom_eq_of_tensor
      (AbHom.comp (tensorMapRight (FreeAb R.I0) (stalkIn (sheafify (C.obj n)) x U hU))
        (tensorMapRight (FreeAb R.I0) ((sheafifyUnit (C.obj n)).app U)))
      (AbHom.comp (tensorMapRight (FreeAb R.I0) (stalkMap (sheafifyUnit (C.obj n)) x))
        (tensorMapRight (FreeAb R.I0) (stalkIn (C.obj n) x U hU)))
      (fun _ _ => rfl)).down p.1
  · exact (abHom_eq_of_tensor
      (AbHom.comp (tensorMapRight (FreeAb R.I1) (stalkIn (sheafify (C.obj (n - 1))) x U hU))
        (tensorMapRight (FreeAb R.I1) ((sheafifyUnit (C.obj (n - 1))).app U)))
      (AbHom.comp (tensorMapRight (FreeAb R.I1) (stalkMap (sheafifyUnit (C.obj (n - 1))) x))
        (tensorMapRight (FreeAb R.I1) (stalkIn (C.obj (n - 1)) x U hU)))
      (fun _ _ => rfl)).down p.2

theorem tensor_zero (M B : AbGroup) (hB : ∀ b : B.Carrier, b = B.zero)
    (t : (TensorAb M B).Carrier) : t = (TensorAb M B).zero := by
  induction t using Quot.ind with
  | _ w =>
    induction w using Quot.ind with
    | _ s =>
      induction s with
      | zero => rfl
      | of p =>
        obtain ⟨m, b⟩ := p
        show tensorPure m b = _
        rw [hB b]
        exact (tensorPure_zero_right m).down
      | add s1 s2 ih1 ih2 =>
        show (TensorAb M B).add (Quot.mk _ (Quot.mk _ s1)) (Quot.mk _ (Quot.mk _ s2)) = _
        rw [ih1, ih2]
        exact (TensorAb M B).zero_add _
      | neg s ih =>
        show (TensorAb M B).neg (Quot.mk _ (Quot.mk _ s)) = _
        rw [ih]
        show -(0 : (TensorAb M B).Carrier) = 0
        exact neg_zero

theorem part4c (R : TwoTermFreeRes) (A : AbGroup) (n : Int) (hn : 2 ≤ n) :
    IsZeroAb (ZHomology (LTensorZCx R (ZCxOfAb A)) n) := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    have h0 : ∀ b : ((ZCxOfAb A).obj n).Carrier, b = ((ZCxOfAb A).obj n).zero := by
      have : (ZCxOfAb A).obj n = ZeroAb := by
        show (if n = 0 then A else ZeroAb) = ZeroAb
        exact if_neg (by omega)
      rw [this]
      intro b
      rfl
    have h1 : ∀ b : ((ZCxOfAb A).obj (n - 1)).Carrier, b = ((ZCxOfAb A).obj (n - 1)).zero := by
      have : (ZCxOfAb A).obj (n - 1) = ZeroAb := by
        show (if n - 1 = 0 then A else ZeroAb) = ZeroAb
        exact if_neg (by omega)
      rw [this]
      intro b
      rfl
    have hz : z = (ZCycles (LTensorZCx R (ZCxOfAb A)) n).zero :=
      Subtype.ext (Prod.ext (tensor_zero _ _ h0 _) (tensor_zero _ _ h1 _))
    exact congrArg (Quot.mk _) hz

theorem part4 :
    (∀ M : AbGroup, PreservesFilteredColims (tensorFunctor M)) ∧
    (∀ (R : TwoTermFreeRes) (X : TopSpace) (C : ZPShChainCx X) (n : Int),
      IsPShIso (sheafifyLTensorComp R C n)) ∧
    (∀ (R : TwoTermFreeRes) (A : AbGroup) (n : Int), 2 ≤ n →
      IsZeroAb (ZHomology (LTensorZCx R (ZCxOfAb A)) n)) :=
  ⟨tensor_pfc, fun R _ C n U => iso_of_bij (sheafifyMap_bij _
    (fun x => lt_bij R C n _ (fun _ _ => rfl) x) U), part4c⟩

/-! Part 5: Sym2 -/

abbrev SD (D : DirSystem) : DirSystem := sym2Functor.mapDirSystem D

def sval (D : DirSystem) (p q : Σ i : D.Idx, (D.obj i).Carrier) (k : D.Idx) (hp : D.le p.1 k)
    (hq : D.le q.1 k) : (Colim (SD D)).Carrier :=
  (colimIn (SD D) k).toFun (sym2Pure ((D.map hp).toFun p.2) ((D.map hq).toFun q.2))

theorem sval_lift (D : DirSystem) (p q : Σ i : D.Idx, (D.obj i).Carrier) (k K : D.Idx)
    (hp : D.le p.1 k) (hq : D.le q.1 k) (hkK : D.le k K) :
    sval D p q k hp hq = sval D p q K (D.le_trans hp hkK) (D.le_trans hq hkK) := by
  have e := colimIn_map (SD D) hkK (sym2Pure ((D.map hp).toFun p.2) ((D.map hq).toFun q.2))
  refine e.symm.trans ?_
  show (colimIn (SD D) K).toFun (sym2Pure ((D.map hkK).toFun ((D.map hp).toFun p.2))
      ((D.map hkK).toFun ((D.map hq).toFun q.2))) =
    (colimIn (SD D) K).toFun (sym2Pure ((D.map (D.le_trans hp hkK)).toFun p.2)
      ((D.map (D.le_trans hq hkK)).toFun q.2))
  rw [D.map_comp hp hkK, D.map_comp hq hkK]

theorem sval_indep (D : DirSystem) (p q : Σ i : D.Idx, (D.obj i).Carrier) (k k' : D.Idx)
    (hp : D.le p.1 k) (hq : D.le q.1 k) (hp' : D.le p.1 k') (hq' : D.le q.1 k') :
    sval D p q k hp hq = sval D p q k' hp' hq' :=
  (sval_lift D p q k (D.join k k') hp hq (D.le_join_left _ _)).trans
    (sval_lift D p q k' (D.join k k') hp' hq' (D.le_join_right _ _)).symm

def sgen2 (D : DirSystem) (p : Σ i : D.Idx, (D.obj i).Carrier) :
    (Colim D).Carrier → (Colim (SD D)).Carrier :=
  Quot.lift (fun q => sval D p q (D.join p.1 q.1) (D.le_join_left _ _) (D.le_join_right _ _))
    (fun q q' ⟨k, h1, h2, e⟩ => by
      have hpK : D.le p.1 (D.join p.1 k) := D.le_join_left _ _
      have hkK : D.le k (D.join p.1 k) := D.le_join_right _ _
      refine (sval_indep D p q _ _ _ _ hpK (D.le_trans h1 hkK)).trans
        ((?_ : sval D p q _ hpK (D.le_trans h1 hkK) = sval D p q' _ hpK (D.le_trans h2 hkK)).trans
          (sval_indep D p q' _ _ _ _ _ _))
      unfold sval
      rw [D.map_comp h1 hkK, D.map_comp h2 hkK, e])

def sgen (D : DirSystem) (a b : (Colim D).Carrier) : (Colim (SD D)).Carrier :=
  Quot.lift (fun p => sgen2 D p b) (fun p p' ⟨k, h1, h2, e⟩ => by
    induction b using Quot.ind with
    | _ q =>
      have hkK : D.le k (D.join k q.1) := D.le_join_left _ _
      have hqK : D.le q.1 (D.join k q.1) := D.le_join_right _ _
      refine (sval_indep D p q _ _ _ _ (D.le_trans h1 hkK) hqK).trans
        ((?_ : sval D p q _ (D.le_trans h1 hkK) hqK = sval D p' q _ (D.le_trans h2 hkK) hqK).trans
          (sval_indep D p' q _ _ _ _ _ _))
      unfold sval
      rw [D.map_comp h1 hkK, D.map_comp h2 hkK, e]) a

def symInv (D : DirSystem) : AbHom (Sym2Ab (Colim D)) (Colim (SD D)) :=
  abQuotLift (freeAbLift (fun pr => sgen D pr.1 pr.2)) (by
    intro x y h
    cases h with
    | add_left a1 a2 b =>
      induction a1 using Quot.ind with
      | _ p1 =>
      induction a2 using Quot.ind with
      | _ p2 =>
      induction b using Quot.ind with
      | _ q =>
      have hJK : D.le (D.join p1.1 p2.1) (D.join (D.join p1.1 p2.1) q.1) := D.le_join_left _ _
      have hqK : D.le q.1 (D.join (D.join p1.1 p2.1) q.1) := D.le_join_right _ _
      have h1K : D.le p1.1 (D.join (D.join p1.1 p2.1) q.1) := D.le_trans (D.le_join_left _ _) hJK
      have h2K : D.le p2.1 (D.join (D.join p1.1 p2.1) q.1) := D.le_trans (D.le_join_right _ _) hJK
      show sval D ⟨D.join p1.1 p2.1, (D.obj _).add ((D.map (D.le_join_left p1.1 p2.1)).toFun p1.2)
          ((D.map (D.le_join_right p1.1 p2.1)).toFun p2.2)⟩ q _ hJK hqK =
        (Colim (SD D)).add (sval D p1 q _ (D.le_join_left _ _) (D.le_join_right _ _))
          (sval D p2 q _ (D.le_join_left _ _) (D.le_join_right _ _))
      rw [sval_indep D p1 q _ _ _ _ h1K hqK, sval_indep D p2 q _ _ _ _ h2K hqK]
      unfold sval
      rw [(D.map hJK).map_add, ← D.map_comp (D.le_join_left p1.1 p2.1) hJK,
        ← D.map_comp (D.le_join_right p1.1 p2.1) hJK]
      exact (congrArg (colimIn (SD D) _).toFun (Quot.sound (AbCong.rel (Sym2Rel.add_left
        ((D.map h1K).toFun p1.2) ((D.map h2K).toFun p2.2) ((D.map hqK).toFun q.2))))).trans
        ((colimIn (SD D) _).map_add (sym2Pure ((D.map h1K).toFun p1.2) ((D.map hqK).toFun q.2))
          (sym2Pure ((D.map h2K).toFun p2.2) ((D.map hqK).toFun q.2)))
    | add_right a b1 b2 =>
      induction a using Quot.ind with
      | _ p =>
      induction b1 using Quot.ind with
      | _ q1 =>
      induction b2 using Quot.ind with
      | _ q2 =>
      have hJK : D.le (D.join q1.1 q2.1) (D.join p.1 (D.join q1.1 q2.1)) := D.le_join_right _ _
      have hpK : D.le p.1 (D.join p.1 (D.join q1.1 q2.1)) := D.le_join_left _ _
      have h1K : D.le q1.1 (D.join p.1 (D.join q1.1 q2.1)) := D.le_trans (D.le_join_left _ _) hJK
      have h2K : D.le q2.1 (D.join p.1 (D.join q1.1 q2.1)) := D.le_trans (D.le_join_right _ _) hJK
      show sval D p ⟨D.join q1.1 q2.1, (D.obj _).add ((D.map (D.le_join_left q1.1 q2.1)).toFun q1.2)
          ((D.map (D.le_join_right q1.1 q2.1)).toFun q2.2)⟩ _ hpK hJK =
        (Colim (SD D)).add (sval D p q1 _ (D.le_join_left _ _) (D.le_join_right _ _))
          (sval D p q2 _ (D.le_join_left _ _) (D.le_join_right _ _))
      rw [sval_indep D p q1 _ _ _ _ hpK h1K, sval_indep D p q2 _ _ _ _ hpK h2K]
      unfold sval
      rw [(D.map hJK).map_add, ← D.map_comp (D.le_join_left q1.1 q2.1) hJK,
        ← D.map_comp (D.le_join_right q1.1 q2.1) hJK]
      exact (congrArg (colimIn (SD D) _).toFun (Quot.sound (AbCong.rel (Sym2Rel.add_right
        ((D.map hpK).toFun p.2) ((D.map h1K).toFun q1.2) ((D.map h2K).toFun q2.2))))).trans
        ((colimIn (SD D) _).map_add (sym2Pure ((D.map hpK).toFun p.2) ((D.map h1K).toFun q1.2))
          (sym2Pure ((D.map hpK).toFun p.2) ((D.map h2K).toFun q2.2)))
    | swap a b =>
      induction a using Quot.ind with
      | _ p =>
      induction b using Quot.ind with
      | _ q =>
      show sval D p q _ (D.le_join_left _ _) (D.le_join_right _ _) =
        sval D q p _ (D.le_join_left _ _) (D.le_join_right _ _)
      rw [sval_indep D q p _ (D.join p.1 q.1) _ _ (D.le_join_right _ _) (D.le_join_left _ _)]
      unfold sval
      exact congrArg (colimIn (SD D) _).toFun (Quot.sound (AbCong.rel (Sym2Rel.swap _ _))))

theorem sym2_pfc : PreservesFilteredColims sym2Functor := by
  intro D
  refine ⟨symInv D, hom_ext (fun a => ?_), hom_ext (fun a => ?_)⟩
  · induction a using Quot.ind with
    | _ p =>
      refine (abHom_eq_of_sym2 (AbHom.comp (symInv D) (sym2Map (colimIn D p.1)))
        (colimIn (SD D) p.1) (fun a b => ?_)).down p.2
      show sval D ⟨p.1, a⟩ ⟨p.1, b⟩ _ (D.le_join_left _ _) (D.le_join_right _ _) = _
      rw [sval_indep D ⟨p.1, a⟩ ⟨p.1, b⟩ _ p.1 _ _ (D.le_refl _) (D.le_refl _)]
      unfold sval
      rw [D.map_id, D.map_id]
  · refine (abHom_eq_of_sym2 (AbHom.comp (colimComp sym2Functor D) (symInv D))
      (AbHom.id _) (fun a b => ?_)).down a
    induction a using Quot.ind with
    | _ p =>
    induction b using Quot.ind with
    | _ q =>
    show sym2Pure ((colimIn D _).toFun ((D.map (D.le_join_left p.1 q.1)).toFun p.2))
      ((colimIn D _).toFun ((D.map (D.le_join_right p.1 q.1)).toFun q.2)) = sym2Pure _ _
    rw [colimIn_map, colimIn_map]
    rfl

/-! Sym2 is not additive -/

def Z2 : AbGroup where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

def beta : AbHom (Sym2Ab Z2) Z2 :=
  abQuotLift (freeAbLift (fun p => p.1 && p.2)) (by
    intro x y h
    cases h with
    | add_left a1 a2 b => cases a1 <;> cases a2 <;> cases b <;> rfl
    | add_right a b1 b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | swap a b => cases a <;> cases b <;> rfl)

theorem eq_zero_of_double {A : AbGroup} {x : A.Carrier} (h : x = x + x) : x = 0 :=
  calc x = (x + x) + -x := by abel
    _ = x + -x := by rw [← h]
    _ = 0 := by abel

theorem sym2Z2_f (b : Bool) : (sym2Pure false b : (Sym2Ab Z2).Carrier) = 0 :=
  eq_zero_of_double (Quot.sound (AbCong.rel (Sym2Rel.add_left (A := Z2) false false b)))

theorem sym2Z2_f' (b : Bool) : (sym2Pure b false : (Sym2Ab Z2).Carrier) = 0 :=
  eq_zero_of_double (Quot.sound (AbCong.rel (Sym2Rel.add_right (A := Z2) b false false)))

theorem sym2Z2_ss : (sym2Pure true true : (Sym2Ab Z2).Carrier) + sym2Pure true true = 0 :=
  (Quot.sound (AbCong.rel (Sym2Rel.add_left (A := Z2) true true true))).symm.trans (sym2Z2_f true)

theorem cases_add (x y : (Sym2Ab Z2).Carrier) (hx : x = 0 ∨ x = sym2Pure true true)
    (hy : y = 0 ∨ y = sym2Pure true true) : x + y = 0 ∨ x + y = sym2Pure true true := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl (add_zero _)
  · exact Or.inr (zero_add _)
  · exact Or.inr (add_zero _)
  · exact Or.inl sym2Z2_ss

theorem cases_neg (x : (Sym2Ab Z2).Carrier) (hx : x = 0 ∨ x = sym2Pure true true) :
    -x = 0 ∨ -x = sym2Pure true true := by
  rcases hx with rfl | rfl
  · exact Or.inl neg_zero
  · right
    calc -sym2Pure (A := Z2) true true
        = -sym2Pure (A := Z2) true true + (sym2Pure (A := Z2) true true + sym2Pure (A := Z2) true true) := by
          rw [sym2Z2_ss, add_zero]
      _ = sym2Pure (A := Z2) true true := by abel

theorem sym2Z2_cases (x : (Sym2Ab Z2).Carrier) : x = 0 ∨ x = sym2Pure true true := by
  induction x using Quot.ind with
  | _ w =>
  induction w using Quot.ind with
  | _ t =>
  induction t with
  | zero => exact Or.inl rfl
  | of p =>
    obtain ⟨a, b⟩ := p
    cases a
    · exact Or.inl (sym2Z2_f b)
    · cases b
      · exact Or.inl (sym2Z2_f' true)
      · exact Or.inr rfl
  | add t1 t2 ih1 ih2 =>
    exact cases_add (Quot.mk _ (Quot.mk _ t1)) (Quot.mk _ (Quot.mk _ t2)) ih1 ih2
  | neg t ih =>
    exact cases_neg (Quot.mk _ (Quot.mk _ t)) ih

theorem beta_inj (x y : (Sym2Ab Z2).Carrier) (h : beta.toFun x = beta.toFun y) : x = y := by
  rcases sym2Z2_cases x with hx | hx <;> rcases sym2Z2_cases y with hy | hy <;> rw [hx, hy] at h ⊢
  · have h' : false = true := h
    exact Bool.noConfusion h'
  · have h' : true = false := h
    exact Bool.noConfusion h'

def chi (g : Bool × Bool → Bool × Bool → Bool)
    (hl : ∀ a1 a2 b : Bool × Bool, g (Bool.xor a1.1 a2.1, Bool.xor a1.2 a2.2) b = Bool.xor (g a1 b) (g a2 b))
    (hr : ∀ a b1 b2 : Bool × Bool, g a (Bool.xor b1.1 b2.1, Bool.xor b1.2 b2.2) = Bool.xor (g a b1) (g a b2))
    (hs : ∀ a b, g a b = g b a) : AbHom (Sym2Ab (ProdAb Z2 Z2)) Z2 :=
  abQuotLift (freeAbLift (fun p => g p.1 p.2)) (by
    intro x y h
    cases h with
    | add_left a1 a2 b => exact hl a1 a2 b
    | add_right a b1 b2 => exact hr a b1 b2
    | swap a b => exact hs a b)

theorem bool6 (P : Bool → Bool → Bool → Bool → Bool → Bool → Prop)
    (h : ∀ a b c d e f, P a b c d e f) : ∀ a b c d e f, P a b c d e f := h

def chi1 : AbHom (Sym2Ab (ProdAb Z2 Z2)) Z2 :=
  chi (fun a b => a.1 && b.1)
    (fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl)

def chi2 : AbHom (Sym2Ab (ProdAb Z2 Z2)) Z2 :=
  chi (fun a b => a.2 && b.2)
    (fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl)

def chi3 : AbHom (Sym2Ab (ProdAb Z2 Z2)) Z2 :=
  chi (fun a b => Bool.xor (a.1 && b.2) (a.2 && b.1))
    (fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl)

theorem sym2_not_add : ¬ IsAdditiveFunctor sym2Functor := by
  intro hadd
  obtain ⟨f, hf⟩ := hadd Z2 Z2
  have hfi := (bij_of_iso hf).1
  let g := AbHom.comp (prodHom beta beta) f
  have hgi : ∀ a b, g.toFun a = g.toFun b → a = b := fun a b h =>
    hfi _ _ (Prod.ext (beta_inj _ _ (congrArg Prod.fst h)) (beta_inj _ _ (congrArg Prod.snd h)))
  have key : ∀ σ : (sym2Functor.obj (ProdAb Z2 Z2)).Carrier,
      (∃ χ : AbHom (sym2Functor.obj (ProdAb Z2 Z2)) Z2, χ.toFun σ = true) →
      ((g.toFun σ).1 || (g.toFun σ).2) = true := by
    intro σ ⟨χ, hχ⟩
    cases h1 : (g.toFun σ).1 <;> cases h2 : (g.toFun σ).2
    · exfalso
      have hz : g.toFun σ = g.toFun (sym2Functor.obj (ProdAb Z2 Z2)).zero := by
        rw [g.map_zero]
        exact Prod.ext h1 h2
      rw [hgi _ _ hz, χ.map_zero] at hχ
      have h' : false = true := hχ
      exact Bool.noConfusion h'
    all_goals rfl
  let u1 : (sym2Functor.obj (ProdAb Z2 Z2)).Carrier := sym2Pure ((true, false) : Bool × Bool) (true, false)
  let u2 : (sym2Functor.obj (ProdAb Z2 Z2)).Carrier := sym2Pure ((false, true) : Bool × Bool) (false, true)
  let u3 : (sym2Functor.obj (ProdAb Z2 Z2)).Carrier := sym2Pure ((true, false) : Bool × Bool) (false, true)
  have f1 := key u1 ⟨chi1, rfl⟩
  have f2 := key u2 ⟨chi2, rfl⟩
  have f3 := key u3 ⟨chi3, rfl⟩
  have f12 := key (u1 + u2) ⟨chi1, rfl⟩
  have f13 := key (u1 + u3) ⟨chi1, rfl⟩
  have f23 := key (u2 + u3) ⟨chi2, rfl⟩
  have f123 := key (u1 + u2 + u3) ⟨chi1, rfl⟩
  rw [tf_add] at f12 f13 f23 f123
  rw [tf_add] at f123
  generalize g.toFun u1 = w1 at *
  generalize g.toFun u2 = w2 at *
  generalize g.toFun u3 = w3 at *
  obtain ⟨a1, b1⟩ := w1
  obtain ⟨a2, b2⟩ := w2
  obtain ⟨a3, b3⟩ := w3
  revert f1 f2 f3 f12 f13 f23 f123
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> decide

theorem part5 : ¬ IsAdditiveFunctor sym2Functor ∧ PreservesFilteredColims sym2Functor :=
  ⟨sym2_not_add, sym2_pfc⟩

/-! Part 6 -/

theorem cp_exact : IsExactFunctor countableProdFunctor := by
  intro A B C f g h
  obtain ⟨hi, ⟨hc, hk⟩, hs⟩ := h
  refine ⟨fun a1 a2 h => funext fun n => hi _ _ (congrFun h n),
    ⟨fun a => funext fun n => hc (a n), fun b hb => ?_⟩, fun c => ?_⟩
  · exact ⟨fun n => Classical.choose (hk (b n) (congrFun hb n)),
      funext fun n => Classical.choose_spec (hk (b n) (congrFun hb n))⟩
  · exact ⟨fun n => Classical.choose (hs (c n)), funext fun n => Classical.choose_spec (hs (c n))⟩

theorem cp_add : IsAdditiveFunctor countableProdFunctor := by
  intro A B
  refine ⟨⟨fun s => (fun n => (s n).1, fun n => (s n).2), rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨fun p n => (p.1 n, p.2 n), rfl, fun _ _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · exact hom_ext (fun _ => rfl)
  · exact hom_ext (fun _ => rfl)

def FinSupB (i : Nat) : AbGroup where
  Carrier := { f : Nat → Bool // ∀ m, i ≤ m → f m = false }
  zero := ⟨fun _ => false, fun _ _ => rfl⟩
  add f g := ⟨fun m => Bool.xor (f.1 m) (g.1 m), fun m hm => by
    show Bool.xor (f.1 m) (g.1 m) = false
    rw [f.2 m hm, g.2 m hm]
    rfl⟩
  neg f := f
  add_assoc a b c := Subtype.ext (funext fun m =>
    (show ∀ x y z : Bool, Bool.xor (Bool.xor x y) z = Bool.xor x (Bool.xor y z) from
      fun x y z => by cases x <;> cases y <;> cases z <;> rfl) (a.1 m) (b.1 m) (c.1 m))
  zero_add a := Subtype.ext (funext fun m =>
    (show ∀ x : Bool, Bool.xor false x = x from fun x => by cases x <;> rfl) (a.1 m))
  add_zero a := Subtype.ext (funext fun m =>
    (show ∀ x : Bool, Bool.xor x false = x from fun x => by cases x <;> rfl) (a.1 m))
  add_left_neg a := Subtype.ext (funext fun m =>
    (show ∀ x : Bool, Bool.xor x x = false from fun x => by cases x <;> rfl) (a.1 m))
  add_comm a b := Subtype.ext (funext fun m =>
    (show ∀ x y : Bool, Bool.xor x y = Bool.xor y x from
      fun x y => by cases x <;> cases y <;> rfl) (a.1 m) (b.1 m))

def DS : DirSystem where
  Idx := Nat
  i0 := 0
  le := fun i j => i ≤ j
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  join := fun i j => max i j
  le_join_left := Nat.le_max_left
  le_join_right := Nat.le_max_right
  obj := FinSupB
  map := fun {_ _} h =>
    { toFun := fun f => ⟨f.1, fun m hm => f.2 m (Nat.le_trans h hm)⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

def evDS : (Colim DS).Carrier → (Nat → Bool) :=
  Quot.lift (fun p => p.2.1) (fun _ _ ⟨_, _, _, e⟩ => congrArg Subtype.val e)

def deltaB (k : Nat) : (FinSupB (k + 1)).Carrier :=
  ⟨fun m => decide (m = k), fun m hm => decide_eq_false (by omega)⟩

theorem cp_not_pfc : ¬ PreservesFilteredColims countableProdFunctor := by
  intro h
  let σ : (countableProdFunctor.obj (Colim DS)).Carrier :=
    fun k => (colimIn DS (k + 1)).toFun (deltaB k)
  obtain ⟨y, hy⟩ := (bij_of_iso (h DS)).2 σ
  obtain ⟨i, g, rfl⟩ := colim_surj _ y
  have e := congrArg evDS (congrFun hy i)
  have e2 : (g i).1 i = (deltaB (i : Nat)).1 (i : Nat) := congrFun e i
  have key : ∀ n : Nat, (deltaB n).1 n = true := fun n => decide_eq_true rfl
  have e3 : (deltaB (i : Nat)).1 (i : Nat) = true := key i
  rw [(g i).2 i (Nat.le_refl i), e3] at e2
  exact Bool.noConfusion e2

/-! NatInfSpace counterexample -/

def Uk (k : Nat) : NatInfOpen := ⟨false, 0, fun m => decide (m = k)⟩
def Vk (k : Nat) : NatInfOpen := ⟨true, k + 1, fun _ => false⟩

theorem memUk (k : Nat) : NatInfSpace.mem (some k) (Uk k) := by
  show (Uk k).memBool (some k) = true
  simp [NatInfOpen.memBool, Uk]

theorem eq_of_memUk {k : Nat} {y : Option Nat} (h : NatInfSpace.mem y (Uk k)) : y = some k := by
  have h' : (Uk k).memBool y = true := h
  cases y with
  | none => simp [NatInfOpen.memBool, Uk] at h'
  | some m => simp [NatInfOpen.memBool, Uk] at h'; rw [h']

theorem ne_of_memVk {k : Nat} {y : Option Nat} (h : NatInfSpace.mem y (Vk k)) : y ≠ some k := by
  intro hy
  subst hy
  have h' : (Vk k).memBool (some k) = true := h
  have hd : decide (k + 1 ≤ k) = false := decide_eq_false (by omega)
  have h2 : (Vk k).memBool (some k) = false := by
    show (if (true && decide (k + 1 ≤ k)) = true then true else false) = false
    rw [hd]
    rfl
  rw [h2] at h'
  exact Bool.noConfusion h'

theorem memVk_none (k : Nat) : NatInfSpace.mem none (Vk k) := rfl

def deltaI (k : Nat) : (TailSumPSh.sec (Uk k)).Carrier :=
  ⟨fun m => if m = k then 1 else 0, ⟨k + 1, fun m hm => if_neg (by omega)⟩,
    fun m hm => if_neg (fun hmk => by subst hmk; simp [NatInfOpen.memBool, Uk] at hm),
    fun hi => Bool.noConfusion (show false = true from hi)⟩

def decOpt (a b : Option Nat) : Decidable (a = b) := inferInstance

def Ek (k : Nat) : ((sheafify TailSumPSh).sec NatInfSpace.top).Carrier :=
  ⟨fun y _ => @dite _ (y = some k) (decOpt y (some k))
      (fun h => (stalkIn TailSumPSh y (Uk k) (by rw [h]; exact memUk k)).toFun (deltaI k))
      (fun _ => (stalk TailSumPSh y).zero), by
    intro y _
    cases y with
    | none =>
      refine ⟨Vk k, fun _ _ => NatInfSpace.mem_top _, memVk_none k, (TailSumPSh.sec (Vk k)).zero, ?_⟩
      intro z hz
      dsimp only
      rw [(stalkIn TailSumPSh z (Vk k) hz).map_zero]
      exact dif_neg (ne_of_memVk hz)
    | some m =>
      by_cases hmk : m = k
      · subst hmk
        refine ⟨Uk m, fun _ _ => NatInfSpace.mem_top _, memUk m, deltaI m, ?_⟩
        intro z hz
        dsimp only
        exact dif_pos (eq_of_memUk hz)
      · refine ⟨Uk m, fun _ _ => NatInfSpace.mem_top _, memUk m, (TailSumPSh.sec (Uk m)).zero, ?_⟩
        intro z hz
        have hz' := eq_of_memUk hz
        have hne : z ≠ some k := by rw [hz']; intro h; exact hmk (Option.some.inj h)
        dsimp only
        rw [(stalkIn TailSumPSh z (Uk m) hz).map_zero]
        exact dif_neg hne⟩

theorem Ek_at (k : Nat) (h : NatInfSpace.mem (some k) NatInfSpace.top) :
    (Ek k).1 (some k) h = (stalkIn TailSumPSh (some k) (Uk k) (memUk k)).toFun (deltaI k) := by
  show @dite _ _ (decOpt _ _) _ _ = _
  exact dif_pos rfl

def pinf : NatInfSpace.Pt := none

theorem stalk_none_zero (a : (stalk (preExt countableProdFunctor TailSumPSh) pinf).Carrier) :
    a = (stalk (preExt countableProdFunctor TailSumPSh) pinf).zero := by
  obtain ⟨V, hV, g, rfl⟩ := stalk_surj _ pinf a
  have hinf : V.containsInf = true := hV
  have hg : g = ((preExt countableProdFunctor TailSumPSh).sec V).zero :=
    funext fun k => Subtype.ext (funext fun m => (g k).2.2.2 hinf m)
  rw [hg]
  exact (stalkIn _ pinf V hV).map_zero

theorem delta_germ_ne (k : Nat) :
    (stalkIn TailSumPSh (some k) (Uk k) (memUk k)).toFun (deltaI k) ≠
      (stalk TailSumPSh (some k)).zero := by
  intro h
  have h' : (stalkIn TailSumPSh (some k) (Uk k) (memUk k)).toFun (deltaI k) =
      (stalkIn TailSumPSh (some k) NatInfSpace.top (NatInfSpace.mem_top _)).toFun
        (TailSumPSh.sec NatInfSpace.top).zero := h
  obtain ⟨W, hW, h1, h2, e⟩ := germ_eq h'
  have hWk : W.memBool (some k) = true := hW
  have hinf : W.containsInf = false := by
    cases hc : W.containsInf
    · rfl
    · have : NatInfSpace.mem none (Uk k) := h1 none hc
      exact absurd (eq_of_memUk this) (by simp)
  have L : ((TailSumPSh.res h1).toFun (deltaI k)).1 k = 1 := by
    show (if W.containsInf then 0 else if W.memBool (some k) then (deltaI k).1 k else 0) = 1
    rw [hinf, hWk]
    show (if k = k then (1 : Int) else 0) = 1
    rw [if_pos rfl]
  have R : ((TailSumPSh.res h2).toFun (TailSumPSh.sec NatInfSpace.top).zero).1 k = 0 := by
    show (if W.containsInf then 0 else if W.memBool (some k) then (0 : Int) else 0) = 0
    rw [hinf, hWk]
    rfl
  have := (L.symm.trans (congrArg (fun f => f.1 k) e)).trans R
  exact absurd this (by decide)

theorem cp_not_iso : ¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh) := by
  intro hiso
  let tt : ((preExt countableProdFunctor (sheafify TailSumPSh)).sec NatInfSpace.top).Carrier :=
    fun k => Ek k
  let σ := ((sheafifyUnit (preExt countableProdFunctor (sheafify TailSumPSh))).app NatInfSpace.top).toFun tt
  obtain ⟨s, hs⟩ := (bij_of_iso (hiso NatInfSpace.top)).2 σ
  have e1 := congrArg (fun (r : SheafifySec _ NatInfSpace.top) => r.1 pinf (NatInfSpace.mem_top pinf)) hs
  have e2 : (stalkIn (preExt countableProdFunctor (sheafify TailSumPSh)) pinf NatInfSpace.top
      (NatInfSpace.mem_top pinf)).toFun tt =
      (stalkIn (preExt countableProdFunctor (sheafify TailSumPSh)) pinf NatInfSpace.top
      (NatInfSpace.mem_top pinf)).toFun
        ((preExt countableProdFunctor (sheafify TailSumPSh)).sec NatInfSpace.top).zero := by
    refine e1.symm.trans ?_
    show (stalkMap (preExtMap countableProdFunctor (sheafifyUnit TailSumPSh)) pinf).toFun
      (s.1 pinf (NatInfSpace.mem_top pinf)) = _
    exact (congrArg _ (stalk_none_zero _)).trans
      ((stalkMap (preExtMap countableProdFunctor (sheafifyUnit TailSumPSh)) pinf).map_zero)
  obtain ⟨W, hW, h1, h2, e⟩ := germ_eq e2
  have hinf : W.containsInf = true := hW
  have hk : NatInfSpace.mem (some W.tailStart) W := by
    show W.memBool (some W.tailStart) = true
    simp [NatInfOpen.memBool, hinf]
  have e3 := congrArg (fun (r : SheafifySec TailSumPSh W) => r.1 (some W.tailStart) hk)
    (congrFun e W.tailStart)
  have e4 : (Ek W.tailStart).1 (some W.tailStart) (NatInfSpace.mem_top _) =
      (stalk TailSumPSh (some W.tailStart)).zero := e3
  apply delta_germ_ne W.tailStart
  rw [← e4]
  exact (Ek_at _ _).symm

theorem part6 : IsExactFunctor countableProdFunctor ∧ IsAdditiveFunctor countableProdFunctor ∧
    ¬ PreservesFilteredColims countableProdFunctor ∧
    ¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh) :=
  ⟨cp_exact, cp_add, cp_not_pfc, cp_not_iso⟩

end OMA.P_mo_507013

theorem OMA.solution : type_of% @OMA.S_mo_507013.main := by
  exact ⟨fun X P => ⟨OMA.P_mo_507013.part1_sheaf P,
      fun x => OMA.P_mo_507013.iso_of_bij (OMA.P_mo_507013.part1_stalk_bij P x)⟩,
    fun G hG X P => OMA.P_mo_507013.part2 G hG P,
    fun G hG X P n => OMA.P_mo_507013.part3 G hG P n,
    OMA.P_mo_507013.part4, OMA.P_mo_507013.part5, OMA.P_mo_507013.part6⟩
