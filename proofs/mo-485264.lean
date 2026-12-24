import OMAStatements.S_mo_485264

open OMA.S_mo_485264

namespace OMA.P_mo_485264

noncomputable def rep {G : GroupData} {X : RightGSet G} (q : BaseSpace X) : X.Carrier :=
  Classical.choose (Quot.exists_rep (r := OrbitRel X) q)

theorem rep_spec {G : GroupData} {X : RightGSet G} (q : BaseSpace X) : proj X (rep q) = q :=
  Classical.choose_spec (Quot.exists_rep (r := OrbitRel X) q)

theorem proj_act {G : GroupData} (X : RightGSet G) (x : X.Carrier) (g : G.Carrier) :
    proj X (X.act x g) = proj X x :=
  (Quot.sound ⟨g, rfl⟩ : proj X x = proj X (X.act x g)).symm

theorem trans_unique {G : GroupData} (E : PrincipalBundle G) (x y : E.Carrier) (g : G.Carrier)
    (hg : E.act x g = y) (h : proj E.toRightGSet x = proj E.toRightGSet y) : E.trans x y h = g :=
  E.act_free x _ _ ((E.act_trans x y h).trans hg.symm)

theorem trans_act {G : GroupData} (E : PrincipalBundle G) (x y : E.Carrier) (g : G.Carrier)
    (h : proj E.toRightGSet x = proj E.toRightGSet (E.act y g)) :
    E.trans x (E.act y g) h = G.mul (E.trans x y (h.trans (proj_act _ y g))) g := by
  apply trans_unique
  rw [← E.act_mul, E.act_trans]

theorem em_ext {G H : GroupData} {φ : GroupHomData G H} {X : RightGSet G} {Y : RightGSet H}
    (a b : EquivMap φ X Y) (h : a.toFun = b.toFun) : a = b := by
  cases a with
  | mk f hf =>
    cases b with
    | mk f' hf' =>
      change f = f' at h
      subst h
      rfl

theorem pb_ext {H G : GroupData} {φ : GroupHomData H G} {E_H : RightGSet H} {E_G : RightGSet G}
    {j : EquivMap φ E_H E_G} (a b : PullbackCarrier j) (h1 : a.base = b.base)
    (h2 : a.total = b.total) : a = b := by
  cases a with
  | mk b1 t1 c1 =>
    cases b with
    | mk b2 t2 c2 =>
      change b1 = b2 at h1
      change t1 = t2 at h2
      subst h1
      subst h2
      rfl

theorem toBase_act {H G : GroupData} (χ : GroupHomData H G) (E : RightGSet H)
    (x : InducedCarrier χ E) (g : G.Carrier) :
    inducedToBase χ E (inducedAct χ E x g) = inducedToBase χ E x := by
  induction x using Quot.ind with
  | _ p => rfl

theorem toTotal_act {H G : GroupData} {χ : GroupHomData H G} {EH : RightGSet H} {EG : RightGSet G}
    (j : EquivMap χ EH EG) (x : InducedCarrier χ EH) (g : G.Carrier) :
    inducedToTotal j (inducedAct χ EH x g) = EG.act (inducedToTotal j x) g := by
  induction x using Quot.ind with
  | _ p => exact (EG.act_mul _ _ _).symm

theorem base_total {H G : GroupData} {χ : GroupHomData H G} {EH : RightGSet H} {EG : RightGSet G}
    (j : EquivMap χ EH EG) (x : InducedCarrier χ EH) :
    baseMap j (inducedToBase χ EH x) = proj EG (inducedToTotal j x) := by
  induction x using Quot.ind with
  | _ p => exact (proj_act EG _ _).symm

theorem base_transition {G2 G1 G0 : GroupData} {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : RightGSet G2} {E1 : RightGSet G1} (j2 : EquivMap ψ E2 E1)
    (x : InducedCarrier (compHom ψ φ) E2) :
    baseMap j2 (inducedToBase (compHom ψ φ) E2 x) = inducedToBase φ E1 (inducedTransition j2 x) := by
  induction x using Quot.ind with
  | _ p => rfl

theorem exists_rep_of_base {H G : GroupData} (χ : GroupHomData H G) (E : PrincipalBundle H)
    (x : InducedCarrier χ E.toRightGSet) (e : E.Carrier)
    (hx : inducedToBase χ E.toRightGSet x = proj E.toRightGSet e) :
    ∃ g, x = Quot.mk (BalancedRel χ E.toRightGSet) (e, g) := by
  induction x using Quot.ind with
  | _ p =>
    refine ⟨G.mul (χ.toFun (H.inv (E.trans p.1 e hx))) p.2,
      Quot.sound ⟨E.trans p.1 e hx, E.act_trans p.1 e hx, ?_⟩⟩
    dsimp only
    rw [← G.mul_assoc, ← χ.map_mul, H.mul_inv, χ.map_one, G.one_mul]

theorem induced_eq {H G : GroupData} {χ : GroupHomData H G} {E_H : PrincipalBundle H}
    {E_G : PrincipalBundle G} (j : EquivMap χ E_H.toRightGSet E_G.toRightGSet)
    (x : InducedCarrier χ E_H.toRightGSet) (e : E_H.Carrier) (g : G.Carrier)
    (ht : inducedToTotal j x = E_G.act (j.toFun e) g)
    (hb : inducedToBase χ E_H.toRightGSet x = proj E_H.toRightGSet e) :
    x = Quot.mk _ (e, g) := by
  obtain ⟨g', rfl⟩ := exists_rep_of_base χ E_H x e hb
  have : g' = g := E_G.act_free (j.toFun e) g' g ht
  rw [this]

theorem hy_lemma {H G : GroupData} {φ : GroupHomData H G} {E_H : RightGSet H} {E_G : RightGSet G}
    (j : EquivMap φ E_H E_G) (y : PullbackCarrier j) :
    proj E_G (j.toFun (rep y.base)) = proj E_G y.total := by
  have h := y.compat
  rw [← rep_spec y.base] at h
  exact h

section P1
variable {H G : GroupData} {φ : GroupHomData H G} {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}

def PsiMap (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
    EquivMap (idHom G) (InducedRightGSet φ E_H.toRightGSet) (PullbackRightGSet j) where
  toFun := fun x => ⟨inducedToBase φ E_H.toRightGSet x, inducedToTotal j x, base_total j x⟩
  map_act := fun x g => by
    apply pb_ext
    · exact toBase_act φ _ x g
    · exact toTotal_act j x g

noncomputable def PhiMap (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
    EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ E_H.toRightGSet) where
  toFun := fun (y : PullbackCarrier j) => Quot.mk (BalancedRel φ E_H.toRightGSet)
    (rep y.base, E_G.trans (j.toFun (rep y.base)) y.total (hy_lemma j y))
  map_act := fun y g =>
    congrArg (fun t => Quot.mk (BalancedRel φ E_H.toRightGSet) (rep (PullbackCarrier.base y), t))
      (trans_act E_G _ _ _ _)

theorem part1 (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
      (∀ (x : InducedCarrier φ E_H.toRightGSet) (g1 g2 : G.Carrier),
        inducedAct φ E_H.toRightGSet x g1 = inducedAct φ E_H.toRightGSet x g2 → g1 = g2) ∧
      ∃ (Ψ : EquivMap (idHom G) (InducedRightGSet φ E_H.toRightGSet) (PullbackRightGSet j))
        (Φ : EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ E_H.toRightGSet)),
        (∀ x, Φ.toFun (Ψ.toFun x) = x) ∧
        (∀ y, Ψ.toFun (Φ.toFun y) = y) ∧
        (∀ x, (Ψ.toFun x).base = inducedToBase φ E_H.toRightGSet x) ∧
        (∀ x, (Ψ.toFun x).total = inducedToTotal j x) := by
  refine ⟨?_, PsiMap j, PhiMap j, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro x g1 g2 h
    have := congrArg (inducedToTotal j) h
    rw [toTotal_act, toTotal_act] at this
    exact E_G.act_free _ _ _ this
  · intro x
    exact (induced_eq j x _ _ (E_G.act_trans _ _ _).symm (rep_spec _).symm).symm
  · intro y
    apply pb_ext
    · exact rep_spec _
    · exact E_G.act_trans _ _ _

end P1

section Frame
variable {G2 G1 G0 : GroupData} {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
  {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
  {P : PrincipalBundle G0}

def descend {H : GroupData} {χ : GroupHomData H G0} {E : RightGSet H}
    (f : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet χ E)) :
    BaseSpace P.toRightGSet → BaseSpace E :=
  Quot.lift (fun p => inducedToBase χ E (f.toFun p)) (by
    intro a b hab
    obtain ⟨g, hg⟩ := hab
    subst hg
    show _ = inducedToBase χ E (f.toFun (P.act a g))
    rw [f.map_act]
    exact (toBase_act χ E _ g).symm)

theorem descend_comm1 (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (f1 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet φ E1.toRightGSet))
    (h : ∀ p, inducedToTotal j1 (f1.toFun p) = f0.toFun p) :
    ∀ m, baseMap j1 (descend f1 m) = baseMap f0 m := by
  intro m
  induction m using Quot.ind with
  | _ p =>
    show baseMap j1 (inducedToBase φ _ (f1.toFun p)) = proj E0.toRightGSet (f0.toFun p)
    exact (base_total j1 (f1.toFun p)).trans (congrArg (proj E0.toRightGSet) (h p))

theorem descend_comm2 (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (f1 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet φ E1.toRightGSet))
    (f2 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet (compHom ψ φ) E2.toRightGSet))
    (h : ∀ p, inducedTransition j2 (f2.toFun p) = f1.toFun p) :
    ∀ m, baseMap j2 (descend f2 m) = descend f1 m := by
  intro m
  induction m using Quot.ind with
  | _ p =>
    show baseMap j2 (inducedToBase _ _ (f2.toFun p)) = inducedToBase φ _ (f1.toFun p)
    exact (base_transition j2 (f2.toFun p)).trans (congrArg (inducedToBase φ E1.toRightGSet) (h p))

variable (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
  (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)

noncomputable def pk (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet) (p : P.Carrier) :
    E2.Carrier := rep (τ2 (proj P.toRightGSet p))

theorem pk_act (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet) (p : P.Carrier)
    (g : G0.Carrier) : pk τ2 (P.act p g) = pk τ2 p := by
  unfold pk
  rw [proj_act]

theorem pk_h (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) (p : P.Carrier) :
    proj E0.toRightGSet (j1.toFun (j2.toFun (pk τ2 p))) = proj E0.toRightGSet (f0.toFun p) := by
  have h := hτ (proj P.toRightGSet p)
  rw [← rep_spec (τ2 (proj P.toRightGSet p))] at h
  exact h

noncomputable def gk (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) (p : P.Carrier) : G0.Carrier :=
  E0.trans (j1.toFun (j2.toFun (pk τ2 p))) (f0.toFun p) (pk_h j2 j1 f0 τ2 hτ p)

theorem gk_spec (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) (p : P.Carrier) :
    E0.act (j1.toFun (j2.toFun (pk τ2 p))) (gk j2 j1 f0 τ2 hτ p) = f0.toFun p :=
  E0.act_trans _ _ _

theorem gk_act (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) (p : P.Carrier) (g : G0.Carrier) :
    gk j2 j1 f0 τ2 hτ (P.act p g) = G0.mul (gk j2 j1 f0 τ2 hτ p) g := by
  have h1 := gk_spec j2 j1 f0 τ2 hτ (P.act p g)
  rw [pk_act] at h1
  have h2 := gk_spec j2 j1 f0 τ2 hτ p
  apply E0.act_free (j1.toFun (j2.toFun (pk τ2 p)))
  rw [h1, ← E0.act_mul, h2]
  exact f0.map_act p g

noncomputable def mkF1 (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) :
    EquivMap (idHom G0) P.toRightGSet (InducedRightGSet φ E1.toRightGSet) where
  toFun := fun p => Quot.mk (BalancedRel φ E1.toRightGSet)
    (j2.toFun (pk τ2 p), gk j2 j1 f0 τ2 hτ p)
  map_act := fun p g => by
    show Quot.mk (BalancedRel φ E1.toRightGSet)
        (j2.toFun (pk τ2 (P.act p g)), gk j2 j1 f0 τ2 hτ (P.act p g)) =
      Quot.mk (BalancedRel φ E1.toRightGSet)
        (j2.toFun (pk τ2 p), G0.mul (gk j2 j1 f0 τ2 hτ p) g)
    rw [pk_act, gk_act]

noncomputable def mkF2 (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) :
    EquivMap (idHom G0) P.toRightGSet (InducedRightGSet (compHom ψ φ) E2.toRightGSet) where
  toFun := fun p => Quot.mk (BalancedRel (compHom ψ φ) E2.toRightGSet)
    (pk τ2 p, gk j2 j1 f0 τ2 hτ p)
  map_act := fun p g => by
    show Quot.mk (BalancedRel (compHom ψ φ) E2.toRightGSet)
        (pk τ2 (P.act p g), gk j2 j1 f0 τ2 hτ (P.act p g)) =
      Quot.mk (BalancedRel (compHom ψ φ) E2.toRightGSet)
        (pk τ2 p, G0.mul (gk j2 j1 f0 τ2 hτ p) g)
    rw [pk_act, gk_act]

theorem descend_mkF2 (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) (m : BaseSpace P.toRightGSet) :
    descend (mkF2 j2 j1 f0 τ2 hτ) m = τ2 m := by
  induction m using Quot.ind with
  | _ p => exact rep_spec (τ2 (proj P.toRightGSet p))

theorem descend_mkF1 (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m) (m : BaseSpace P.toRightGSet) :
    descend (mkF1 j2 j1 f0 τ2 hτ) m = baseMap j2 (τ2 m) := by
  induction m using Quot.ind with
  | _ p => exact congrArg (baseMap j2) (rep_spec (τ2 (proj P.toRightGSet p)))

theorem mkF_unique (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (τ2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet)
    (hτ : ∀ m, baseMap j1 (baseMap j2 (τ2 m)) = baseMap f0 m)
    (f1 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet φ E1.toRightGSet))
    (f2 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet (compHom ψ φ) E2.toRightGSet))
    (h1 : ∀ p, inducedToTotal j1 (f1.toFun p) = f0.toFun p)
    (h2 : ∀ p, inducedTransition j2 (f2.toFun p) = f1.toFun p)
    (hd : ∀ p, inducedToBase (compHom ψ φ) E2.toRightGSet (f2.toFun p) = τ2 (proj P.toRightGSet p)) :
    f1 = mkF1 j2 j1 f0 τ2 hτ ∧ f2 = mkF2 j2 j1 f0 τ2 hτ := by
  have key : ∀ p, f2.toFun p = (mkF2 j2 j1 f0 τ2 hτ).toFun p := by
    intro p
    obtain ⟨g, hg⟩ := exists_rep_of_base (compHom ψ φ) E2 (f2.toFun p) (pk τ2 p)
      ((hd p).trans (rep_spec _).symm)
    have hf1 : f1.toFun p = Quot.mk (BalancedRel φ E1.toRightGSet) (j2.toFun (pk τ2 p), g) := by
      rw [← h2 p, hg]
      rfl
    have hf0 := h1 p
    rw [hf1] at hf0
    have : g = gk j2 j1 f0 τ2 hτ p :=
      E0.act_free (j1.toFun (j2.toFun (pk τ2 p))) g _ (hf0.trans (gk_spec j2 j1 f0 τ2 hτ p).symm)
    rw [hg, this]
    rfl
  refine ⟨em_ext _ _ (funext fun p => ?_), em_ext _ _ (funext key)⟩
  rw [← h2 p, key p]
  rfl

theorem blt_ext {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (B B' : BaseLiftTriangle j2 j1 f0) (h1 : B.tau1 = B'.tau1) (h2 : B.tau2 = B'.tau2) :
    B = B' := by
  cases B with
  | mk a b c d =>
    cases B' with
    | mk a' b' c' d' =>
      change a = a' at h1
      change b = b' at h2
      subst h1
      subst h2
      rfl

theorem flt_ext {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (F F' : FrameLiftTriangle j2 j1 f0) (h1 : F.f1 = F'.f1) (h2 : F.f2 = F'.f2) :
    F = F' := by
  cases F with
  | mk a b c d =>
    cases F' with
    | mk a' b' c' d' =>
      change a = a' at h1
      change b = b' at h2
      subst h1
      subst h2
      rfl

theorem bht_ext {I : IntervalData}
    {H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    {B0 : BaseLiftTriangle j2 j1 (H0 I.i0)} {B1 : BaseLiftTriangle j2 j1 (H0 I.i1)}
    (B B' : BaseHomotopyTriangle I j2 j1 H0 B0 B1) (h1 : B.H1 = B'.H1) (h2 : B.H2 = B'.H2) :
    B = B' := by
  cases B with
  | mk a b c d e f g h =>
    cases B' with
    | mk a' b' c' d' e' f' g' h' =>
      change a = a' at h1
      change b = b' at h2
      subst h1
      subst h2
      rfl

theorem fht_ext {I : IntervalData}
    {H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    {F0 : FrameLiftTriangle j2 j1 (H0 I.i0)} {F1 : FrameLiftTriangle j2 j1 (H0 I.i1)}
    (F F' : FrameHomotopyTriangle I j2 j1 H0 F0 F1) (h1 : F.L1 = F'.L1) (h2 : F.L2 = F'.L2) :
    F = F' := by
  cases F with
  | mk a b c d e f g h =>
    cases F' with
    | mk a' b' c' d' e' f' g' h' =>
      change a = a' at h1
      change b = b' at h2
      subst h1
      subst h2
      rfl

def toBaseF (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (F : FrameLiftTriangle j2 j1 f0) : BaseLiftTriangle j2 j1 f0 where
  tau1 := descend F.f1
  tau2 := descend F.f2
  comm1 := descend_comm1 j1 f0 F.f1 F.comm1
  comm2 := descend_comm2 j2 F.f1 F.f2 F.comm2

theorem hB (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (B : BaseLiftTriangle j2 j1 f0) : ∀ m, baseMap j1 (baseMap j2 (B.tau2 m)) = baseMap f0 m :=
  fun m => (congrArg (baseMap j1) (B.comm2 m)).trans (B.comm1 m)

noncomputable def toFrameB (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (B : BaseLiftTriangle j2 j1 f0) : FrameLiftTriangle j2 j1 f0 where
  f1 := mkF1 j2 j1 f0 B.tau2 (hB j2 j1 f0 B)
  f2 := mkF2 j2 j1 f0 B.tau2 (hB j2 j1 f0 B)
  comm1 := fun p => gk_spec j2 j1 f0 B.tau2 (hB j2 j1 f0 B) p
  comm2 := fun _ => rfl

theorem part2 (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet) :
      ∃ (toBase : FrameLiftTriangle j2 j1 f0 → BaseLiftTriangle j2 j1 f0)
        (toFrame : BaseLiftTriangle j2 j1 f0 → FrameLiftTriangle j2 j1 f0),
        (∀ F, toFrame (toBase F) = F) ∧
        (∀ B, toBase (toFrame B) = B) ∧
        (∀ F p, (toBase F).tau1 (proj P.toRightGSet p) =
          inducedToBase φ E1.toRightGSet (F.f1.toFun p)) ∧
        (∀ F p, (toBase F).tau2 (proj P.toRightGSet p) =
          inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p)) := by
  refine ⟨toBaseF j2 j1 f0, toFrameB j2 j1 f0, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro F
    obtain ⟨h1, h2⟩ := mkF_unique j2 j1 f0 (descend F.f2) (hB j2 j1 f0 (toBaseF j2 j1 f0 F))
      F.f1 F.f2 F.comm1 F.comm2 (fun _ => rfl)
    exact flt_ext j2 j1 _ _ h1.symm h2.symm
  · intro B
    apply blt_ext j2 j1
    · funext m
      exact (descend_mkF1 j2 j1 f0 B.tau2 (hB j2 j1 f0 B) m).trans (B.comm2 m)
    · funext m
      exact descend_mkF2 j2 j1 f0 B.tau2 (hB j2 j1 f0 B) m

theorem part3 (I : IntervalData)
        (H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
        (F0 : FrameLiftTriangle j2 j1 (H0 I.i0))
        (F1 : FrameLiftTriangle j2 j1 (H0 I.i1))
        (B0 : BaseLiftTriangle j2 j1 (H0 I.i0))
        (B1 : BaseLiftTriangle j2 j1 (H0 I.i1)) :
      (∀ p, B0.tau1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (F0.f1.toFun p)) →
      (∀ p, B0.tau2 (proj P.toRightGSet p) = inducedToBase (compHom ψ φ) E2.toRightGSet (F0.f2.toFun p)) →
      (∀ p, B1.tau1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (F1.f1.toFun p)) →
      (∀ p, B1.tau2 (proj P.toRightGSet p) = inducedToBase (compHom ψ φ) E2.toRightGSet (F1.f2.toFun p)) →
      ∃ (toBaseH : FrameHomotopyTriangle I j2 j1 H0 F0 F1 → BaseHomotopyTriangle I j2 j1 H0 B0 B1)
        (toFrameH : BaseHomotopyTriangle I j2 j1 H0 B0 B1 → FrameHomotopyTriangle I j2 j1 H0 F0 F1),
        (∀ F, toFrameH (toBaseH F) = F) ∧
        (∀ B, toBaseH (toFrameH B) = B) ∧
        (∀ F p t, (toBaseH F).H1 (proj P.toRightGSet p) t =
          inducedToBase φ E1.toRightGSet ((F.L1 t).toFun p)) ∧
        (∀ F p t, (toBaseH F).H2 (proj P.toRightGSet p) t =
          inducedToBase (compHom ψ φ) E2.toRightGSet ((F.L2 t).toFun p)) := by
  intro a0 b0 a1 b1
  refine ⟨fun F =>
    { H1 := fun m t => descend (F.L1 t) m
      H2 := fun m t => descend (F.L2 t) m
      comm1 := fun m t => descend_comm1 j1 (H0 t) (F.L1 t) (F.comm1 t) m
      comm2 := fun m t => descend_comm2 j2 (F.L1 t) (F.L2 t) (F.comm2 t) m
      end1_i0 := fun m => by
        show descend (F.L1 I.i0) m = B0.tau1 m
        rw [F.end1_i0]
        induction m using Quot.ind with
        | _ p => exact (a0 p).symm
      end1_i1 := fun m => by
        show descend (F.L1 I.i1) m = B1.tau1 m
        rw [F.end1_i1]
        induction m using Quot.ind with
        | _ p => exact (a1 p).symm
      end2_i0 := fun m => by
        show descend (F.L2 I.i0) m = B0.tau2 m
        rw [F.end2_i0]
        induction m using Quot.ind with
        | _ p => exact (b0 p).symm
      end2_i1 := fun m => by
        show descend (F.L2 I.i1) m = B1.tau2 m
        rw [F.end2_i1]
        induction m using Quot.ind with
        | _ p => exact (b1 p).symm },
    fun B =>
    { L1 := fun t => mkF1 j2 j1 (H0 t) (fun m => B.H2 m t)
        (fun m => (congrArg (baseMap j1) (B.comm2 m t)).trans (B.comm1 m t))
      L2 := fun t => mkF2 j2 j1 (H0 t) (fun m => B.H2 m t)
        (fun m => (congrArg (baseMap j1) (B.comm2 m t)).trans (B.comm1 m t))
      comm1 := fun t p => gk_spec j2 j1 (H0 t) (fun m => B.H2 m t)
        (fun m => (congrArg (baseMap j1) (B.comm2 m t)).trans (B.comm1 m t)) p
      comm2 := fun _ _ => rfl
      end1_i0 := (mkF_unique j2 j1 (H0 I.i0) (fun m => B.H2 m I.i0) _ F0.f1 F0.f2 F0.comm1 F0.comm2
        (fun p => (b0 p).symm.trans (B.end2_i0 _).symm)).1.symm
      end1_i1 := (mkF_unique j2 j1 (H0 I.i1) (fun m => B.H2 m I.i1) _ F1.f1 F1.f2 F1.comm1 F1.comm2
        (fun p => (b1 p).symm.trans (B.end2_i1 _).symm)).1.symm
      end2_i0 := (mkF_unique j2 j1 (H0 I.i0) (fun m => B.H2 m I.i0) _ F0.f1 F0.f2 F0.comm1 F0.comm2
        (fun p => (b0 p).symm.trans (B.end2_i0 _).symm)).2.symm
      end2_i1 := (mkF_unique j2 j1 (H0 I.i1) (fun m => B.H2 m I.i1) _ F1.f1 F1.f2 F1.comm1 F1.comm2
        (fun p => (b1 p).symm.trans (B.end2_i1 _).symm)).2.symm },
    ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro F
    apply fht_ext j2 j1
    · funext t
      exact (mkF_unique j2 j1 (H0 t) (fun m => descend (F.L2 t) m) _ (F.L1 t) (F.L2 t)
        (F.comm1 t) (F.comm2 t) (fun _ => rfl)).1.symm
    · funext t
      exact (mkF_unique j2 j1 (H0 t) (fun m => descend (F.L2 t) m) _ (F.L1 t) (F.L2 t)
        (F.comm1 t) (F.comm2 t) (fun _ => rfl)).2.symm
  · intro B
    apply bht_ext j2 j1
    · funext m t
      exact (descend_mkF1 j2 j1 (H0 t) (fun m => B.H2 m t) _ m).trans (B.comm2 m t)
    · funext m t
      exact descend_mkF2 j2 j1 (H0 t) (fun m => B.H2 m t) _ m

end Frame

def Z2 : GroupData where
  Carrier := Bool
  mul := fun (a b : Bool) => a != b
  one := false
  inv := fun a => a
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul := by intro a; cases a <;> rfl
  mul_inv := by intro a; cases a <;> rfl

def E0R : RightGSet Z2 where
  Carrier := Bool
  act := fun (a b : Bool) => a != b
  act_one := by intro a; cases a <;> rfl
  act_mul := by intro x g h; cases x <;> cases g <;> cases h <;> rfl

def E0 : PrincipalBundle Z2 where
  toRightGSet := E0R
  act_free := by
    intro x g h hh
    cases x <;> cases g <;> cases h <;> first | rfl | exact Bool.noConfusion hh
  trans := fun (x y : Bool) _ => x != y
  act_trans := by intro x y _; cases x <;> cases y <;> rfl

def E1R : RightGSet Z2 where
  Carrier := Bool × Bool
  act := fun (x : Bool × Bool) (g : Bool) => (x.1 != g, x.2)
  act_one := by intro x; cases x with | mk a b => cases a <;> rfl
  act_mul := by intro x g h; cases x with | mk a b => cases a <;> cases g <;> cases h <;> rfl

def second : BaseSpace E1R → Bool :=
  Quot.lift (fun (z : Bool × Bool) => z.2) (by
    intro a b hab
    obtain ⟨g, hg⟩ := hab
    subst hg
    rfl)

def E1 : PrincipalBundle Z2 where
  toRightGSet := E1R
  act_free := by
    intro x g h hh
    have := congrArg Prod.fst hh
    cases x with
    | mk a b => cases a <;> cases g <;> cases h <;> first | rfl | exact Bool.noConfusion this
  trans := fun (x y : Bool × Bool) _ => x.1 != y.1
  act_trans := by
    intro x y h
    have h2 : x.2 = y.2 := congrArg second h
    cases x with
    | mk x1 x2 =>
      cases y with
      | mk y1 y2 =>
        change x2 = y2 at h2
        subst h2
        cases x1 <;> cases y1 <;> rfl

def J1 : EquivMap (idHom Z2) E1.toRightGSet E0.toRightGSet where
  toFun := fun (x : Bool × Bool) => x.1
  map_act := fun _ _ => rfl

def F0m : EquivMap (idHom Z2) E0.toRightGSet E0.toRightGSet where
  toFun := fun x => x
  map_act := fun _ _ => rfl

def f1r : E0.Carrier → InducedCarrier (idHom Z2) E1.toRightGSet :=
  fun (p : Bool) => Quot.mk _ (((false, p) : Bool × Bool), p)

theorem part4 : ∃ (G1 G0 : GroupData) (φ : GroupHomData G1 G0)
        (E1 : PrincipalBundle G1) (E0 : PrincipalBundle G0) (P : PrincipalBundle G0)
        (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
        (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
        (f1_raw : P.Carrier → InducedCarrier φ E1.toRightGSet),
      (∃ g : G0.Carrier, g ≠ G0.one) ∧
      (∀ p, inducedToTotal j1 (f1_raw p) = f0.toFun p) ∧
      ¬ (∃ τ1 : BaseSpace P.toRightGSet → BaseSpace E1.toRightGSet,
          ∀ p, τ1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (f1_raw p)) := by
  refine ⟨Z2, Z2, idHom Z2, E1, E0, E0, J1, F0m, f1r, ⟨true, fun h => Bool.noConfusion h⟩, ?_, ?_⟩
  · intro p
    cases p <;> rfl
  · intro ⟨τ1, hτ⟩
    have e : proj E0.toRightGSet false = proj E0.toRightGSet true := Quot.sound ⟨true, rfl⟩
    have hh := (hτ false).symm.trans ((congrArg τ1 e).trans (hτ true))
    have h3 : false = true := congrArg second hh
    exact Bool.noConfusion h3

end OMA.P_mo_485264

theorem OMA.solution : type_of% @OMA.S_mo_485264.main := by
  refine ⟨fun H G φ E_H E_G j => OMA.P_mo_485264.part1 j,
    fun G2 G1 G0 ψ φ E2 E1 E0 P j2 j1 f0 => OMA.P_mo_485264.part2 j2 j1 f0,
    fun G2 G1 G0 ψ φ E2 E1 E0 P I j2 j1 H0 F0 F1 B0 B1 => OMA.P_mo_485264.part3 j2 j1 I H0 F0 F1 B0 B1,
    OMA.P_mo_485264.part4⟩
