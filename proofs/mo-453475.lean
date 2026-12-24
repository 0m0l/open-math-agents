import OMAStatements.S_mo_453475
import Mathlib.GroupTheory.Perm.Basic

open OMA.S_mo_453475

namespace WeylProof
universe u
variable {H Γ : GroupObj.{u}}

lemma cancel (a b : H.Carrier) : H.mul (H.inv a) (H.mul a b) = b := by
  rw [← H.mul_assoc, H.inv_mul, H.one_mul]

lemma cancel' (a b : H.Carrier) : H.mul a (H.mul (H.inv a) b) = b := by
  rw [← H.mul_assoc, H.mul_inv, H.one_mul]

lemma uniqueInv {a b : H.Carrier} (h : H.mul a b = H.one) : H.inv a = b := by
  rw [← cancel a b, h, H.mul_one]

lemma rev (a b : H.Carrier) : H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) := by
  apply uniqueInv
  rw [H.mul_assoc, cancel', H.mul_inv]

lemma unitInv (G : GroupObj.{u}) : G.inv G.one = G.one :=
  uniqueInv (G.one_mul _)

variable (r : GrpAutAction Γ H)

lemma unitAct (g : Γ.Carrier) : r.act g H.one = H.one := by
  have h := r.act_mul_elem g H.one H.one
  rw [H.one_mul] at h
  exact (cancel (r.act g H.one) (r.act g H.one)).symm.trans
    (by rw [← h, H.inv_mul])

lemma actInv (g : Γ.Carrier) (a : H.Carrier) :
    r.act g (H.inv a) = H.inv (r.act g a) := by
  symm
  apply uniqueInv
  rw [← r.act_mul_elem, H.mul_inv, unitAct]

def prodGroup : GroupObj.{u} where
  Carrier := SdpCarrier H Γ
  mul := sdpMul r
  one := sdpOne H Γ
  inv := sdpInv r
  mul_assoc := by
    intros
    simp only [sdpMul, r.act_mul_grp, r.act_mul_elem, GroupObj.mul_assoc]
  one_mul := by
    intro x
    simp [sdpMul, sdpOne, r.act_one, GroupObj.one_mul]
  mul_one := by
    intro x
    simp [sdpMul, sdpOne, unitAct, GroupObj.mul_one]
  inv_mul := by
    intro x
    simp only [sdpMul, sdpInv, sdpOne, ← r.act_mul_elem, GroupObj.inv_mul, unitAct]
  mul_inv := by
    intro x
    simp only [sdpMul, sdpInv, sdpOne, ← r.act_mul_grp, GroupObj.mul_inv, r.act_one]

lemma compose (a b : H.Carrier) (x : SdpCarrier H Γ) :
    sdpConjLeft r a (sdpConjLeft r b x) = sdpConjLeft r (H.mul a b) x := by
  simp only [sdpConjLeft, rev, r.act_mul_elem, H.mul_assoc]

lemma ident (x : SdpCarrier H Γ) : sdpConjLeft r H.one x = x := by
  simp [sdpConjLeft, unitInv, unitAct, H.one_mul, H.mul_one]

lemma distributes (a : H.Carrier) (x y : SdpCarrier H Γ) :
    sdpConjLeft r a (sdpMul r x y) =
      sdpMul r (sdpConjLeft r a x) (sdpConjLeft r a y) := by
  simp only [sdpConjLeft, sdpMul, r.act_mul_elem, r.act_mul_grp, actInv,
    H.mul_assoc, cancel]

variable {D : DualLeviData.{u}} {W : GroupObj.{u}} {p : GrpHom W D.Gamma}
  {f g k : LParam D W p}

lemma reflP (f : LParam D W p) : MhatConjugate f f :=
  ⟨_, D.Mhat.one_mem, fun _ => (ident _ _).symm⟩

lemma symP (h : MhatConjugate f g) : MhatConjugate g f := by
  obtain ⟨m, hm, e⟩ := h
  refine ⟨_, D.Mhat.inv_mem hm, fun x => ?_⟩
  rw [e, compose, D.Ghat.inv_mul, ident]

lemma transP (h : MhatConjugate f g) (j : MhatConjugate g k) :
    MhatConjugate f k := by
  obtain ⟨m, hm, e⟩ := h
  obtain ⟨n, hn, d⟩ := j
  refine ⟨_, D.Mhat.mul_mem hn hm, fun x => ?_⟩
  rw [d, e, compose]

lemma lifts {a b : D.Ghat.Carrier} (h : SameWeyl D a b)
    (e : ∀ x, g.toFun x = sdpConjLeft D.rho a (f.toFun x))
    (d : ∀ x, k.toFun x = sdpConjLeft D.rho b (f.toFun x)) :
    MhatConjugate g k := by
  refine ⟨_, D.That_sub_Mhat h, fun x => ?_⟩
  rw [d, e, compose, D.Ghat.mul_assoc, D.Ghat.inv_mul, D.Ghat.mul_one]

def move (a : D.Ghat.Carrier) (ha : IsGammaInvWeyl D a)
    (hn : NormalizesMhat D a) (f : LParam D W p) : LParam D W p where
  toFun x := sdpConjLeft D.rho a (f.toFun x)
  isHom := by
    intro x y
    simp only [f.isHom x y, distributes]
  proj_eq := f.proj_eq
  mem_Mhat := by
    intro x
    have h := D.Mhat.mul_mem (hn _ (f.mem_Mhat x)).1
      (D.That_sub_Mhat (ha.2 (f.toFun x).2))
    rw [D.Ghat.mul_assoc _ (D.Ghat.inv a), cancel] at h
    exact h

def permG : GroupObj where
  Carrier := Equiv.Perm (Fin 3)
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

def inner (G : GroupObj) : GrpAutAction G G where
  act a b := G.mul (G.mul a b) (G.inv a)
  act_one := by intro b; rw [unitInv, G.one_mul, G.mul_one]
  act_mul_grp := by intros; simp only [rev, G.mul_assoc]
  act_mul_elem := by intros; simp only [G.mul_assoc, cancel]

def sub (q : Prop) : SubgroupPred permG := {
    mem := fun x => q ∨ x = permG.one
    one_mem := Or.inr rfl
    mul_mem := by
      rintro a b (h|rfl) (j|rfl)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inl j
      · exact Or.inr (permG.one_mul _)
    inv_mem := by
      rintro a (h|rfl)
      · exact Or.inl h
      · exact Or.inr (unitInv _) }

lemma stable (q : Prop) (a : permG.Carrier) {x : permG.Carrier} :
    (sub q).mem x → (sub q).mem ((inner permG).act a x) := by
  rintro (h|rfl)
  · exact Or.inl h
  · exact Or.inr (by simp only [inner, permG.mul_one, permG.mul_inv])

def datum (q : Prop) : DualLeviData where
  Ghat := permG
  That := sub q
  Mhat := sub q
  That_sub_Mhat := id
  Gamma := permG
  rho := inner permG
  rho_pres_That := stable q
  rho_pres_Mhat := stable q

lemma norm (q : Prop) (x : permG.Carrier) : InNormT (datum q) x := by
  rintro t (h|rfl)
  · exact ⟨Or.inl h, Or.inl h⟩
  · exact ⟨Or.inr (by simp only [datum, permG.mul_one, permG.mul_inv]),
      Or.inr (by simp only [datum, permG.mul_one, permG.inv_mul])⟩

def a : permG.Carrier := Equiv.swap (0 : Fin 3) 1
def b : permG.Carrier := Equiv.swap (1 : Fin 3) 2

def domain := prodGroup (inner permG)
def projection : GrpHom domain (datum True).Gamma := ⟨Prod.snd, fun _ _ => rfl⟩
def inclusion : LParam (datum True) domain projection :=
  ⟨id, fun _ _ => rfl, fun _ => rfl, fun _ => Or.inl trivial⟩

def atZero (x : Equiv.Perm (Fin 3)) := x 0

lemma bad : ¬ IsSdpHom (WD := domain) (datum True)
    (fun x => naiveConj a (inclusion.toFun x)) := by
  intro h
  have e := h (permG.one, b) (a, permG.one)
  have d := congrArg (fun z : SdpCarrier permG permG =>
    atZero z.1) e
  change (0 : Fin 3) = 2 at d
  contradiction

lemma outside : ¬ (sub False).mem (twistCocycle (inner permG) a b) := by
  rintro (h|e)
  · exact h
  have d := congrArg atZero e
  change (2 : Fin 3) = 0 at d
  contradiction

variable (L : LeviNormalizerData.{u})

def pull (n : L.GF.Carrier) (hn : L.NF.mem n) (x : (leviGroup L).Carrier) :
    (leviGroup L).Carrier :=
  ⟨_, (L.NF_norm_MF hn x.2).1⟩

lemma intertwine (σ : RepObj (leviGroup L))
    (p q : (leviGroup L).Carrier → (leviGroup L).Carrier)
    (t : (leviGroup L).Carrier)
    (e : ∀ x, (leviGroup L).mul t (p x) = (leviGroup L).mul (q x) t)
    (x : (leviGroup L).Carrier) (v : σ.Space) :
    σ.act t (σ.act (p x) v) = σ.act (q x) (σ.act t v) := by
  rw [← σ.act_mul, e, σ.act_mul]

lemma compareRep (n m : L.GF.Carrier) (hn : L.NF.mem n) (hm : L.NF.mem m)
    (h : L.MF.mem (L.GF.mul m (L.GF.inv n))) (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L n hn σ) (twistRep L m hm σ)) := by
  have ht := L.MF.inv_mem (L.NF_norm_MF hm h).1
  have hi (x : L.GF.Carrier) : L.GF.inv (L.GF.inv x) = x :=
    uniqueInv (L.GF.inv_mul x)
  simp only [cancel, rev, hi] at ht
  let t : (leviGroup L).Carrier := ⟨_, ht⟩
  refine ⟨⟨σ.act t, σ.act ((leviGroup L).inv t), ?_, ?_,
    intertwine L σ (pull L n hn) (pull L m hm) t ?_⟩⟩
  · intro v
    change σ.Space at v
    rw [← σ.act_mul, GroupObj.inv_mul, σ.act_one]
  · intro v
    change σ.Space at v
    rw [← σ.act_mul, GroupObj.mul_inv, σ.act_one]
  · intro x
    apply Subtype.ext
    simp only [leviGroup, pull, t, L.GF.mul_assoc, cancel']

lemma trivialRep (n : L.GF.Carrier) (hn : L.NF.mem n) (h : L.MF.mem n)
    (σ : RepObj (leviGroup L)) : Nonempty (RepIso (twistRep L n hn σ) σ) := by
  let t : (leviGroup L).Carrier := ⟨n, h⟩
  refine ⟨⟨σ.act t, σ.act ((leviGroup L).inv t), ?_, ?_,
    intertwine L σ (pull L n hn) id t ?_⟩⟩
  · intro v
    change σ.Space at v
    rw [← σ.act_mul, GroupObj.inv_mul, σ.act_one]
  · intro v
    change σ.Space at v
    rw [← σ.act_mul, GroupObj.mul_inv, σ.act_one]
  · intro x
    apply Subtype.ext
    simp only [leviGroup, pull, t, id, L.GF.mul_assoc, cancel']

end WeylProof

open WeylProof

theorem OMA.solution : type_of% @OMA.S_mo_453475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H Γ r
    exact ⟨(prodGroup r).mul_assoc, (prodGroup r).one_mul, (prodGroup r).mul_one,
      (prodGroup r).inv_mul, (prodGroup r).mul_inv, by
        intros
        simp only [sdpConjLeft, sdpMul, sdpInv, unitInv, r.act_one,
          Γ.one_mul, Γ.mul_one]⟩
  · intro D W p
    refine ⟨reflP, fun _ _ => symP, fun _ _ _ => transP, move,
      fun _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      refine ⟨hw.2, ?_⟩
      intro x y
      simp only [twistCocycle, D.rho.act_mul_grp, D.rho.act_mul_elem, actInv,
        D.Ghat.mul_assoc, cancel]
    · intro w z hw hz h j e f
      exact lifts (f := f) e (fun _ => rfl) (fun _ => rfl)
    · intro w hw h f g e
      obtain ⟨m, hm, d⟩ := e
      refine ⟨_, (h m hm).1, fun x => ?_⟩
      simp only [move, d, compose, D.Ghat.mul_assoc, D.Ghat.inv_mul, D.Ghat.mul_one]
    · intro w z hw hz h j h' j' f
      refine ⟨_, D.Mhat.one_mem, fun x => ?_⟩
      rw [ident]
      exact compose _ _ _ _
    · exact fun _ _ _ h _ => ⟨_, h, fun _ => rfl⟩
    · intro w hw h e f x
      simp only [move, sdpConjLeft, naiveConj, actInv, e]
  · exact ⟨datum True, domain, projection, a, ⟨norm True a, fun _ => Or.inl trivial⟩,
      norm True a, inclusion, fun x y => distributes (inner permG) a x y, bad⟩
  · refine ⟨datum False, a, norm False a, norm False a, fun h => outside (h.2 b),
      permG.one, b, Or.inr rfl, ?_⟩
    change ¬ (sub False).mem (permG.mul (permG.mul a permG.one)
      ((inner permG).act b (permG.inv a)))
    rw [permG.mul_one]
    exact outside
  · intro L
    refine ⟨compareRep L, trivialRep L, ?_, ?_⟩
    · intro n m hn hm h σ
      refine ⟨⟨fun v => v, fun v => v, fun _ => rfl, fun _ => rfl, ?_⟩⟩
      intro x v
      change σ.act (pull L _ h x) v = σ.act (pull L m hm (pull L n hn x)) v
      apply congrArg (fun t => σ.act t v)
      apply Subtype.ext
      simp only [pull, rev, L.GF.mul_assoc]
    · intro D W p F w z n m hn hm σ f g compat e h d j k
      have u := transP (symP (compat _ _ (compareRep L n m hn hm h σ)))
        (transP k (lifts e d j))
      exact ⟨u, fun i => transP (symP (compat _ _ i)) u,
        fun back v => back _ _ (transP u (symP v))⟩
