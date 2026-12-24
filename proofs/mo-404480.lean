import OMAStatements.S_mo_404480
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_404480

namespace OMA.P_mo_404480

abbrev OF (n : Nat) := OMA.S_mo_404480.FreeGroup n
abbrev MF (n : Nat) := _root_.FreeGroup (Fin n)

def mkM {n : Nat} (w : List (Letter n)) : MF n := _root_.FreeGroup.mk w

theorem mkM_nil {n : Nat} : (mkM ([] : List (Letter n))) = 1 := rfl

theorem mkM_cons {n : Nat} (a : Letter n) (w : List (Letter n)) :
    mkM (a :: w) = (if a.2 then _root_.FreeGroup.of a.1 else (_root_.FreeGroup.of a.1)⁻¹) * mkM w := by
  obtain ⟨i, b⟩ := a
  cases b
  · show _root_.FreeGroup.mk ((i, false) :: w) = (_root_.FreeGroup.mk [(i, true)])⁻¹ * _root_.FreeGroup.mk w
    rw [_root_.FreeGroup.inv_mk, _root_.FreeGroup.mul_mk]
    rfl
  · show _root_.FreeGroup.mk ((i, true) :: w) = _root_.FreeGroup.mk [(i, true)] * _root_.FreeGroup.mk w
    rw [_root_.FreeGroup.mul_mk]
    rfl

theorem mkM_append {n : Nat} (u v : List (Letter n)) : mkM (u ++ v) = mkM u * mkM v := by
  unfold mkM
  rw [_root_.FreeGroup.mul_mk]

theorem mkM_invWord {n : Nat} (u : List (Letter n)) : mkM (invWord u) = (mkM u)⁻¹ := by
  unfold mkM
  rw [_root_.FreeGroup.inv_mk]
  rfl

theorem reduceWord_eq {n : Nat} (w : List (Letter n)) :
    reduceWord w = _root_.FreeGroup.reduce w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rw [_root_.FreeGroup.reduce.cons]
    simp only [reduceWord, ih]
    generalize _root_.FreeGroup.reduce rest = L
    cases L with
    | nil => rfl
    | cons b tl =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only [reduceStep, invLetter, Prod.mk.injEq]

theorem mkM_reduceWord {n : Nat} (w : List (Letter n)) : mkM (reduceWord w) = mkM w := by
  unfold mkM
  rw [reduceWord_eq]
  exact _root_.FreeGroup.reduce.self

theorem reduceWord_self {n : Nat} : ∀ w : List (Letter n), IsReduced w = true → reduceWord w = w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [OMA.S_mo_404480.IsReduced, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have ih := reduceWord_self (b :: rest) h.2
    show reduceStep a (reduceWord (b :: rest)) = _
    rw [ih]
    simp only [reduceStep]
    rw [if_neg h.1]

def toM {n : Nat} (u : OF n) : MF n := mkM u.word

theorem toM_inj {n : Nat} {u v : OF n} (h : toM u = toM v) : u = v := by
  have h2 := _root_.FreeGroup.reduce.sound h
  rw [← reduceWord_eq, ← reduceWord_eq, reduceWord_self _ u.reduced,
    reduceWord_self _ v.reduced] at h2
  cases u
  cases v
  cases h2
  rfl

theorem toM_mk {n : Nat} (w : List (Letter n)) : toM (mkFreeGroup w) = mkM w :=
  mkM_reduceWord w

/-! Tuple action -/

def S {n : Nat} {H : Type} [Group H] (s : BraidGen n) (g : Fin n → H) (k : Fin n) : H :=
  if s.pos then
    (if k.val = s.idx then
      g ⟨s.idx, Nat.lt_of_succ_lt s.lt⟩ * g ⟨s.idx + 1, s.lt⟩ * (g ⟨s.idx, Nat.lt_of_succ_lt s.lt⟩)⁻¹
     else if k.val = s.idx + 1 then g ⟨s.idx, Nat.lt_of_succ_lt s.lt⟩ else g k)
  else
    (if k.val = s.idx then g ⟨s.idx + 1, s.lt⟩
     else if k.val = s.idx + 1 then
       (g ⟨s.idx + 1, s.lt⟩)⁻¹ * g ⟨s.idx, Nat.lt_of_succ_lt s.lt⟩ * g ⟨s.idx + 1, s.lt⟩
     else g k)

def act {n : Nat} {H : Type} [Group H] : BraidWord n → (Fin n → H) → (Fin n → H)
  | [], g => g
  | s :: rest, g => act rest (S s g)

def psi {n : Nat} (s : BraidGen n) : MF n →* MF n :=
  _root_.FreeGroup.lift (fun k => mkM (artinGenWord s k))

def Psi {n : Nat} : BraidWord n → (MF n →* MF n)
  | [] => MonoidHom.id _
  | s :: rest => (psi s).comp (Psi rest)

theorem psi_of {n : Nat} (s : BraidGen n) (k : Fin n) :
    psi s (_root_.FreeGroup.of k) = S s _root_.FreeGroup.of k := by
  simp only [psi, _root_.FreeGroup.lift_apply_of]
  unfold artinGenWord S
  split_ifs <;> simp [mkM_cons, mkM_nil, mul_assoc]

theorem S_nat {n : Nat} {H K : Type} [Group H] [Group K] (f : H →* K) (s : BraidGen n)
    (g : Fin n → H) : (fun k => f (S s g k)) = S s (fun k => f (g k)) := by
  funext k
  unfold S
  split_ifs <;> simp

theorem act_nat {n : Nat} {H K : Type} [Group H] [Group K] (f : H →* K) (β : BraidWord n) :
    ∀ g : Fin n → H, (fun k => f (act β g k)) = act β (fun k => f (g k)) := by
  induction β with
  | nil => intro g; rfl
  | cons s rest ih =>
    intro g
    show (fun k => f (act rest (S s g) k)) = act rest (S s (fun k => f (g k)))
    rw [ih, S_nat]

theorem lift_psi {n : Nat} {H : Type} [Group H] (s : BraidGen n) (g : Fin n → H) :
    (_root_.FreeGroup.lift g).comp (psi s) = _root_.FreeGroup.lift (S s g) := by
  apply _root_.FreeGroup.ext_hom
  intro k
  simp only [MonoidHom.comp_apply, psi_of, _root_.FreeGroup.lift_apply_of]
  have := congrFun (S_nat (_root_.FreeGroup.lift g) s _root_.FreeGroup.of) k
  simp only [_root_.FreeGroup.lift_apply_of] at this
  exact this

theorem lift_Psi {n : Nat} {H : Type} [Group H] (β : BraidWord n) :
    ∀ g : Fin n → H, (_root_.FreeGroup.lift g).comp (Psi β) = _root_.FreeGroup.lift (act β g) := by
  induction β with
  | nil => intro g; rfl
  | cons s rest ih =>
    intro g
    show (_root_.FreeGroup.lift g).comp ((psi s).comp (Psi rest)) = _
    rw [← MonoidHom.comp_assoc, lift_psi, ih]
    rfl

theorem Psi_eq {n : Nat} (β : BraidWord n) : Psi β = _root_.FreeGroup.lift (act β _root_.FreeGroup.of) := by
  rw [← lift_Psi, _root_.FreeGroup.lift_of_eq_id]
  rfl

theorem flatMap_eq {n : Nat} (s : BraidGen n) (w : List (Letter n)) :
    mkM (w.flatMap (fun a => if a.2 then artinGenWord s a.1 else invWord (artinGenWord s a.1)))
      = psi s (mkM w) := by
  induction w with
  | nil => simp [mkM_nil]
  | cons a w ih =>
    rw [List.flatMap_cons, mkM_append, ih, mkM_cons, map_mul]
    congr 1
    obtain ⟨i, b⟩ := a
    cases b
    · simp [mkM_invWord, psi, _root_.FreeGroup.lift_apply_of]
    · simp [psi, _root_.FreeGroup.lift_apply_of]

theorem artinActWord_eq {n : Nat} (β : BraidWord n) (w : List (Letter n)) :
    mkM (artinActWord β w) = Psi β (mkM w) := by
  induction β with
  | nil => exact mkM_reduceWord w
  | cons s rest ih =>
    show mkM (reduceWord _) = psi s (Psi rest (mkM w))
    rw [mkM_reduceWord, flatMap_eq, ih]

theorem toM_artinAct {n : Nat} (β : BraidWord n) (u : OF n) :
    toM (artinAct β u) = Psi β (toM u) := by
  cases β with
  | nil => exact mkM_reduceWord u.word
  | cons s rest =>
    show mkM (reduceWord _) = psi s (Psi rest (mkM u.word))
    rw [mkM_reduceWord, flatMap_eq, artinActWord_eq]

theorem toM_artinAct' {n : Nat} (β : BraidWord n) (u : OF n) :
    toM (artinAct β u) = _root_.FreeGroup.lift (act β _root_.FreeGroup.of) (toM u) := by
  rw [toM_artinAct, Psi_eq]

theorem toM_gen {n : Nat} (i : Fin n) : toM (fgGen i) = _root_.FreeGroup.of i := rfl

/-! Tuple identities -/

theorem S_inv_S {n : Nat} {H : Type} [Group H] (s : BraidGen n) (g : Fin n → H) :
    S s.inv (S s g) = g := by
  obtain ⟨i, hi, p⟩ := s
  funext k
  obtain ⟨k, hk⟩ := k
  cases p <;>
  · simp only [S, BraidGen.inv, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
      if_false, ite_true, ite_false]
    by_cases h1 : k = i
    · subst h1; simp [mul_assoc]
    · by_cases h2 : k = i + 1
      · subst h2; simp [mul_assoc]
      · simp [h1, h2]

theorem inv_inv' {n : Nat} (s : BraidGen n) : s.inv.inv = s := by
  obtain ⟨i, hi, p⟩ := s
  cases p <;> rfl

theorem act_append {n : Nat} {H : Type} [Group H] (a b : BraidWord n) (g : Fin n → H) :
    act (a ++ b) g = act b (act a g) := by
  induction a generalizing g with
  | nil => rfl
  | cons s rest ih => exact ih (S s g)

theorem braidWordInv_cons {n : Nat} (s : BraidGen n) (rest : BraidWord n) :
    braidWordInv (s :: rest) = braidWordInv rest ++ [s.inv] := by
  simp [braidWordInv]

theorem act_inv_act {n : Nat} {H : Type} [Group H] (β : BraidWord n) :
    ∀ g : Fin n → H, act (braidWordInv β) (act β g) = g ∧ act β (act (braidWordInv β) g) = g := by
  induction β with
  | nil => intro g; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    intro g
    rw [braidWordInv_cons, act_append, act_append]
    constructor
    · show act [s.inv] (act (braidWordInv rest) (act rest (S s g))) = g
      rw [(ih _).1]
      exact S_inv_S s g
    · show act rest (S s (act [s.inv] (act (braidWordInv rest) g))) = g
      have : S s (act [s.inv] (act (braidWordInv rest) g)) = act (braidWordInv rest) g := by
        show S s (S s.inv _) = _
        have := S_inv_S s.inv (act (braidWordInv rest) g)
        rw [inv_inv'] at this
        exact this
      rw [this, (ih g).2]

theorem S_const {n : Nat} {H : Type} [Group H] (s : BraidGen n) (c : H) :
    S s (fun _ => c) = fun _ => c := by
  funext k
  unfold S
  split_ifs <;> simp

theorem act_const {n : Nat} {H : Type} [Group H] (β : BraidWord n) (c : H) :
    act β (fun _ => c) = fun _ => c := by
  induction β with
  | nil => rfl
  | cons s rest ih => show act rest (S s _) = _; rw [S_const, ih]

/-! Braid relations on tuples -/

theorem act_braidEq {n : Nat} {β₁ β₂ : BraidWord n} (h : BraidEq β₁ β₂) :
    ∀ (H : Type) [Group H] (g : Fin n → H), act β₁ g = act β₂ g := by
  induction h with
  | refl w => intro H _ g; rfl
  | symm _ ih => intro H _ g; exact (ih H g).symm
  | trans _ _ ih1 ih2 => intro H _ g; exact (ih1 H g).trans (ih2 H g)
  | congr_append _ _ ih1 ih2 =>
    intro H _ g
    rw [act_append, act_append, ih1 H g, ih2 H]
  | cancel_pos_neg i hi =>
    intro H _ g
    exact S_inv_S ⟨i, hi, true⟩ g
  | cancel_neg_pos i hi =>
    intro H _ g
    exact S_inv_S ⟨i, hi, false⟩ g
  | far_comm i j hi hj hfar b₁ b₂ =>
    intro H _ g
    show S ⟨j, hj, b₂⟩ (S ⟨i, hi, b₁⟩ g) = S ⟨i, hi, b₁⟩ (S ⟨j, hj, b₂⟩ g)
    funext k
    obtain ⟨k, hk⟩ := k
    have d1 : i ≠ j := by omega
    have d2 : i ≠ j + 1 := by omega
    have d3 : i + 1 ≠ j := by omega
    have d4 : i + 1 ≠ j + 1 := by omega
    have d1' : j ≠ i := by omega
    have d2' : j + 1 ≠ i := by omega
    have d3' : j ≠ i + 1 := by omega
    have d4' : j + 1 ≠ i + 1 := by omega
    cases b₁ <;> cases b₂ <;>
    · simp only [S, Bool.false_eq_true, if_true, if_false, ite_true, ite_false]
      by_cases h1 : k = i
      · subst h1; simp [d1, d2, d3, d4, d1', d2', d3', d4']
      · by_cases h2 : k = i + 1
        · subst h2; simp [d1, d2, d3, d4, d1', d2', d3', d4']
        · by_cases h3 : k = j
          · subst h3; simp [h1, h2, d1, d2, d3, d4, d1', d2', d3', d4']
          · by_cases h4 : k = j + 1
            · subst h4; simp [h1, h2, h3, d1, d2, d3, d4, d1', d2', d3', d4']
            · simp [h1, h2, h3, h4]
  | braid_rel i hi =>
    intro H _ g
    show S ⟨i, Nat.lt_of_succ_lt hi, true⟩ (S ⟨i + 1, hi, true⟩ (S ⟨i, Nat.lt_of_succ_lt hi, true⟩ g))
      = S ⟨i + 1, hi, true⟩ (S ⟨i, Nat.lt_of_succ_lt hi, true⟩ (S ⟨i + 1, hi, true⟩ g))
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [S, if_true, ite_true]
    have f1 : i + 1 + 1 ≠ i := by omega
    have f2 : i ≠ i + 1 + 1 := by omega
    have f3 : i + 1 ≠ i := by omega
    have f4 : i ≠ i + 1 := by omega
    have f5 : i + 1 + 1 ≠ i + 1 := by omega
    have f6 : i + 1 ≠ i + 1 + 1 := by omega
    have f7 : i + 2 ≠ i := by omega
    have f8 : i + 2 ≠ i + 1 := by omega
    have f9 : i + 2 = i + 1 + 1 := by omega
    by_cases h1 : k = i
    · subst h1; simp [f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> group
    · by_cases h2 : k = i + 1
      · subst h2; simp [f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> group
      · by_cases h3 : k = i + 2
        · subst h3; simp [f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> group
        · have e1 : k ≠ i + 1 + 1 := by omega
          simp [h1, h2, e1]

/-! Group conversions -/

def toGrp (H : Type) [Group H] : Grp where
  Carrier := H
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

abbrev grpInst (G : Grp) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : One G.Carrier := ⟨G.one⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul

theorem evalWord_eq {n : Nat} (G : Grp) [Group G.Carrier] (hm : ∀ a b : G.Carrier, G.mul a b = a * b)
    (h1 : G.one = 1) (hi : ∀ a : G.Carrier, G.inv a = a⁻¹) (g : Fin n → G.Carrier)
    (w : List (Letter n)) : evalWord G g w = _root_.FreeGroup.lift g (mkM w) := by
  induction w with
  | nil => simp [evalWord, mkM_nil, h1]
  | cons a w ih =>
    rw [mkM_cons, map_mul, ← ih]
    show G.mul (evalLetter G g a) (evalWord G g w) = _
    rw [hm]
    congr 1
    unfold evalLetter
    split_ifs <;> simp [hi]

theorem rel_eq {n : Nat} (G : Grp) [Group G.Carrier] (hm : ∀ a b : G.Carrier, G.mul a b = a * b)
    (h1 : G.one = 1) (hi : ∀ a : G.Carrier, G.inv a = a⁻¹) (g : Fin n → G.Carrier)
    (β : BraidWord n) (i : Fin n) :
    evalWord G g (artinAct β (fgGen i)).word = act β g i := by
  rw [evalWord_eq G hm h1 hi]
  show _root_.FreeGroup.lift g (toM (artinAct β (fgGen i))) = _
  rw [toM_artinAct, toM_gen, ← MonoidHom.comp_apply, lift_Psi, _root_.FreeGroup.lift_apply_of]

def Cyc {n : Nat} (β : BraidWord n) : Prop :=
  ∀ (H : Type) [Group H] (g : Fin n → H), act β g = g → ∀ i j, g i = g j

theorem cyc_iff {n : Nat} (β : BraidWord n) : IsCyclicClosureGroup β ↔ Cyc β := by
  constructor
  · intro h H inst g hfix i j
    exact h.2 (toGrp H) ⟨g, fun i =>
      (@rel_eq n (toGrp H) inst (fun _ _ => rfl) rfl (fun _ => rfl) g β i).trans (congrFun hfix i)⟩ i j
  · intro h
    refine ⟨fun G c i => ?_, fun G hh i j => ?_⟩
    · letI := grpInst G
      rw [rel_eq G (fun _ _ => rfl) rfl (fun _ => rfl), act_const]
    · letI := grpInst G
      apply h G.Carrier hh.val
      funext i
      rw [← rel_eq G (fun _ _ => rfl) rfl (fun _ => rfl)]
      exact hh.rel i

/-! Permutation and abelian groups -/

theorem S_comm {n : Nat} {H : Type} [CommGroup H] (s : BraidGen n) (g : Fin n → H) :
    S s g = fun k => g (swapFin s.idx s.lt k) := by
  funext k
  unfold S swapFin
  obtain ⟨i, hi, p⟩ := s
  cases p <;> simp only [Bool.false_eq_true, if_true, if_false, ite_true, ite_false] <;>
    split_ifs <;> simp [mul_comm, mul_left_comm]

theorem act_comm {n : Nat} {H : Type} [CommGroup H] (β : BraidWord n) :
    ∀ g : Fin n → H, act β g = fun k => g (braidPerm β k) := by
  induction β with
  | nil => intro g; rfl
  | cons s rest ih =>
    intro g
    show act rest (S s g) = _
    rw [S_comm, ih]
    rfl

def zg {n : Nat} (k : Fin n) : Multiplicative ℤ := Multiplicative.ofAdd (k.val : ℤ)

theorem zg_inj {n : Nat} {a b : Fin n} (h : zg a = zg b) : a = b := by
  unfold zg at h
  have : (a.val : ℤ) = b.val := Multiplicative.ofAdd.injective h
  exact Fin.ext (by exact_mod_cast this)

theorem perm_of_act {n : Nat} {β₁ β₂ : BraidWord n} (h : act β₁ (zg (n := n)) = act β₂ zg) :
    braidPerm β₁ = braidPerm β₂ := by
  rw [act_comm, act_comm] at h
  funext k
  exact zg_inj (congrFun h k)

theorem braidPerm_append {n : Nat} (a b : BraidWord n) (k : Fin n) :
    braidPerm (a ++ b) k = braidPerm a (braidPerm b k) := by
  induction a with
  | nil => rfl
  | cons s rest ih => show swapFin _ _ (braidPerm (rest ++ b) k) = _; rw [ih]; rfl

theorem perm_inv {n : Nat} (γ : BraidWord n) (k : Fin n) :
    braidPerm γ (braidPerm (braidWordInv γ) k) = k ∧ braidPerm (braidWordInv γ) (braidPerm γ k) = k := by
  have h1 : act (braidWordInv γ ++ γ) (zg (n := n)) = act [] zg := by
    rw [act_append]; exact (act_inv_act γ _).2
  have h2 : act (γ ++ braidWordInv γ) (zg (n := n)) = act [] zg := by
    rw [act_append]; exact (act_inv_act γ _).1
  have p1 := congrFun (perm_of_act h1) k
  have p2 := congrFun (perm_of_act h2) k
  rw [braidPerm_append] at p1 p2
  exact ⟨p2, p1⟩

theorem iter_conj {α : Type} (f : α → α) (p q : α → α) (hqp : ∀ x, q (p x) = x) :
    ∀ k x, iterFun (fun y => p (f (q y))) k (p x) = p (iterFun f k x) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih => intro x; show p (f (q (iterFun _ k (p x)))) = p (f (iterFun f k x)); rw [ih, hqp]

theorem single_conj {n : Nat} (β γ : BraidWord n) :
    IsSingleComponent (γ ++ β ++ braidWordInv γ) ↔ IsSingleComponent β := by
  have hp : braidPerm (γ ++ β ++ braidWordInv γ) =
      fun y => braidPerm γ (braidPerm β (braidPerm (braidWordInv γ) y)) := by
    funext y; rw [braidPerm_append, braidPerm_append]
  unfold IsSingleComponent
  rw [hp]
  have hqp : ∀ x, braidPerm (braidWordInv γ) (braidPerm γ x) = x := fun x => (perm_inv γ x).2
  have hpq : ∀ x, braidPerm γ (braidPerm (braidWordInv γ) x) = x := fun x => (perm_inv γ x).1
  constructor
  · intro h i j
    obtain ⟨k, hk⟩ := h (braidPerm γ i) (braidPerm γ j)
    refine ⟨k, ?_⟩
    rw [iter_conj _ _ _ hqp] at hk
    have := congrArg (braidPerm (braidWordInv γ)) hk
    rwa [hqp, hqp] at this
  · intro h i j
    obtain ⟨k, hk⟩ := h (braidPerm (braidWordInv γ) i) (braidPerm (braidWordInv γ) j)
    refine ⟨k, ?_⟩
    have := iter_conj (braidPerm β) _ _ hqp k (braidPerm (braidWordInv γ) i)
    rw [hpq, hk, hpq] at this
    exact this

theorem isConst_act {n : Nat} {H : Type} [Group H] (β : BraidWord n) (g : Fin n → H)
    (h : ∀ i j, g i = g j) : ∀ i j, act β g i = act β g j := by
  intro i j
  have : g = fun _ => g i := funext fun k => h k i
  rw [this, act_const]

theorem cyc_conj {n : Nat} (β γ : BraidWord n) :
    Cyc (γ ++ β ++ braidWordInv γ) ↔ Cyc β := by
  have hA : ∀ (H : Type) [Group H] (g : Fin n → H),
      act (γ ++ β ++ braidWordInv γ) g = act (braidWordInv γ) (act β (act γ g)) := by
    intro H _ g; rw [act_append, act_append]
  constructor
  · intro h H _ g hfix i j
    have hT : act γ (act (braidWordInv γ) g) = g := (act_inv_act γ g).2
    have h2 := h H (act (braidWordInv γ) g) (by
      rw [hA, hT, hfix])
    have := isConst_act γ _ h2 i j
    rwa [hT] at this
  · intro h H _ g hfix i j
    have h3 : act β (act γ g) = act γ g := by
      have := congrArg (act γ) hfix
      rw [hA, (act_inv_act γ _).2] at this
      exact this
    have h4 := isConst_act (braidWordInv γ) _ (h H (act γ g) h3) i j
    rwa [(act_inv_act γ g).1] at h4

/-! Markov stabilization -/

theorem act_embed {n : Nat} {H : Type} [Group H] (β : BraidWord (n + 1)) :
    ∀ g : Fin (n + 2) → H,
      (∀ (k : Fin (n + 2)) (hk : k.val < n + 1),
        act (embedBraid β) g k = act β (fun j => g j.castSucc) ⟨k.val, hk⟩) ∧
      (∀ (k : Fin (n + 2)), k.val = n + 1 → act (embedBraid β) g k = g k) := by
  induction β with
  | nil =>
    intro g
    exact ⟨fun k hk => rfl, fun k _ => rfl⟩
  | cons s rest ih =>
    intro g
    obtain ⟨ih1, ih2⟩ := ih (S ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ g)
    have hres : (fun j : Fin (n + 1) => S ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ g j.castSucc)
        = S s (fun j => g j.castSucc) := by
      funext j
      rfl
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · show act (embedBraid rest) (S ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ g) k = act rest (S s _) _
      rw [ih1 k hk, hres]
    · show act (embedBraid rest) (S ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ g) k = g k
      rw [ih2 k hk]
      have e1 : k.val ≠ s.idx := by have := s.lt; omega
      have e2 : k.val ≠ s.idx + 1 := by have := s.lt; omega
      simp only [S, e1, e2, if_false, ite_false]
      split_ifs <;> rfl

theorem markov_fix {n : Nat} {H : Type} [Group H] (pos : Bool) (β : BraidWord (n + 1))
    (g : Fin (n + 2) → H) :
    act (markovStab pos β) g = g ↔
      (act β (fun j => g j.castSucc) = (fun j => g j.castSucc) ∧
        g ⟨n + 1, by omega⟩ = g ⟨n, by omega⟩) := by
  have hA := (act_embed β g).1
  have hL := (act_embed β g).2
  set r : Fin (n + 1) → H := fun j => g j.castSucc with hr
  set A := act β r with hAdef
  have hm : act (markovStab pos β) g = S ⟨n, Nat.lt_succ_self (n + 1), pos⟩ (act (embedBraid β) g) := by
    unfold markovStab; rw [act_append]; rfl
  rw [hm]
  have Ec : act (embedBraid β) g ⟨n, by omega⟩ = A ⟨n, by omega⟩ := hA _ (by simp)
  have El : act (embedBraid β) g ⟨n + 1, by omega⟩ = g ⟨n + 1, by omega⟩ := hL _ rfl
  have Ek : ∀ k : Fin (n + 2), (hk : k.val < n) → act (embedBraid β) g k = A ⟨k.val, by omega⟩ :=
    fun k hk => hA k (by omega)
  have gk : ∀ k : Fin (n + 2), (hk : k.val < n + 1) → g k = r ⟨k.val, hk⟩ := fun k hk => rfl
  constructor
  · intro hfix
    have hc := congrFun hfix ⟨n, by omega⟩
    have hl := congrFun hfix ⟨n + 1, by omega⟩
    simp only [S] at hc hl
    have hAn : A ⟨n, by omega⟩ = r ⟨n, by omega⟩ ∧ g ⟨n + 1, by omega⟩ = g ⟨n, by omega⟩ := by
      cases pos
      · simp only [Bool.false_eq_true, if_false, ite_false, if_true, ite_true] at hc hl
        simp only [show n + 1 ≠ n from by omega, if_false, ite_false, if_true] at hl
        rw [El] at hc
        rw [El, Ec] at hl
        have hb : A ⟨n, by omega⟩ = g ⟨n + 1, by omega⟩ := by
          have := congrArg (fun x => g ⟨n + 1, by omega⟩ * x * (g ⟨n + 1, by omega⟩)⁻¹) hl
          simpa [mul_assoc] using this
        exact ⟨by rw [hb, hc]; rfl, hc⟩
      · simp only [if_true, ite_true] at hc hl
        simp only [show n + 1 ≠ n from by omega, if_false, ite_false, if_true] at hl
        rw [Ec, El] at hc
        rw [Ec] at hl
        have hc' : g ⟨n + 1, by omega⟩ = g ⟨n, by omega⟩ := by
          rw [hl] at hc
          simpa using hc
        exact ⟨hl.trans hc', hc'⟩
    refine ⟨?_, hAn.2⟩
    funext j
    obtain ⟨j, hj⟩ := j
    by_cases hjn : j = n
    · subst hjn; exact hAn.1
    · have := congrFun hfix ⟨j, by omega⟩
      simp only [S, show j ≠ n from hjn, show j ≠ n + 1 from by omega, if_false, ite_false] at this
      split_ifs at this <;> (rw [Ek _ (by simp; omega)] at this; exact this)
  · rintro ⟨h1, h2⟩
    funext k
    obtain ⟨k, hk⟩ := k
    have hAn : A ⟨n, by omega⟩ = g ⟨n, by omega⟩ := congrFun h1 ⟨n, by omega⟩
    by_cases hkn : k = n
    · subst hkn
      cases pos
      · simp only [S, Bool.false_eq_true, if_false, ite_false, if_true, ite_true]
        rw [El, h2]
      · simp only [S, if_true, ite_true]
        rw [Ec, El, hAn, h2]
        simp
    · by_cases hk1 : k = n + 1
      · subst hk1
        cases pos
        · simp only [S, Bool.false_eq_true, if_false, ite_false, if_true, ite_true,
            show n + 1 ≠ n from by omega]
          rw [El, Ec, hAn, h2]
          simp
        · simp only [S, if_true, ite_true, show n + 1 ≠ n from by omega, if_false, ite_false]
          rw [Ec, hAn, h2]
      · have hk2 : k < n := by omega
        simp only [S, hkn, hk1, if_false, ite_false]
        split_ifs <;>
        · rw [Ek _ (by simp; omega)]
          exact congrFun h1 ⟨k, by omega⟩

theorem cyc_markov {n : Nat} (pos : Bool) (β : BraidWord (n + 1)) :
    Cyc (markovStab pos β) ↔ Cyc β := by
  constructor
  · intro h H _ r hfix i j
    let g : Fin (n + 2) → H := fun k => if hk : k.val < n + 1 then r ⟨k.val, hk⟩ else r ⟨n, by omega⟩
    have hgr : (fun j : Fin (n + 1) => g j.castSucc) = r := by
      funext j
      exact (dif_pos (show (j.castSucc).val < n + 1 from j.isLt)).trans rfl
    have hg := (markov_fix pos β g).2 ⟨by rw [hgr]; exact hfix, by simp [g]⟩
    have := h H g hg i.castSucc j.castSucc
    have e1 := congrFun hgr i
    have e2 := congrFun hgr j
    exact e1.symm.trans (this.trans e2)
  · intro h H _ g hfix
    obtain ⟨h1, h2⟩ := (markov_fix pos β g).1 hfix
    have hc := h H _ h1
    have key : ∀ k : Fin (n + 2), g k = g ⟨0, by omega⟩ := by
      intro k
      obtain ⟨k, hk⟩ := k
      by_cases hkl : k < n + 1
      · exact hc ⟨k, hkl⟩ ⟨0, by omega⟩
      · have : k = n + 1 := by omega
        subst this
        rw [h2]
        exact hc ⟨n, by omega⟩ ⟨0, by omega⟩
    intro i j
    rw [key i, key j]

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterFun f (a + b) x = iterFun f a (iterFun f b x) := by
  induction a with
  | zero => simp [iterFun]
  | succ a ih => rw [Nat.succ_add]; show f _ = f _; rw [ih]

theorem perm_embed {n : Nat} (β : BraidWord (n + 1)) :
    ∀ k : Fin (n + 2),
      (∀ hk : k.val < n + 1, (braidPerm (embedBraid β) k).val = (braidPerm β ⟨k.val, hk⟩).val) ∧
      (k.val = n + 1 → braidPerm (embedBraid β) k = k) := by
  induction β with
  | nil => intro k; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons s rest ih =>
    intro k
    obtain ⟨ih1, ih2⟩ := ih k
    have hs := s.lt
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · show (swapFin s.idx _ (braidPerm (embedBraid rest) k)).val = (swapFin s.idx _ (braidPerm rest _)).val
      have e := ih1 hk
      unfold swapFin
      rw [e]
      split_ifs <;> simp_all
    · show swapFin s.idx _ (braidPerm (embedBraid rest) k) = k
      rw [ih2 hk]
      unfold swapFin
      have e1 : k.val ≠ s.idx := by omega
      have e2 : k.val ≠ s.idx + 1 := by omega
      simp [e1, e2]

theorem single_markov {n : Nat} (pos : Bool) (β : BraidWord (n + 1)) :
    IsSingleComponent (markovStab pos β) ↔ IsSingleComponent β := by
  set f := braidPerm β with hf
  set F := braidPerm (markovStab pos β) with hF
  have hFk : ∀ k, F k = braidPerm (embedBraid β) (swapFin n (Nat.lt_succ_self (n + 1)) k) := by
    intro k; rw [hF]; unfold markovStab; rw [braidPerm_append]; rfl
  -- three cases of F
  have Fa : ∀ k : Fin (n + 2), (hk : k.val < n) → (F k).val = (f ⟨k.val, by omega⟩).val := by
    intro k hk
    rw [hFk]
    have : swapFin n (Nat.lt_succ_self (n + 1)) k = k := by
      unfold swapFin; simp [show k.val ≠ n by omega, show k.val ≠ n + 1 by omega]
    rw [this, (perm_embed β k).1 (by omega)]
  have Fb : ∀ k : Fin (n + 2), k.val = n → (F k).val = n + 1 := by
    intro k hk
    rw [hFk]
    have : swapFin n (Nat.lt_succ_self (n + 1)) k = ⟨n + 1, by omega⟩ := by
      unfold swapFin; simp [hk]
    rw [this, (perm_embed β _).2 rfl]
  have Fc : ∀ k : Fin (n + 2), k.val = n + 1 → (F k).val = (f ⟨n, by omega⟩).val := by
    intro k hk
    rw [hFk]
    have : swapFin n (Nat.lt_succ_self (n + 1)) k = ⟨n, by omega⟩ := by
      unfold swapFin; simp [hk]
    rw [this, (perm_embed β _).1 (by simp)]
  let π : Fin (n + 2) → Fin (n + 1) := fun k => if hk : k.val < n + 1 then ⟨k.val, hk⟩ else ⟨n, by omega⟩
  let ι : Fin (n + 1) → Fin (n + 2) := fun k => ⟨k.val, by omega⟩
  have πι : ∀ k, π (ι k) = k := by
    intro k
    exact (dif_pos (show (ι k).val < n + 1 from k.isLt)).trans (Fin.ext rfl)
  constructor
  · intro h i j
    have proj : ∀ (t : Nat) (x : Fin (n + 2)), ∃ t', iterFun f t' (π x) = π (iterFun F t x) := by
      intro t
      induction t with
      | zero => intro x; exact ⟨0, rfl⟩
      | succ t ih =>
        intro x
        obtain ⟨t', ht'⟩ := ih x
        set y := iterFun F t x with hy
        show ∃ t'', iterFun f t'' (π x) = π (F y)
        by_cases ha : y.val < n
        · refine ⟨t' + 1, ?_⟩
          show f (iterFun f t' (π x)) = _
          rw [ht']
          apply Fin.ext
          have := Fa y ha
          simp only [π, ha, Nat.lt_succ_of_lt ha, dite_true]
          rw [dif_pos (by rw [this]; exact (f _).isLt)]
          simp only [this]
        · by_cases hb : y.val = n
          · refine ⟨t', ?_⟩
            rw [ht']
            apply Fin.ext
            have := Fb y hb
            simp only [π, hb, Nat.lt_succ_self, dite_true]
            rw [dif_neg (by omega)]
          · have hc : y.val = n + 1 := by have := y.isLt; omega
            refine ⟨t' + 1, ?_⟩
            show f (iterFun f t' (π x)) = _
            rw [ht']
            apply Fin.ext
            have := Fc y hc
            simp only [π, show ¬ (y.val < n + 1) by omega, dite_false]
            rw [dif_pos (by rw [this]; exact (f _).isLt)]
            simp only [this]
    obtain ⟨t, ht⟩ := h (ι i) (ι j)
    obtain ⟨t', ht'⟩ := proj t (ι i)
    refine ⟨t', ?_⟩
    have e1 : iterFun f t' i = π (iterFun F t (ι i)) := by
      have h9 := ht'
      rwa [πι] at h9
    have e2 : π (iterFun F t (ι i)) = j := (congrArg π ht).trans (πι j)
    exact e1.trans e2
  · intro h
    -- one f-step from ι m
    have step : ∀ m : Fin (n + 1), ∃ t, iterFun F t (ι m) = ι (f m) := by
      intro m
      by_cases hm : m.val < n
      · refine ⟨1, ?_⟩
        apply Fin.ext
        show (F (ι m)).val = _
        rw [Fa (ι m) hm]
      · have hmn : m.val = n := by have := m.isLt; omega
        refine ⟨2, ?_⟩
        apply Fin.ext
        show (F (F (ι m))).val = _
        have h1 := Fb (ι m) hmn
        have h2 := Fc (F (ι m)) h1
        rw [h2]
        show _ = (f m).val
        congr 2
        exact Fin.ext hmn.symm
    have steps : ∀ (t : Nat) (m : Fin (n + 1)), ∃ t', iterFun F t' (ι m) = ι (iterFun f t m) := by
      intro t
      induction t with
      | zero => intro m; exact ⟨0, rfl⟩
      | succ t ih =>
        intro m
        obtain ⟨t1, h1⟩ := ih m
        obtain ⟨t2, h2⟩ := step (iterFun f t m)
        exact ⟨t2 + t1, by rw [iter_add, h1, h2]; rfl⟩
    have reachι : ∀ a b : Fin (n + 1), ∃ t, iterFun F t (ι a) = ι b := by
      intro a b
      obtain ⟨t, ht⟩ := h a b
      obtain ⟨t', ht'⟩ := steps t a
      exact ⟨t', by rw [ht', ht]⟩
    -- every point reaches some ι and is reached from some ι
    have toι : ∀ x : Fin (n + 2), ∃ m t, iterFun F t x = ι m := by
      intro x
      by_cases hx : x.val < n + 1
      · exact ⟨⟨x.val, hx⟩, 0, rfl⟩
      · have hc : x.val = n + 1 := by have := x.isLt; omega
        refine ⟨f ⟨n, by omega⟩, 1, ?_⟩
        apply Fin.ext
        show (F x).val = _
        rw [Fc x hc]
    have fromι : ∀ y : Fin (n + 2), ∃ m t, iterFun F t (ι m) = y := by
      intro y
      by_cases hy : y.val < n + 1
      · exact ⟨⟨y.val, hy⟩, 0, rfl⟩
      · have hc : y.val = n + 1 := by have := y.isLt; omega
        refine ⟨⟨n, by omega⟩, 1, ?_⟩
        apply Fin.ext
        show (F (ι ⟨n, by omega⟩)).val = _
        rw [Fb _ rfl, hc]
    intro i j
    obtain ⟨m1, t1, h1⟩ := toι i
    obtain ⟨m2, t2, h2⟩ := fromι j
    obtain ⟨t3, h3⟩ := reachι m1 m2
    exact ⟨t2 + (t3 + t1), by rw [iter_add, iter_add, h1, h3, h2]⟩

/-! B_2 -/

def σp : BraidGen 2 := ⟨0, by decide, true⟩
def σn : BraidGen 2 := ⟨0, by decide, false⟩

def nf : ℤ → BraidWord 2
  | Int.ofNat k => List.replicate k σp
  | Int.negSucc k => List.replicate (k + 1) σn

theorem gen2 (s : BraidGen 2) : s = if s.pos then σp else σn := by
  obtain ⟨i, hi, p⟩ := s
  have : i = 0 := by omega
  subst this
  cases p <;> rfl

theorem cons_nf (s : BraidGen 2) (w : ℤ) :
    BraidEq (s :: nf w) (nf ((if s.pos then 1 else -1) + w)) := by
  rw [gen2 s]
  cases hp : s.pos
  · simp only [Bool.false_eq_true, if_false, ite_false]
    show BraidEq (σn :: nf w) (nf (-1 + w))
    cases w with
    | ofNat k =>
      cases k with
      | zero => exact BraidEq.refl _
      | succ k =>
        have : (-1 : ℤ) + Int.ofNat (k + 1) = Int.ofNat k := by
          first | omega | (simp; done) | (simp; omega)
        rw [this]
        show BraidEq ([σn, σp] ++ List.replicate k σp) (List.replicate k σp)
        exact (BraidEq.congr_append (BraidEq.cancel_neg_pos 0 (by decide)) (BraidEq.refl _))
    | negSucc k =>
      have : (-1 : ℤ) + Int.negSucc k = Int.negSucc (k + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      rw [this]
      exact BraidEq.refl _
  · simp only [if_true, ite_true]
    show BraidEq (σp :: nf w) (nf (1 + w))
    cases w with
    | ofNat k =>
      have : (1 : ℤ) + Int.ofNat k = Int.ofNat (k + 1) := by
        first | omega | (simp; done) | (simp; omega)
      rw [this]
      exact BraidEq.refl _
    | negSucc k =>
      have e : nf (1 + Int.negSucc k) = List.replicate k σn := by
        cases k with
        | zero => rfl
        | succ j =>
          have : (1 : ℤ) + Int.negSucc (j + 1) = Int.negSucc j := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
          rw [this]; rfl
      rw [e]
      show BraidEq ([σp, σn] ++ List.replicate k σn) (List.replicate k σn)
      exact (BraidEq.congr_append (BraidEq.cancel_pos_neg 0 (by decide)) (BraidEq.refl _))

theorem braidEq_nf (β : BraidWord 2) : BraidEq β (nf (braidWrithe β)) := by
  induction β with
  | nil => exact BraidEq.refl _
  | cons s rest ih =>
    have h1 : BraidEq (s :: rest) (s :: nf (braidWrithe rest)) :=
      BraidEq.congr_append (u₁ := [s]) (BraidEq.refl _) ih
    exact h1.trans (cons_nf s _)

def gD (N : Nat) (x : ZMod N) (k : Fin 2) : DihedralGroup N := DihedralGroup.sr (x + (k.val : ZMod N))

theorem act_gD (N : Nat) (β : BraidWord 2) :
    ∀ x : ZMod N, act β (gD N x) = gD N (x - (braidWrithe β : ZMod N)) := by
  induction β with
  | nil => intro x; simp [act, braidWrithe]
  | cons s rest ih =>
    intro x
    show act rest (S s (gD N x)) = _
    have hS : S s (gD N x) = gD N (x - (if s.pos then 1 else -1)) := by
      rw [gen2 s]
      cases s.pos
      · funext k
        fin_cases k <;>
        · simp [S, σn, gD, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr] <;> ring_nf
      · funext k
        fin_cases k <;>
        · simp [S, σp, gD, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr] <;> ring_nf
    rw [hS, ih]
    congr 1
    simp only [braidWrithe]
    split_ifs <;> push_cast <;> ring

theorem cyc_two_pm (β : BraidWord 2) (hw : braidWrithe β = 1 ∨ braidWrithe β = -1) : Cyc β := by
  intro H _ g hfix i j
  rcases hw with hw | hw
  · have he : ∀ g : Fin 2 → H, act β g = S σp g := by
      intro g
      have := act_braidEq (braidEq_nf β) H g
      rw [hw] at this
      exact this
    rw [he] at hfix
    have h1 := congrFun hfix 1
    simp [S, σp] at h1
    have key : ∀ k : Fin 2, g k = g 0 := by
      intro k; fin_cases k
      · rfl
      · exact h1.symm.trans (by rfl)
    rw [key i, key j]
  · have he : ∀ g : Fin 2 → H, act β g = S σn g := by
      intro g
      have := act_braidEq (braidEq_nf β) H g
      rw [hw] at this
      exact this
    rw [he] at hfix
    have h0 := congrFun hfix 0
    simp [S, σn] at h0
    have key : ∀ k : Fin 2, g k = g 0 := by
      intro k; fin_cases k
      · rfl
      · exact h0.trans (by rfl)
    rw [key i, key j]

theorem single_two_pm (β : BraidWord 2) (hw : braidWrithe β = 1 ∨ braidWrithe β = -1) :
    IsSingleComponent β := by
  have hp : braidPerm β = braidPerm (nf (braidWrithe β)) :=
    perm_of_act (act_braidEq (braidEq_nf β) _ _)
  unfold IsSingleComponent
  rw [hp]
  have aux : ∀ s : BraidGen 2, ∀ i j : Fin 2, ∃ k : Fin 2, iterFun (braidPerm [s]) k.val i = j := by
    intro s; rw [gen2 s]; cases s.pos <;> decide
  rcases hw with hw | hw <;> rw [hw] <;> intro i j
  · obtain ⟨k, hk⟩ := aux σp i j; exact ⟨k.val, hk⟩
  · obtain ⟨k, hk⟩ := aux σn i j; exact ⟨k.val, hk⟩

theorem not_cyc_two (β : BraidWord 2) (hw : ¬ (braidWrithe β = 1 ∨ braidWrithe β = -1)) :
    ¬ Cyc β := by
  intro h
  set N := (braidWrithe β).natAbs
  have hz : ((braidWrithe β : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr Int.natAbs_dvd_self
  have hfix : act β (gD N 0) = gD N 0 := by rw [act_gD, hz, sub_zero]
  have := h _ _ hfix 0 1
  simp [gD] at this
  have h1 : ((1 : ℕ) : ZMod N) = 0 := by rw [Nat.cast_one]; exact this.symm
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hN : (braidWrithe β).natAbs = 1 := Nat.dvd_one.mp h1
  apply hw
  rcases Int.natAbs_eq (braidWrithe β) with e | e
  · left; omega
  · right; omega

theorem gen_fix_two (β : BraidWord 2) (h : ∀ i : Fin 2, artinAct β (fgGen i) = fgGen i) :
    BraidEq β [] := by
  have h0 := congrArg toM (h 0)
  rw [toM_artinAct', toM_gen, _root_.FreeGroup.lift_apply_of] at h0
  -- act β of 0 = of 0; push through dihedral hom
  have hn := congrFun (act_nat (_root_.FreeGroup.lift (gD 0 0)) β _root_.FreeGroup.of) 0
  have hgg : (fun k => (_root_.FreeGroup.lift (gD 0 0)) (_root_.FreeGroup.of k)) = gD 0 0 := by
    funext k; simp
  rw [hgg, act_gD] at hn
  have hn' : _root_.FreeGroup.lift (gD 0 0) (act β _root_.FreeGroup.of 0)
      = gD 0 (0 - (Int.cast (braidWrithe β) : ZMod 0)) 0 := hn
  rw [h0, _root_.FreeGroup.lift_apply_of] at hn'
  have hsr : (0 : ZMod 0) + (((0 : Fin 2).val : ℕ) : ZMod 0)
      = (0 - (Int.cast (braidWrithe β) : ZMod 0)) + (((0 : Fin 2).val : ℕ) : ZMod 0) :=
    DihedralGroup.sr.inj hn'
  have hz : (Int.cast (braidWrithe β) : ZMod 0) = 0 := by
    have h8 := add_right_cancel hsr
    rw [zero_sub] at h8
    exact neg_eq_zero.mp h8.symm
  have hw : braidWrithe β = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (braidWrithe β) 0).mp hz
    simpa using this
  have := braidEq_nf β
  rw [hw] at this
  exact this

/-! Clause 4 -/

theorem fix_all {n : Nat} (β : BraidWord n) (h : ∀ i : Fin n, artinAct β (fgGen i) = fgGen i)
    {H : Type} [Group H] (g : Fin n → H) : act β g = g := by
  have hof : act β _root_.FreeGroup.of = _root_.FreeGroup.of := by
    funext i
    have := congrArg toM (h i)
    rw [toM_artinAct', toM_gen, _root_.FreeGroup.lift_apply_of] at this
    exact this
  have := act_nat (_root_.FreeGroup.lift g) β _root_.FreeGroup.of
  rw [hof] at this
  simp only [_root_.FreeGroup.lift_apply_of] at this
  exact this.symm

/-! Boundary product -/

theorem prodT_S {H : Type} [Group H] : ∀ (n : Nat) (s : BraidGen n) (g : Fin n → H),
    (List.ofFn (S s g)).prod = (List.ofFn g).prod
  | 0, s, _ => absurd s.lt (by omega)
  | m + 1, s, g => by
    obtain ⟨i, hi, p⟩ := s
    cases i with
    | zero =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := g),
        List.ofFn_succ (f := fun i => g i.succ)]
      simp only [List.prod_cons]
      have hrest : (List.ofFn fun i : Fin m' => S ⟨0, hi, p⟩ g i.succ.succ)
          = List.ofFn fun i => g i.succ.succ := by
        congr 1; funext i; simp [S, Fin.val_succ]
      rw [hrest]
      cases p <;> simp [S] <;> group
    | succ j =>
      rw [List.ofFn_succ, List.ofFn_succ (f := g)]
      simp only [List.prod_cons]
      have h0 : S ⟨j + 1, hi, p⟩ g 0 = g 0 := by simp [S]
      have hrest : (fun i : Fin m => S ⟨j + 1, hi, p⟩ g i.succ)
          = S ⟨j, by omega, p⟩ (fun i => g i.succ) := by
        funext i; simp [S, Fin.val_succ, Fin.succ_mk]
      rw [h0, hrest, prodT_S m]

theorem prodT_act {n : Nat} {H : Type} [Group H] (β : BraidWord n) :
    ∀ g : Fin n → H, (List.ofFn (act β g)).prod = (List.ofFn g).prod := by
  induction β with
  | nil => intro g; rfl
  | cons s rest ih => intro g; show (List.ofFn (act rest (S s g))).prod = _; rw [ih, prodT_S]

theorem lift_boundary {n : Nat} {H : Type} [Group H] (g : Fin n → H) :
    _root_.FreeGroup.lift g (toM (boundaryLoop n)) = (List.ofFn g).prod := by
  unfold boundaryLoop
  rw [toM_mk]
  unfold mkM
  rw [_root_.FreeGroup.lift_mk, List.ofFn_eq_map, List.map_map]
  rfl

/-! Concrete 3-braids -/

def gT : Fin 3 → DihedralGroup 3 := fun k =>
  if k.val = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1

def gF : Fin 3 → DihedralGroup 5 := fun k =>
  if k.val = 0 then DihedralGroup.sr 0 else if k.val = 1 then DihedralGroup.sr 1 else DihedralGroup.sr 3

theorem single_of {β : BraidWord 3} (h : ∀ i j : Fin 3, ∃ k : Fin 6, iterFun (braidPerm β) k.val i = j) :
    IsSingleComponent β := by
  intro i j
  obtain ⟨k, hk⟩ := h i j
  exact ⟨k.val, hk⟩

end OMA.P_mo_404480

open OMA.P_mo_404480

theorem OMA.solution : type_of% @OMA.S_mo_404480.main := by
  have actEq : ∀ {n : Nat} {β₁ β₂ : BraidWord n}, BraidEq β₁ β₂ →
      ∀ u : OMA.S_mo_404480.FreeGroup n, artinAct β₁ u = artinAct β₂ u := by
    intro n β₁ β₂ h u
    apply toM_inj
    rw [toM_artinAct', toM_artinAct', act_braidEq h]
  refine ⟨⟨actEq, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n β u v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply toM_inj
      rw [toM_artinAct]
      unfold fgMul
      rw [toM_mk, toM_mk, mkM_append, mkM_append, map_mul]
      show Psi β (toM u) * Psi β (toM v) = toM (artinAct β u) * toM (artinAct β v)
      rw [toM_artinAct, toM_artinAct]
    · apply toM_inj
      rw [toM_artinAct]
      show Psi β 1 = 1
      exact map_one _
    · apply toM_inj
      rw [toM_artinAct]
      unfold fgInv
      rw [toM_mk, toM_mk, mkM_invWord, mkM_invWord, map_inv]
      show (Psi β (toM u))⁻¹ = (toM (artinAct β u))⁻¹
      rw [toM_artinAct]
    · apply toM_inj
      rw [toM_artinAct, toM_artinAct, ← MonoidHom.comp_apply, Psi_eq β, lift_Psi,
        (act_inv_act β _).1, _root_.FreeGroup.lift_of_eq_id]
      rfl
    · apply toM_inj
      rw [toM_artinAct, toM_artinAct, ← MonoidHom.comp_apply, Psi_eq (braidWordInv β), lift_Psi,
        (act_inv_act β _).2, _root_.FreeGroup.lift_of_eq_id]
      rfl
    · apply toM_inj
      rw [toM_artinAct', lift_boundary, prodT_act, ← lift_boundary,
        _root_.FreeGroup.lift_of_eq_id]
      rfl
  · intro β
    constructor
    · intro h i
      rw [actEq h]
      apply toM_inj
      rw [toM_artinAct]
      rfl
    · exact gen_fix_two β
  · intro n β γ
    exact ⟨single_conj β γ, by rw [cyc_iff, cyc_iff]; exact cyc_conj β γ⟩
  · intro n pos β
    exact ⟨single_markov pos β, by rw [cyc_iff, cyc_iff]; exact cyc_markov pos β⟩
  · intro β
    constructor
    · rintro ⟨_, hc⟩
      by_contra hw
      exact not_cyc_two β hw ((cyc_iff β).1 hc)
    · intro hw
      exact ⟨single_two_pm β hw, (cyc_iff β).2 (cyc_two_pm β hw)⟩
  · intro n hn β h
    have hp : braidPerm β = id := by
      have := act_comm β (zg (n := n))
      rw [fix_all β h] at this
      funext k
      exact (zg_inj (congrFun this k)).symm
    constructor
    · intro hs
      obtain ⟨k, hk⟩ := hs ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [hp] at hk
      have : ∀ k (x : Fin n), iterFun id k x = x := by
        intro k; induction k with
        | zero => intro x; rfl
        | succ k ih => intro x; show id _ = _; rw [ih]; rfl
      rw [this] at hk
      exact absurd (congrArg Fin.val hk) (by simp)
    · intro hc
      have := (cyc_iff β).1 hc (Multiplicative ℤ) zg (fix_all β h zg) ⟨0, by omega⟩ ⟨1, by omega⟩
      exact absurd (congrArg Fin.val (zg_inj this)) (by simp)
  · refine ⟨⟨0, fun h => absurd (congrArg OMA.S_mo_404480.FreeGroup.word h) (by decide)⟩,
      single_of (by decide), ?_, single_of (by decide), ?_, by decide, single_of (by decide), ?_⟩
    · rw [cyc_iff]
      intro H _ g hfix i j
      have h0 := congrFun hfix 0
      have h1 := congrFun hfix 1
      simp [act, S, unknot3Braid] at h0 h1
      have e1 : g 1 = g 0 := by
        have := congrArg (fun x => (g 0)⁻¹ * x * g 0) h0
        simpa [mul_assoc] using this
      have key : ∀ k : Fin 3, g k = g 0 := by
        intro k; fin_cases k
        · rfl
        · exact e1
        · exact h1.trans e1
      rw [key i, key j]
    · rw [cyc_iff]
      intro h
      have := h (DihedralGroup 3) gT (by funext k; revert k; decide) 0 1
      exact absurd this (by decide)
    · rw [cyc_iff]
      intro h
      have := h (DihedralGroup 5) gF (by funext k; revert k; decide) 0 1
      exact absurd this (by decide)
