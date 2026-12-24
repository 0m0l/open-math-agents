import OMAStatements.S_mo_18780
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_18780.Aux18780

section Gen

variable {X : Type} (T : DecTopSpace X)

lemma closed_univ : IsClosed T bUniv :=
  T.open_ext _ _ (fun _ => rfl) T.open_empty

lemma closed_empty : IsClosed T bEmpty :=
  T.open_ext _ _ (fun _ => rfl) T.open_univ

lemma closed_inter {C D : BSet X} (hC : IsClosed T C) (hD : IsClosed T D) :
    IsClosed T (bInter C D) :=
  T.open_ext _ _ (fun x => by simp only [bCompl, bInter, bUnion]; cases C x <;> cases D x <;> rfl)
    (T.open_union _ _ hC hD)

lemma closed_union {C D : BSet X} (hC : IsClosed T C) (hD : IsClosed T D) :
    IsClosed T (bUnion C D) :=
  T.open_ext _ _ (fun x => by simp only [bCompl, bInter, bUnion]; cases C x <;> cases D x <;> rfl)
    (T.open_inter _ _ hC hD)

lemma closed_compl {U : BSet X} (hU : T.isOpen U) : IsClosed T (bCompl U) :=
  T.open_ext _ _ (fun x => by simp only [bCompl]; cases U x <;> rfl) hU

lemma open_compl {C : BSet X} (hC : IsClosed T C) : T.isOpen (bCompl C) := hC

lemma lc_open {U : BSet X} (hU : T.isOpen U) : IsLocallyClosed T U :=
  ⟨U, bUniv, hU, closed_univ T, fun x => by simp only [bInter, bUniv]; cases U x <;> rfl⟩

lemma lc_closed {C : BSet X} (hC : IsClosed T C) : IsLocallyClosed T C :=
  ⟨bUniv, C, T.open_univ, hC, fun x => by simp only [bInter, bUniv]; cases C x <;> rfl⟩

lemma lc_inter {L M : BSet X} (hL : IsLocallyClosed T L) (hM : IsLocallyClosed T M) :
    IsLocallyClosed T (bInter L M) := by
  obtain ⟨U1, C1, hU1, hC1, h1⟩ := hL
  obtain ⟨U2, C2, hU2, hC2, h2⟩ := hM
  refine ⟨bInter U1 U2, bInter C1 C2, T.open_inter _ _ hU1 hU2, closed_inter T hC1 hC2,
    fun x => ?_⟩
  show (L x && M x) = ((U1 x && U2 x) && (C1 x && C2 x))
  rw [h1 x, h2 x]; simp only [bInter]
  cases U1 x <;> cases U2 x <;> cases C1 x <;> cases C2 x <;> rfl

lemma con_ext {S S' : BSet X} (h : bEq S S') (hS : IsConstructible T S) :
    IsConstructible T S' := by
  obtain ⟨Ls, hL, hS⟩ := hS
  exact ⟨Ls, hL, fun x => (h x).symm.trans (hS x)⟩

lemma con_of_lc {L : BSet X} (hL : IsLocallyClosed T L) : IsConstructible T L :=
  ⟨[L], by simpa using hL, fun x => by
    show L x = (L x || false); cases L x <;> rfl⟩

lemma con_empty : IsConstructible T bEmpty := ⟨[], by simp, fun _ => rfl⟩

lemma finUnion_append (l1 l2 : List (BSet X)) (x : X) :
    bFinUnion (l1 ++ l2) x = (bFinUnion l1 x || bFinUnion l2 x) := by
  induction l1 with
  | nil => rfl
  | cons A As ih =>
    show (A x || bFinUnion (As ++ l2) x) = ((A x || bFinUnion As x) || bFinUnion l2 x)
    rw [ih, Bool.or_assoc]

lemma con_union {A B : BSet X} (hA : IsConstructible T A) (hB : IsConstructible T B) :
    IsConstructible T (bUnion A B) := by
  obtain ⟨L1, h1, e1⟩ := hA
  obtain ⟨L2, h2, e2⟩ := hB
  refine ⟨L1 ++ L2, fun L hL => ?_, fun x => ?_⟩
  · rcases List.mem_append.mp hL with h | h
    · exact h1 L h
    · exact h2 L h
  · rw [finUnion_append]; simp only [bUnion]; rw [e1 x, e2 x]

lemma con_inter_lc {L : BSet X} (hL : IsLocallyClosed T L) (Ms : List (BSet X))
    (hMs : ∀ M ∈ Ms, IsLocallyClosed T M) : IsConstructible T (bInter L (bFinUnion Ms)) := by
  induction Ms with
  | nil => exact con_ext T (fun x => by simp only [bInter, bFinUnion, bEmpty]; simp) (con_empty T)
  | cons M Ms ih =>
    have h1 := con_of_lc T (lc_inter T hL (hMs M (by simp)))
    have h2 := ih (fun M' hM' => hMs M' (by simp [hM']))
    refine con_ext T (fun x => ?_) (con_union T h1 h2)
    show (bInter L M x || bInter L (bFinUnion Ms) x) = (L x && (M x || bFinUnion Ms x))
    simp only [bInter]; cases L x <;> cases M x <;> simp

lemma con_inter {A B : BSet X} (hA : IsConstructible T A) (hB : IsConstructible T B) :
    IsConstructible T (bInter A B) := by
  obtain ⟨Ls, hLs, eA⟩ := hA
  obtain ⟨Ms, hMs, eB⟩ := hB
  have key : IsConstructible T (bInter (bFinUnion Ls) (bFinUnion Ms)) := by
    clear eA
    induction Ls with
    | nil => exact con_ext T (fun x => by simp only [bInter, bFinUnion, bEmpty]; simp) (con_empty T)
    | cons L Ls ih =>
      have h1 := con_inter_lc T (hLs L (by simp)) Ms hMs
      have h2 := ih (fun M' hM' => hLs M' (by simp [hM']))
      refine con_ext T (fun x => ?_) (con_union T h1 h2)
      show (bInter L (bFinUnion Ms) x || bInter (bFinUnion Ls) (bFinUnion Ms) x) =
        ((L x || bFinUnion Ls x) && bFinUnion Ms x)
      simp only [bInter]; cases L x <;> cases bFinUnion Ms x <;> simp
  exact con_ext T (fun x => by simp only [bInter]; rw [eA x, eB x]) key

lemma con_univ : IsConstructible T bUniv := con_of_lc T (lc_open T T.open_univ)

lemma con_compl_lc {L : BSet X} (hL : IsLocallyClosed T L) : IsConstructible T (bCompl L) := by
  obtain ⟨U, C, hU, hC, e⟩ := hL
  have h1 := con_of_lc T (lc_closed T (closed_compl T hU))
  have h2 := con_of_lc T (lc_open T (T.open_inter _ _ hU (open_compl T hC)))
  refine con_ext T (fun x => ?_) (con_union T h1 h2)
  simp only [bUnion, bInter, bCompl]; rw [e x]; simp only [bInter]
  cases U x <;> cases C x <;> rfl

lemma con_compl {A : BSet X} (hA : IsConstructible T A) : IsConstructible T (bCompl A) := by
  obtain ⟨Ls, hLs, eA⟩ := hA
  have key : IsConstructible T (bCompl (bFinUnion Ls)) := by
    clear eA
    induction Ls with
    | nil => exact con_ext T (fun x => rfl) (con_univ T)
    | cons L Ls ih =>
      have h1 := con_compl_lc T (hLs L (by simp))
      have h2 := ih (fun M' hM' => hLs M' (by simp [hM']))
      refine con_ext T (fun x => ?_) (con_inter T h1 h2)
      show (bCompl L x && bCompl (bFinUnion Ls) x) = !(L x || bFinUnion Ls x)
      simp only [bCompl]; cases L x <;> cases bFinUnion Ls x <;> rfl
  exact con_ext T (fun x => by simp only [bCompl]; rw [eA x]) key

lemma con_open {U : BSet X} (hU : T.isOpen U) : IsConstructible T U := con_of_lc T (lc_open T hU)

lemma con_closed {C : BSet X} (hC : IsClosed T C) : IsConstructible T C :=
  con_of_lc T (lc_closed T hC)

/-! disjoint stratification -/

def cnt (L : List (BSet X)) (x : X) : ℕ := (L.map (fun A => (A x).toNat)).sum

lemma cnt_cons (A : BSet X) (L : List (BSet X)) (x : X) :
    cnt (A :: L) x = (A x).toNat + cnt L x := by
  simp [cnt]

lemma cnt_append (L M : List (BSet X)) (x : X) : cnt (L ++ M) x = cnt L x + cnt M x := by
  simp [cnt]

lemma cnt_map_inter (L : List (BSet X)) (V : BSet X) (x : X) :
    cnt (L.map (fun M => bInter M V)) x = (V x).toNat * cnt L x := by
  induction L with
  | nil => simp [cnt]
  | cons A As ih =>
    rw [List.map_cons, cnt_cons, cnt_cons, ih, mul_add]
    simp only [bInter]; cases A x <;> cases V x <;> simp

lemma one_le_cnt {L : List (BSet X)} {B : BSet X} (hB : B ∈ L) {x : X} (hx : B x = true) :
    1 ≤ cnt L x := by
  induction L with
  | nil => simp at hB
  | cons A As ih =>
    rw [cnt_cons]
    rcases List.mem_cons.mp hB with h | h
    · subst h; rw [hx]; simp
    · have := ih h; omega

lemma pd_of_cnt (L : List (BSet X)) (h : ∀ x, cnt L x ≤ 1) : PairwiseDisjoint L := by
  induction L with
  | nil => trivial
  | cons A As ih =>
    refine ⟨fun B hB x hx => ?_, ih (fun x => ?_)⟩
    · have h1 := one_le_cnt hB hx.2
      have h2 := h x
      rw [cnt_cons, hx.1] at h2
      simp at h2; omega
    · have h2 := h x; rw [cnt_cons] at h2; omega

lemma finUnion_map_inter (L : List (BSet X)) (V : BSet X) (x : X) :
    bFinUnion (L.map (fun M => bInter M V)) x = (bFinUnion L x && V x) := by
  induction L with
  | nil => rfl
  | cons A As ih =>
    show (bInter A V x || bFinUnion (As.map (fun M => bInter M V)) x) = _
    rw [ih]; show _ = ((A x || bFinUnion As x) && V x)
    simp only [bInter]; cases A x <;> cases V x <;> simp

lemma ds_of_con {S : BSet X} (hS : IsConstructible T S) : HasDisjointStratification T S := by
  obtain ⟨Ls, hLs, eS⟩ := hS
  suffices key : ∃ Ms : List (BSet X), (∀ M ∈ Ms, IsLocallyClosed T M) ∧ (∀ x, cnt Ms x ≤ 1) ∧
      bEq (bFinUnion Ls) (bFinUnion Ms) by
    obtain ⟨Ms, h1, h2, h3⟩ := key
    exact ⟨Ms, h1, pd_of_cnt Ms h2, fun x => (eS x).trans (h3 x)⟩
  clear eS
  induction Ls with
  | nil => exact ⟨[], by simp, fun x => by simp [cnt], fun x => rfl⟩
  | cons L Ls ih =>
    obtain ⟨Ms, h1, h2, h3⟩ := ih (fun M' hM' => hLs M' (by simp [hM']))
    obtain ⟨U, C, hU, hC, eL⟩ := hLs L (by simp)
    let V1 := bCompl U
    let V2 := bInter U (bCompl C)
    have lv1 : IsLocallyClosed T V1 := lc_closed T (closed_compl T hU)
    have lv2 : IsLocallyClosed T V2 := lc_open T (T.open_inter _ _ hU (open_compl T hC))
    refine ⟨L :: (Ms.map (fun M => bInter M V1) ++ Ms.map (fun M => bInter M V2)),
      fun M hM => ?_, fun x => ?_, fun x => ?_⟩
    · rcases List.mem_cons.mp hM with h | h
      · subst h; exact ⟨U, C, hU, hC, eL⟩
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨M', hM', rfl⟩ := List.mem_map.mp h
          exact lc_inter T (h1 M' hM') lv1
        · obtain ⟨M', hM', rfl⟩ := List.mem_map.mp h
          exact lc_inter T (h1 M' hM') lv2
    · rw [cnt_cons, cnt_append, cnt_map_inter, cnt_map_inter, eL x]
      have := h2 x
      show (bInter U C x).toNat + ((bCompl U x).toNat * cnt Ms x +
        (bInter U (bCompl C) x).toNat * cnt Ms x) ≤ 1
      simp only [bInter, bCompl]
      cases U x <;> cases C x <;> simp <;> omega
    · show (L x || bFinUnion Ls x) =
        (L x || bFinUnion (Ms.map (fun M => bInter M V1) ++ Ms.map (fun M => bInter M V2)) x)
      rw [finUnion_append, finUnion_map_inter, finUnion_map_inter, h3 x, eL x]
      show (bInter U C x || _) = (bInter U C x || ((_ && bCompl U x) || (_ && bInter U (bCompl C) x)))
      simp only [bInter, bCompl]
      cases U x <;> cases C x <;> cases bFinUnion Ms x <;> rfl

lemma con_finUnion (Ls : List (BSet X)) (h : ∀ L ∈ Ls, IsConstructible T L) :
    IsConstructible T (bFinUnion Ls) := by
  induction Ls with
  | nil => exact con_empty T
  | cons L Ls ih =>
    exact con_union T (h L (by simp)) (ih (fun M hM => h M (by simp [hM])))

lemma compl_compl_beq (C : BSet X) : bEq (bCompl (bCompl C)) C := fun x => by
  simp only [bCompl]; cases C x <;> rfl

lemma boolsub (B : BoolSubalg X) (hB : ∀ U : BSet X, T.isOpen U → B.mem U) (S : BSet X)
    (hS : IsConstructible T S) : B.mem S := by
  obtain ⟨Ls, hLs, eS⟩ := hS
  have hL : ∀ L ∈ Ls, B.mem L := by
    intro L hL
    obtain ⟨U, C, hU, hC, e⟩ := hLs L hL
    have hC' : B.mem C := B.ext _ _ (compl_compl_beq C) (B.mem_compl _ (hB _ hC))
    exact B.ext _ _ (fun x => (e x).symm) (B.mem_inter _ _ (hB U hU) hC')
  have : B.mem (bFinUnion Ls) := by
    clear eS hLs
    induction Ls with
    | nil => exact B.mem_empty
    | cons L Ls ih =>
      exact B.mem_union _ _ (hL L (by simp)) (ih (fun M hM => hL M (by simp [hM])))
  exact B.ext _ _ (fun x => (eS x).symm) this

def Tcon : DecTopSpace X where
  isOpen := IsConstructible T
  open_ext := fun _ _ h hA => con_ext T h hA
  open_empty := con_empty T
  open_univ := con_univ T
  open_union := fun _ _ hA hB => con_union T hA hB
  open_inter := fun _ _ hA hB => con_inter T hA hB

lemma tcon_iff (S : BSet X) : IsConstructible (Tcon T) S ↔ IsConstructible T S := by
  constructor
  · rintro ⟨Ls, hLs, eS⟩
    refine con_ext T (fun x => (eS x).symm) (con_finUnion T Ls (fun L hL => ?_))
    obtain ⟨U, C, hU, hC, e⟩ := hLs L hL
    have hC' : IsConstructible T C := con_ext T (compl_compl_beq C) (con_compl T hC)
    exact con_ext T (fun x => (e x).symm) (con_inter T hU hC')
  · intro h
    exact con_of_lc (Tcon T) (lc_open (Tcon T) h)

end Gen

section Pre

variable {X Y : Type} {T1 : DecTopSpace X} {T2 : DecTopSpace Y}

lemma lc_pre (f : ContMap T1 T2) {L : BSet Y} (hL : IsLocallyClosed T2 L) :
    IsLocallyClosed T1 (bPreimage f.toFun L) := by
  obtain ⟨U, C, hU, hC, e⟩ := hL
  exact ⟨bPreimage f.toFun U, bPreimage f.toFun C, f.continuous U hU, f.continuous _ hC,
    fun x => e (f.toFun x)⟩

lemma con_pre (f : ContMap T1 T2) {S : BSet Y} (hS : IsConstructible T2 S) :
    IsConstructible T1 (bPreimage f.toFun S) := by
  obtain ⟨Ls, hLs, eS⟩ := hS
  refine ⟨Ls.map (bPreimage f.toFun), ?_, fun x => ?_⟩
  · intro L hL
    obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
    exact lc_pre f (hLs L' hL')
  · show S (f.toFun x) = _
    rw [eS (f.toFun x)]
    clear eS hLs
    induction Ls with
    | nil => rfl
    | cons L Ls ih =>
      show (L (f.toFun x) || bFinUnion Ls (f.toFun x)) = (bPreimage f.toFun L x || _)
      rw [ih]; rfl

end Pre

theorem pillar1 : Pillar1ConstructibleBooleanAlgebra := fun X T =>
  ⟨fun _ h => con_open T h, fun _ h => con_closed T h, fun _ h => con_of_lc T h, con_empty T,
    fun _ _ hA hB => con_union T hA hB, fun _ _ hA hB => con_inter T hA hB,
    fun _ h => con_compl T h, fun _ h => ds_of_con T h, fun B hB S hS => boolsub T B hB S hS⟩

theorem pillar2 : Pillar2AbstractConstructibleSpaceFunctoriality :=
  ⟨fun X T => ⟨Tcon T, fun _ => Iff.rfl, fun _ h => con_open T h,
    fun _ h => ⟨h, con_ext T (fun x => rfl) (con_compl T h)⟩, fun S => tcon_iff T S⟩,
    fun _ _ _ _ f _ h => con_pre f h⟩

theorem patch : PatchLaws := by
  refine ⟨fun X T => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _; exact ⟨bUniv, con_univ T, rfl, fun _ _ => trivial⟩
  · intro x h; exact h.elim
  · intro U V hU hV x hx
    obtain ⟨B1, c1, b1, s1⟩ := hU x hx.1
    obtain ⟨B2, c2, b2, s2⟩ := hV x hx.2
    refine ⟨bInter B1 B2, con_inter T c1 c2, by simp [bInter, b1, b2], fun y hy => ?_⟩
    simp only [bInter, Bool.and_eq_true] at hy
    exact ⟨s1 y hy.1, s2 y hy.2⟩
  · intro A hA x ⟨U, hU, hx⟩
    obtain ⟨B, c, b, s⟩ := hA U hU x hx
    exact ⟨B, c, b, fun y hy => ⟨U, hU, s y hy⟩⟩
  · intro B hB
    refine ⟨fun x hx => ⟨B, hB, hx, fun _ h => h⟩, fun x hx => ⟨bCompl B, con_compl T hB, ?_, ?_⟩⟩
    · simp only [bCompl]; simpa using hx
    · intro y hy; simp only [bCompl] at hy; simpa using hy
  · intro X Y T S f V hV x hx
    obtain ⟨B, c, b, s⟩ := hV (f.toFun x) hx
    exact ⟨bPreimage f.toFun B, con_pre f c, b, fun y hy => s _ hy⟩


/-! rational numbers -/

lemma ratDen_cast (d : ℕ) : ((ratDen d : ℤ) : ℚ) = (d : ℚ) + 1 := by
  simp [ratDen]

lemma den_pos (d : ℕ) : (0 : ℚ) < (d : ℚ) + 1 := by positivity

def toQ : RatQ → ℚ :=
  Quot.lift (fun p : RatRaw => (p.1 : ℚ) / ((p.2 : ℚ) + 1)) (fun p q h => by
    have h' : ((p.1 * ratDen q.2 : ℤ) : ℚ) = ((q.1 * ratDen p.2 : ℤ) : ℚ) := by
      rw [show p.1 * ratDen q.2 = q.1 * ratDen p.2 from h]
    push_cast [ratDen_cast] at h'
    rw [div_eq_div_iff (den_pos _).ne' (den_pos _).ne']
    exact h')

lemma toQ_mk (p : RatRaw) : toQ (Quot.mk ratRel p) = (p.1 : ℚ) / ((p.2 : ℚ) + 1) := rfl

lemma toQ_inj : Function.Injective toQ := by
  intro x y h
  induction x using Quot.ind with
  | mk p =>
  induction y using Quot.ind with
  | mk q =>
  apply Quot.sound
  rw [toQ_mk, toQ_mk, div_eq_div_iff (den_pos _).ne' (den_pos _).ne'] at h
  show p.1 * ratDen q.2 = q.1 * ratDen p.2
  have : ((p.1 * ratDen q.2 : ℤ) : ℚ) = ((q.1 * ratDen p.2 : ℤ) : ℚ) := by
    push_cast [ratDen_cast]; exact h
  exact_mod_cast this

def ofQ (r : ℚ) : RatQ := Quot.mk ratRel (r.num, r.den - 1)

lemma toQ_ofQ (r : ℚ) : toQ (ofQ r) = r := by
  rw [ofQ, toQ_mk]
  have h1 : r.den - 1 + 1 = r.den := Nat.sub_add_cancel r.pos
  have h2 : ((r.den - 1 : ℕ) : ℚ) + 1 = (r.den : ℚ) := by exact_mod_cast h1
  simp only
  rw [h2, Rat.num_div_den]

lemma natsub_cast (a b : ℕ) :
    ((((a + 1) * (b + 1) - 1 : ℕ)) : ℚ) + 1 = ((a : ℚ) + 1) * ((b : ℚ) + 1) := by
  have h1 : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))
  have h2 : ((((a + 1) * (b + 1) - 1 + 1 : ℕ)) : ℚ) = (((a + 1) * (b + 1) : ℕ) : ℚ) := by
    rw [h1]
  push_cast at h2
  exact h2

lemma toQ_add (x y : RatQ) : toQ (rAdd x y) = toQ x + toQ y := by
  induction x using Quot.ind with
  | mk p =>
  induction y using Quot.ind with
  | mk q =>
  show toQ (Quot.mk ratRel (ratAddRaw p q)) = _
  rw [toQ_mk, toQ_mk, toQ_mk]
  simp only [ratAddRaw]
  rw [natsub_cast]
  push_cast [ratDen_cast]
  have := den_pos p.2; have := den_pos q.2
  field_simp

lemma toQ_mul (x y : RatQ) : toQ (rMul x y) = toQ x * toQ y := by
  induction x using Quot.ind with
  | mk p =>
  induction y using Quot.ind with
  | mk q =>
  show toQ (Quot.mk ratRel (ratMulRaw p q)) = _
  rw [toQ_mk, toQ_mk, toQ_mk]
  simp only [ratMulRaw]
  rw [natsub_cast]
  push_cast
  have := den_pos p.2; have := den_pos q.2
  field_simp

lemma toQ_ofInt (k : ℤ) : toQ (rOfInt k) = k := by
  simp [rOfInt, toQ_mk]

lemma toQ_zero : toQ rZero = 0 := by simp [rZero, toQ_ofInt]

lemma rEqBool_eq (x y : RatQ) : rEqBool x y = decide (toQ x = toQ y) := by
  induction x using Quot.ind with
  | mk p =>
  induction y using Quot.ind with
  | mk q =>
  show decide (p.1 * ratDen q.2 = q.1 * ratDen p.2) = _
  apply decide_eq_decide.mpr
  rw [toQ_mk, toQ_mk, div_eq_div_iff (den_pos _).ne' (den_pos _).ne']
  constructor
  · intro h
    have : ((p.1 * ratDen q.2 : ℤ) : ℚ) = ((q.1 * ratDen p.2 : ℤ) : ℚ) := by rw [h]
    push_cast [ratDen_cast] at this; exact this
  · intro h
    have : ((p.1 * ratDen q.2 : ℤ) : ℚ) = ((q.1 * ratDen p.2 : ℤ) : ℚ) := by
      push_cast [ratDen_cast]; exact h
    exact_mod_cast this

lemma rEqZero (x : RatQ) : rEqBool x rZero = decide (toQ x = 0) := by
  rw [rEqBool_eq, toQ_zero]

lemma ratQ_ext {x y : RatQ} (h : toQ x = toQ y) : x = y := toQ_inj h

/-! polynomials -/

noncomputable def P1 : Poly1 → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℚ) + Polynomial.X * P1 cs

lemma toQ_ev1 (p : Poly1) (z : RatQ) : toQ (evalPoly1 p z) = (P1 p).eval (toQ z) := by
  induction p with
  | nil => simp [evalPoly1, P1, toQ_zero]
  | cons c cs ih => simp [evalPoly1, P1, toQ_add, toQ_mul, toQ_ofInt, ih]

noncomputable def ev2 : Poly2 → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | p :: ps, x, z => (P1 p).eval z + x * ev2 ps x z

lemma toQ_ev2 (P : Poly2) (pt : Aff2) :
    toQ (evalPoly2 P pt) = ev2 P (toQ pt.1) (toQ pt.2) := by
  obtain ⟨x, z⟩ := pt
  induction P with
  | nil => simp [evalPoly2, ev2, toQ_zero]
  | cons p ps ih => simp [evalPoly2, ev2, toQ_add, toQ_mul, toQ_ev1, ih]

noncomputable def sub2 : Poly2 → Polynomial ℚ → Polynomial ℚ → Polynomial ℚ
  | [], _, _ => 0
  | p :: ps, a, b => (P1 p).comp b + a * sub2 ps a b

lemma eval_sub2 (P : Poly2) (a b : Polynomial ℚ) (t : ℚ) :
    (sub2 P a b).eval t = ev2 P (a.eval t) (b.eval t) := by
  induction P with
  | nil => simp [sub2, ev2]
  | cons p ps ih => simp [sub2, ev2, ih]

lemma dens (f : Polynomial ℚ) (h : ∀ t : ℚ, t ≠ 0 → f.eval t = 0) : f.eval 0 = 0 := by
  have : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0} : Set ℚ)ᶜ)
    · intro t ht; exact h t ht
    · exact (Set.finite_singleton 0).infinite_compl
  rw [this]; simp

lemma ev2_dens (P : Poly2) (h : ∀ x z : ℚ, x ≠ 0 → ev2 P x z = 0) (x z : ℚ) :
    ev2 P x z = 0 := by
  by_cases hx : x = 0
  · subst hx
    have := dens (sub2 P Polynomial.X (Polynomial.C z)) (fun t ht => by
      rw [eval_sub2]; simpa using h t z ht)
    rw [eval_sub2] at this; simpa using this
  · exact h x z hx

/-! polynomial arithmetic on lists -/

def add1 : Poly1 → Poly1 → Poly1
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q

lemma P1_add1 (p q : Poly1) : P1 (add1 p q) = P1 p + P1 q := by
  induction p generalizing q with
  | nil => simp [add1, P1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1, P1]
    | cons b q => simp only [add1, P1, ih]; push_cast; rw [Polynomial.C_add]; ring

def smul1 (c : ℤ) (q : Poly1) : Poly1 := q.map (fun b => c * b)

lemma P1_smul1 (c : ℤ) (q : Poly1) : P1 (smul1 c q) = Polynomial.C (c : ℚ) * P1 q := by
  induction q with
  | nil => simp [smul1, P1]
  | cons b q ih =>
    simp only [smul1, List.map_cons, P1] at ih ⊢
    rw [ih]; push_cast; rw [Polynomial.C_mul]; ring

def mul1 : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)

lemma P1_mul1 (p q : Poly1) : P1 (mul1 p q) = P1 p * P1 q := by
  induction p with
  | nil => simp [mul1, P1]
  | cons a p ih =>
    simp only [mul1, P1_add1, P1_smul1, P1, ih]
    simp; ring

def add2 : Poly2 → Poly2 → Poly2
  | [], Q => Q
  | p :: P, [] => p :: P
  | p :: P, q :: Q => add1 p q :: add2 P Q

lemma ev2_add2 (P Q : Poly2) (x z : ℚ) : ev2 (add2 P Q) x z = ev2 P x z + ev2 Q x z := by
  induction P generalizing Q with
  | nil => simp [add2, ev2]
  | cons p P ih =>
    cases Q with
    | nil => simp [add2, ev2]
    | cons q Q => simp only [add2, ev2, ih, P1_add1, Polynomial.eval_add]; ring

lemma ev2_map_mul1 (p : Poly1) (Q : Poly2) (x z : ℚ) :
    ev2 (Q.map (mul1 p)) x z = (P1 p).eval z * ev2 Q x z := by
  induction Q with
  | nil => simp [ev2]
  | cons q Q ih => simp only [List.map_cons, ev2, ih, P1_mul1, Polynomial.eval_mul]; ring

def mul2 : Poly2 → Poly2 → Poly2
  | [], _ => []
  | p :: P, Q => add2 (Q.map (mul1 p)) ([] :: mul2 P Q)

lemma ev2_mul2 (P Q : Poly2) (x z : ℚ) : ev2 (mul2 P Q) x z = ev2 P x z * ev2 Q x z := by
  induction P with
  | nil => simp [mul2, ev2]
  | cons p P ih =>
    simp only [mul2, ev2_add2, ev2_map_mul1, ev2, ih, P1]
    simp; ring

/-! Zariski sets -/

lemma zar_iff (ps : List Poly2) (pt : Aff2) :
    zarZeroSet ps pt = true ↔ ∀ P ∈ ps, ev2 P (toQ pt.1) (toQ pt.2) = 0 := by
  simp [zarZeroSet, List.all_eq_true, rEqZero, toQ_ev2]

def prodList (ps qs : List Poly2) : List Poly2 := ps.flatMap (fun p => qs.map (mul2 p))

lemma zar_union (ps qs : List Poly2) :
    bEq (bUnion (zarZeroSet ps) (zarZeroSet qs)) (zarZeroSet (prodList ps qs)) := by
  intro pt
  apply Bool.eq_iff_iff.mpr
  simp only [bUnion, Bool.or_eq_true, zar_iff, prodList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | h) R ⟨P, hP, Q, hQ, rfl⟩
    · rw [ev2_mul2, h P hP, zero_mul]
    · rw [ev2_mul2, h Q hQ, mul_zero]
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨P, hP, h1⟩, ⟨Q, hQ, h2⟩⟩ := hc
    have := h (mul2 P Q) ⟨P, hP, Q, hQ, rfl⟩
    rw [ev2_mul2] at this
    exact mul_ne_zero h1 h2 this

lemma zar_inter (ps qs : List Poly2) :
    bEq (bInter (zarZeroSet ps) (zarZeroSet qs)) (zarZeroSet (ps ++ qs)) := by
  intro pt
  apply Bool.eq_iff_iff.mpr
  simp only [bInter, Bool.and_eq_true, zar_iff, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩ P (hP | hP)
    · exact h1 P hP
    · exact h2 P hP
  · intro h; exact ⟨fun P hP => h P (Or.inl hP), fun P hP => h P (Or.inr hP)⟩

def Tzar : DecTopSpace Aff2 where
  isOpen := IsZarOpen
  open_ext := fun A B h ⟨ps, hps⟩ => ⟨ps, fun pt => by
    simp only [bCompl] at hps ⊢; rw [← h pt]; exact hps pt⟩
  open_empty := ⟨[], fun pt => rfl⟩
  open_univ := ⟨[[[1]]], fun pt => by
    show false = zarZeroSet [[[1]]] pt
    symm; rw [Bool.eq_false_iff]; intro h
    rw [zar_iff] at h
    have := h _ (List.mem_singleton_self _)
    simp [ev2, P1] at this⟩
  open_union := fun A B ⟨ps, hps⟩ ⟨qs, hqs⟩ => ⟨ps ++ qs, fun pt => by
    rw [← zar_inter ps qs pt]
    show (!(A pt || B pt)) = (zarZeroSet ps pt && zarZeroSet qs pt)
    rw [← hps pt, ← hqs pt]
    show _ = ((!A pt) && (!B pt))
    cases A pt <;> cases B pt <;> rfl⟩
  open_inter := fun A B ⟨ps, hps⟩ ⟨qs, hqs⟩ => ⟨prodList ps qs, fun pt => by
    rw [← zar_union ps qs pt]
    show (!(A pt && B pt)) = (zarZeroSet ps pt || zarZeroSet qs pt)
    rw [← hps pt, ← hqs pt]
    show _ = ((!A pt) || (!B pt))
    cases A pt <;> cases B pt <;> rfl⟩


lemma pt_ext {p q : Aff2} (h1 : toQ p.1 = toQ q.1) (h2 : toQ p.2 = toQ q.2) : p = q :=
  Prod.ext (toQ_inj h1) (toQ_inj h2)

lemma blowupImage_iff (pt : Aff2) :
    blowupImage pt = true ↔ (toQ pt.1 ≠ 0 ∨ toQ pt.2 = 0) := by
  simp [blowupImage, rEqZero]

lemma toQ_bm2 (q : Aff2) : toQ (blowupMap q).2 = toQ q.1 * toQ q.2 := toQ_mul _ _

lemma image_iff (pt : Aff2) : blowupImage pt = true ↔ ∃ q : Aff2, blowupMap q = pt := by
  rw [blowupImage_iff]
  constructor
  · rintro (h | h)
    · refine ⟨(pt.1, ofQ (toQ pt.2 / toQ pt.1)), pt_ext rfl ?_⟩
      rw [toQ_bm2, toQ_ofQ]; field_simp
    · refine ⟨(pt.1, rZero), pt_ext rfl ?_⟩
      rw [toQ_bm2, toQ_zero, h, mul_zero]
  · rintro ⟨q, rfl⟩
    rw [toQ_bm2]
    by_cases h : toQ q.1 = 0
    · right; rw [h, zero_mul]
    · left; exact h

lemma closed_zar {C : BSet Aff2} (hC : IsClosed Tzar C) :
    ∃ ps : List Poly2, ∀ pt, C pt = zarZeroSet ps pt := by
  obtain ⟨ps, hps⟩ := hC
  refine ⟨ps, fun pt => ?_⟩
  have := hps pt
  simp only [bCompl, Bool.not_not] at this
  exact this

lemma ev_of_image (P : Poly2) (h : ∀ pt, blowupImage pt = true → toQ (evalPoly2 P pt) = 0) :
    ∀ x z : ℚ, ev2 P x z = 0 := by
  apply ev2_dens
  intro x z hx
  have := h (ofQ x, ofQ z) (by rw [blowupImage_iff, toQ_ofQ]; left; exact hx)
  rwa [toQ_ev2, toQ_ofQ, toQ_ofQ] at this

theorem pillar3 : Pillar3ChevalleyNonLocallyClosedImage := by
  let L1 : BSet Aff2 := fun pt => !(rEqBool pt.1 rZero)
  let L2 : BSet Aff2 := fun pt => rEqBool pt.1 rZero && rEqBool pt.2 rZero
  have Px : ∀ x z, ev2 [[], [1]] x z = x := by intro x z; simp [ev2, P1]
  have Pz : ∀ x z, ev2 [[0, 1]] x z = z := by intro x z; simp [ev2, P1]
  have hL1 : IsLocallyClosed Tzar L1 := by
    refine lc_open Tzar ⟨[[[], [1]]], fun pt => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp [bCompl, L1, rEqZero, zar_iff, Px]
  have hL2 : IsLocallyClosed Tzar L2 := by
    refine lc_closed Tzar ⟨[[[], [1]], [[0, 1]]], fun pt => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp [bCompl, L2, rEqZero, zar_iff, Px, Pz]
  have hds : HasDisjointStratification Tzar blowupImage := by
    refine ⟨[L1, L2], ?_, ?_, fun pt => ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact hL1
      · exact hL2
    · refine ⟨fun B hB x hx => ?_, fun B hB => by simp at hB, trivial⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      subst hB
      have h1 := hx.1; have h2 := hx.2
      simp only [L1, L2] at h1 h2
      cases hc : rEqBool x.1 rZero <;> simp_all
    · show (!(rEqBool pt.1 rZero) || rEqBool pt.2 rZero) =
        ((!(rEqBool pt.1 rZero)) || ((rEqBool pt.1 rZero && rEqBool pt.2 rZero) || false))
      cases rEqBool pt.1 rZero <;> cases rEqBool pt.2 rZero <;> rfl
  refine ⟨Tzar, fun U => Iff.rfl, image_iff, ?_, hds, ?_, ?_⟩
  · obtain ⟨Ls, h1, _, h3⟩ := hds
    exact ⟨Ls, h1, h3⟩
  · intro P hP pt
    apply toQ_inj
    rw [toQ_ev2, toQ_zero]
    exact ev_of_image P (fun q hq => by rw [hP q hq, toQ_zero]) _ _
  · rintro ⟨U, C, hU, hC, e⟩
    obtain ⟨ps, hps⟩ := closed_zar hC
    obtain ⟨qs, hqs⟩ := hU
    have Cuniv : ∀ pt, C pt = true := by
      intro pt
      rw [hps pt, zar_iff]
      intro P hP
      refine ev_of_image P (fun q hq => ?_) _ _
      have h1 := e q
      rw [hq] at h1
      simp only [bInter] at h1
      have h2 : C q = true := by
        cases hc : C q
        · rw [hc, Bool.and_false] at h1; exact absurd h1 (by decide)
        · rfl
      rw [hps q, zar_iff] at h2
      rw [toQ_ev2]; exact h2 P hP
    have hU' : ∀ pt, blowupImage pt = U pt := by
      intro pt; rw [e pt]; simp only [bInter]; rw [Cuniv pt, Bool.and_true]
    have line : ∀ Q ∈ qs, ∀ t : ℚ, t ≠ 0 → ev2 Q 0 t = 0 := by
      intro Q hQ t ht
      have h1 : blowupImage (rZero, ofQ t) = false := by
        rw [Bool.eq_false_iff, Ne, blowupImage_iff, toQ_zero, toQ_ofQ]; simp [ht]
      rw [hU'] at h1
      have h2 : bCompl U (rZero, ofQ t) = true := by simp [bCompl, h1]
      rw [hqs, zar_iff] at h2
      have := h2 Q hQ
      rwa [toQ_zero, toQ_ofQ] at this
    have h0 : bCompl U (rZero, rZero) = true := by
      rw [hqs, zar_iff]
      intro Q hQ
      rw [toQ_zero]
      have := dens (sub2 Q 0 Polynomial.X) (fun t ht => by
        rw [eval_sub2]; simpa using line Q hQ t ht)
      rw [eval_sub2] at this; simpa using this
    have h3 : blowupImage (rZero, rZero) = true := by
      rw [blowupImage_iff]; right; exact toQ_zero
    rw [hU'] at h3
    simp [bCompl, h3] at h0

lemma ev_tc (x z : ℚ) : ev2 testCurvePoly x z = 1 + x * z ^ 2 := by
  simp only [testCurvePoly, ev2, P1, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
  push_cast; ring

lemma testCurve_iff (pt : Aff2) :
    testCurve pt = true ↔ 1 + toQ pt.1 * toQ pt.2 ^ 2 = 0 := by
  simp [testCurve, zar_iff, ev_tc]

lemma tci_iff (pt : Aff2) :
    testCurveImage pt = true ↔ (toQ pt.1 ≠ 0 ∧ toQ pt.1 + toQ pt.2 * toQ pt.2 = 0) := by
  simp [testCurveImage, rEqBool_eq, toQ_add, toQ_mul, toQ_zero]

theorem pillar4 : Pillar4ZariskiClosureVsRingedQuotient := by
  refine ⟨?_, ?_, ⟨[testCurvePoly], fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro P Q h pt
    apply toQ_inj
    rw [toQ_ev2, toQ_ev2]
    have hx : ∀ x z : ℚ, x ≠ 0 → ev2 P x z = ev2 Q x z := by
      intro x z hx
      have := congrArg toQ (h (ofQ x, ofQ (z / x)))
      rw [toQ_ev2, toQ_ev2] at this
      have e1 : toQ (blowupMap (ofQ x, ofQ (z / x))).1 = x := toQ_ofQ x
      have e2 : toQ (blowupMap (ofQ x, ofQ (z / x))).2 = z := by
        rw [toQ_bm2]; simp only [toQ_ofQ]; field_simp
      rwa [e1, e2] at this
    by_cases h0 : toQ pt.1 = 0
    · rw [h0]
      have := dens (sub2 P Polynomial.X (Polynomial.C (toQ pt.2)) -
        sub2 Q Polynomial.X (Polynomial.C (toQ pt.2))) (fun t ht => by
          rw [Polynomial.eval_sub, eval_sub2, eval_sub2]; simpa [sub_eq_zero] using hx t _ ht)
      rw [Polynomial.eval_sub, eval_sub2, eval_sub2, sub_eq_zero] at this
      simpa using this
    · exact hx _ _ h0
  · rintro ⟨P, hP⟩
    have h1 := congrArg toQ (hP (rZero, ofQ 1))
    have h2 := congrArg toQ (hP (rZero, rZero))
    rw [toQ_ev2] at h1 h2
    have e1 : toQ (blowupMap (rZero, ofQ 1)).2 = 0 := by rw [toQ_bm2, toQ_zero, zero_mul]
    have e2 : toQ (blowupMap (rZero, rZero)).2 = 0 := by rw [toQ_bm2, toQ_zero, zero_mul]
    rw [e1, show (blowupMap (rZero, ofQ 1)).1 = rZero from rfl] at h1
    rw [e2, show (blowupMap (rZero, rZero)).1 = rZero from rfl] at h2
    simp only [toQ_ofQ, toQ_zero] at h1 h2
    exact one_ne_zero (h1.symm.trans h2)
  · intro p q h
    have h1 : toQ p.1 = toQ q.1 := by
      have := congrArg (fun r : Aff2 => toQ r.1) h
      exact this
    have h2 : toQ p.1 * toQ p.2 = toQ q.1 * toQ q.2 := by rw [← toQ_bm2, ← toQ_bm2, h]
    apply Bool.eq_iff_iff.mpr
    rw [testCurve_iff, testCurve_iff]
    by_cases h0 : toQ p.1 = 0
    · rw [← h1, h0]; simp
    · rw [h1] at h2
      have h3 : toQ p.2 = toQ q.2 := mul_left_cancel₀ (h1 ▸ h0) h2
      rw [h1, h3]
  · intro pt
    rw [tci_iff]
    constructor
    · rintro ⟨hx, hs⟩
      refine ⟨(ofQ (toQ pt.1), ofQ (toQ pt.2 / toQ pt.1)), ?_, pt_ext (toQ_ofQ _) ?_⟩
      · rw [testCurve_iff, toQ_ofQ, toQ_ofQ]
        field_simp
        linear_combination hs
      · rw [toQ_bm2, toQ_ofQ, toQ_ofQ]; field_simp
    · rintro ⟨q, hq, rfl⟩
      rw [testCurve_iff] at hq
      rw [toQ_bm2]
      have hx : toQ q.1 ≠ 0 := by
        intro h0; rw [h0] at hq; simp at hq
      refine ⟨hx, ?_⟩
      show toQ q.1 + toQ q.1 * toQ q.2 * (toQ q.1 * toQ q.2) = 0
      linear_combination toQ q.1 * hq
  · intro pt h
    rw [tci_iff] at h
    rw [blowupImage_iff]; left; exact h.1
  · intro C hC hsub
    obtain ⟨ps, hps⟩ := hC
    refine ⟨?_, ?_, ?_⟩
    · rw [hps, zar_iff]
      intro P hP
      rw [toQ_zero]
      have key : ∀ t : ℚ, t ≠ 0 → ev2 P (-t ^ 2) t = 0 := by
        intro t ht
        have h1 := hsub (ofQ (-t ^ 2), ofQ t) (by
          rw [tci_iff, toQ_ofQ, toQ_ofQ]
          refine ⟨by simpa using ht, by ring⟩)
        rw [hps, zar_iff] at h1
        have := h1 P hP
        rwa [toQ_ofQ, toQ_ofQ] at this
      have := dens (sub2 P (-Polynomial.X ^ 2) Polynomial.X) (fun t ht => by
        rw [eval_sub2]; simpa using key t ht)
      rw [eval_sub2] at this; simpa using this
    · rw [blowupImage_iff]; right; exact toQ_zero
    · rw [Bool.eq_false_iff, Ne, tci_iff, toQ_zero]; simp

end OMA.S_mo_18780.Aux18780

open OMA.S_mo_18780.Aux18780 in
theorem OMA.solution : type_of% @OMA.S_mo_18780.main :=
  ⟨patch, pillar1, pillar2, pillar3, pillar4⟩
