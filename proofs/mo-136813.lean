import OMAStatements.S_mo_136813

open OMA.S_mo_136813

namespace OMA.P_mo_136813

def discrete (A : Type) : TopSpace where
  X := A
  IsClosed _ := True
  closed_empty := trivial
  closed_univ := trivial
  closed_union _ _ := trivial
  closed_inter _ _ := trivial
  closed_sInter _ _ := trivial

theorem map_ext {A B : TopSpace} (f g : ContMap A B)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem bool_const {Y : TopSpace} (hY : IsT1 Y) (f : ContMap indiscreteBool Y) :
    ∀ b, f.toFun b = f.toFun false := by
  have h := f.cont (fun y => y = f.toFun false) (hY (f.toFun false))
  rcases h with h | h
  · exact h
  · exact False.elim (h false rfl)

def bool_equiv (Y : TopSpace) (hY : IsT1 Y) :
    ContMap indiscreteBool Y ≃ ContMap unitSpace Y where
  toFun f := ⟨fun _ => f.toFun false, fun _ _ => trivial⟩
  invFun f := ⟨fun _ => f.toFun (), fun F _ => by
    by_cases h : F (f.toFun ())
    · exact Or.inl (fun _ => h)
    · exact Or.inr (fun _ => h)⟩
  left_inv f := map_ext _ _ (fun b => (bool_const hY f b).symm)
  right_inv f := map_ext _ _ (fun x => by cases x; rfl)

theorem mem_bool {I : Type} (U : Ultrafilter I)
    (p : MaxFilter (fun _ : I => indiscreteBool) U) (F : ClosedFam (fun _ : I => indiscreteBool)) :
    p.mem F ↔ U.sets (fun i => (F i).1 false) := by
  have hsame (i : I) (b : Bool) : (F i).1 b ↔ (F i).1 false := by
    rcases (F i).2 with h | h
    · exact ⟨fun _ => h false, fun _ => h b⟩
    · exact ⟨fun hb => False.elim (h b hb), fun hf => False.elim (h false hf)⟩
  constructor
  · intro hm
    rcases U.ultra (fun i => (F i).1 false) with h | h
    · exact h
    · have he : latEq U F famBot := U.upward h (fun i hi b =>
        ⟨fun hb => hi ((hsame i b).1 hb), False.elim⟩)
      exact False.elim (p.bot_not_mem (p.respects he hm))
  · intro h
    exact p.respects (show latEq U famTop F from
      U.upward h (fun i hi b => ⟨fun _ => (hsame i b).2 hi, fun _ => trivial⟩)) p.top_mem

def single {I : Type} {X : I → TopSpace} (hX : ∀ i, IsT1 (X i))
    (x : ∀ i, (X i).X) : ClosedFam X :=
  fun i => ⟨fun y => y = x i, hX i (x i)⟩

def point {I : Type} {X : I → TopSpace} (U : Ultrafilter I)
    (hX : ∀ i, IsT1 (X i)) (x : ∀ i, (X i).X) : MaxFilter X U where
  mem F := U.sets (fun i => (F i).1 (x i))
  respects h hF := U.upward (U.inter_mem h hF) (fun i hi => (hi.1 (x i)).1 hi.2)
  top_mem := U.univ_mem
  bot_not_mem := U.empty_not_mem
  upward hF h := U.upward (U.inter_mem hF h) (fun i hi => hi.2 (x i) hi.1)
  meet_mem hF hG := U.inter_mem hF hG
  maximal F h := by
    refine ⟨single hX x, ?_, ?_⟩
    · exact U.upward U.univ_mem (fun i _ => rfl)
    · rcases U.ultra (fun i => (F i).1 (x i)) with hf | hf
      · exact False.elim (h hf)
      · exact U.upward hf (fun i hi y =>
          ⟨fun hy => hi (hy.2 ▸ hy.1), False.elim⟩)

theorem max_ext {I : Type} {X : I → TopSpace} {U : Ultrafilter I}
    (p q : MaxFilter X U) (h : ∀ F, p.mem F ↔ q.mem F) : p = q := by
  cases p
  cases q
  congr
  exact funext (fun F => propext (h F))

theorem point_eq {I : Type} {X : I → TopSpace} (U : Ultrafilter I)
    (hX : ∀ i, IsT1 (X i)) (x y : ∀ i, (X i).X) (h : prodEq U x y) :
    point U hX x = point U hX y := by
  apply max_ext
  intro F
  constructor
  · intro hf
    exact U.upward (U.inter_mem h hf) (fun i hi => hi.1 ▸ hi.2)
  · intro hf
    exact U.upward (U.inter_mem h hf) (fun i hi => hi.1.symm ▸ hi.2)

def pointQuot {I : Type} {X : I → TopSpace} (U : Ultrafilter I)
    (hX : ∀ i, IsT1 (X i)) : Quot (@prodEq I X U) → MaxFilter X U :=
  Quot.lift (point U hX) (fun x y h => point_eq U hX x y h)

theorem pointQuot_inj {I : Type} {X : I → TopSpace} (U : Ultrafilter I)
    (hX : ∀ i, IsT1 (X i)) (a b : Quot (@prodEq I X U))
    (h : pointQuot U hX a = pointQuot U hX b) : a = b := by
  induction a using Quot.inductionOn with
  | _ x =>
    induction b using Quot.inductionOn with
    | _ y =>
      apply Quot.sound
      have hm : (point U hX y).mem (single hX x) := by
        change point U hX x = point U hX y at h
        rw [← h]
        exact U.upward U.univ_mem (fun i _ => rfl)
      exact U.upward hm (fun i hi => hi.symm)

def kolmEquiv (P : TopSpace) (hP : IsT1 P) : KolmQuot P ≃ P.X where
  toFun := Quot.lift id (fun x y h => ((h (fun z => z = x) (hP x)).1 rfl).symm)
  invFun := Quot.mk _
  left_inv q := by induction q using Quot.inductionOn; rfl
  right_inv _ := rfl

def natFilter (q : Ultrafilter Nat) : MaxFilter (fun _ : Nat => discreteNat) (principalUF 0) where
  mem F := q.sets (F 0).1
  respects h hf := q.upward hf (fun i hi => (h i).1 hi)
  top_mem := q.univ_mem
  bot_not_mem := q.empty_not_mem
  upward hf h := q.upward hf h
  meet_mem hf hg := q.inter_mem hf hg
  maximal F h := by
    refine ⟨fun i => ⟨fun k => ¬ (F i).1 k, trivial⟩, ?_, ?_⟩
    · exact (q.ultra (F 0).1).resolve_left h
    · exact fun k => ⟨fun hk => hk.2 hk.1, False.elim⟩

theorem tails (q : Ultrafilter Nat) (hn : ∀ n, ¬ q.sets (fun k => k = n)) :
    ∀ n, q.sets (fun k => n ≤ k) := by
  intro n
  induction n with
  | zero => exact q.upward q.univ_mem (fun k _ => Nat.zero_le k)
  | succ n ih =>
    exact q.upward (q.inter_mem ih ((q.ultra (fun k => k = n)).resolve_left (hn n)))
      (fun k hk => Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk.1 (Ne.symm hk.2)))

end OMA.P_mo_136813

open OMA.P_mo_136813

theorem OMA.solution : type_of% @OMA.S_mo_136813.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro I X U
    exact ⟨discrete (MaxFilter X U), Equiv.refl _, fun _ => trivial, fun _ => trivial⟩
  · intro Y hY
    exact ⟨bool_equiv Y hY⟩
  · rintro ⟨f, g, h⟩
    have he : f.toFun false = f.toFun true := by cases f.toFun false; cases f.toFun true; rfl
    have hf := congrArg g.toFun he
    rw [h false, h true] at hf
    cases hf
  · intro I U p q
    exact max_ext p q (fun F => (mem_bool U p F).trans (mem_bool U q F).symm)
  · intro I X U hX
    let P := discrete (Quot (@prodEq I X U))
    let W := discrete (MaxFilter X U)
    have hp : IsT1 P := fun _ => trivial
    exact ⟨P, W, Equiv.refl _, Equiv.refl _, ⟨pointQuot U hX, fun _ _ => trivial⟩,
      hp, ⟨kolmEquiv P hp⟩, pointQuot_inj U hX,
      fun f => ⟨fun q => f.toFun (kolmEquiv P hp q), fun _ => rfl⟩⟩
  · intro q hn
    refine ⟨natFilter q, tails q hn, ?_⟩
    intro x
    exact ⟨cofiniteFam (x 0 + 1), tails q hn _, Nat.not_succ_le_self _⟩
