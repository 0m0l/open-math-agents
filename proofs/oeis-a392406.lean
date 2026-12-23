import OMAStatements.S_oeis_a392406

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Uniform bound of seven successful epoch transitions, via a spacing
-- argument on two levels of run words. The last section proves the
-- precise fuel and stopping criterion for integer seeds.

/- Nonempty words written from most recent symbol to oldest. -/
namespace Runs82

inductive W where
| atom : Nat → W
| put : Nat → W → W
deriving Repr, DecidableEq

open W

def top : W → Nat
| atom a => a
| put a _ => a

def len : W → Nat
| atom _ => 1
| put _ P => len P + 1

def bump : W → W
| atom a => atom (a+1)
| put a P => put (a+1) P

def f : W → W
| atom _ => atom 1
| put a P => if top P = a then bump (f P) else put 1 (f P)

@[simp] theorem len_bump (P : W) : len (bump P) = len P := by cases P <;> rfl

@[simp] theorem top_bump (P : W) : top (bump P) = top P + 1 := by cases P <;> rfl

@[simp] theorem top_put (a : Nat) (P : W) : top (put a P) = a := rfl

theorem short (P : W) : len (f P) ≤ len P ∧
    (len (f P) = len P → top (f P) = 1) := by
  induction P with
  | atom a => simp [len, f, top]
  | put a P ih =>
    rw [f,len]
    split
    · rw [len_bump]; omega
    · rw [len]
      exact ⟨by omega, fun _ => rfl⟩

theorem two_short (P : W) (a : Nat) :
    len (f (f (put a P))) < len (put a P) := by
  have hp := short P
  have hz := short (f P)
  have ht := short (f (put a P))
  rw [len]
  by_cases h : top P = a
  · rw [f,if_pos h]; rw [f,if_pos h,len_bump] at ht
    omega
  · rw [f,if_neg h]
    rw [f]
    split
    · rw [len_bump];omega
    · rw [len];omega

def rank (P : W) : Nat :=
  match P with
  | atom _ => 0
  | put a X => rank (f (put a X)) + 1
termination_by len P + len (f P)
decreasing_by have := two_short X a; omega

theorem rank_put (a : Nat) (P : W) : rank (put a P) = rank (f (put a P))+1 := by rw [rank]

@[simp] theorem rank_atom (a : Nat) : rank (atom a) = 0 := by rw [rank]

theorem same {a : Nat} {P : W} (h : top P = a) :
    rank (put a P) = rank (bump (f P))+1 := by
  rw [rank_put,f,if_pos h]

theorem diff {a : Nat} {P : W} (h : top P ≠ a) :
    rank (put a P) = rank (put 1 (f P))+1 := by
  rw [rank_put,f,if_neg h]

theorem except {a b : Nat} {P : W} (ha : top P ≠ a) (hb : top P ≠ b) :
    rank (put a P) = rank (put b P) := by rw [diff ha,diff hb]


theorem bump_spike {P : W} (h : rank P ≠ rank (bump P)) :
    ∃ a Q, P = put a Q ∧ (top Q = a ∨ top Q = a+1) := by
  cases P with
  | atom a => simp [bump] at h
  | put a P =>
    exact ⟨a,P,rfl,by
      by_cases h0 : top P = a
      · exact Or.inl h0
      by_cases h1 : top P = a+1
      · exact Or.inr h1
      exact False.elim (h (except h0 h1))⟩

theorem bump_spacing {P : W} (h : rank P ≠ rank (bump P)) :
    rank (bump (bump P)) = rank (bump (bump (bump P))) := by
  obtain ⟨a,Q,rfl,hq⟩ := bump_spike h
  apply except <;> omega

theorem spacing {a : Nat} {P : W} (ha : top P = a)
    (h : rank P ≠ rank (put a P)) :
    rank (put a (put a P)) = rank (put a (put a (put a P))) := by
  have h2 : rank (bump (bump (f P))) = rank (bump (bump (bump (f P)))) := by
    cases P with
    | atom b => simp [f,bump]
    | put b Q =>
      apply bump_spacing
      rw [same ha,rank_put] at h
      omega
  rw [rank_put a (put a P), rank_put a (put a (put a P))]
  simpa only [f,top_put,ha,if_true,Nat.add_right_cancel_iff] using h2

theorem different_two {a : Nat} {P : W} (ha : top P ≠ a) :
    rank (put a (put a P)) = rank (put 2 (f P))+1 := by
  rw [rank_put]
  simp [f,ha,bump]

theorem different_three {a : Nat} {P : W} (ha : top P ≠ a) :
    rank (put a (put a (put a P))) = rank (put 3 (f P))+1 := by
  rw [rank_put]
  simp [f,ha,bump]

theorem distinct_pair {a b : Nat} {P : W} (h : top P ≠ a) (hab : a ≠ b) :
    rank (put b (put a P)) = rank (put 1 (put 1 (f P)))+1 := by
  rw [rank_put];simp [f,h,hab]

theorem distinct_twin {a b : Nat} {P : W} (h : top P ≠ a) (hab : a ≠ b) :
    rank (put b (put b (put a P))) = rank (put 2 (put 1 (f P)))+1 := by
  rw [rank_put];simp [f,h,hab,bump]

end Runs82

namespace Runs82

open W

def One (T : W) : Prop :=
  rank T = rank (put 1 T) ∧ rank T ≠ rank (bump T)

def Two (T : W) : Prop :=
  rank T ≠ rank (put 1 T) ∧
  rank (put 1 T) = rank (put 2 T) ∧
  rank (put 1 T) ≠ rank (put 1 (put 1 T))

def Long (T : W) (a : Nat) : Prop :=
  top T + 1 = a ∧ rank T ≠ rank (put 1 T) ∧
  rank (put a T) ≠ rank (put 1 (put a T))

inductive Edge (T : W) : W → Prop
| one (h : One T) : Edge T (bump T)
| two (h : Two T) : Edge T (put 1 (put 1 T))
| three (h : Long T 2) : Edge T (put 1 (put 2 T))
| four (h : Long T 3) : Edge T (put 1 (put 3 T))

theorem one_shape {a : Nat} {T : W} (h : One (put a T)) :
    top T = a ∨ top T = a+1 := by
  by_cases h1 : top T = a
  · exact Or.inl h1
  by_cases h2 : top T = a+1
  · exact Or.inr h2
  exact False.elim (h.2 (except h1 h2))

theorem two_tail {T : W} (ht : top T ≠ 1) (h : Two T) :
    top (f T) = 1 ∨ top (f T) = 2 := by
  have ht2 := h.2.2
  rw [diff ht,different_two ht] at ht2
  by_cases h1 : top (f T) = 1
  · exact Or.inl h1
  by_cases h2 : top (f T) = 2
  · exact Or.inr h2
  exact False.elim (ht2 (congrArg (· + 1) (except h1 h2)))

theorem single_track {T : W} (ht : top T ≠ 1) (hm : top (f T) = 1) (h : Two T) :
    rank (put 1 (put 1 T)) = rank (put 1 (put 1 (put 1 T))) ∧
    rank (put 2 (put 1 T)) = rank (put 1 (put 2 (put 1 T))) := by
  have hd : rank (f T) ≠ rank (put 1 (f T)) := by
    cases T with
    | atom a =>
      rw [rank_put, f, rank_atom]
      omega
    | put a X =>
      have hn := h.1
      rw [diff ht,rank_put] at hn
      omega
  constructor
  · rw [different_two ht,different_three ht]
    have h2 : top (f T) ≠ 2 := by omega
    have h3 : top (f T) ≠ 3 := by omega
    rw [except h2 h3]
  · have hsp := spacing hm hd
    rw [distinct_pair ht (show (1:Nat) ≠ 2 by decide),rank_put 1 (put 2 (put 1 T))]
    simpa [f,ht] using hsp

theorem double_track {T : W} (ht : top T ≠ 1) (hm : top (f T) = 2) (h : Two T) :
    ¬One (put 1 (put 1 T)) ∧ ¬Two (put 1 (put 1 T)) := by
  have hn := h.2.2
  rw [diff ht,different_two ht] at hn
  have h13 := except (a:=1) (b:=3) (P:=f T) (by omega) (by omega)
  have h34 := except (a:=3) (b:=4) (P:=f T) (by omega) (by omega)
  constructor
  · intro ho
    have h1 := ho.1
    rw [different_two ht,different_three ht] at h1
    omega
  · intro hh
    apply hh.2.2
    rw [different_three ht, rank_put 1 (put 1 (put 1 (put 1 T)))]
    simpa [f,ht,bump] using h34


theorem long_after {T : W} {a : Nat} (ha : a ≠ 1) (h : Long T a) :
    ¬Two (put 1 (put a T)) ∧ ¬Long (put 1 (put a T)) 2 := by
  have hat := h.1
  have hx : top T ≠ a := by omega
  have he : f (put a T) = put 1 (f T) := by rw [f,if_neg hx]
  have hp : top (put a T) ≠ 1 := ha
  constructor
  · intro hh
    apply hh.2.2
    rw [different_two hp, different_three hp, he, except (a:=2) (b:=3)
        (P:=put 1 (f T)) (by simp) (by simp)]
  · intro hh
    have hc := h.2.2
    rw [diff hx,distinct_pair hx ha] at hc
    have hs := spacing (a:=1) (P:=put 1 (f T)) rfl
        (show rank (put 1 (f T)) ≠ rank (put 1 (put 1 (f T))) by omega)
    apply hh.2.2
    have ht : top (put 1 (put a T)) ≠ 2 := by simp
    rw [diff ht, distinct_pair ht (by decide : (2:Nat) ≠ 1)]
    simpa [f,hx,ha] using hs

theorem long_three_bar {T : W}
    (h : Long T 2) (ho : One (put 1 (put 2 T))) (hh : Two (put 2 (put 2 T))) :
    ¬Long (put 1 (put 1 (put 2 (put 2 T)))) 2 := by
  have ht := h.1
  have ht2 : top T ≠ 2 := by omega
  have hj : top (put 2 (put 2 T)) ≠ 1 := by simp
  have hs := ho.1
  rw [distinct_pair ht2 (by decide : (2:Nat) ≠ 1),
      distinct_twin ht2 (by decide : (2:Nat) ≠ 1)] at hs
  have hy : rank (put 2 (put 2 T)) ≠ rank (put 2 (put 2 (put 2 T))) := by
    rw [← hh.2.1]
    exact hh.1
  rw [different_two ht2,different_three ht2] at hy
  have hf : f (put 2 (put 2 T)) = put 2 (f T) := by simp [f,ht2,bump]
  have hv := hh.2.2
  rw [diff hj,different_two hj,hf] at hv
  have hm : top (f T) = 2 := by
    by_cases hm : top (f T) = 2
    · exact hm
    have hm1 : top (f T) ≠ 1 := by
      intro hm1
      exact hy (congrArg (·+1) (except (by omega : top (f T) ≠ 2) (by omega)))
    rw [distinct_pair hm (by decide : (2:Nat) ≠ 1),different_two hm] at hv
    rw [distinct_pair hm1 (by decide : (1:Nat) ≠ 2),different_two hm1] at hs
    omega
  intro hu
  have htop : top (put 1 (put 1 (put 2 (put 2 T)))) ≠ 2 := by simp
  apply hu.2.2
  rw [diff htop,distinct_pair htop (by decide : (2:Nat) ≠ 1)]
  have hgg : f (put 1 (put 1 (put 2 (put 2 T)))) = put 2 (put 2 (f T)) := by
    rw [f,top_put,if_pos rfl,f,if_neg hj,hf];rfl
  rw [hgg]
  have h21 : top (put 2 (put 2 (f T))) ≠ 1 := by simp
  rw [diff h21,different_two h21]
  have hhg : top (f (put 2 (put 2 (f T)))) ≥ 3 := by
    rw [f,top_put,if_pos rfl,f,if_pos hm,top_bump,top_bump]
    have hp : 0 < top (f (f T)) := by
      cases f T with
      | atom _ => simp [f,top]
      | put a X => rw [f];split <;> simp
    omega
  rw [except (P:=f (put 2 (put 2 (f T)))) (a:=1) (b:=2) (by omega) (by omega)]

end Runs82

namespace Runs82
open W

inductive Walk : W → Nat → Prop
| nil (T : W) : Walk T 0
| step {T U : W} {n : Nat} (e : Edge T U) (w : Walk U n) : Walk T (n+1)

def Cap (T : W) (m : Nat) : Prop := ∀ n, Walk T n → n ≤ m

theorem four_stop {T : W} (h : Long T 3) : Cap (put 1 (put 3 T)) 0 := by
  obtain ⟨h2,h3⟩ := long_after (by decide) h
  intro n w
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | one a => have := one_shape a; simp at this
    | two a => contradiction
    | three a => contradiction
    | four a => have := a.1; simp at this

theorem single_stop {T : W} (ht : top T ≠ 1) (hm : top (f T) = 1)
    (h : Two T) : Cap (put 1 (put 1 T)) 1 := by
  obtain ⟨h1,h2⟩ := single_track ht hm h
  intro n w
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | two a => exact False.elim (a.1 h1)
    | three a => exact False.elim (a.2.1 h1)
    | four a => exact False.elim (a.2.1 h1)
    | one _ =>
      change Walk (put 2 (put 1 T)) _ at w
      cases w with
      | nil => omega
      | step e' w' =>
        cases e' with
        | one b => have := one_shape b; simp at this
        | two b => exact False.elim (b.1 h2)
        | three b => exact False.elim (b.2.1 h2)
        | four b => exact False.elim (b.2.1 h2)

theorem single_free {T : W} (ht : top T ≠ 1) (hm : top (f T) = 1)
    (h : ¬One T) : Cap T 2 := by
  intro n w
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | one a => contradiction
    | two a => have := single_stop ht hm a _ w; omega
    | three a => have := a.1; omega
    | four a => have := four_stop a _ w; omega

theorem from_one_tail {T : W} (ht : top T = 1)
    (h : Two T) : Cap (put 1 (put 1 T)) 3 := by
  have hc := spacing ht h.1
  intro n w
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | one a =>
      have hlo : ¬One (put 2 (put 1 T)) := fun o => by
        have := one_shape o; simp at this
      have hs : top (f (put 2 (put 1 T))) = 1 := by simp [f]
      have := single_free (by simp : top (put 2 (put 1 T)) ≠ 1) hs hlo _ w
      omega
    | two a => exact False.elim (a.1 hc)
    | three a => exact False.elim (a.2.1 hc)
    | four a => exact False.elim (a.2.1 hc)


theorem three_bound {T : W} (h : Long T 2) : Cap (put 1 (put 2 T)) 4 := by
  obtain ⟨h2,h3⟩ := long_after (by decide) h
  intro n w
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | two a => contradiction
    | three a => contradiction
    | four a => have := a.1; simp at this
    | one u =>
      change Walk (put 2 (put 2 T)) _ at w
      cases w with
      | nil => omega
      | step e' w' =>
        cases e' with
        | one _ =>
          have hlo : ¬One (put 3 (put 2 T)) := fun o => by
            have := one_shape o; simp at this
          have hs : top (f (put 3 (put 2 T))) = 1 := by simp [f]
          have := single_free (by simp : top (put 3 (put 2 T)) ≠ 1) hs hlo _ w'
          omega
        | two v =>
          have hx := h.1
          have hm : top (f (put 2 (put 2 T))) = 2 := by
            simp [f, show top T ≠ 2 by omega]
          obtain ⟨ha,hb⟩ := double_track (by simp) hm v
          have hc := long_three_bar h u v
          cases w' with
          | nil => omega
          | step e'' w'' =>
            cases e'' with
            | one _ => contradiction
            | two _ => contradiction
            | three _ => contradiction
            | four a => have := a.1; simp at this
        | three a => have := a.1; simp at this
        | four a => have := four_stop a _ w'; omega

theorem two_bound {T : W} (h : Two T) : Cap (put 1 (put 1 T)) 5 := by
  intro n w
  by_cases ht : top T = 1
  · have := from_one_tail ht h _ w; omega
  rcases two_tail ht h with hm | hm
  · have := single_stop ht hm h _ w; omega
  obtain ⟨ha,hb⟩ := double_track ht hm h
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | one _ => contradiction
    | two _ => contradiction
    | three a => have := three_bound a _ w; omega
    | four a => have := a.1; simp at this

theorem double_one {T : W} (h : One T) (hh : One (bump T)) :
    Cap (bump (bump T)) 2 := by
  obtain ⟨a,Q,rfl,ht⟩ := bump_spike h.2
  have hq := one_shape (a:=a+1) (T:=Q) hh
  have hx : top Q ≠ a+1+1 := by omega
  have hlo : ¬One (put (a+1+1) Q) := fun o => by
    have := one_shape o; omega
  have hs : top (f (put (a+1+1) Q)) = 1 := by simp [f,hx]
  exact single_free (by simp : top (put (a+1+1) Q) ≠ 1) hs hlo

theorem seven (T : W) : Cap T 7 := by
  intro n w
  cases w with
  | nil => omega
  | step e w =>
    cases e with
    | two a => have := two_bound a _ w; omega
    | three a => have := three_bound a _ w; omega
    | four a => have := four_stop a _ w; omega
    | one h =>
      cases w with
      | nil => omega
      | step e' w' =>
        cases e' with
        | one a => have := double_one h a _ w'; omega
        | two a => have := two_bound a _ w'; omega
        | three a => have := three_bound a _ w'; omega
        | four a => have := four_stop a _ w'; omega

end Runs82

namespace Runs82
open W

/- For words of length >1 store W = first encoding and z = final raw symbol. -/
def cost (P : W) : Int := ((rank P : Nat) : Int)+1

def goodTail : W → Prop
| atom _ => True
| put d P => top P < d

def done (P : W) (z : Int) : Prop := z = cost P ∧ goodTail P

def update (P : W) (z : Int) : W :=
  if z = cost P then bump P else put 1 P

inductive Ends : W → Int → Prop
| now {P z} (h : done P z) : Ends P z
| later {P z} (h : Ends (update P z) (cost P)) : Ends P z

def Bad (P : W) (z : Int) : Prop := ¬Ends P z
def Move (P : W) : Prop := ∃ z, Bad P z ∧ z ≠ cost P
def Hold (P : W) : Prop := Bad P (cost P)

theorem cost_put (d : Nat) (P : W) : cost (put d P) = (rank (f (put d P)) : Int)+2 := by
  rw [cost,rank_put]
  omega

theorem bad_next {P z} (h : Bad P z) : Bad (update P z) (cost P) :=
  fun w => h (Ends.later w)

theorem move_next {P} (h : Move P) : Bad (put 1 P) (cost P) := by
  obtain ⟨z,hz,hn⟩ := h
  simpa [update,hn] using bad_next hz

theorem hold_next {P} (h : Hold P) : Bad (bump P) (cost P) := by
  simpa [update] using bad_next h

theorem hold_le {d P} (h : Hold (put d P)) : d ≤ top P := by
  by_cases he : top P < d
  · exact False.elim (h (Ends.now ⟨rfl,he⟩))
  · omega

theorem cost_except {P : W} {a b : Nat} (ha : top P ≠ a) (hb : top P ≠ b) :
    cost (put a P) = cost (put b P) := by rw [cost,cost,except ha hb]

theorem hold_reach {P : W} {a : Nat} (ha : a < top P)
    (h : Hold (put a P)) :
    Bad (put (top P) P) (cost (put a P)) := by
  suffices aux : ∀ l b : Nat, a+l=b → b ≤ top P →
      Bad (put b P) (cost (put a P)) by
    exact aux (top P-a) (top P) (by omega) (by omega)
  intro l
  induction l with
  | zero =>
    intro b hb _
    rw [show b=a by omega]; exact h
  | succ l ih =>
    intro b hb hu
    have h1 := ih (a+l) rfl (by omega)
    have hh : cost (put a P) = cost (put (a+l) P) := cost_except (by omega) (by omega)
    rw [hh] at h1 ⊢
    rw [show b=a+l+1 by omega]
    exact hold_next h1

theorem hold_equal {P : W} (h : Hold (put (top P) P)) :
    Move (put (top P+1) P) ∧ cost (put (top P) P) ≠ cost (put (top P+1) P) := by
  have hn : Bad (put (top P+1) P) (cost (put (top P) P)) := hold_next h
  have hm : cost (put (top P) P) ≠ cost (put (top P+1) P) :=
    fun e => hn (Ends.now ⟨e,by change top P < top P+1;omega⟩)
  exact ⟨⟨_,hn,hm⟩,hm⟩

theorem hold_less {P : W} {a : Nat} (ha : a < top P) (h : Hold (put a P)) :
    Move (put (top P) P) ∧ cost (put a P) ≠ cost (put (top P) P) := by
  have hr := hold_reach ha h
  have hn : cost (put a P) ≠ cost (put (top P) P) := by
    intro e
    rw [e] at hr
    have := (hold_equal hr).2
    exact this (e.symm.trans (cost_except (by omega) (by omega)))
  exact ⟨⟨_,hr,hn⟩,hn⟩


def Active (T : W) : Prop := ∃ d P, 2 ≤ d ∧ Move (put d P) ∧ f (put d P) = T

theorem hold_activates {P} (h : Hold (put 1 P)) : ∃ T, Active T := by
  have hh := hold_le h
  by_cases he : top P = 1
  · rw [← he] at h
    exact ⟨_,top P+1,P,by omega,(hold_equal h).1,rfl⟩
  · exact ⟨_,top P,P,by omega,(hold_less (by omega) h).1,rfl⟩

theorem move_activates {P} (h : Move P) : ∃ T, Active T := by
  apply Classical.byContradiction
  intro no
  have lift : ∀ V, Move V → Move (put 1 V) ∧ cost V ≠ cost (put 1 V) := by
    intro V hv
    have he := move_next hv
    have hn : cost V ≠ cost (put 1 V) := by
      intro e
      rw [e] at he
      exact no (hold_activates he)
    exact ⟨⟨_,he,hn⟩,hn⟩
  have h1 := (lift _ h).1
  have h2 := lift _ h1
  have h3 := lift _ h2.1
  have h4 := lift _ h3.1
  have ha := h2.2
  have hb := h4.2
  rw [cost_put,cost_put 1 (put 1 P)] at ha
  rw [cost_put,cost_put 1 (put 1 (put 1 (put 1 P)))] at hb
  have he (V : W) : f (put 1 (put 1 V)) = bump (f (put 1 V)) := by
    rw [f,top_put,if_pos rfl]
  rw [he] at ha
  rw [he,he,he,he,he] at hb
  have := bump_spacing (P:=f (put 1 P)) (by omega)
  omega

theorem initial_active {P z} (h : Bad P z) : ∃ T, Active T := by
  by_cases hz : z = cost P
  · rw [hz] at h
    cases P with
    | atom d => exact False.elim (h (Ends.now ⟨rfl,True.intro⟩))
    | put d P =>
      have hl := hold_le h
      by_cases hd : d=top P
      · rw [hd] at h
        exact move_activates (hold_equal h).1
      · exact move_activates (hold_less (by omega) h).1
  · exact move_activates ⟨z,h,hz⟩

end Runs82

namespace Runs82
open W

theorem decide_step {P} (h : Move P) :
    (cost P = cost (put 1 P) ∧ Hold (put 1 P)) ∨
    (cost P ≠ cost (put 1 P) ∧ Move (put 1 P)) := by
  have hh := move_next h
  by_cases he : cost P = cost (put 1 P)
  · rw [he] at hh; exact Or.inl ⟨he,hh⟩
  · exact Or.inr ⟨he,_,hh,he⟩

theorem same_end {P} (ht : top P = 1) (h : Hold (put 1 P)) :
    Active (put 1 (f P)) ∧ cost (put 1 P) ≠ (rank (put 1 (f P)) : Int)+2 := by
  have hx : Move (put 2 P) ∧ cost (put 1 P) ≠ cost (put 2 P) := by
    have hr : Hold (put (top P) P) := by rw [ht];exact h
    have hs := hold_equal hr
    rw [ht] at hs
    exact hs
  have hy : f (put 2 P) = put 1 (f P) := by simp [f,ht]
  refine ⟨⟨2,P,by decide,hx.1,hy⟩,?_⟩
  have := hx.2
  rw [cost_put 2 P,hy] at this
  exact this

theorem epoch {T : W} (e : Active T) : ∃ U, Edge T U ∧ Active U := by
  obtain ⟨d,P,hd,h0,rfl⟩ := e
  let V := put d P
  let T := f V
  let A := put 1 V
  let B := put 1 A
  let C := put 1 B
  let D := put 1 C
  have ht : top V = d := rfl
  have h0 : Move V := h0
  change ∃ U, Edge T U ∧ Active U
  have fv : cost V = (rank T : Int)+2 := cost_put d P
  have fa : f A = put 1 T := by
    change f (put 1 V) = put 1 (f V)
    rw [f,if_neg (by omega)]
  have fb : f B = put 2 T := by
    change f (put 1 A) = put 2 T
    rw [f,if_pos (show top A = 1 from rfl),fa];rfl
  have fc : f C = put 3 T := by
    change f (put 1 B) = put 3 T
    rw [f,if_pos (show top B = 1 from rfl),fb];rfl
  have fd : f D = put 4 T := by
    change f (put 1 C) = put 4 T
    rw [f,if_pos (show top C = 1 from rfl),fc];rfl
  have ga : cost A = (rank (put 1 T) : Int)+2 := by rw [← fa];exact cost_put _ _
  have gb : cost B = (rank (put 2 T) : Int)+2 := by rw [← fb];exact cost_put _ _
  have gc : cost C = (rank (put 3 T) : Int)+2 := by rw [← fc];exact cost_put _ _
  have gd : cost D = (rank (put 4 T) : Int)+2 := by rw [← fd];exact cost_put _ _
  rcases decide_step h0 with ⟨hva,hA⟩ | ⟨hva,hA⟩
  · obtain ⟨hu,hc⟩ := hold_less (P:=V) (a:=1) (by dsimp only [D,C,B,A,T,V] at *;omega) hA
    have fx : f (put (top V) V) = bump T := by rw [f,if_pos rfl]
    have hx := cost_put (top V) V
    rw [fx] at hx
    exact ⟨_,Edge.one ⟨by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega⟩,_,_,by dsimp only [D,C,B,A,T,V] at *;omega,hu,fx⟩
  · change Move A at hA
    rcases decide_step hA with ⟨hab,hB⟩ | ⟨hab,hB⟩
    · obtain ⟨hu,hc⟩ := same_end (P:=A) rfl hB
      rw [fa] at hu hc
      exact ⟨_,Edge.two ⟨by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega⟩,hu⟩
    · change Move B at hB
      by_cases h1 : top T = 1
      · have hh := except (a:=2) (b:=3) (P:=T) (by dsimp only [D,C,B,A,T,V] at *;omega) (by dsimp only [D,C,B,A,T,V] at *;omega)
        have hC := move_next hB
        rw [show cost B = cost (put 1 B) by dsimp only [D,C,B,A,T,V] at *;omega] at hC
        obtain ⟨hu,hc⟩ := same_end (P:=B) rfl hC
        rw [fb] at hu hc
        exact ⟨_,Edge.three ⟨by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega⟩,hu⟩
      · have h2 : top T = 2 := by
          by_cases ht2 : top T = 2
          · exact ht2
          have := except h1 ht2
          dsimp only [D,C,B,A,T,V] at *;omega
        have hh := except (a:=1) (b:=3) (P:=T) (by dsimp only [D,C,B,A,T,V] at *;omega) (by dsimp only [D,C,B,A,T,V] at *;omega)
        have hC : Move C := ⟨_,move_next hB,by dsimp only [D,C,B,A,T,V] at *;omega⟩
        have hg := except (a:=3) (b:=4) (P:=T) (by dsimp only [D,C,B,A,T,V] at *;omega) (by dsimp only [D,C,B,A,T,V] at *;omega)
        have hD := move_next hC
        rw [show cost C = cost (put 1 C) by dsimp only [D,C,B,A,T,V] at *;omega] at hD
        obtain ⟨hu,hc⟩ := same_end (P:=C) rfl hD
        rw [fc] at hu hc
        exact ⟨_,Edge.four ⟨by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega,by dsimp only [D,C,B,A,T,V] at *;omega⟩,hu⟩


theorem active_walk {T : W} (h : Active T) (n : Nat) : Walk T n := by
  induction n generalizing T with
  | zero => exact Walk.nil _
  | succ n ih =>
    obtain ⟨U,e,ha⟩ := epoch h
    exact Walk.step e (ih ha)

theorem terminates (P : W) (z : Int) : Ends P z := by
  apply Classical.byContradiction
  intro h
  obtain ⟨T,e⟩ := initial_active (P:=P) (z:=z) h
  have := seven T 8 (active_walk e 8)
  omega

end Runs82

namespace Runs82

open W OMA.S_oeis_a392406

def upLast : List Nat → List Nat
| [] => []
| [a] => [a+1]
| a::b::xs => a :: upLast (b::xs)

theorem up_cons {l : List Nat} (h : l ≠ []) (x : Nat) : upLast (x::l) = x :: upLast l := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem up_end (l : List Nat) (x : Nat) : upLast (l ++ [x]) = l ++ [x+1] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,List.cons_append,up_cons (by simp),ih]

theorem aux_nz {α : Type} [DecidableEq α] (s : List α) (z : α) (d : Nat) :
    runLengthsAux s z d ≠ [] := by
  induction s generalizing z d with
  | nil => simp [runLengthsAux]
  | cons a s ih =>
    rw [runLengthsAux]
    split
    · apply ih
    · simp

theorem aux_end {α : Type} [DecidableEq α] (s : List α) (c z x : α) (d : Nat) :
    runLengthsAux ((s ++ [z]) ++ [x]) c d =
       if x = z then upLast (runLengthsAux (s ++ [z]) c d)
       else runLengthsAux (s ++ [z]) c d ++ [1] := by
  induction s generalizing c d with
  | nil =>
    by_cases hz : z = c
    · subst z;by_cases hx : x = c <;> simp [runLengthsAux,hx,upLast]
    · by_cases hx : x = z <;> simp [runLengthsAux,hz,hx,upLast]
  | cons a s ih =>
    simp only [List.cons_append,runLengthsAux]
    by_cases ha : a = c
    · simp only [if_pos ha];exact ih _ _
    · simp only [if_neg ha]
      rw [ih]
      by_cases hx : x = z
      · rw [if_pos hx,if_pos hx,up_cons (aux_nz _ _ _)]
      · rw [if_neg hx,if_neg hx,List.cons_append]

theorem append_run {α : Type} [DecidableEq α] (s : List α) (z x : α) :
    runLengths ((s ++ [z]) ++ [x]) =
       if x = z then upLast (runLengths (s ++ [z]))
       else runLengths (s ++ [z]) ++ [1] := by
  cases s with
  | nil => by_cases hx : x = z <;> simp [runLengths,runLengthsAux,hx,upLast]
  | cons a s =>
    simp only [List.cons_append,runLengths]
    exact aux_end _ _ _ _ _

def elems : W → List Nat
| atom a => [a]
| put a P => elems P ++ [a]

theorem up_elems (P : W) : upLast (elems P) = elems (bump P) := by
  cases P with
  | atom => rfl
  | put a P => exact up_end (elems P) a

theorem enc (P : W) : runLengths (elems P) = elems (f P) := by
  induction P with
  | atom => rfl
  | put a P ih =>
    have hs : ∃ s, elems P = s ++ [top P] := by
      cases P with
      | atom => exact ⟨[],rfl⟩
      | put _ Q => exact ⟨elems Q,rfl⟩
    obtain ⟨s,hs⟩ := hs
    rw [elems,hs,append_run,← hs,ih,f]
    by_cases h : top P = a
    · rw [if_pos h,if_pos h.symm,up_elems]
    · rw [if_neg h,if_neg (Ne.symm h)]
      rfl


theorem width (P : W) : (elems P).length = len P ∧ 0 < len P := by
  induction P with
  | atom => simp [elems,len]
  | put a P ih => simp [elems,len,ih.1]

theorem fuel_ok (m : Nat) (P : W) (h : len P + len (f P) ≤ m) :
    compressedResistanceAux m (elems P) = rank P := by
  induction m generalizing P with
  | zero => have := (width P).2;omega
  | succ m ih =>
    cases P with
    | atom a => simp [compressedResistanceAux,elems]
    | put a P =>
      have hp := two_short P a
      have hw := width (put a P)
      have h1 := (width P).2
      have hl : ¬ (elems (put a P)).length ≤ 1 := by rw [hw.1,len];omega
      rw [compressedResistanceAux,if_neg hl,enc,ih _ (by omega),rank_put]
      omega

theorem exact_rank (P : W) : compressedResistance (elems P) = rank P := by
  unfold compressedResistance
  apply fuel_ok
  have := (short P).1
  have := (width P).1
  omega

theorem get_last {α : Type} (pre : List α) (a d : α) :
    (pre ++ [a]).getD pre.length d = a := by
  induction pre with
  | nil => rfl
  | cons x pre ih => rw [List.length_cons,List.cons_append,List.getD_cons_succ,ih]

theorem get_prev {α : Type} (pre : List α) (a b d : α) :
    ((pre ++ [a]) ++ [b]).getD pre.length d = a := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    rw [List.length_cons,List.cons_append,List.cons_append,List.getD_cons_succ,ih]

theorem terminal_shape {P : W} (h : goodTail P) : TerminalRunShape (elems P) := by
  cases P with
  | atom _ => exact Or.inl rfl
  | put a P =>
    have hp : top P < a := h
    obtain ⟨s,hs⟩ : ∃ s, elems P = s ++ [top P] := by
      cases P with
      | atom => exact ⟨[],rfl⟩
      | put _ Q => exact ⟨elems Q,rfl⟩
    rw [elems,hs]
    refine Or.inr ⟨?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil];omega
    · rw [show ((s++[top P])++[a]).length-2=s.length by simp,
          show ((s++[top P])++[a]).length-1=(s++[top P]).length by simp,
          get_prev,get_last]
      exact hp

theorem extension {s : List Int} {z : Int} {P : W} (hn : 1 ≤ s.length)
    (he : runLengths (s ++ [z]) = elems P) :
    extendOnce (s ++ [z]) = (s ++ [z]) ++ [cost P] := by
  have hl : ¬ (s++[z]).length ≤ 1 := by
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  rw [extendOnce,runsResistance,if_neg hl,he,exact_rank]
  have hw : ((1+rank P:Nat):Int) = cost P := by rw [cost];omega
  rw [hw]


theorem append_shape {s : List Int} {z : Int} {P : W}
    (he : runLengths (s ++ [z]) = elems P) :
    runLengths ((s ++ [z]) ++ [cost P]) = elems (update P z) := by
  rw [append_run,he,update]
  by_cases h : z=cost P
  · rw [if_pos h,if_pos h.symm,up_elems]
  · rw [if_neg h,if_neg (Ne.symm h)]
    rfl

theorem criterion {s : List Int} {z : Int} {P : W} (hn : 1 ≤ s.length)
    (he : runLengths (s ++ [z]) = elems P) (h : done P z) :
    StoppingCriterion ((s ++ [z]) ++ [cost P]) := by
  refine ⟨?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil];omega
  · rw [show ((s++[z])++[cost P]).length-2=s.length by simp,
        show ((s++[z])++[cost P]).length-1=(s++[z]).length by simp,
        get_last,get_prev]
    exact h.1.symm
  · rw [List.dropLast_concat,he]
    exact terminal_shape h.2

theorem realize {P : W} {z : Int} (h : Ends P z) (s : List Int) (hn : 1 ≤ s.length)
    (he : runLengths (s ++ [z]) = elems P) :
    ∃ k : Nat, StoppingCriterion (Nat.iterate extendOnce k (s ++ [z])) := by
  induction h generalizing s with
  | @now P z h =>
    exact ⟨1, by
      change StoppingCriterion (extendOnce (s++[z]))
      rw [extension hn he]
      exact criterion hn he h⟩
  | @later P z h ih =>
    have hs : 1 ≤ (s++[z]).length := by
      simp only [List.length_append,List.length_cons,List.length_nil];omega
    obtain ⟨k,hk⟩ := ih _ hs (append_shape he)
    refine ⟨k+1, ?_⟩
    change StoppingCriterion (Nat.iterate extendOnce k (extendOnce (s++[z])))
    rw [extension hn he]
    exact hk

theorem represent (xs : List Nat) (h : xs ≠ []) : ∃ P, elems P = xs := by
  have aux : ∀ (u : List Nat) (a : Nat), ∃ P, elems P = (a::u).reverse := by
    intro u
    induction u with
    | nil => exact fun a => ⟨atom a,rfl⟩
    | cons b u ih =>
      intro a
      obtain ⟨P,hP⟩ := ih b
      exact ⟨put a P,by rw [elems,hP,← List.reverse_cons]⟩
  cases hxs : xs.reverse with
  | nil => exact False.elim (h (List.reverse_eq_nil_iff.mp hxs))
  | cons a u =>
    obtain ⟨P,hP⟩ := aux u a
    rw [← hxs,List.reverse_reverse] at hP
    exact ⟨P,hP⟩

theorem all_seeds : ∀ seed : List Int, 1 ≤ seed.length →
    ∃ k : Nat, StoppingCriterion (Nat.iterate extendOnce k seed) := by
  intro seed hn
  let z := (runsResistance seed : Int)
  have he : runLengths (seed++[z]) ≠ [] := by
    cases seed with
    | nil => exact aux_nz [] z 1
    | cons a s => exact aux_nz (s++[z]) a 1
  obtain ⟨P,hP⟩ := represent _ he
  obtain ⟨k,hk⟩ := realize (terminates P z) seed hn hP.symm
  exact ⟨k+1,hk⟩

end Runs82

theorem OMA.solution : type_of% @OMA.S_oeis_a392406.main := by
  exact Runs82.all_seeds
