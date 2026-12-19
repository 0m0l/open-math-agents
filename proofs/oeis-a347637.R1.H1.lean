import OMAReductions.R_oeis_a347637_R1
import Mathlib


namespace PebbleClosure
open OMA.S_oeis_a347637
abbrev Pair (c : Position) : Prop :=
  (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)

def pos (t : Fin 3) (i : Fin 4) : Bool := decide (i=0 ∨ i.val=t.val+1)
def sgn (x : Bool) : ℤ := if x then 1 else -1
def contrast (c : Position) (t : Fin 3) : ℤ := ∑ i, sgn (pos t i)*(c i : ℤ)
def delta (k : ℤ) (t : Fin 3) (i j : Fin 4) : ℤ :=
  sgn (pos t j)*k - sgn (pos t i)*(k+1)
abbrev zeros (x y z : ℤ) : Prop := (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)

lemma pair_iff (c : Position) : Pair c ↔ zeros (contrast c 0) (contrast c 1) (contrast c 2) := by
  simp [Pair,zeros,contrast,Fin.sum_univ_four,pos,sgn]
  omega

lemma move_contrast (k : ℕ) (c : Position) (i j : Fin 4) (ne : i≠j)
    (h : k+1≤ c i) (t : Fin 3) :
    contrast (move k c i j) t=contrast c t+delta k t i j := by
  have point (v : Fin 4) : sgn (pos t v)*(move k c i j v : ℤ) =
      sgn (pos t v)*(c v : ℤ) - (if v=i then sgn (pos t i)*(k+1 : ℕ) else 0) +
      (if v=j then sgn (pos t j)*(k:ℤ) else 0) := by
    by_cases e : v=i
    · subst v; simp [move,ne,Nat.cast_sub h,mul_sub]
    · by_cases f : v=j
      · subst v; simp [move,e,mul_add]
      · simp [move,e,f]
  simp only [contrast,point,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,delta,Nat.cast_add,Nat.cast_one]
  ring

def pack (k z : ℤ) : Fin 10 :=
  if z=0 then 0 else if z=2 then 1 else if z= -2 then 2 else
  if z=2*k then 3 else if z= -(2*k) then 4 else if z=2*k+2 then 5 else
  if z= -(2*k+2) then 6 else if z=4*k+2 then 7 else if z= -(4*k+2) then 8 else 9

def model (z : Fin 10) : ℤ := ![0,2,-2,6,-6,8,-8,14,-14,123] z

lemma zero_pack (k z : ℤ) : model (pack k z)=0 ↔ z=0 := by
  unfold pack
  split_ifs <;> simp_all [model]

def off (k : ℤ) (a b c d : Bool) : ℤ := (sgn a+sgn c)*(k+1)-(sgn b+sgn d)*k

set_option maxHeartbeats 4000000 in
lemma transfer (k : ℤ) (hk : 3≤k) (a b c d : Bool) :
    model (pack k (off k a b c d))=off 3 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [off,sgn,Bool.false_eq_true,if_false,if_true] <;> unfold pack <;>
    split_ifs <;> first | rfl | omega

def goalOffset (k : ℤ) (i j u v : Fin 4) (r : Fin 3) : ℤ :=
  off k (pos r i) (pos r j) (pos r u) (pos r v)

def twoeq (a b c x y z : ℤ) : Prop := (a=x ∧ b=y) ∨ (a=x ∧ c=z) ∨ (b=y ∧ c=z)
instance (a b c x y z : ℤ) : Decidable (twoeq a b c x y z) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma finite_avoid : ∀ (a b c : Fin 10) (p q : Fin 4), p≠q →
    ¬ zeros (model a) (model b) (model c) →
    ∃ i j : Fin 4, (i=p ∨ i=q) ∧ i≠j ∧ ∀ u v : Fin 4, u≠v →
    ¬twoeq (model a) (model b) (model c) (goalOffset 3 i j u v 0) (goalOffset 3 i j u v 1) (goalOffset 3 i j u v 2) := by
  intro a; fin_cases a <;> decide +kernel


lemma two_donors (k : ℕ) (hk : 3≤k) (c : Position) (hc : ¬Pair c)
    (p q : Fin 4) (pq : p≠q) (hp : k+1≤ c p) (hq : k+1≤ c q) :
    ∃ i j : Fin 4, i≠j ∧ k+1≤ c i ∧ ∀ u v : Fin 4, u≠v →
        k+1≤ move k c i j u → ¬Pair (move k (move k c i j) u v) := by
  let z (r : Fin 3) := pack k (contrast c r)
  have no : ¬zeros (model (z 0)) (model (z 1)) (model (z 2)) := by
    simpa only [z,zeros,zero_pack, pair_iff] using hc
  obtain ⟨i,j,who,ij,against⟩ := finite_avoid _ _ _ p q pq no
  have donor : k+1≤ c i := by rcases who with rfl|rfl <;> assumption
  refine ⟨i,j,ij,donor,?_⟩
  intro u v uv other he
  apply against u v uv
  have get (r : Fin 3) (eq : contrast (move k (move k c i j) u v) r=0) :
      model (z r)=goalOffset 3 i j u v r := by
    rw [move_contrast k _ _ _ uv other,move_contrast k _ _ _ ij donor] at eq
    have re : contrast c r = goalOffset k i j u v r := by
      dsimp [delta] at eq
      dsimp [goalOffset,off]
      linear_combination eq
    rw [show z r=pack k (goalOffset k i j u v r) by rw [←re]]
    exact transfer k (by exact_mod_cast hk) _ _ _ _
  rcases (pair_iff _).mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨get 0 h1,get 1 h2⟩
  · exact Or.inr (Or.inl ⟨get 0 h1,get 2 h2⟩)
  · exact Or.inr (Or.inr ⟨get 1 h1,get 2 h2⟩)

lemma move_bounds (k : ℕ) (c : Position) (i j v : Fin 4) :
    c v≤ move k c i j v+(k+1) ∧ move k c i j v≤ c v+k := by
  by_cases h : v=i
  · subst v; simp [move]; omega
  · by_cases e : v=j
    · subst v; simp [move,h]; omega
    · simp [move,h,e]

lemma has_mate (c : Position) (h : Pair c) (v : Fin 4) : ∃ w,w≠v ∧ c w=c v := by
  classical
  rcases h with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> fin_cases v <;>
    first | exact ⟨0,by decide,by grind⟩ | exact ⟨1,by decide,by grind⟩ |
      exact ⟨2,by decide,by grind⟩ | exact ⟨3,by decide,by grind⟩

/-- Every unpaired position of total greater than 8k+2 has a legal move
whose every legal response still leaves an unpaired position. -/
theorem structural (k : ℕ) (hk : 3≤k) (c : Position) (total : 8*k+2<∑ i,c i) (hc : ¬Pair c) :
    ∃ i j : Fin 4, i≠j ∧ k+1≤ c i ∧ ∀ u v : Fin 4, u≠v →
        k+1≤ move k c i j u → ¬Pair (move k (move k c i j) u v) := by
  classical
  obtain ⟨p,_,largest⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have maxp (i : Fin 4) : c i≤ c p := largest i (Finset.mem_univ _)
  have hp : k+1≤ c p := by
    rw [Fin.sum_univ_four] at total
    have := maxp 0;have := maxp 1;have := maxp 2;have := maxp 3
    omega
  by_cases two : ∃ q, p≠q ∧ k+1≤ c q
  · obtain ⟨q,pq,hq⟩ := two
    exact two_donors k hk c hc p q pq hp hq
  · have others (i : Fin 4) (h : i≠p) : c i≤k := by
      by_contra! bad
      exact two ⟨i,h.symm,bad⟩
    have sum : (∑ i∈Finset.univ.erase p,c i) ≤ 3*k := by
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase p,k := Finset.sum_le_sum fun i hi => others i (Finset.mem_erase.mp hi).1
        _ = 3*k := by simp
    have eq := Finset.sum_erase_add Finset.univ c (Finset.mem_univ p)
    have big : 5*k+2<c p := by omega
    obtain ⟨j,ne⟩ := exists_ne p
    refine ⟨p,j,ne.symm,hp,?_⟩
    intro u v _ _ pair
    obtain ⟨w,wp,equal⟩ := has_mate _ pair p
    have lowp := (move_bounds k c p j p).1
    have lowp' := (move_bounds k (move k c p j) u v p).1
    have hiw := (move_bounds k c p j w).2
    have hiw' := (move_bounds k (move k c p j) u v w).2
    have := others w wp
    omega

end PebbleClosure

theorem OMA.solution : OMA.R_oeis_a347637_R1.H1 := PebbleClosure.structural
