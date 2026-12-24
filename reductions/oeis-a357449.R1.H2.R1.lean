import OMAReductions.R_oeis_a357449_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A357449
Use @perturbedmuffin's injectivity result. Separate global avoidance
in the old text from matches ending strictly beyond that text.
-/
namespace OMA.R_oeis_a357449_R1_H2_R1
open OMA.S_oeis_a357449 OMA.R_oeis_a357449_R1 Finset

def H1 : Prop := ∀ m : ℕ, 20 < m → ∀ K : ℕ, ∃ n > K,
    (pre n).foldr max 0 < a n ∧
    ¬ (bin (m+a n)).IsInfix ((pre n).flatMap bin)

def H2 : Prop := ∀ m : ℕ, 20 < m → ∃ K : ℕ, ∀ n > K,
    (pre n).foldr max 0 < a n →
    ∀ s b t : List ℕ, bin (a n) = b ++ t → b ≠ [] →
      s ++ bin (m+a n) = (pre n).flatMap bin ++ b →
      (bin (m+a n)).IsInfix (((pre n).flatMap bin).drop (((pre n).flatMap bin).length / 2))

lemma maximum (l : List ℕ) (x : ℕ) :
    (l ++ [x]).foldr max 0 = max (l.foldr max 0) x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,max_assoc]

lemma prior {l w y : List ℕ}
    (avoid : ∀ s b t : List ℕ, y = b ++ t → b ≠ [] → s ++ w = l ++ b →
      w.IsInfix (l.drop (l.length / 2)))
    (occ : w.IsInfix (l++y)) : w.IsInfix l := by
  obtain ⟨s,t,e⟩ := occ
  rcases List.append_eq_append_iff.mp e with ⟨b,h,_⟩ | ⟨b,h,u⟩
  · exact ⟨s,b,h.symm⟩
  by_cases z : b = []
  · subst b
    exact ⟨s,[],by simpa using h⟩
  exact (avoid s b t u z h).trans (List.drop_suffix _ _).isInfix

theorem main : H1 → H2 → OMA.R_oeis_a357449_R1.H2 := by
  intro fresh localTest m hm
  by_contra miss
  have first (x : ℕ) : ∃ t, (∃ i, a (i+1) = x) → a (t+1) = x := by
    by_cases hx : ∃ i, a (i+1) = x
    · exact ⟨hx.choose,fun _ => hx.choose_spec⟩
    exact ⟨0,fun e => (hx e).elim⟩
  choose t ht using first
  obtain ⟨K,hK⟩ := localTest m hm
  obtain ⟨n,hn,recN,old⟩ := fresh m hm (max K ((range (m+1)).sup t))
  have missing (j : ℕ) : m ∉ pre j := by
    induction j with
    | zero => simp [pre]
    | succ j ih =>
      rw [pre,List.mem_append,List.mem_singleton]
      rintro (e|e)
      · exact ih e
      change m = a j at e
      cases j with
      | zero => simp [a,pre,OMA.S_oeis_a357449.next] at e;omega
      | succ j => exact miss ⟨j,e.symm⟩
  have avail : ¬ (bin (m+(pre (n+1)).foldr max 0)).IsInfix
      ((pre (n+1)).flatMap bin) := by
    have e : pre (n+1) = pre n ++ [a n] := rfl
    rw [e,maximum,max_eq_right recN.le,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact fun hit => old (prior (hK n (by omega) recN) hit)
  have small : a (n+1) ≤ m := by
    unfold a OMA.S_oeis_a357449.next
    rw [if_neg (pre_ne_nil n)]
    exact Nat.sInf_le ⟨by omega,missing _,avail⟩
  have early : t (a (n+1)) < n :=
    lt_of_le_of_lt (le_sup (f := t) (mem_range.mpr (by omega : a (n+1) < m+1)))
      (lt_of_le_of_lt (le_max_right _ _) hn)
  exact a_ne_of_lt early (ht _ ⟨n,rfl⟩)

end OMA.R_oeis_a357449_R1_H2_R1
