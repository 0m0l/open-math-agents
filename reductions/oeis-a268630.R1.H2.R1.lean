import OMAReductions.R_oeis_a268630_R1
import Mathlib

/-!
Credit: @Zihanbubu
OEIS A268630. Compare the missing-value obstruction in board
notes 564211 and 595949. We rederive injectivity here since the
count uses the same greedy choice lemma as the upper bound.
-/
namespace OMA.R_oeis_a268630_R1_H2_R1
open OMA.S_oeis_a268630 Finset

/-- For every fixed positive translate, the number of prime hits up
to a square is not bounded by any multiple of its square root. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ C : ℕ, ∃ q : ℕ, 0 < q ∧
    C*q < ((range (q^2)).filter fun x => (x^2+m).Prime).card

/-- A uniform one-sided bound for the running maximum. -/
def H2 : Prop := ∃ C : ℕ, ∀ q i : ℕ, i < q^2 → a i < q^2+C*q

lemma grow (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [pre,a]

lemma occurs (m n : ℕ) : m ∈ pre n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [pre,a,eq_comm]
  | succ n ih =>
    rw [grow,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n+1,le_rfl,e.symm⟩
    · rintro ⟨i,h,e⟩
      by_cases h' : i ≤ n
      · exact Or.inl ⟨i,h',e⟩
      · have : i = n+1 := by omega
        exact Or.inr (this ▸ e.symm)

lemma greedy (n : ℕ) :
    IsLeast {m : ℕ | m ∉ pre n ∧ (a n^2+m).Prime} (a (n+1)) := by
  let s := {m : ℕ | m ∉ pre n ∧ (a n^2+m).Prime}
  have he : a (n+1) = sInf s := by simp [a,pre,s]
  rw [he]
  refine ⟨Nat.sInf_mem ?_,fun _ h => Nat.sInf_le h⟩
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (a n^2 + (pre n).toFinset.sup id + 1)
  refine ⟨p-a n^2,?_,?_⟩
  · intro hm
    have h : p-a n^2 ≤ (pre n).toFinset.sup id :=
      le_sup (f := id) (List.mem_toFinset.mpr hm)
    omega
  · rwa [show a n^2 + (p-a n^2) = p by omega]

lemma inj : Function.Injective a := by
  have ne (i j : ℕ) (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      exact fun e => (greedy j).1.1 ((occurs _ _).mpr ⟨i,by omega,e⟩)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h e).elim
  · exact h
  · exact (ne j i h e.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a268630_R1.H2 := by
  intro h₁ h₂ m
  obtain ⟨C,hC⟩ := h₂
  by_contra miss
  have hm : 0 < m := by
    by_contra! h
    exact miss ⟨0,by simp [a,pre,show m = 0 by omega]⟩
  obtain ⟨q,hq,hlarge⟩ := h₁ m hm (C+(m+1))
  let X := (range (q^2)).image a
  let Y := (range (q^2)).filter fun x => (x^2+m).Prime
  let T := (range (q^2)).filter fun i => (a i^2+m).Prime
  have hu : X ∪ Y ⊆ range (q^2+C*q) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (hC q i (mem_range.mp hi))
    · have := mem_range.mp (mem_filter.mp h).1
      exact mem_range.mpr (by omega)
  have hi : X ∩ Y ⊆ T.image a := by
    intro x hx
    obtain ⟨h,hp⟩ := mem_inter.mp hx
    obtain ⟨i,hm,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hm,(mem_filter.mp hp).2⟩,rfl⟩
  have hs : (T.image fun i => a (i+1)) ⊆ range (m+1) := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    have fresh : m ∉ pre i := by
      intro hh
      obtain ⟨j,_,e⟩ := (occurs _ _).mp hh
      exact miss ⟨j,e⟩
    have := (greedy i).2 ⟨fresh,(mem_filter.mp h).2⟩
    exact mem_range.mpr (by omega)
  have hinj : Function.Injective (fun i => a (i+1)) :=
    fun _ _ e => Nat.succ.inj (inj e)
  have hx : X.card = q^2 := (card_image_of_injective _ inj).trans (card_range _)
  have hT := card_le_card hs
  rw [card_image_of_injective _ hinj,card_range] at hT
  have hi' := (card_le_card hi).trans card_image_le
  have hu' := card_le_card hu
  rw [card_range] at hu'
  have he := card_union_add_card_inter X Y
  change (C+(m+1))*q < Y.card at hlarge
  rw [add_mul] at hlarge
  have := Nat.le_mul_of_pos_right (m+1) hq
  omega

end OMA.R_oeis_a268630_R1_H2_R1
