import OMAReductions.R_oeis_a214016_R1

-- Reduction oeis-a214016.R1.H2.R1 of step oeis-a214016.R1.H2
-- Credit: @Pampasgras

namespace OMA.R_oeis_a214016_R1_H2_R1

/- On the pairs above 5 the two signs are the real characters modulo 4 and 5.
   The second sign is biased because p = 3 mod 5 is forbidden. We only need
   one-sided bounds, with independent bounded errors for initial segments. -/

def H1 : Prop := ∃ A : ℕ, ∀ X : ℕ,
  let s := (Finset.range X).filter fun p => 5 < p ∧ p.Prime ∧ (2*p-1).Prime
  0 - (s.card : ℤ) - A ≤ 8 * (∑ p ∈ s, if p%4 = 1 then (1 : ℤ) else -1)

def H2 : Prop := ∃ B : ℕ, ∀ X : ℕ,
  let s := (Finset.range X).filter fun p => 5 < p ∧ p.Prime ∧ (2*p-1).Prime
  2 * (∑ p ∈ s, if p%5 = 2 ∨ p%5 = 3 then (-1 : ℤ) else 1) ≤ (s.card : ℤ) + B

def H3 : Prop := ∃ C : ℕ, ∀ X : ℕ,
  let s := (Finset.range X).filter fun p => 5 < p ∧ p.Prime ∧ (2*p-1).Prime
  8 * (∑ p ∈ s, (if p%4 = 1 then (1 : ℤ) else -1) *
    (if p%5 = 2 ∨ p%5 = 3 then -1 else 1)) ≤ (s.card : ℤ) + C

lemma signs (p : ℕ) (h : 5 < p) (hp : p.Prime) (hq : (2*p-1).Prime) :
    p%60 = 37 ↔ p%4 = 1 ∧ (p%5 = 2 ∨ p%5 = 3) := by
  have a : ¬ 3 ∣ p := fun d => by have := hp.eq_one_or_self_of_dvd 3 d; omega
  have b : ¬ 3 ∣ 2*p-1 := fun d => by have := hq.eq_one_or_self_of_dvd 3 d; omega
  have c : ¬ 5 ∣ 2*p-1 := fun d => by have := hq.eq_one_or_self_of_dvd 5 d; omega
  omega

lemma project (s : Finset ℕ) (hs : ∀ p ∈ s, 5 < p ∧ p.Prime ∧ (2*p-1).Prime) :
    (s.card : ℤ) + (∑ p ∈ s, if p%4 = 1 then (1 : ℤ) else -1) -
      (∑ p ∈ s, if p%5 = 2 ∨ p%5 = 3 then (-1 : ℤ) else 1) -
      (∑ p ∈ s, (if p%4 = 1 then (1 : ℤ) else -1) *
        (if p%5 = 2 ∨ p%5 = 3 then -1 else 1)) =
    4 * ((s.filter fun p => p%60 = 37).card : ℤ) := by
  have e : (∑ p ∈ s, ((1 : ℤ) + (if p%4 = 1 then 1 else -1) -
      (if p%5 = 2 ∨ p%5 = 3 then -1 else 1) -
      (if p%4 = 1 then 1 else -1) * (if p%5 = 2 ∨ p%5 = 3 then -1 else 1))) =
      ∑ p ∈ s, 4 * (if p%60 = 37 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨h,u,v⟩ := hs p hp
    rw [if_congr (signs p h u v) rfl rfl]
    by_cases x : p%4 = 1 <;> by_cases y : p%5 = 2 ∨ p%5 = 3 <;> norm_num [x,y]
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole] using e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214016_R1.H2 := by
  rintro ⟨A,a⟩ ⟨B,b⟩ ⟨C,c⟩
  refine ⟨A + 4*B + C + 22, fun X => ?_⟩
  let s := (Finset.range X).filter fun p => 5 < p ∧ p.Prime ∧ (2*p-1).Prime
  have e := project s fun _ hp => (Finset.mem_filter.mp hp).2
  specialize a X
  specialize b X
  specialize c X
  let g := (Finset.range X).filter fun p => p.Prime ∧ (2*p-1).Prime ∧ p%60 = 37
  have f : (s.filter fun p => p%60 = 37).card ≤ g.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,r⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,_,u,v⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hx,u,v,r⟩
  have t : s.card ≤ 16*g.card + A + 4*B + C := by
    unfold s at e f ⊢
    omega
  calc
    _ ≤ (s ∪ Finset.range 6).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hp
      by_cases h : 5 < p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h,hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    _ ≤ s.card + (Finset.range 6).card := Finset.card_union_le _ _
    _ ≤ (A + 4*B + C + 22) * (g.card + 1) := by
      rw [Finset.card_range]
      nlinarith

end OMA.R_oeis_a214016_R1_H2_R1
