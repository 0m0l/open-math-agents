import OMAReductions.R_OeisA229969_conjecture_5b_R2

-- Reduction OeisA229969.conjecture_5b.R2.H2.R1 of step OeisA229969.conjecture_5b.R2.H2
-- Credit: @NotAnonymous33

namespace OMA.R_OeisA229969_conjecture_5b_R2_H2_R1

open scoped Classical

/-- After imposing primality on the two linear forms, at least half
the rows surviving the fourth-root sieve also survive the cube-root sieve. -/
def H1 : Prop := ∀ n : ℕ, 5004 < n →
  let rows := (({1, 2, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun t =>
    let z := n - t.1 - t.2
    t.2 ≤ z ∧ (t.1*t.2+1).Prime ∧ (t.1*z+1).Prime
  let s := fun t : ℕ × ℕ => t.2*(n - t.1 - t.2)+1
  let B := fun j : ℕ => rows.filter fun t => s t < (s t).minFac ^ j
  (B 4).card ≤ 2 * (B 3).card

/-- Upper bound for pairs of primes a ≤ b < a² on yz+1 = ab,
normalized by the sum of the two sieve counts. Only y ≤ z is counted.
Both inequalities are conjectural, tested by trial division from 5005 to 65000. -/
def H2 : Prop := ∀ n : ℕ, 5004 < n →
  let rows := (({1, 2, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun t =>
    let z := n - t.1 - t.2
    t.2 ≤ z ∧ (t.1*t.2+1).Prime ∧ (t.1*z+1).Prime
  let s := fun t : ℕ × ℕ => t.2*(n - t.1 - t.2)+1
  let B := fun j : ℕ => rows.filter fun t => s t < (s t).minFac ^ j
  let C := rows.filter fun t => ∃ a b : ℕ,
    a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧ s t = a*b
  3 * C.card < (B 3).card + (B 4).card

/-- The entire composite loss at the cube-root threshold comes from
products of two primes in a restricted range, including prime squares. -/
theorem factor_loss {s : ℕ} (hs : 1 < s) (hr : s < s.minFac ^ 3) (hc : ¬s.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧ s = a*b := by
  let a := s.minFac
  let b := s/a
  have ha : a.Prime := Nat.minFac_prime (by omega : s ≠ 1)
  have e : s = a*b := (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hc
  have hbt : b < a^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    calc a*b = s := e.symm
         _ < a^3 := hr
         _ = a*a^2 := by ring
  refine ⟨a,b,ha,?_,hab,hbt,e⟩
  have hb : 2 ≤ b := ha.two_le.trans hab
  by_contra h
  have hd : b ∣ s := ⟨a, e.trans (Nat.mul_comm _ _)⟩
  have hle : a ≤ b.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show b ≠ 1 by omega)).two_le ((Nat.minFac_dvd b).trans hd)
  exact (not_le_of_gt hbt) ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega) h))

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_5b_R2.H2 := by
  intro h₁ h₂ n _ _ hn
  let rows := (({1, 2, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun t =>
    let z := n - t.1 - t.2
    t.2 ≤ z ∧ (t.1*t.2+1).Prime ∧ (t.1*z+1).Prime
  let s := fun t : ℕ × ℕ => t.2*(n - t.1 - t.2)+1
  let B := fun j : ℕ => rows.filter fun t => s t < (s t).minFac ^ j
  let C := rows.filter fun t => ∃ a b : ℕ,
    a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧ s t = a*b
  have low : (B 4).card ≤ 2 * (B 3).card := h₁ n hn
  have high : 3 * C.card < (B 3).card + (B 4).card := h₂ n hn
  obtain ⟨⟨x,y⟩,ht,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show C.card < (B 3).card by omega)
  obtain ⟨hrow,hr⟩ := Finset.mem_filter.mp ht
  obtain ⟨hm,hyz,hl,hp⟩ := Finset.mem_filter.mp hrow
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  have ypos := (Finset.mem_Icc.mp hy).1
  let z := n-x-y
  change y ≤ z at hyz
  have xpos : 0 < x := by simp at hx; omega
  have zpos : 0 < z := by omega
  refine ⟨x,y,z,xpos,ypos,zpos,by unfold z at zpos ⊢; omega,hx,hl,hp,?_⟩
  by_contra h
  have hyz' : 1 < y*z+1 := Nat.lt_add_of_pos_left (Nat.mul_pos ypos zpos)
  exact hc (Finset.mem_filter.mpr ⟨hrow, factor_loss hyz' hr h⟩)

end OMA.R_OeisA229969_conjecture_5b_R2_H2_R1
