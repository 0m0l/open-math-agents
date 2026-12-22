import OMAReductions.R_oeis_a177356_R1_H2_R2

-- Credit: @Schnuffel356
namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R1

open OMA.S_oeis_a177356

-- Compare states at current moduli a+i and 2a+i. When the second
-- quotient is no larger, x + (a+1)*(y-2*x) expands by at least b.
-- Keep the negative term on the other side throughout.
lemma comparison (a i b q r x y u v : ℕ)
    (hx : u + (a+i+1)*q = b*x) (hy : v + (2*a+i+1)*r = b*y) (hr : r ≤ q) :
    b*(x+(a+1)*y)+2*(a+1)*u ≤ u+(a+1)*v+b*(2*(a+1)*x) := by
  have h := Nat.mul_le_mul_left ((a+1)*(2*a+i+1)) hr
  calc
    _ = (u+(a+i+1)*q)+(a+1)*(v+(2*a+i+1)*r)+2*(a+1)*u := by
      rw [hx, hy]; ring
    _ ≤ u+(a+1)*v+2*(a+1)*(u+(a+i+1)*q) := by
      nlinarith only [h, Nat.zero_le (a*i*q)]
    _ = _ := by rw [hx]; ring

lemma force_zero (b n s j L : ℕ) (hs : s ≤ n)
    (hsign : 2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n)))
    (hsize : (j+L+n) + (j+n+1)*(j+(j+n)+L+n) < b^L)
    (hd : ∀ i < L,
      b * rumorSeq b n s (j+(j+n)+i) / (j+(j+n)+i+1+n) ≤
      b * rumorSeq b n s (j+i) / (j+i+1+n)) :
    rumorSeq b n s j = 0 := by
  let a := j+n
  let x := fun i => rumorSeq b n s (j+i)
  let y := fun i => rumorSeq b n s (j+a+i)
  have grow (i : ℕ) (hi : i ≤ L) :
      b^i*x 0 + 2*(a+1)*x i ≤ x i + (a+1)*y i := by
    induction i with
    | zero =>
      rw [pow_zero, one_mul, Nat.mul_right_comm 2 (a+1), Nat.mul_comm (2*x 0)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsign) _
    | succ i ih =>
      have hx := Nat.mod_add_div (b*x i) (j+i+1+n)
      have hy := Nat.mod_add_div (b*y i) (j+a+i+1+n)
      change x (i+1) + (j+i+1+n)*_ = b*x i at hx
      change y (i+1) + (j+a+i+1+n)*_ = b*y i at hy
      rw [show j+i+1+n = a+i+1 by unfold a; omega] at hx
      rw [show j+a+i+1+n = 2*a+i+1 by unfold a; omega] at hy
      have hh := hd i hi
      change b*y i / (j+a+i+1+n) ≤ b*x i / (j+i+1+n) at hh
      rw [show j+i+1+n = a+i+1 by unfold a; omega,
          show j+a+i+1+n = 2*a+i+1 by unfold a; omega] at hh
      have h := comparison a i b _ _ _ _ _ _ hx hy hh
      rw [pow_succ]
      nlinarith only [h, Nat.mul_le_mul_left b (ih (by omega))]
  have bound (k : ℕ) : rumorSeq b n s k ≤ k+n := by
    cases k with
    | zero => simpa [rumorSeq] using hs
    | succ k => exact (Nat.mod_lt _ (by omega : 0 < k+1+n)).le
  by_contra hn
  have hp : 1 ≤ x 0 := Nat.pos_of_ne_zero hn
  have h := calc
    b^L ≤ b^L*x 0 := Nat.le_mul_of_pos_right _ hp
    _ ≤ x L + (a+1)*y L := (Nat.le_add_right _ _).trans (grow L le_rfl)
    _ ≤ (j+L+n)+(a+1)*(j+a+L+n) :=
      Nat.add_le_add (bound _) (Nat.mul_le_mul_left _ (bound _))
  exact (Nat.not_le_of_lt hsize) h

-- Along arbitrarily long prefixes at least half the normalized states
-- do not decrease upon doubling the current modulus.
def H1 : Prop :=
  ∀ (b n s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2 * ((Finset.range N).filter fun j =>
      2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n))).card

-- On every sufficiently long prefix a strict majority of the paired
-- quotient blocks satisfy coordinatewise dominance. Only logarithmic
-- block lengths are needed, as specified by the power inequality.
def H2 : Prop :=
  ∀ (b n s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∃ M : ℕ, ∀ N ≥ M, ∃ L : ℕ,
      (N+L+n)+(N+n+1)*(N+(N+n)+L+n) < b^L ∧
      N < 2 * ((Finset.range N).filter fun j => ∀ i < L,
        b * rumorSeq b n s (j+(j+n)+i) / (j+(j+n)+i+1+n) ≤
        b * rumorSeq b n s (j+i) / (j+i+1+n)).card

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2.H1 := by
  intro h₁ h₂ b n s hb hb' hn hs hsn
  obtain ⟨M, hM⟩ := h₂ b n s hb hb' hn hs hsn
  obtain ⟨N, hN, hp⟩ := h₁ b n s hb hb' hn hs hsn M
  obtain ⟨L, hl, hq⟩ := hM N hN
  let P := (Finset.range N).filter fun j =>
    2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n))
  let Q := (Finset.range N).filter fun j => ∀ i < L,
    b * rumorSeq b n s (j+(j+n)+i) / (j+(j+n)+i+1+n) ≤
    b * rumorSeq b n s (j+i) / (j+i+1+n)
  change N ≤ 2 * P.card at hp
  change N < 2 * Q.card at hq
  have sub : P ∪ Q ⊆ Finset.range N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card sub
  rw [Finset.card_range] at hc
  have := Finset.card_union_add_card_inter P Q
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (P ∩ Q).card by omega)
  obtain ⟨hjP, hjQ⟩ := Finset.mem_inter.mp hj
  obtain ⟨hr, hsign⟩ := Finset.mem_filter.mp hjP
  have hjN := (Finset.mem_range.mp hr).le
  refine ⟨j, force_zero b n s j L hsn hsign ?_ (Finset.mem_filter.mp hjQ).2⟩
  apply lt_of_le_of_lt _ hl
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

end OMA.R_oeis_a177356_R1_H2_R2_H1_R1

