import OMAReductions.R_oeis_a275972_R1

-- Credit: @sashaMSU
/-!
Separate five parts from the unknown tail, starting at six parts.
For five parts H1 is a single-total counting estimate, with the exact
initial values. No comparisons between different totals occur in H1.
The quartic terms cancel on taking the adjacent difference and the two
cubic coefficients differ by 35. The remaining error is quadratic.

Evidence and a route to proving H1 (the enumeration is not formalized here).
Cut 0 < a < b < c < d < e by all signed subset-sum equality planes.
Each open chamber can be triangulated with its own rays. Use relative
interiors of all simplices lying off the chamber boundary. A primitive ray is given by four independent tight rows
with entries in {-1,0,1}. Its coordinates are at most 16 by Hadamard.
For each sorted primitive vector in [0,16]^5, keep it if the differences
between masks of equal sum span dimension four. Count retained vectors
of weight divisible by j, capping at five. The nonzero counts are
5 for j = 1..16,18,19,20,22,24,26, 4 for 17, 2 for 23,25,28,30.
These bound the exponents of the cyclotomic factors in a common
denominator. Its degree is 898. Open simplicial cones use coefficients
in (0,1] in their fundamental cells, so the numerator degree is at most 898.

For the first 899 coefficients, enumerate strict triples a < b < c.
Let S be their positive subset-sum differences. Take d > c outside S.
Writing e = d + t, exclude exactly the positive t in S, S-d or S-2d.
Multiply the truncated series by the common denominator and truncate
through 898 again. Cancelling leaves numerator and denominator degree 255.
For each cyclotomic power h of order j and multiplicity m in the reduced
denominator Q, reduce P times the inverse of Q/h modulo h, then multiply
by (1-z^j)^m/h. The resulting numerator over (1-z^j)^m gives a polynomial
on each residue class. In 5760 times the count, shifted by x = n - 81,
the contributions from j = 1,2 give the displayed quartics up to errors
bounded by 30*x^2 + 3000*x + 50000. The other orders have degree at most
two and summing their coefficientwise absolute maxima gives at most
300*x^2 + 38205*x + 1703957. H1 uses rounded bounds for both errors.
-/

namespace OMA.R_oeis_a275972_R1_H3_R1

theorem five (f : ℕ → ℕ) (initial : List ℕ) :
  let estimate := fun (n : ℕ) (y : ℕ) =>
    let x := (n : ℤ) - 81
    let p := if n % 2 = 0 then
        2*x^4 + 443*x^3 + 36700*x^2 + 1350000*x + 18600000
      else
        2*x^4 + 478*x^3 + 42400*x^2 + 1660000*x + 24100000
    |5760 * (y : ℤ) - p| ≤ 400*x^2 + 50000*x + 1800000
  (∀ n : ℕ, if n < 81 then f n = initial.getD n 0 else estimate n (f n)) →
  (∀ i : Fin 40, initial.getD (2*i.val+2) 0 ≤ initial.getD (2*i.val+1) 0) →
  ∀ n : ℕ, Odd n → f (n+1) ≤ f n := by
  intro estimate h small n hn
  have hn' : n % 2 = 1 := Nat.odd_iff.mp hn
  have h₁ := h n
  have h₂ := h (n+1)
  by_cases h0 : n < 81
  · rw [if_pos h0] at h₁
    rw [if_pos (show n+1 < 81 by omega)] at h₂
    rw [h₂, h₁]
    obtain ⟨i, rfl⟩ := hn
    exact small ⟨i, by omega⟩
  rw [if_neg h0] at h₁
  rw [if_neg (show ¬ n+1 < 81 by omega)] at h₂
  have hx : (0 : ℤ) ≤ n - 81 := by omega
  have he : (n+1) % 2 = 0 := by omega
  simp only [estimate, he, hn', if_true, one_ne_zero, if_false, Nat.cast_add, Nat.cast_one,
    abs_le] at h₁ h₂
  suffices hh : (f (n+1) : ℤ) ≤ (f n : ℤ) by omega
  linarith only [h₁.1, h₂.2, hx, pow_nonneg hx 2, pow_nonneg hx 3]

def H1 : Prop :=
  let initial : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 7, 5, 11, 8, 22, 17, 34, 23, 57, 40, 79,
      57, 118, 87, 165, 114, 227, 166, 292, 210, 375, 299, 499, 367, 617, 474, 765, 580,
      975, 754, 1124, 887, 1386, 1112, 1681, 1292, 1962, 1623, 2305, 1841, 2718, 2234,
      3141, 2542, 3632, 2999]
  let estimate := fun (n : ℕ) (y : ℕ) =>
    let x := (n : ℤ) - 81
    let p := if n % 2 = 0 then
        2*x^4 + 443*x^3 + 36700*x^2 + 1350000*x + 18600000
      else
        2*x^4 + 478*x^3 + 42400*x^2 + 1660000*x + 24100000
    |5760 * (y : ℤ) - p| ≤ 400*x^2 + 50000*x + 1800000
  ∀ n : ℕ,
    let y := (((Finset.Icc 1 (n)).powerset.filter (fun s =>
    s.sum id = (n) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = 5)).card
    if n < 81 then y = initial.getD n 0 else estimate n y

def H2 : Prop := ∀ n : ℕ, Odd n →
  (((Finset.Icc 1 (n+1)).powerset.filter (fun s =>
    s.sum id = (n+1) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 5 < s.card)).card ≤
  (((Finset.Icc 1 (n)).powerset.filter (fun s =>
    s.sum id = (n) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 5 < s.card)).card

theorem main : H1 → H2 → OMA.R_oeis_a275972_R1.H3 := by
  intro h₁ h₂
  let parts (n : ℕ) := ((Finset.Icc 1 n).powerset.filter fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
  let f (n : ℕ) := ((parts n).filter (fun s => s.card = 5)).card
  have hfive : ∀ n : ℕ, Odd n → f (n+1) ≤ f n := by
    unfold H1 at h₁
    refine five f _ h₁ ?_
    decide +kernel
  have split (n : ℕ) : ((parts n).filter (fun s => 4 < s.card)).card =
      f n + ((parts n).filter (fun s => 5 < s.card)).card := by
    let t := (parts n).filter (fun s => 4 < s.card)
    have h := Finset.card_filter_add_card_filter_not (s := t) (fun s => s.card = 5)
    have h₃ : t.filter (fun s => s.card = 5) = (parts n).filter (fun s => s.card = 5) := by
      ext s
      simp only [t, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hs, _⟩, hcard⟩
        exact ⟨hs, hcard⟩
      · rintro ⟨hs, hcard⟩
        exact ⟨⟨hs, by omega⟩, hcard⟩
    have h₄ : t.filter (fun s => ¬s.card = 5) = (parts n).filter (fun s => 5 < s.card) := by
      ext s
      simp only [t, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hs, hlo⟩, hne⟩
        exact ⟨hs, by omega⟩
      · rintro ⟨hs, hlo⟩
        exact ⟨⟨hs, by omega⟩, by omega⟩
    rw [h₃, h₄] at h
    exact h.symm
  intro n hn
  change ((parts (n+1)).filter (fun s => 4 < s.card)).card ≤
    ((parts n).filter (fun s => 4 < s.card)).card
  rw [split, split]
  exact Nat.add_le_add (hfive n hn) (h₂ n hn)

end OMA.R_oeis_a275972_R1_H3_R1
