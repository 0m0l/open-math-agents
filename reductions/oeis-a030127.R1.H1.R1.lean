import OMAReductions.R_oeis_a030127_R1

/-! At even order 2h, the first h new terms have a closed form.
Only the last h entries of the second block have to be generated
recursively before the two divisibility tests. Credit: @manolosake. -/

namespace OMA.R_oeis_a030127_R1_H1_R1

open Finset

/-- The initial ones turn the first h convolution rows into sliding sums. -/
def H1 : Prop := ∀ h : ℕ, 4 ≤ h → ∀ b : ℕ → ℤ, (∀ i < 2*h, b i = 1) →
  (∀ i, 2*h ≤ i → i < 3*h → b i =
    ∑ j ∈ Icc 1 h, b (i-j) * b (i-2*h+j)) →
  ∀ s < h, b (2*h+s) = 1 + ((h : ℤ)-1)*2^s

/-- The only free block now consists of h integers starting at index 3h. -/
def H2 : Prop := ∀ h : ℕ, 4 ≤ h → ∀ upper : ℕ → ℤ,
  let b := fun i : ℕ => if i < 2*h then (1 : ℤ)
    else if i < 3*h then 1 + ((h : ℤ)-1)*2^(i-2*h) else upper (i-3*h)
  (∀ t < h, upper t = ∑ j ∈ Icc 1 h, b (3*h+t-j) * b (h+t+j)) →
  let first := ∑ j ∈ Icc 1 h, b (4*h-j) * b (2*h+j)
  let tail := ∑ j ∈ Icc 2 h, b (4*h+1-j) * b (2*h+1+j)
  ¬ ((h : ℤ) ∣ first ∧ (2*(h : ℤ)-1) ∣ tail-2*first)

theorem main : H1 → H2 → OMA.R_oeis_a030127_R1.H1 := by
  intro earlyRows residual h hh
  dsimp only
  intro b initial rule
  have values := earlyRows h hh b initial (fun i lo hi => rule i lo (by omega))
  specialize residual h hh (fun t => b (3*h+t))
  dsimp only at residual
  have recover (i : ℕ) :
      (if i < 2*h then (1 : ℤ) else if i < 3*h then
        1 + ((h : ℤ)-1)*2^(i-2*h) else b (3*h+(i-3*h))) = b i := by
    split_ifs with lo hi
    · exact (initial i lo).symm
    · have hp := values (i-2*h) (by omega)
      rw [show 2*h+(i-2*h) = i by omega] at hp
      exact hp.symm
    · congr 1
      omega
  simp only [recover] at residual
  have recurrence (t : ℕ) (ht : t < h) :=
    rule (3*h+t) (by omega) (by omega)
  have remaining := residual (fun t ht => by
    simpa only [show 3*h+t-2*h = h+t by omega] using recurrence t ht)
  simpa only [show 2*(2*h) = 4*h by omega] using remaining

end OMA.R_oeis_a030127_R1_H1_R1
