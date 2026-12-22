import Mathlib

/-!
# Multiexponential analysis of counts with errors

Source: https://mathoverflow.net/questions/356682
Credit: @dr-jun

Use deterministic observation intervals; the source specifies no error
distribution. For a finite observation horizon, even a continuous record with
nonzero error cannot uniformly bound the largest positive rate or distinguish
one positive component from two. Both alternatives start at the same level.

For two proposed distinct rates and normalized starting level, a single pass
through positive observation times tests compatibility with the entire set of
error bars and a specified interval of fast-component fractions. The finite
maximum below is the smallest admissible fraction whenever the test succeeds.

For any specified finite number of distinct positive rates, regular-grid data
(with arbitrary missing indices) have a polynomial feasibility description for
exactly which largest growth factors Q are compatible with the error bars.
The amplitudes in this last description are positive and need not sum to one.
-/

namespace OMA.S_mo_356682
noncomputable section
open Finset

def mixture (r K w t : ℝ) := (1-w)*Real.exp (r*t) + w*Real.exp (K*t)

def fraction (r K t y : ℝ) := (y-Real.exp (r*t))/(Real.exp (K*t)-Real.exp (r*t))

def leastFraction (t : Finset ℝ) (r K a : ℝ) (lo : ℝ → ℝ) : ℝ :=
  (insert a (t.image (fun s => fraction r K s (lo s)))).max' (insert_nonempty ..)

def observed {ι : Type} (T : Finset ι) (lo hi f : ι → ℝ) : Prop :=
  ∀ t ∈ T, lo t ≤ f t ∧ f t ≤ hi t

def positiveDistinct {n : ℕ} (k a : Fin n → ℝ) : Prop :=
  Function.Injective k ∧ ∀ i, 0 < a i ∧ 0 < k i

def hasLargest {n : ℕ} (q : Fin n → ℝ) (Q : ℝ) : Prop :=
  (∀ i, q i ≤ Q) ∧ ∃ i, q i = Q

theorem main :
    (∀ T ε L : ℝ, 0 < T → 0 < ε → ∃ K w : ℝ,
      1 < K ∧ L < K ∧ 0 < w ∧ w < 1 ∧ mixture 1 K w 0 = 1 ∧
      ∀ t ∈ Set.Icc 0 T, |mixture 1 K w t - Real.exp t| ≤ ε) ∧
    (∀ (T : Finset ℝ) (r K a b : ℝ) (lo hi : ℝ → ℝ),
      r < K → (∀ s ∈ T, 0 < s) →
      ((∃ w ∈ Set.Icc a b, observed T lo hi (mixture r K w)) ↔
        leastFraction T r K a lo ≤ b ∧
        ∀ s ∈ T, leastFraction T r K a lo ≤ fraction r K s (hi s))) ∧
    ∀ (n : ℕ) (T : Finset ℕ) (δ Q : ℝ) (lo hi : ℕ → ℝ), 0 < δ →
      ((∃ k a : Fin n → ℝ, positiveDistinct k a ∧ hasLargest (fun i => Real.exp (δ*k i)) Q ∧
          observed T lo hi (fun j => ∑ i, a i * Real.exp ((j:ℝ)*δ*k i))) ↔
        ∃ q a : Fin n → ℝ, Function.Injective q ∧ (∀ i, 0 < a i ∧ 1 < q i) ∧
          hasLargest q Q ∧ observed T lo hi (fun j => ∑ i, a i * q i^j)) := by
  sorry

end
end OMA.S_mo_356682
