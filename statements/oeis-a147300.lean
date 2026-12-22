import Mathlib
/-! # A147300: least parameter minimizing the radical
Source: https://oeis.org/A147300

The key encodes the pair (radical, parameter) in radix n. Besides the defining
minimum we give a half-interval bound, and for every even input determine the
minimum radical and characterize all ties by their prime supports.
-/
namespace OMA.S_oeis_a147300

def rad (k : ℕ) : ℕ := k.primeFactors.prod id

def key (n m : ℕ) : ℕ := rad (m * n * (n - m)) * n + m

def a (n : ℕ) : ℕ :=
  if h : 2 ≤ n then
    let s := Finset.Icc 1 (n - 1)
    let hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    ((s.image (key n)).min' (hs.image (key n))) % n
  else 0

theorem main : ∀ n : ℕ, 2 ≤ n →
    0 < a n ∧ a n < n ∧
    (∀ m : ℕ, 0 < m → m < n →
      rad (a n * n * (n - a n)) ≤ rad (m * n * (n - m))) ∧
    (∀ m : ℕ, 0 < m → m < n →
      rad (m * n * (n - m)) = rad (a n * n * (n - a n)) → a n ≤ m) ∧
    a n ≤ n / 2 ∧
    (Even n → rad (a n * n * (n - a n)) = rad n ∧
      ∀ m : ℕ, 0 < m → m < n →
        (rad (m * n * (n - m)) = rad (a n * n * (n - a n)) ↔
          m.primeFactors ⊆ n.primeFactors ∧ (n - m).primeFactors ⊆ n.primeFactors)) := by
  sorry
end OMA.S_oeis_a147300
