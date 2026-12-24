import Mathlib

/-!
# The descending chain condition for the different

Tai-Hsuan Chung, *Stable Reduction via the Log Canonical Model*, Lemma A.6,
citing McKernan and Prokhorov, Lemma 4.4.
https://arxiv.org/abs/2411.17909

For a subset of (0,1] containing 1, form all finite sums, including zero.
For each sum f in [0,1] and each positive integer m, include (m - 1 + f)/m in D(I).
The set D(I) satisfies the descending chain condition exactly when I does.
-/

namespace OMA.S_arxiv_2411_17909

def different (I : Set ℝ) : Set ℝ :=
  (fun p : ℕ × ℝ ↦ ((p.1 : ℝ) - 1 + p.2) / (p.1 : ℝ)) ''
    (Set.Ici 1 ×ˢ ((AddSubmonoid.closure I : Set ℝ) ∩ Set.Icc 0 1))

theorem main :
    ∀ (I : Set ℝ), I ⊆ Set.Ioc 0 1 → 1 ∈ I → (I.IsWF ↔ (different I).IsWF) := by
  sorry

end OMA.S_arxiv_2411_17909
