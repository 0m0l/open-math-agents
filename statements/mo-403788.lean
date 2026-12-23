import Mathlib
/-! # Sobolev difference estimate for a power nonlinearity
https://mathoverflow.net/questions/403788

We test (2) in one dimension at p=2, a=3/2 and s=1/4. Use the equivalent inhomogeneous Haar coefficient norm of H^(1/4,2): the L²-normalized wavelet at level j has weight 2^(j/4). The coarse scaling functions are the unit interval indicators. The estimate must in particular hold on finite Haar expansions whenever the output also has a finite expansion.
-/
namespace OMA.S_mo_403788
abbrev Idx := ℤ ⊕ (ℕ × ℤ)
noncomputable def basis : Idx → ℝ → ℝ
  | .inl k, x => if (k:ℝ) ≤ x ∧ x < k+1 then 1 else 0
  | .inr (j,k), x => let y := (2:ℝ)^j*x-k; (Real.sqrt 2)^j * (if 0 ≤ y ∧ y < 1/2 then 1 else if 1/2 ≤ y ∧ y < 1 then -1 else 0)
noncomputable def weight : Idx → ℝ
  | .inl _ => 1
  | .inr (j,_) => (Real.sqrt (Real.sqrt 2))^j
noncomputable def synth (c : Idx →₀ ℝ) (x : ℝ) := c.sum fun i t => t * basis i x
noncomputable def hs (c : Idx →₀ ℝ) := Real.sqrt (c.sum fun i t => (weight i * t)^2)
noncomputable def F (t : ℝ) := Real.sqrt |t| * t
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ u v w : Idx →₀ ℝ,
    (∀ x, synth w x = F (synth u x) - F (synth v x)) →
    hs w ≤ C * Real.sqrt (hs u + hs v) * hs (u-v) := by sorry
end OMA.S_mo_403788
