import Mathlib
/-! # How to calculate the Lauricella function of type A by using matlab?
https://mathoverflow.net/questions/270303
The degree-layer algorithm uses R(u,v,k)=(u)_k/(v)_k. Choose t>1 with
t² sum ‖xᵢ‖<1, then an integer K satisfying the displayed linear inequalities.
The computable geometric bound supplies a stopping criterion in N. -/
namespace OMA.S_mo_270303
open Finset
noncomputable def R (u v : ℂ) : ℕ → ℂ
| 0 => 1
| k+1 => R u v k * ((u+k)/(v+k))
noncomputable def C (u v : ℂ) (K : ℕ) := ∑ k ∈ range (K+1), ‖R u v k‖
noncomputable def L {d : ℕ} (a : ℂ) (b c x : Fin d → ℂ) (m : ℕ) := ∑ k ∈ (univ : Finset (Fin d)).piAntidiag m, (Nat.multinomial univ k : ℂ) * R a 1 m * ∏ i, (R (b i) (c i) (k i) * x i ^ k i)
theorem main : ∀ {d : ℕ} (a : ℂ) (b c x : Fin d → ℂ) (hc : ∀ i (j : ℕ), c i + j ≠ 0) (t : ℝ) (K N : ℕ), 1 < t → let q := t^2 * ∑ i, ‖x i‖; q < 1 → ‖a‖ + t ≤ (t-1)*K → (∀ i, ‖b i‖ + t*‖c i‖ ≤ (t-1)*K) → Summable (L a b c x) ∧ ‖(∑' m, L a b c x m) - ∑ m ∈ range N, L a b c x m‖ ≤ (C a 1 K * ∏ i, C (b i) (c i) K) * q^N / (1-q) := by sorry
end OMA.S_mo_270303
