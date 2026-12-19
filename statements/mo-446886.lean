import Mathlib

/-!
# Ramanujan's pi formulas with a twist (nine years later)

Source: https://mathoverflow.net/questions/446886

Method 2 asks whether the following transformation works for any parameters within the
radius of convergence. Let `p` be a positive integer, `r` real, and `s₁` a real sequence.
Write `c = C^(1/p)` for the nonzero real root (the positive root for even `p`), and
`d = c + 4r`. Define
`s₂(m) = choose(2m,m) * ∑_{pn ≤ m} r^(m-pn) * choose(m,pn) * s₁(n) / choose(2pn,pn)`.
Terms with `pn > m` are omitted since their binomial coefficient vanishes.

For a defined real prefactor (`0 < c/d`), if the evaluations `1/C` and `1/d` lie
strictly inside the radii of the two power series, then for all real `A,B`,
`∑ₙ s₁(n) * (A*n+B)/C^n = (c/d)^(3/2) * ∑ₘ s₂(m) * ((A/p)*m+B-D₂)/d^m`,
where `D₂ = 2r*(A/p-2B)/c`. The two weighted series converge there.
-/

namespace OMA.S_mo_446886

noncomputable def central (m : ℕ) : ℝ := (2 * m).choose m

noncomputable def transform (p : ℕ) (r : ℝ) (s : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (m + 1)).filter (fun n => p * n ≤ m),
    central m * (m.choose (p * n) : ℝ) * r ^ (m - p * n) * s n / central (p * n)

def InsideRadius (s : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ R : ℝ, |x| < R ∧ Summable (fun n => |s n| * R ^ n)

theorem main :
    ∀ (p : ℕ) (hp : 0 < p) (r c A B : ℝ) (s : ℕ → ℝ)
    (hc : c ≠ 0) (hroot : Odd p ∨ 0 < c)
    (hreal : 0 < c / (c + 4 * r))
    (hseed : InsideRadius s (1 / c ^ p))
    (htrans : InsideRadius (transform p r s) (1 / (c + 4 * r))),
    ∃ S T : ℝ,
      HasSum (fun n : ℕ => s n * (A * n + B) / (c ^ p) ^ n) S ∧
      HasSum (fun m : ℕ => transform p r s m *
        (A / p * m + B - 2 * r * (A / p - 2 * B) / c) / (c + 4 * r) ^ m) T ∧
      S = (c / (c + 4 * r)) ^ (3 / 2 : ℝ) * T := by
  sorry

end OMA.S_mo_446886
