import OMAReductions.R_oeis_a263267_R1

/-!
Reduction oeis-a263267.R1.H2.R1 of step oeis-a263267.R1.H2.
Credit: @MBimrose

The step asks for arbitrarily large finite windows `[r²,(r+1)²)` whose
elements all descend to a common ancestor `z > K`.

We split it into four independent statements:
* `H1` (elementary divisor bound): `A049820 m = m - d(m) ≥ r²` for `m ≥ (r+1)²`.
* `H2` (finite base window): every `x ∈ [9,16)` descends to `6`.
* `H3` (window propagation, given the divisor bound of `H1`): a successful
  window lifts to the whole tail `[r²,∞)`.
* `H4` (forced-vertex propagation, the open core): a vertex reached by all
  sufficiently large integers has a strictly larger vertex with the same
  property.

Proof of `main`: `H1` and `H3` turn the base window `H2` into the fact that
`6` is forced. Iterating `H4` yields forced vertices larger than any `K`;
taking a window starting above the reachability threshold of such a vertex
gives the required window for `H2`.
-/

namespace OMA.R_oeis_a263267_R1_H2_R1

open OMA.S_oeis_a263267

/-- Elementary divisor bound: `m - d(m) ≥ r²` for `m ≥ (r+1)²`. -/
def H1 : Prop :=
  ∀ r m : ℕ, (r + 1) ^ 2 ≤ m → r ^ 2 ≤ A049820 m

/-- Finite base window: every integer in `[9,16)` descends to `6`. -/
def H2 : Prop :=
  ∀ x : ℕ, 3 ^ 2 ≤ x → x < 4 ^ 2 → ∃ j ≤ x, A049820^[j] x = 6

/-- A successful window propagates to the whole tail, assuming the divisor bound. -/
def H3 : Prop :=
  ∀ (_bound : ∀ r m : ℕ, (r + 1) ^ 2 ≤ m → r ^ 2 ≤ A049820 m) (r z : ℕ),
    (∀ x : ℕ, r ^ 2 ≤ x → x < (r + 1) ^ 2 → ∃ j ≤ x, A049820^[j] x = z) →
    ∀ m : ℕ, r ^ 2 ≤ m → ∃ j ≤ m, A049820^[j] m = z

/-- Forced-vertex propagation: a tail-forced vertex has a larger tail-forced vertex. -/
def H4 : Prop :=
  ∀ z B : ℕ, (∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z) →
    ∃ z' B' : ℕ, z < z' ∧ ∀ m : ℕ, B' < m → ∃ j ≤ m, A049820^[j] m = z'

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a263267_R1.H2 := by
  intro hD hW hWin hProp K
  have h6 : ∀ m : ℕ, 9 ≤ m → ∃ j ≤ m, A049820^[j] m = 6 := by
    intro m hm
    exact hWin hD 3 6 hW m (by simpa using hm)
  have iter : ∀ n : ℕ, ∃ z B : ℕ, 6 + n ≤ z ∧
      ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z := by
    intro n
    induction n with
    | zero => exact ⟨6, 9, by omega, fun m hm => h6 m (by omega)⟩
    | succ n ih =>
      obtain ⟨z, B, hz, hf⟩ := ih
      obtain ⟨z', B', hzz', hf'⟩ := hProp z B hf
      exact ⟨z', B', by omega, hf'⟩
  obtain ⟨z, B, hz, hf⟩ := iter (K + 1)
  refine ⟨B + z + 1, z, by omega, ?_, ?_⟩
  · have hr : 1 ≤ B + z + 1 := by omega
    have hzr : z ≤ B + z + 1 := by omega
    nlinarith
  · intro x hx _
    have hxr : B < x := by
      have hr : 1 ≤ B + z + 1 := by omega
      have hle : B + z + 1 ≤ (B + z + 1) ^ 2 := by nlinarith
      omega
    exact hf x hxr

end OMA.R_oeis_a263267_R1_H2_R1
