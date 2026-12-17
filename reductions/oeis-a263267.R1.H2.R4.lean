import OMAReductions.R_oeis_a263267_R1

/-!
Reduction oeis-a263267.R1.H2.R4: structural facts about the forced-vertex chain.
Credit: @MBimrose

`H1` says forced vertices are unbounded above (every `K` is exceeded by some `z`
to which every sufficiently large `m` descends).
`H2` says any two forced vertices are comparable along the orbit relation.

We prove `H2`, and modulo the divisor bound `OMA.R_oeis_a263267_R1.H1`, the
equivalence `OMA.R_oeis_a263267_R1.H2 ↔ H1`. These formalize the local
propagation core `H4` used in R1/R2/R3: proving the target means ruling out a
maximal forced vertex.
-/

namespace OMA.R_oeis_a263267_R1_H2_R4

open OMA.S_oeis_a263267

/-- Forced vertices are unbounded above. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ z B : ℕ, K < z ∧
    ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z

/-- Any two forced vertices are comparable along the orbit relation. -/
def H2 : Prop :=
  ∀ z y Bz By : ℕ,
    (∀ m : ℕ, Bz < m → ∃ j ≤ m, A049820^[j] m = z) →
    (∀ m : ℕ, By < m → ∃ j ≤ m, A049820^[j] m = y) →
    (z ≤ y ∧ ∃ j : ℕ, A049820^[j] y = z) ∨
      (y ≤ z ∧ ∃ j : ℕ, A049820^[j] z = y)

private theorem iterate_le_self (x d : ℕ) : A049820^[d] x ≤ x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (Nat.sub_le _ _) ih

theorem forced_ordered : H2 := by
  intro z y Bz By hBz hBy
  let m : ℕ := max Bz By + 1
  have hmz : Bz < m := by omega
  have hmy : By < m := by omega
  obtain ⟨jz, hjzm, hjz⟩ := hBz m hmz
  obtain ⟨jy, hjym, hjy⟩ := hBy m hmy
  rcases le_total jz jy with hle | hle
  · let d : ℕ := jy - jz
    have hdj : d + jz = jy := by omega
    have hy_eq : A049820^[d] z = y := by
      calc A049820^[d] z = A049820^[d] (A049820^[jz] m) := by rw [hjz]
        _ = A049820^[d + jz] m := by rw [Function.iterate_add_apply]
        _ = A049820^[jy] m := by rw [hdj]
        _ = y := hjy
    have hyle : y ≤ z := by
      rw [← hy_eq]
      exact iterate_le_self z d
    exact Or.inr ⟨hyle, d, hy_eq⟩
  · let d : ℕ := jz - jy
    have hdj : d + jy = jz := by omega
    have hz_eq : A049820^[d] y = z := by
      calc A049820^[d] y = A049820^[d] (A049820^[jy] m) := by rw [hjy]
        _ = A049820^[d + jy] m := by rw [Function.iterate_add_apply]
        _ = A049820^[jz] m := by rw [hdj]
        _ = z := hjz
    have hzle : z ≤ y := by
      rw [← hz_eq]
      exact iterate_le_self y d
    exact Or.inl ⟨hzle, d, hz_eq⟩

/-- Modulo the divisor bound, the target is equivalent to `H1`. -/
theorem unbounded_iff (bound : OMA.R_oeis_a263267_R1.H1) :
    OMA.R_oeis_a263267_R1.H2 ↔ H1 := by
  constructor
  · intro hH2 K
    obtain ⟨r, z, hKz, _hzr, hwin⟩ := hH2 K
    refine ⟨z, r^2, hKz, ?_⟩
    intro m hm
    exact OMA.R_oeis_a263267_R1.window bound hwin m (by omega)
  · intro hunb K
    obtain ⟨z, B, hKz, hB⟩ := hunb K
    let r : ℕ := B + z + 1
    have hr1 : 1 ≤ r := by omega
    have hrz : z < r := by omega
    have hrB : B < r := by omega
    have hrmul : r ≤ r * r := by nlinarith
    have hr2 : r * r = r^2 := by ring
    refine ⟨r, z, hKz, by omega, ?_⟩
    intro x hx _
    have hBx : B < x := by omega
    exact hB x hBx

theorem main : H1 → H2 → OMA.R_oeis_a263267_R1.H2 := by
  intro hunb _hord K
  obtain ⟨z, B, hKz, hB⟩ := hunb K
  let r : ℕ := B + z + 1
  have hr1 : 1 ≤ r := by omega
  have hrz : z < r := by omega
  have hrB : B < r := by omega
  have hrmul : r ≤ r * r := by nlinarith
  have hr2 : r * r = r^2 := by ring
  refine ⟨r, z, hKz, by omega, ?_⟩
  intro x hx _
  have hBx : B < x := by omega
  exact hB x hBx

end OMA.R_oeis_a263267_R1_H2_R4
