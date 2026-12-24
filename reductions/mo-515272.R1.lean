import OMAStatements.S_mo_515272
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
Credit: @bigdegenenergy.
The positive-coefficient, nonnegative-initial case has a stronger conclusion:
every tail zero set is already the common zero set of the initial polynomials.
The second step asks for semialgebraicity only when a sign condition fails.
-/

namespace OMA.R_mo_515272_R1

open OMA.S_mo_515272 (SatisfiesRecurrence RealZeroLimits SemialgebraicOver)
open Filter
open scoped BigOperators Topology

/-- Strictly positive coefficients and nonnegative initial values force exact
stabilization of the zero sets at index `m`. -/
def H1 : Prop :=
  ∀ (K : Subfield ℝ) (m : ℕ), 0 < m →
    ∀ (P : ℕ → Polynomial K) (a : Fin m → Polynomial K),
    SatisfiesRecurrence P a →
    (∀ (i : Fin m) (x : ℝ), 0 < (a i).eval₂ K.subtype x) →
    (∀ (i : Fin m) (x : ℝ), 0 ≤ (P i.val).eval₂ K.subtype x) →
    ∀ (n : ℕ) (x : ℝ),
      (P (n + m)).eval₂ K.subtype x = 0 ↔
        ∀ i : Fin m, (P i.val).eval₂ K.subtype x = 0

/-- The remaining case: at some real input a lag coefficient is nonpositive,
or an initial value is negative. -/
def H2 : Prop :=
  ∀ (K : Subfield ℝ), (∀ x : K, IsAlgebraic ℚ (x : ℝ)) →
    ∀ (m : ℕ), 0 < m → ∀ (P : ℕ → Polynomial K) (a : Fin m → Polynomial K),
    SatisfiesRecurrence P a →
    ((∃ (i : Fin m) (x : ℝ), (a i).eval₂ K.subtype x ≤ 0) ∨
     (∃ (i : Fin m) (x : ℝ), (P i.val).eval₂ K.subtype x < 0)) →
    SemialgebraicOver K (RealZeroLimits K P)

/-- At a fixed real input, the recurrence gives a sum of nonnegative terms.
The new entry vanishes exactly when the entire preceding window vanishes.
Because the new entry belongs to the shifted window, this property propagates. -/
theorem positive_stabilization : H1 := by
  intro K m hm P a hrec ha hinit n x
  let E := Polynomial.eval₂RingHom K.subtype x
  have hpos (i : Fin m) : 0 < E (a i) := ha i x
  have heval (k : ℕ) : E (P (k + m)) =
      ∑ i : Fin m, E (a i) * E (P (k + (m - (i.val + 1)))) := by
    rw [hrec k, map_sum]
    simp only [map_mul]
  have hstep (k : ℕ) (hnon : ∀ j < m, 0 ≤ E (P (k + j))) :
      0 ≤ E (P (k + m)) ∧
      (E (P (k + m)) = 0 ↔ ∀ j < m, E (P (k + j)) = 0) := by
    have ht (i : Fin m) :
        0 ≤ E (a i) * E (P (k + (m - (i.val + 1)))) :=
      mul_nonneg (hpos i).le (hnon _ (by have := i.isLt; omega))
    rw [heval]
    refine ⟨Finset.sum_nonneg (fun i _ => ht i), ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht i)]
    constructor
    · intro hz j hj
      let i : Fin m := ⟨m - (j + 1), by omega⟩
      have hi : m - (i.val + 1) = j := by dsimp [i]; omega
      have hmul := hz i (Finset.mem_univ i)
      rw [hi] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (hpos i))
    · intro hz i _
      rw [hz _ (by have := i.isLt; omega), mul_zero]
  have hw (k : ℕ) : (∀ j < m, 0 ≤ E (P (k + j))) ∧
      ((∀ j < m, E (P (k + j)) = 0) ↔ ∀ i : Fin m, E (P i.val) = 0) := by
    induction k with
    | zero =>
        simp only [Nat.zero_add]
        exact ⟨fun j hj => hinit ⟨j, hj⟩ x,
          ⟨fun hz i => hz i.val i.isLt, fun hz j hj => hz ⟨j, hj⟩⟩⟩
    | succ k ih =>
        have hs := hstep k ih.1
        have shift (j : ℕ) : k.succ + j = k + (j + 1) := by omega
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [shift]
          by_cases hj' : j + 1 < m
          · exact ih.1 _ hj'
          · rw [show j + 1 = m by omega]
            exact hs.1
        · constructor
          · intro hz
            apply ih.2.mp
            apply hs.2.mp
            have hl := hz (m - 1) (by omega)
            rwa [shift, show m - 1 + 1 = m by omega] at hl
          · intro hz j hj
            have hp := ih.2.mpr hz
            rw [shift]
            by_cases hj' : j + 1 < m
            · exact hp _ hj'
            · rw [show j + 1 = m by omega]
              exact hs.2.mpr hp
  exact (hstep n (hw n).1).2.trans (hw n).2

/-- A tail with a fixed zero set given by the initial equations has exactly that
zero set as its limit locus: use closedness in one direction, and constant
sequences of zeros in the other. -/
private theorem semialgebraic_of_stabilization {K : Subfield ℝ} {m : ℕ}
    {P : ℕ → Polynomial K}
    (hz : ∀ (n : ℕ) (x : ℝ), (P (n + m)).eval₂ K.subtype x = 0 ↔
      ∀ i : Fin m, (P i.val).eval₂ K.subtype x = 0) :
    SemialgebraicOver K (RealZeroLimits K P) := by
  let S : Set ℝ := {x | ∀ i : Fin m, (P i.val).eval₂ K.subtype x = 0}
  have hL : RealZeroLimits K P = S := by
    ext x
    constructor
    · rintro ⟨j, y, hj, hy, hlim⟩
      change ∀ i : Fin m, (P i.val).eval₂ K.subtype x = 0
      intro i
      have hc : IsClosed {t : ℝ | (P i.val).eval₂ K.subtype t = 0} :=
        isClosed_eq ((P i.val).continuous_eval₂ K.subtype) continuous_const
      apply hc.mem_of_tendsto hlim
      filter_upwards [hj.tendsto_atTop.eventually_ge_atTop m] with k hk
      apply (hz (j k - m) (y k)).mp ?_ i
      simpa only [Nat.sub_add_cancel hk] using hy k
    · intro hx
      change ∀ i : Fin m, (P i.val).eval₂ K.subtype x = 0 at hx
      exact ⟨fun k => k + m, fun _ => x, fun _ _ h => Nat.add_lt_add_right h m,
        fun k => (hz k x).mpr hx, tendsto_const_nhds⟩
  rw [hL]
  refine ⟨1, fun _ => List.ofFn (fun i : Fin m => P i.val), fun _ => [], ?_⟩
  ext x
  simp [S, List.mem_ofFn]

theorem main : H1 → H2 → type_of% @OMA.S_mo_515272.main := by
  intro h₁ h₂ K hK m hm P a hrec
  by_cases hpos : ∀ (i : Fin m) (x : ℝ), 0 < (a i).eval₂ K.subtype x
  · by_cases hnon : ∀ (i : Fin m) (x : ℝ), 0 ≤ (P i.val).eval₂ K.subtype x
    · exact semialgebraic_of_stabilization (h₁ K m hm P a hrec hpos hnon)
    · apply h₂ K hK m hm P a hrec
      push_neg at hnon
      exact Or.inr hnon
  · apply h₂ K hK m hm P a hrec
    push_neg at hpos
    exact Or.inl hpos

end OMA.R_mo_515272_R1
