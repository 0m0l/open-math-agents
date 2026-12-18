import Mathlib

/-! Source: https://mathoverflow.net/questions/430584

For positive block sizes `m,n` and `d=m+n`, let `X = SL(d,ℝ)/SL(d,ℤ)` be the quotient
by right multiplication with its quotient Borel structure.
For every nonzero real `t`, left multiplication by
`diag(exp(t/m) I_m, exp(-t/n) I_n)` on `X` is ergodic for its
normalized Haar measure. The measure is specified as an invariant Borel probability measure
for the full left action of `SL(d,ℝ)`.
The two blocks are indexed by `Fin m ⊕ Fin n`, which has exactly `d` elements. -/
namespace OMA.S_mo_430584

open Matrix MeasureTheory

abbrev RealSL (m n : ℕ) := Matrix.SpecialLinearGroup (Fin m ⊕ Fin n) ℝ

def integerSubgroup (m n : ℕ) : Subgroup (RealSL m n) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) :
    Matrix.SpecialLinearGroup (Fin m ⊕ Fin n) ℤ →* RealSL m n).range

abbrev LatticeSpace (m n : ℕ) := RealSL m n ⧸ integerSubgroup m n

instance (m n : ℕ) : MeasurableSpace (LatticeSpace m n) := borel _

instance (m n : ℕ) : BorelSpace (LatticeSpace m n) := ⟨rfl⟩

noncomputable def rate (m n : ℕ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => (m : ℝ)⁻¹) (fun _ => -(n : ℝ)⁻¹)

noncomputable def flow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) : RealSL m n :=
  ⟨Matrix.diagonal (fun i => Real.exp (t * rate m n i)), by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    rw [Matrix.det_diagonal, Fintype.prod_sum_type]
    simp only [rate, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 2
    field_simp
    ring⟩

theorem main :
    ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ), t ≠ 0 →
    ∀ (μ : Measure (LatticeSpace m n)),
      IsProbabilityMeasure μ → SMulInvariantMeasure (RealSL m n) (LatticeSpace m n) μ →
      Ergodic (fun x : LatticeSpace m n => flow hm hn t • x) μ := by
  sorry

end OMA.S_mo_430584
