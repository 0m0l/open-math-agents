import OMAStatements.S_mo_478453

open MeasureTheory Set Filter
open scoped Topology

open OMA.S_mo_478453

private lemma affine_linearGrowth (l : Plane →L[ℝ] ℝ) (c : ℝ) :
    LinearGrowth (fun x => l x + c) := by
  refine ⟨‖l‖ + |c|, add_nonneg (norm_nonneg _) (abs_nonneg _), fun x => ?_⟩
  calc
    |l x + c| ≤ |l x| + |c| := abs_add_le _ _
    _ ≤ ‖l‖ * ‖x‖ + |c| := by
      have h : |l x| ≤ ‖l‖ * ‖x‖ := by simpa only [Real.norm_eq_abs] using l.le_opNorm x
      exact add_le_add h le_rfl
    _ ≤ (‖l‖ + |c|) * (1 + ‖x‖) := by
      nlinarith only [norm_nonneg l, mul_nonneg (abs_nonneg c) (norm_nonneg x)]

private lemma affineMax_convexOn (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ univ (affineMax l c n) := by
  have ha (i : ℕ) : ConvexOn ℝ univ (fun x => l i x + c i) :=
    ((l i).toLinearMap.convexOn convex_univ).add_const (c i)
  induction n with
  | zero => exact ha 0
  | succ n ih => exact ih.sup (ha (n + 1))

private lemma affineMax_linearGrowth (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    LinearGrowth (affineMax l c n) := by
  induction n with
  | zero => exact affine_linearGrowth (l 0) (c 0)
  | succ n ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨B, _, hb⟩ := affine_linearGrowth (l (n + 1)) (c (n + 1))
    refine ⟨max A B, hA.trans (le_max_left _ _), fun x => ?_⟩
    have hx : 0 ≤ 1 + ‖x‖ := by positivity
    rw [affineMax]
    exact abs_max_le_max_abs_abs.trans (max_le
      ((ha x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
      ((hb x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)))

-- adapted from `G54.measurable_sup'` in proofs/Green54.green_54.lean
private lemma affineMax_measurable (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    Measurable (affineMax l c n) := by
  induction n with
  | zero => exact (l 0).continuous.measurable.add_const (c 0)
  | succ n ih => exact ih.max ((l (n + 1)).continuous.measurable.add_const (c (n + 1)))

theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by
  intro μ ν _ _ hμ hν
  constructor
  · intro h l c n
    exact h _ (affineMax_convexOn l c n) (affineMax_linearGrowth l c n)
  · intro h f hf hg
    have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    -- The finite maxima increase to the supremum of the affine minorants.
    obtain ⟨l, c, hminorant, hsup⟩ :=
      hf.real_univ_sSup_of_nat_affine_eq hf_cont.lowerSemicontinuous
    have hmax_le (n : ℕ) (x : Plane) : affineMax l c n x ≤ f x := by
      induction n with
      | zero => exact hminorant 0 x
      | succ n ih => exact max_le ih (hminorant (n + 1) x)
    have hmono (x : Plane) : Monotone (fun n => affineMax l c n x) :=
      monotone_nat_of_le_succ (fun n => le_max_left _ _)
    have hlim (x : Plane) : Tendsto (fun n => affineMax l c n x) atTop (𝓝 (f x)) := by
      have hbdd : BddAbove (range (fun n => affineMax l c n x)) :=
        ⟨f x, forall_mem_range.mpr (fun n => hmax_le n x)⟩
      have hx : (⨆ n, affineMax l c n x) = f x := by
        refine le_antisymm (ciSup_le (fun n => hmax_le n x)) ?_
        have hx' := congrFun hsup x
        rw [iSup_apply] at hx'
        rw [← hx']
        apply ciSup_le
        intro n
        have hdiag : l n x + c n ≤ affineMax l c n x := by
          cases n with
          | zero => exact le_rfl
          | succ n => exact le_max_right _ _
        exact hdiag.trans (le_ciSup hbdd n)
      rw [← hx]
      exact tendsto_atTop_ciSup (hmono x) hbdd
    -- The first minorant and the target bound every maximum from below and above.
    obtain ⟨A, _, hA⟩ := hg
    obtain ⟨B, _, hB⟩ := affine_linearGrowth (l 0) (c 0)
    let bound (x : Plane) := max A B * (1 + ‖x‖)
    have hbound (n : ℕ) (x : Plane) : ‖affineMax l c n x‖ ≤ bound x := by
      rw [Real.norm_eq_abs, abs_le]
      have hx : 0 ≤ 1 + ‖x‖ := by positivity
      constructor
      · calc
          -bound x ≤ -(B * (1 + ‖x‖)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right A B) hx)
          _ ≤ affineMax l c 0 x := (abs_le.mp (hB x)).1
          _ ≤ affineMax l c n x := hmono x (Nat.zero_le n)
      · exact (hmax_le n x).trans ((abs_le.mp (hA x)).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left A B) hx))
    have hint (ρ : Measure Plane) [IsFiniteMeasure ρ]
        (hρ : Integrable (fun x : Plane => ‖x‖) ρ) :
        Tendsto (fun n => ∫ x, affineMax l c n x ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
      have hb : Integrable bound ρ := ((integrable_const (1 : ℝ)).add hρ).const_mul _
      exact tendsto_integral_of_dominated_convergence bound
        (fun n => (affineMax_measurable l c n).aestronglyMeasurable) hb
        (fun n => ae_of_all ρ (hbound n)) (ae_of_all ρ hlim)
    exact le_of_tendsto_of_tendsto' (hint μ hμ) (hint ν hν) (h l c)
