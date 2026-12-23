import OMAStatements.S_arxiv_2205_00730
import Mathlib

namespace OMA.P_arxiv_2205_00730

/-- Squeeze: a function lying above a family of continuous minorants attaining it in the
supremum sense, and below a continuous majorant agreeing at the point, is continuous there. -/
lemma cwa_of_bounds {P : Type} [Nonempty P] (F : P → ℝ → ℝ) (S : Set ℝ) (t0 : ℝ)
    (hF : ∀ p, ContinuousWithinAt (F p) S t0)
    (hB : ∀ t ∈ S, BddAbove (Set.range fun p => F p t))
    (g : ℝ → ℝ) (hg : ContinuousWithinAt g S t0) (hg0 : g t0 = ⨆ p, F p t0)
    (hle : ∀ t ∈ S, (⨆ p, F p t) ≤ g t) :
    ContinuousWithinAt (fun t => ⨆ p, F p t) S t0 := by
  rw [ContinuousWithinAt, tendsto_order]
  have hS' : ∀ᶠ t in nhdsWithin t0 S, t ∈ S := self_mem_nhdsWithin
  constructor
  · intro a ha
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup ha
    have h1 := (tendsto_order.1 (hF p)).1 a hp
    filter_upwards [h1, hS'] with t ht htS
    exact lt_of_lt_of_le ht (le_ciSup (hB t htS) p)
  · intro a ha
    have h1 := (tendsto_order.1 hg).2 a (by rw [hg0]; exact ha)
    filter_upwards [h1, hS'] with t ht htS
    exact lt_of_le_of_lt (hle t htS) ht

theorem solution_main : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hc hcv hB
  set f : ℝ → ℝ := fun t => ⨆ p, F p t with hf
  have hconv : ConvexOn ℝ (Set.Icc 0 1) f := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    refine ciSup_le (fun p => ?_)
    calc F p (a • x + b • y) ≤ a • F p x + b • F p y := (hcv p).2 hx hy ha hb hab
      _ ≤ a • f x + b • f y := by
        simp only [smul_eq_mul]
        have h1 : F p x ≤ f x := le_ciSup (hB x hx) p
        have h2 : F p y ≤ f y := le_ciSup (hB y hy) p
        nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hup : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ (1 - t) * f 0 + t * f 1 := by
    intro t ht
    have := hconv.2 h0 h1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at this
    exact this
  have hg : Continuous (fun t : ℝ => (1 - t) * f 0 + t * f 1) := by fun_prop
  have hA : ContinuousWithinAt f (Set.Icc 0 1) 0 :=
    cwa_of_bounds F _ 0 (fun p => hc p 0 h0) hB _ hg.continuousWithinAt
      (by simp [hf]) hup
  have hZ : ContinuousWithinAt f (Set.Icc 0 1) 1 :=
    cwa_of_bounds F _ 1 (fun p => hc p 1 h1) hB _ hg.continuousWithinAt
      (by simp [hf]) hup
  exact hconv.continuousOn_Icc zero_lt_one
    ((continuousWithinAt_Icc_iff_Ici zero_lt_one).1 hA)
    ((continuousWithinAt_Icc_iff_Iic zero_lt_one).1 hZ)

end OMA.P_arxiv_2205_00730

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main :=
  OMA.P_arxiv_2205_00730.solution_main
