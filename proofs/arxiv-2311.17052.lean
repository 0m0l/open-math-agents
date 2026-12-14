import OMAStatements.S_arxiv_2311_17052
import Mathlib

-- Problem: A large-scale particle system with independent jumps and distributed synchronization
-- Upstream: formal-conjectures statements/arxiv-2311.17052.lean:0 (declaration OMA.S_arxiv_2311_17052.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  set r : ℝ := Real.sqrt lam with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hlam
  have hr2 : r ^ 2 = lam := Real.sq_sqrt hlam.le
  have hL : ∀ ζ : ℝ, ζ < 1 → OMA.S_arxiv_2311_17052.L (-ζ) = 1 / (1 - ζ) := by
    intro ζ hζ
    unfold OMA.S_arxiv_2311_17052.L
    have hf : (fun x : ℝ => Real.exp (-(-ζ) * x) * Real.exp (-x)) = fun x => Real.exp ((ζ - 1) * x) := by
      funext x
      rw [← Real.exp_add]
      ring_nf
    rw [hf, integral_exp_mul_Ioi (by linarith) 0]
    have h1 : (1 - ζ) ≠ 0 := by linarith
    have h2 : (ζ - 1) ≠ 0 := by linarith
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  have hv : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, OMA.S_arxiv_2311_17052.v lam ζ = lam / (1 - ζ) + 1 / ζ := by
    intro ζ hζ
    unfold OMA.S_arxiv_2311_17052.v
    rw [hL ζ hζ.2]
    have h0 : ζ ≠ 0 := hζ.1.ne'
    have h1 : (1 - ζ) ≠ 0 := by linarith [hζ.2]
    field_simp
    ring
  have hkey : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      OMA.S_arxiv_2311_17052.v lam ζ = (1 + r) ^ 2 + (1 - (1 + r) * ζ) ^ 2 / (ζ * (1 - ζ)) := by
    intro ζ hζ
    rw [hv ζ hζ, ← hr2]
    have h0 : ζ ≠ 0 := hζ.1.ne'
    have h1 : (1 - ζ) ≠ 0 := by linarith [hζ.2]
    field_simp
    ring
  set ζs : ℝ := 1 / (1 + r) with hζs
  have hζs0 : 0 < ζs := by positivity
  have hζs1 : ζs < 1 := by rw [hζs, div_lt_one (by linarith)]; linarith
  have hζsI : ζs ∈ Set.Ioo (0 : ℝ) 1 := ⟨hζs0, hζs1⟩
  have hnum : ∀ ζ : ℝ, 1 - (1 + r) * ζ = 0 ↔ ζ = ζs := by
    intro ζ
    rw [hζs]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  have hvs : OMA.S_arxiv_2311_17052.v lam ζs = (1 + r) ^ 2 := by
    rw [hkey ζs hζsI, (hnum ζs).mpr rfl]
    simp
  have hge : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, (1 + r) ^ 2 ≤ OMA.S_arxiv_2311_17052.v lam ζ := by
    intro ζ hζ
    rw [hkey ζ hζ]
    have : 0 < ζ * (1 - ζ) := mul_pos hζ.1 (by linarith [hζ.2])
    have : 0 ≤ (1 - (1 + r) * ζ) ^ 2 / (ζ * (1 - ζ)) := div_nonneg (sq_nonneg _) this.le
    linarith
  have heqiff : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, OMA.S_arxiv_2311_17052.v lam ζ = (1 + r) ^ 2 ↔ ζ = ζs := by
    intro ζ hζ
    rw [hkey ζ hζ, ← hnum ζ]
    have hp : 0 < ζ * (1 - ζ) := mul_pos hζ.1 (by linarith [hζ.2])
    constructor
    · intro h
      have : (1 - (1 + r) * ζ) ^ 2 / (ζ * (1 - ζ)) = 0 := by linarith
      rw [div_eq_zero_iff] at this
      rcases this with h' | h'
      · exact pow_eq_zero_iff (by norm_num) |>.mp h'
      · exact absurd h' hp.ne'
    · intro h
      rw [h]
      simp
  -- the quadratic f(ζ) = w ζ² - (1 + w - lam) ζ + 1
  have hf : ∀ (w ζ : ℝ), ζ ∈ Set.Ioo (0 : ℝ) 1 →
      ζ * (1 - ζ) * (OMA.S_arxiv_2311_17052.v lam ζ - w) = w * ζ ^ 2 - (1 + w - lam) * ζ + 1 := by
    intro w ζ hζ
    rw [hv ζ hζ]
    have h0 : ζ ≠ 0 := hζ.1.ne'
    have h1 : (1 - ζ) ≠ 0 := by linarith [hζ.2]
    field_simp
    ring
  refine ⟨hv, ⟨⟨ζs, hζsI, hvs⟩, ?_⟩, heqiff, ?_⟩
  · rintro y ⟨ζ, hζ, rfl⟩
    exact hge ζ hζ
  · intro w hw
    have hw0 : 0 < w := by nlinarith
    set A : ℝ := 1 + w - lam with hA
    set D : ℝ := A ^ 2 - 4 * w with hD
    have hDfac : D = (w - (1 + r) ^ 2) * (w - (1 - r) ^ 2) := by rw [hD, hA, ← hr2]; ring
    have hD0 : 0 ≤ D := by rw [hDfac]; apply mul_nonneg <;> nlinarith
    have hA0 : 0 < A := by rw [hA, ← hr2]; nlinarith
    set s : ℝ := Real.sqrt D with hsdef
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = D := Real.sq_sqrt hD0
    have hsA : s < A := by nlinarith
    set z : ℝ := (A - s) / (2 * w) with hz
    set z' : ℝ := (A + s) / (2 * w) with hz'
    have hzz : z ≤ z' := by rw [hz, hz']; apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have hz0 : 0 < z := by rw [hz]; apply div_pos <;> linarith
    have hfact : ∀ ζ : ℝ, w * ζ ^ 2 - A * ζ + 1 = w * (ζ - z) * (ζ - z') := by
      intro ζ
      rw [hz, hz']
      field_simp
      nlinarith [hs2, hD]
    have hfs : w * ζs ^ 2 - A * ζs + 1 = r * ((1 + r) ^ 2 - w) / (1 + r) ^ 2 := by
      rw [hζs, hA, ← hr2]
      field_simp
      ring
    have hfs0 : w * ζs ^ 2 - A * ζs + 1 ≤ 0 := by
      rw [hfs]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos hr.le
      linarith
    have hprod : (ζs - z) * (ζs - z') ≤ 0 := by
      have h := hfact ζs
      rw [h] at hfs0
      by_contra hc
      push_neg at hc
      have : 0 < w * ((ζs - z) * (ζs - z')) := mul_pos hw0 hc
      nlinarith
    have hzs : z ≤ ζs := by
      by_contra hc
      push_neg at hc
      have h1 : ζs - z < 0 := by linarith
      have h2 : ζs - z' < 0 := by linarith
      nlinarith
    have hz's : ζs ≤ z' := by
      by_contra hc
      push_neg at hc
      have h1 : 0 < ζs - z := by linarith
      have h2 : 0 < ζs - z' := by linarith
      nlinarith
    have hzinv : OMA.S_arxiv_2311_17052.zetaInv lam w = z := rfl
    rw [hzinv]
    refine ⟨⟨hz0, hzs⟩, ?_⟩
    intro ζ hζ
    have hζI : ζ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hζ.1, lt_of_le_of_lt hζ.2 hζs1⟩
    have hpos : 0 < ζ * (1 - ζ) := mul_pos hζI.1 (by linarith [hζI.2])
    have hfζ := hf w ζ hζI
    rw [← hA, hfact ζ] at hfζ
    constructor
    · intro hvw
      rw [hvw, sub_self, mul_zero] at hfζ
      have h3 : (ζ - z) * (ζ - z') = 0 := by
        have h6 : w * ((ζ - z) * (ζ - z')) = 0 := by rw [← mul_assoc, ← hfζ]
        exact (mul_eq_zero.mp h6).resolve_left hw0.ne'
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · -- ζ = z', so z' ≤ ζs ≤ z', hence the root is double
        have hz'eq : z' = ζs := le_antisymm (by linarith [hζ.2]) hz's
        have hfz : w * ζs ^ 2 - A * ζs + 1 = 0 := by
          rw [hfact ζs, ← hz'eq]; ring
        rw [hfs] at hfz
        have hw1 : w = (1 + r) ^ 2 := by
          have hne : (1 + r) ^ 2 ≠ 0 := by positivity
          field_simp at hfz
          rw [mul_zero] at hfz
          rcases mul_eq_zero.mp hfz with h4 | h4
          · exact absurd h4 hr.ne'
          · linarith
        have hD00 : D = 0 := by rw [hDfac, hw1]; ring
        have hs00 : s = 0 := by rw [hsdef, hD00, Real.sqrt_zero]
        have : z = z' := by rw [hz, hz', hs00]; simp
        linarith
    · intro hζz
      have h5 : ζ * (1 - ζ) * (OMA.S_arxiv_2311_17052.v lam ζ - w) = 0 := by
        rw [hfζ, hζz]; ring
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h hpos.ne'
      · linarith

