import OMAStatements.S_mo_375255

-- Problem: mo-375255 (statement written in this run, statements/mo-375255.lean)
-- Credit: @julianibarz

open Set
open OMA.S_mo_375255

namespace OMA.ThomaeSquare

def Rational (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x

def InteriorRational (x : ℝ) : Prop := Rational x ∧ 0 < x ∧ x < 1

theorem invDen_cast (r : ℚ) : invDen (r : ℝ) = 1 / (r.den : ℝ) := by
  unfold invDen
  have h : ∃ s : ℚ, (s : ℝ) = (r : ℝ) := ⟨r, rfl⟩
  rw [dif_pos h]
  have hr : h.choose = r := Rat.cast_injective h.choose_spec
  rw [hr]

theorem invDen_zero {x : ℝ} (h : ¬ Rational x) : invDen x = 0 := by
  unfold invDen
  exact dif_neg h

theorem invDen_pos {x : ℝ} (h : Rational x) : 0 < invDen x := by
  obtain ⟨r, rfl⟩ := h
  rw [invDen_cast]
  exact one_div_pos.mpr (by exact_mod_cast r.den_pos)

theorem invDen_nonneg (x : ℝ) : 0 ≤ invDen x := by
  by_cases h : Rational x
  · exact (invDen_pos h).le
  · rw [invDen_zero h]

-- In the unit interval, bounding the denominator also bounds the numerator.
theorem small_invDen_near {x ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {y : ℝ}, y ∈ Icc 0 1 → y ≠ x → dist y x < δ → invDen y < ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let bad : Set ℝ :=
    (fun p : ℤ × ℕ => (p.1 : ℝ) / (p.2 : ℝ)) ''
      (Icc (0 : ℤ) (N : ℤ) ×ˢ Icc (0 : ℕ) N) \ {x}
  have hfin : bad.Finite :=
    (((finite_Icc _ _).prod (finite_Icc _ _)).image _).sdiff
  have hx : x ∈ badᶜ := by simp [bad]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl x hx
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyx hyd
  by_cases hyRat : Rational y
  · obtain ⟨r, rfl⟩ := hyRat
    rw [invDen_cast]
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    apply (one_div_lt hd hε).2
    refine hN.trans ?_
    have hr : N < r.den := by
      by_contra! hr
      have hnum : (0 : ℤ) ≤ r.num ∧ r.num ≤ (N : ℤ) := by
        change (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 at hy
        rw [Rat.cast_def] at hy
        have hlower : (0 : ℝ) ≤ r.num := by
          simpa using (le_div_iff₀ hd).mp hy.1
        have hupper := (div_le_iff₀ hd).mp hy.2
        have hNr : (r.den : ℝ) ≤ N := by exact_mod_cast hr
        constructor
        · exact_mod_cast hlower
        · have hbound : (r.num : ℝ) ≤ N := by linarith
          exact_mod_cast hbound
      have hmem : (r : ℝ) ∈ bad :=
        ⟨⟨(r.num, r.den), ⟨hnum, Nat.zero_le _, hr⟩, (Rat.cast_def r).symm⟩,
          by simpa using hyx⟩
      exact (hball hyd) hmem
    exact_mod_cast hr
  · rwa [invDen_zero hyRat]

theorem nearby_interval {x δ : ℝ} (hx : x ∈ Icc 0 1) (hδ : 0 < δ) :
    max 0 (x - δ) < min 1 (x + δ) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))

theorem nearby_interior {x δ y : ℝ}
    (hl : max 0 (x - δ) < y) (hu : y < min 1 (x + δ)) :
    y ∈ Ioo 0 1 ∧ dist y x < δ := by
  rw [max_lt_iff] at hl
  rw [lt_min_iff] at hu
  refine ⟨⟨hl.1, hu.1⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hl.2, hu.2]

theorem exists_rat_near {x δ : ℝ} (hx : x ∈ Icc 0 1) (hδ : 0 < δ) :
    ∃ y, InteriorRational y ∧ dist y x < δ := by
  obtain ⟨r, hl, hu⟩ := exists_rat_btwn (nearby_interval hx hδ)
  obtain ⟨hy, hdist⟩ := nearby_interior hl hu
  exact ⟨(r : ℝ), ⟨⟨r, rfl⟩, hy.1, hy.2⟩, hdist⟩

theorem exists_irr_near {x δ : ℝ} (hx : x ∈ Icc 0 1) (hδ : 0 < δ) :
    ∃ y ∈ Icc (0 : ℝ) 1, ¬ Rational y ∧ dist y x < δ := by
  obtain ⟨y, hy, hl, hu⟩ := exists_irrational_btwn (nearby_interval hx hδ)
  obtain ⟨hint, hdist⟩ := nearby_interior hl hu
  exact ⟨y, ⟨hint.1.le, hint.2.le⟩, hy, hdist⟩

theorem not_continuous_of_oscillation {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {η : ℝ}
    (hη : 0 < η)
    (hzero : ∀ δ > 0, ∃ q ∈ sq, dist q p < δ ∧ f q = 0)
    (hlarge : ∀ δ > 0, ∃ q ∈ sq, dist q p < δ ∧ η ≤ f q) :
    ¬ ContinuousWithinAt f sq p := by
  intro h
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp h (η / 2) (by positivity)
  obtain ⟨q, hq, hdistq, hqzero⟩ := hzero δ hδ
  obtain ⟨r, hr, hdistr, hrlarge⟩ := hlarge δ hδ
  have hqclose := hclose hq hdistq
  have hrclose := hclose hr hdistr
  rw [Real.dist_eq, hqzero, abs_lt] at hqclose
  rw [Real.dist_eq, abs_lt] at hrclose
  linarith [hqclose.1, hrclose.2]

theorem dist_replace_fst (p : ℝ × ℝ) (x : ℝ) : dist (x, p.2) p = dist x p.1 := by
  rw [Prod.dist_eq]
  exact max_eq_left (by simp)

theorem dist_replace_snd (p : ℝ × ℝ) (y : ℝ) : dist (p.1, y) p = dist y p.2 := by
  rw [Prod.dist_eq]
  exact max_eq_right (by simp)

theorem eq_zero_near_fA (p : ℝ × ℝ) (hp : p ∈ sq) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q ∈ sq, dist q p < δ ∧ fA q = 0 := by
  obtain ⟨x, hx, hxr, hxd⟩ := exists_irr_near hp.1 hδ
  refine ⟨(x, p.2), ⟨hx, hp.2⟩, (dist_replace_fst p x).trans_lt hxd, ?_⟩
  exact if_neg hxr

theorem eq_zero_near_fB (p : ℝ × ℝ) (hp : p ∈ sq) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q ∈ sq, dist q p < δ ∧ fB q = 0 := by
  obtain ⟨x, hx, hxr, hxd⟩ := exists_irr_near hp.1 hδ
  refine ⟨(x, p.2), ⟨hx, hp.2⟩, (dist_replace_fst p x).trans_lt hxd, ?_⟩
  exact if_neg (fun h : InteriorRational x ∧ InteriorRational p.2 => hxr h.1.1)

theorem fA_discontinuous {p : ℝ × ℝ} (hp : p ∈ sq) (hy : Rational p.2) :
    ¬ ContinuousWithinAt fA sq p := by
  apply not_continuous_of_oscillation (invDen_pos hy) (eq_zero_near_fA p hp)
  intro δ hδ
  obtain ⟨x, hx, hxd⟩ := exists_rat_near hp.1 hδ
  refine ⟨(x, p.2), ⟨⟨hx.2.1.le, hx.2.2.le⟩, hp.2⟩, (dist_replace_fst p x).trans_lt hxd, ?_⟩
  exact (if_pos hx.1 : fA (x, p.2) = invDen p.2).ge

theorem fB_discontinuous {p : ℝ × ℝ} (hp : p ∈ sq)
    (h : InteriorRational p.1 ∨ InteriorRational p.2) :
    ¬ ContinuousWithinAt fB sq p := by
  rcases h with hx | hy
  · apply not_continuous_of_oscillation (invDen_pos hx.1) (eq_zero_near_fB p hp)
    intro δ hδ
    obtain ⟨y, hy, hyd⟩ := exists_rat_near hp.2 hδ
    refine ⟨(p.1, y), ⟨hp.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩, (dist_replace_snd p y).trans_lt hyd, ?_⟩
    have hv : fB (p.1, y) = invDen y + invDen p.1 := if_pos (And.intro hx hy)
    rw [hv]
    linarith [invDen_nonneg y]
  · apply not_continuous_of_oscillation (invDen_pos hy.1) (eq_zero_near_fB p hp)
    intro δ hδ
    obtain ⟨x, hx, hxd⟩ := exists_rat_near hp.1 hδ
    refine ⟨(x, p.2), ⟨⟨hx.2.1.le, hx.2.2.le⟩, hp.2⟩, (dist_replace_fst p x).trans_lt hxd, ?_⟩
    have hv : fB (x, p.2) = invDen p.2 + invDen x := if_pos (And.intro hx hy)
    rw [hv]
    linarith [invDen_nonneg x]

theorem fA_continuous {p : ℝ × ℝ} (hy : ¬ Rational p.2) :
    ContinuousWithinAt fA sq p := by
  classical
  have hpval : fA p = 0 := by simp [fA, invDen_zero hy]
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := small_invDen_near (x := p.2) hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hbound : invDen q.2 < ε := by
    by_cases heq : q.2 = p.2
    · rwa [heq, invDen_zero hy]
    · exact hsmall hq.2 heq hd.2
  rw [Real.dist_eq, hpval, sub_zero, fA]
  split
  · rwa [abs_of_nonneg (invDen_nonneg q.2)]
  · simpa using hε

theorem fB_continuous {p : ℝ × ℝ}
    (hx : ¬ InteriorRational p.1) (hy : ¬ InteriorRational p.2) :
    ContinuousWithinAt fB sq p := by
  have hpval : fB p = 0 := if_neg (fun h : InteriorRational p.1 ∧ InteriorRational p.2 => hx h.1)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δx, hδx, hsmallx⟩ := small_invDen_near (x := p.1) hhalf
  obtain ⟨δy, hδy, hsmally⟩ := small_invDen_near (x := p.2) hhalf
  refine ⟨min δx δy, lt_min hδx hδy, ?_⟩
  intro q hq hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  rw [Real.dist_eq, hpval, sub_zero, fB]
  split
  next h =>
    -- On the nonzero branch, each coordinate is interior rational and differs from its limit.
    have hne₁ : q.1 ≠ p.1 := fun heq => hx (heq ▸ h.1)
    have hne₂ : q.2 ≠ p.2 := fun heq => hy (heq ▸ h.2)
    have h₁ := hsmallx hq.1 hne₁ (hd.1.trans_le (min_le_left _ _))
    have h₂ := hsmally hq.2 hne₂ (hd.2.trans_le (min_le_right _ _))
    rw [abs_of_nonneg (add_nonneg (invDen_nonneg q.2) (invDen_nonneg q.1))]
    linarith
  next =>
    simpa using hε

end OMA.ThomaeSquare

open OMA.ThomaeSquare

theorem OMA.solution : type_of% @OMA.S_mo_375255.main := by
  constructor
  · intro p hp
    constructor
    · intro h
      by_contra hy
      exact h (fA_continuous hy)
    · exact fA_discontinuous hp
  · intro p hp
    constructor
    · intro h
      by_contra h'
      exact h (fB_continuous (fun hx => h' (Or.inl hx)) (fun hy => h' (Or.inr hy)))
    · exact fB_discontinuous hp
