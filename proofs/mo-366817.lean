import OMAStatements.S_mo_366817
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X366

open OMA.S_mo_366817

variable {n m : ℕ}

theorem mr_le (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) (j : Fin m) (hj : 0 < V i j) :
    minRatio V p i ≤ p j / V i j := by
  unfold minRatio
  apply csInf_le
  · exact ((Set.toFinite _).image _).bddBelow
  · exact ⟨j, hj, rfl⟩

theorem mr_mem (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) (hV : ∃ j, 0 < V i j) :
    ∃ j, 0 < V i j ∧ minRatio V p i = p j / V i j := by
  unfold minRatio
  obtain ⟨j0, hj0⟩ := hV
  have hne : ((fun j => p j / V i j) '' {j : Fin m | 0 < V i j}).Nonempty := ⟨_, j0, hj0, rfl⟩
  obtain ⟨j, hj, he⟩ := hne.csInf_mem ((Set.toFinite _).image _)
  exact ⟨j, hj, he.symm⟩

theorem row_pos (V : Fin n → Fin m → ℝ) (hV0 : ∀ i j, 0 ≤ V i j) (hV1 : ∀ i, ∑ j, V i j = 1)
    (i : Fin n) : ∃ j, 0 < V i j := by
  by_contra h
  push Not at h
  have : ∑ j, V i j = 0 := Finset.sum_eq_zero (fun j _ => le_antisymm (h j) (hV0 i j))
  rw [hV1 i] at this
  norm_num at this

theorem mr_pos (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) (hV : ∃ j, 0 < V i j)
    (hp : ∀ j, 0 < p j) : 0 < minRatio V p i := by
  obtain ⟨j, hj, he⟩ := mr_mem V p i hV
  rw [he]; exact div_pos (hp j) hj

theorem mr_smul (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) (hV : ∃ j, 0 < V i j)
    (c : ℝ) (hc : 0 < c) : minRatio V (fun j => c * p j) i = c * minRatio V p i := by
  apply le_antisymm
  · obtain ⟨j, hj, he⟩ := mr_mem V p i hV
    rw [he, ← mul_div_assoc]
    exact mr_le V _ i j hj
  · obtain ⟨j, hj, he⟩ := mr_mem V (fun j => c * p j) i hV
    rw [he, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mr_le V p i j hj) hc.le

theorem mr_min (V : Fin n → Fin m → ℝ) (p p' : Fin m → ℝ) (i : Fin n) (hV : ∃ j, 0 < V i j) :
    minRatio V (fun j => min (p j) (p' j)) i = min (minRatio V p i) (minRatio V p' i) := by
  apply le_antisymm
  · apply le_min
    · obtain ⟨j, hj, he⟩ := mr_mem V p i hV
      rw [he]
      exact (mr_le V _ i j hj).trans (div_le_div_of_nonneg_right (min_le_left _ _) hj.le)
    · obtain ⟨j, hj, he⟩ := mr_mem V p' i hV
      rw [he]
      exact (mr_le V _ i j hj).trans (div_le_div_of_nonneg_right (min_le_right _ _) hj.le)
  · obtain ⟨j, hj, he⟩ := mr_mem V (fun j => min (p j) (p' j)) i hV
    rw [he, ← min_div_div_right hj.le]
    exact min_le_min (mr_le V p i j hj) (mr_le V p' i j hj)

theorem mr_max (V : Fin n → Fin m → ℝ) (p p' : Fin m → ℝ) (i : Fin n) (hV : ∃ j, 0 < V i j) :
    max (minRatio V p i) (minRatio V p' i) ≤ minRatio V (fun j => max (p j) (p' j)) i := by
  obtain ⟨j, hj, he⟩ := mr_mem V (fun j => max (p j) (p' j)) i hV
  rw [he, ← max_div_div_right hj.le]
  exact max_le_max (mr_le V p i j hj) (mr_le V p' i j hj)

theorem obj_smul (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j) (q p : Fin m → ℝ)
    (hp : ∀ j, 0 < p j) (c : ℝ) (hc : 0 < c) :
    obj V E (fun j => c * q j) (fun j => c * p j) =
      c * obj V E q p - c * Real.log c * ∑ i, ∑ j, E i j * q j := by
  unfold obj
  simp only [mr_smul V p _ (hV _) c hc]
  rw [← Finset.mul_sum]
  have : ∀ i, (∑ j, E i j * (c * q j)) * Real.log (c * minRatio V p i) =
      c * ((∑ j, E i j * q j) * Real.log (minRatio V p i)) + c * Real.log c * ∑ j, E i j * q j := by
    intro i
    rw [Real.log_mul hc.ne' (mr_pos V p i (hV i) hp).ne']
    have : ∑ j, E i j * (c * q j) = c * ∑ j, E i j * q j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem obj_scale (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j) (q p : Fin m → ℝ)
    (hp : ∀ j, 0 < p j) (c : ℝ) (hc : 0 < c) :
    obj V E q (fun j => c * p j) =
      c * ∑ j, p j - ∑ i, (∑ j, E i j * q j) * Real.log (minRatio V p i)
        - Real.log c * ∑ i, ∑ j, E i j * q j := by
  unfold obj
  simp only [mr_smul V p _ (hV _) c hc]
  have : ∀ i, (∑ j, E i j * q j) * Real.log (c * minRatio V p i) =
      ((∑ j, E i j * q j) * Real.log (minRatio V p i)) + Real.log c * ∑ j, E i j * q j := by
    intro i
    rw [Real.log_mul hc.ne' (mr_pos V p i (hV i) hp).ne']
    ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem submod (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j) (q q' p p' : Fin m → ℝ)
    (hab : ∀ i, ∑ j, E i j * q j ≤ ∑ j, E i j * q' j) (hb : ∀ i, 0 ≤ ∑ j, E i j * q' j)
    (hp : ∀ j, 0 < p j) (hp' : ∀ j, 0 < p' j) :
    obj V E q (fun j => min (p j) (p' j)) + obj V E q' (fun j => max (p j) (p' j)) ≤
      obj V E q p + obj V E q' p' := by
  unfold obj
  have hs : ∑ j, min (p j) (p' j) + ∑ j, max (p j) (p' j) = ∑ j, p j + ∑ j, p' j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => min_add_max _ _)
  have key : ∀ i, (∑ j, E i j * q j) * Real.log (minRatio V p i) +
      (∑ j, E i j * q' j) * Real.log (minRatio V p' i) ≤
      (∑ j, E i j * q j) * Real.log (minRatio V (fun j => min (p j) (p' j)) i) +
      (∑ j, E i j * q' j) * Real.log (minRatio V (fun j => max (p j) (p' j)) i) := by
    intro i
    set a := ∑ j, E i j * q j
    set b := ∑ j, E i j * q' j
    have h1 := mr_pos V p i (hV i) hp
    have h2 := mr_pos V p' i (hV i) hp'
    rw [mr_min V p p' i (hV i)]
    have hz := mr_max V p p' i (hV i)
    have hab' := hab i
    have hb' := hb i
    rcases le_total (minRatio V p i) (minRatio V p' i) with h | h
    · rw [min_eq_left h]
      have : Real.log (minRatio V p' i) ≤ Real.log (minRatio V (fun j => max (p j) (p' j)) i) :=
        Real.log_le_log h2 ((le_max_right _ _).trans hz)
      nlinarith
    · rw [min_eq_right h]
      have h3 : Real.log (minRatio V p i) ≤ Real.log (minRatio V (fun j => max (p j) (p' j)) i) :=
        Real.log_le_log h1 ((le_max_left _ _).trans hz)
      have h4 : Real.log (minRatio V p' i) ≤ Real.log (minRatio V p i) := Real.log_le_log h2 h
      nlinarith
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  linarith


theorem colsum (E : Fin n → Fin m → ℝ) (hE1 : ∀ j, ∑ i, E i j = 1) (q : Fin m → ℝ) :
    ∑ i, ∑ j, E i j * q j = ∑ j, q j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_mul, hE1 j, one_mul]

theorem min_sum (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j)
    (hE1 : ∀ j, ∑ i, E i j = 1) (hm : 0 < m) (q p : Fin m → ℝ) (hq : ∀ j, 0 < q j)
    (hmin : IsUniquePosMinimizer V E q p) : ∑ j, p j = ∑ j, q j := by
  have hp := hmin.1
  have hS : 0 < ∑ j, p j := Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hT : 0 < ∑ j, q j := Finset.sum_pos (fun j _ => hq j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  by_contra hne
  set S := ∑ j, p j
  set T := ∑ j, q j
  set c := T / S
  have hc : 0 < c := div_pos hT hS
  have hc1 : c ≠ 1 := by
    intro h; apply hne; rw [div_eq_one_iff_eq hS.ne'] at h; exact h.symm
  have h1 := hmin.2.1 (fun j => c * p j) (fun j => mul_pos hc (hp j))
  rw [obj_scale V E hV q p hp c hc, colsum E hE1] at h1
  have h0 : obj V E q p = S - ∑ i, (∑ j, E i j * q j) * Real.log (minRatio V p i) := rfl
  rw [h0] at h1
  have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hc) (by
    intro h; apply hc1; rw [inv_eq_one] at h; exact h)
  rw [Real.log_inv] at hl
  have hci : c⁻¹ = S / T := by simp [c]
  rw [hci] at hl
  have hcS : c * S = T := by simp [c]; field_simp
  have : T * (-Real.log c) < T * (S / T - 1) := mul_lt_mul_of_pos_left hl hT
  have e : T * (S / T - 1) = S - T := by field_simp
  rw [e] at this
  nlinarith

theorem min_homog (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j)
    (f : (Fin m → ℝ) → (Fin m → ℝ))
    (hf : ∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q))
    (q : Fin m → ℝ) (c : ℝ) (hq : ∀ j, 0 < q j) (hc : 0 < c) :
    f (fun j => c * q j) = fun j => c * f q j := by
  have hcq : ∀ j, 0 < c * q j := fun j => mul_pos hc (hq j)
  have h1 := hf _ hcq
  have h2 := hf q hq
  symm
  apply h1.2.2 _ (fun j => mul_pos hc (h2.1 j))
  have hx : ∀ j, 0 < f (fun j => c * q j) j / c := fun j => div_pos (h1.1 j) hc
  have e : f (fun j => c * q j) = fun j => c * (f (fun j => c * q j) j / c) := by
    funext j; field_simp
  have h3 := h2.2.1 _ hx
  conv_rhs => rw [e]
  rw [obj_smul V E hV q _ h2.1 c hc, obj_smul V E hV q _ hx c hc]
  have := mul_le_mul_of_nonneg_left h3 hc.le
  linarith

theorem min_mono (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j) (q q' p p' : Fin m → ℝ)
    (hab : ∀ i, ∑ j, E i j * q j ≤ ∑ j, E i j * q' j) (hb : ∀ i, 0 ≤ ∑ j, E i j * q' j)
    (h1 : IsUniquePosMinimizer V E q p) (h2 : IsUniquePosMinimizer V E q' p') :
    ∀ j, p j ≤ p' j := by
  have hs := submod V E hV q q' p p' hab hb h1.1 h2.1
  have hmax := h2.2.1 (fun j => max (p j) (p' j)) (fun j => (h1.1 j).trans_le (le_max_left _ _))
  have hmin : obj V E q (fun j => min (p j) (p' j)) ≤ obj V E q p := by linarith
  have := h1.2.2 _ (fun j => lt_min (h1.1 j) (h2.1 j)) hmin
  intro j
  have := congrFun this j
  rw [← this]; exact min_le_right _ _


noncomputable def rmax (hm : 0 < m) (a b : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
    (fun j => a j / b j)

noncomputable def rmin (hm : 0 < m) (a b : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
    (fun j => a j / b j)

theorem osc_eq (hm : 0 < m) (a b : Fin m → ℝ) :
    simplexOsc hm a b = rmax hm a b / rmin hm a b - 1 := rfl

theorem ratio_facts (hm : 0 < m) (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hs : ∑ j, a j = ∑ j, b j) :
    0 < rmin hm a b ∧ rmin hm a b ≤ 1 ∧ 1 ≤ rmax hm a b ∧
      ∀ j, rmin hm a b * b j ≤ a j ∧ a j ≤ rmax hm a b * b j := by
  have hj : ∀ j, rmin hm a b * b j ≤ a j ∧ a j ≤ rmax hm a b * b j := by
    intro j
    constructor
    · have : rmin hm a b ≤ a j / b j := Finset.inf'_le _ (Finset.mem_univ j)
      rwa [le_div_iff₀ (hb j)] at this
    · have : a j / b j ≤ rmax hm a b := Finset.le_sup' (fun j => a j / b j) (Finset.mem_univ j)
      rwa [div_le_iff₀ (hb j)] at this
  have hB : 0 < ∑ j, b j := Finset.sum_pos (fun j _ => hb j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_, ?_, hj⟩
  · unfold rmin
    obtain ⟨j, -, he⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty) (fun j => a j / b j)
    rw [he]
    exact div_pos (ha j) (hb j)
  · have : rmin hm a b * ∑ j, b j ≤ ∑ j, b j := by
      rw [Finset.mul_sum, ← hs]
      exact Finset.sum_le_sum (fun j _ => (hj j).1)
    nlinarith
  · have : ∑ j, b j ≤ rmax hm a b * ∑ j, b j := by
      rw [Finset.mul_sum]
      conv_lhs => rw [← hs]
      exact Finset.sum_le_sum (fun j _ => (hj j).2)
    nlinarith

theorem osc_nonneg (hm : 0 < m) (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hs : ∑ j, a j = ∑ j, b j) : 0 ≤ simplexOsc hm a b := by
  obtain ⟨h1, h2, h3, -⟩ := ratio_facts hm a b ha hb hs
  rw [osc_eq, sub_nonneg, le_div_iff₀ h1]
  linarith

theorem E_le_one (E : Fin n → Fin m → ℝ) (hE0 : ∀ i j, 0 ≤ E i j) (hE1 : ∀ j, ∑ i, E i j = 1)
    (i : Fin n) (j : Fin m) : E i j ≤ 1 := by
  rw [← hE1 j]
  exact Finset.single_le_sum (fun i _ => hE0 i j) (Finset.mem_univ i)

theorem contract (hm : 0 < m) (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j)
    (hE0 : ∀ i j, 0 ≤ E i j) (hE1 : ∀ j, ∑ i, E i j = 1)
    (f : (Fin m → ℝ) → (Fin m → ℝ))
    (hf : ∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q))
    (ε : ℝ) (hε : 0 < ε) (hεE : ∀ i j, ε ≤ E i j) (hε1 : ε ≤ 1)
    (q q' : Fin m → ℝ) (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (hsq : ∑ j, q j = 1) (hsq' : ∑ j, q' j = 1) :
    simplexOsc hm (f q) (f q') ≤ (1 - ε) * simplexOsc hm q q' := by
  obtain ⟨hμ0, hμ1, hM1, hqj⟩ := ratio_facts hm q q' hq hq' (by rw [hsq, hsq'])
  set μ := rmin hm q q'
  set M := rmax hm q q'
  have hEq' : ∀ i, ∑ j, E i j * q' j ≤ 1 := by
    intro i
    rw [← hsq']
    exact Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (hq' j).le (E_le_one E hE0 hE1 i j))
  have hEq'0 : ∀ i, 0 ≤ ∑ j, E i j * q' j :=
    fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hE0 i j) (hq' j).le)
  have hEq0 : ∀ i, 0 ≤ ∑ j, E i j * q j :=
    fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hE0 i j) (hq j).le)
  have hlow : ∀ i, μ * ∑ j, E i j * q' j + ε * (1 - μ) ≤ ∑ j, E i j * q j := by
    intro i
    have : ε * (1 - μ) ≤ ∑ j, E i j * (q j - μ * q' j) := by
      have e : ε * (1 - μ) = ∑ j, ε * (q j - μ * q' j) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq, hsq', mul_one]
      rw [e]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hεE i j)
        (by linarith [(hqj j).1]))
    have e2 : ∑ j, E i j * (q j - μ * q' j) = ∑ j, E i j * q j - μ * ∑ j, E i j * q' j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  have hup : ∀ i, ∑ j, E i j * q j + ε * (M - 1) ≤ M * ∑ j, E i j * q' j := by
    intro i
    have : ε * (M - 1) ≤ ∑ j, E i j * (M * q' j - q j) := by
      have e : ε * (M - 1) = ∑ j, ε * (M * q' j - q j) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq, hsq', mul_one]
      rw [e]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hεE i j)
        (by linarith [(hqj j).2]))
    have e2 : ∑ j, E i j * (M * q' j - q j) = M * ∑ j, E i j * q' j - ∑ j, E i j * q j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  set β := μ + ε * (1 - μ)
  set α := M - ε * (M - 1)
  have hβ : 0 < β := by nlinarith
  have hα : 0 < α := by nlinarith
  have hβμ : μ ≤ β := by nlinarith
  have hαβ : α - β = (1 - ε) * (M - μ) := by ring
  have hsc : ∀ c : ℝ, ∀ i, ∑ j, E i j * (c * q' j) = c * ∑ j, E i j * q' j := by
    intro c i
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have m1 := min_mono V E hV (fun j => β * q' j) q (f (fun j => β * q' j)) (f q)
    (by
      intro i; rw [hsc]
      have := hlow i
      have := hEq' i
      have := hEq'0 i
      nlinarith)
    hEq0 (hf _ (fun j => mul_pos hβ (hq' j))) (hf q hq)
  have m2 := min_mono V E hV q (fun j => α * q' j) (f q) (f (fun j => α * q' j))
    (by
      intro i; rw [hsc]
      have := hup i
      have := mul_nonneg (mul_nonneg hε.le (sub_nonneg.2 hM1)) (sub_nonneg.2 (hEq' i))
      nlinarith)
    (fun i => by rw [hsc]; exact mul_nonneg hα.le (hEq'0 i)) (hf q hq)
    (hf _ (fun j => mul_pos hα (hq' j)))
  rw [min_homog V E hV f hf q' β hq' hβ] at m1
  rw [min_homog V E hV f hf q' α hq' hα] at m2
  have hfq' := (hf q' hq').1
  have hR : rmax hm (f q) (f q') ≤ α := by
    unfold rmax
    apply Finset.sup'_le
    intro j _
    rw [div_le_iff₀ (hfq' j)]; exact m2 j
  have hr : β ≤ rmin hm (f q) (f q') := by
    unfold rmin
    apply Finset.le_inf'
    intro j _
    rw [le_div_iff₀ (hfq' j)]; exact m1 j
  have hr0 : 0 < rmin hm (f q) (f q') := hβ.trans_le hr
  rw [osc_eq, osc_eq]
  have s1 : rmax hm (f q) (f q') / rmin hm (f q) (f q') ≤ α / β :=
    div_le_div₀ hα.le hR hβ hr
  have s2 : α / β - 1 = (1 - ε) * (M - μ) / β := by
    rw [← hαβ]; field_simp
  have s3 : (1 - ε) * (M - μ) / β ≤ (1 - ε) * (M - μ) / μ :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) hμ0 hβμ
  have s4 : (1 - ε) * (M / μ - 1) = (1 - ε) * (M - μ) / μ := by
    field_simp
  linarith


theorem absdiff (hm : 0 < m) (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hsa : ∑ j, a j = 1) (hsb : ∑ j, b j = 1) (j : Fin m) :
    |a j - b j| ≤ simplexOsc hm a b := by
  obtain ⟨hμ0, hμ1, hM1, hj⟩ := ratio_facts hm a b ha hb (by rw [hsa, hsb])
  rw [osc_eq]
  set μ := rmin hm a b
  set M := rmax hm a b
  have hb1 : b j ≤ 1 := by
    rw [← hsb]; exact Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ j)
  have h1 : M ≤ M / μ := le_div_self (by linarith) hμ0 hμ1
  have h2 : 2 - μ ≤ M / μ := by
    rw [le_div_iff₀ hμ0]; nlinarith
  have e1 := (hj j).1
  have e2 := (hj j).2
  rw [abs_sub_le_iff]
  constructor
  · nlinarith [(hb j).le]
  · nlinarith [(hb j).le]

theorem converge (hm : 0 < m) (V E : Fin n → Fin m → ℝ) (hV : ∀ i, ∃ j, 0 < V i j)
    (hE0 : ∀ i j, 0 ≤ E i j) (hE1 : ∀ j, ∑ i, E i j = 1)
    (f : (Fin m → ℝ) → (Fin m → ℝ))
    (hf : ∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q))
    (ε : ℝ) (hε : 0 < ε) (hεE : ∀ i j, ε ≤ E i j) (hε1 : ε ≤ 1)
    (p0 : Fin m → ℝ) (hp0 : ∀ j, 0 < p0 j) (hs0 : ∑ j, p0 j = 1) :
    ∃ pStar : Fin m → ℝ,
      Tendsto (fun t => f^[t] p0) atTop (𝓝 pStar) ∧
      ∀ (t : ℕ) (j : Fin m),
        |f^[t] p0 j - pStar j| ≤ ((1 - ε) ^ t / ε) * simplexOsc hm (f p0) p0 := by
  have hu : ∀ t, (∀ j, 0 < f^[t] p0 j) ∧ ∑ j, f^[t] p0 j = 1 := by
    intro t
    induction t with
    | zero => exact ⟨hp0, hs0⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.1).1, by rw [min_sum V E hV hE1 hm _ _ ih.1 (hf _ ih.1), ih.2]⟩
  set w := simplexOsc hm (f p0) p0
  have hw : 0 ≤ w := osc_nonneg hm _ _ (hf p0 hp0).1 hp0
    (by rw [min_sum V E hV hE1 hm _ _ hp0 (hf p0 hp0)])
  have hstep : ∀ t, simplexOsc hm (f^[t+1] p0) (f^[t] p0) ≤ (1 - ε) ^ t * w := by
    intro t
    induction t with
    | zero => simp [w]
    | succ t ih =>
      have e1 : f^[t + 1 + 1] p0 = f (f^[t+1] p0) := Function.iterate_succ_apply' _ _ _
      have e2 : f^[t + 1] p0 = f (f^[t] p0) := Function.iterate_succ_apply' _ _ _
      rw [e1]
      conv_lhs => rw [show simplexOsc hm (f (f^[t+1] p0)) (f^[t+1] p0) =
        simplexOsc hm (f (f^[t+1] p0)) (f (f^[t] p0)) by rw [← e2]]
      have hc := contract hm V E hV hE0 hE1 f hf ε hε hεE hε1 _ _ (hu (t+1)).1 (hu t).1
        (hu (t+1)).2 (hu t).2
      rw [← e2] at hc ⊢
      calc _ ≤ (1 - ε) * simplexOsc hm (f^[t + 1] p0) (f^[t] p0) := hc
        _ ≤ (1 - ε) * ((1 - ε) ^ t * w) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - ε) ^ (t + 1) * w := by ring
  have hdist : ∀ t, dist (f^[t] p0) (f^[t+1] p0) ≤ w * (1 - ε) ^ t := by
    intro t
    rw [dist_pi_le_iff (mul_nonneg hw (pow_nonneg (by linarith) _))]
    intro j
    rw [Real.dist_eq, abs_sub_comm]
    calc _ ≤ simplexOsc hm (f^[t+1] p0) (f^[t] p0) :=
          absdiff hm _ _ (hu (t+1)).1 (hu t).1 (hu (t+1)).2 (hu t).2 j
      _ ≤ (1 - ε) ^ t * w := hstep t
      _ = w * (1 - ε) ^ t := by ring
  have hr : 1 - ε < 1 := by linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 - ε) w hr hdist)
  refine ⟨L, hL, fun t j => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto (1 - ε) w hr hdist hL t
  have h2 := dist_le_pi_dist (f^[t] p0) L j
  rw [Real.dist_eq] at h2
  have e : w * (1 - ε) ^ t / (1 - (1 - ε)) = ((1 - ε) ^ t / ε) * w := by
    rw [sub_sub_cancel]; ring
  linarith

theorem klem (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    a - a * Real.log a ≤ x - a * Real.log x ∧
      (x - a * Real.log x ≤ a - a * Real.log a → x = a) := by
  have e : Real.log x = Real.log a + Real.log (x / a) := by
    rw [Real.log_div hx.ne' ha.ne']; ring
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have h2 : a * Real.log (x / a) ≤ x - a := by
    have := mul_le_mul_of_nonneg_left h1 ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at this; exact this
  refine ⟨by rw [e]; nlinarith, fun h => ?_⟩
  by_contra hne
  have h3 := Real.log_lt_sub_one_of_pos (div_pos hx ha) (by
    intro h'; apply hne; rw [div_eq_one_iff_eq ha.ne'] at h'; exact h')
  have h4 : a * Real.log (x / a) < x - a := by
    have := mul_lt_mul_of_pos_left h3 ha
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at this; exact this
  rw [e] at h
  nlinarith

theorem two_part :
    let V2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    let E2 : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then 1 else 0
    let swap2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q i => q (1 - i)
    (∀ i j, 0 ≤ V2 i j) ∧ (∀ i, ∑ j : Fin 2, V2 i j = 1) ∧
    (∀ i j, 0 ≤ E2 i j) ∧ (∀ j, ∑ i : Fin 2, E2 i j = 1) ∧
    (∀ q : Fin 2 → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V2 E2 q (swap2 q)) ∧
    (∀ q : Fin 2 → ℝ, q 0 ≠ q 1 → ¬ ∃ L : Fin 2 → ℝ, Tendsto (fun t => swap2^[t] q) atTop (𝓝 L)) := by
  intro V2 E2 swap2
  have hV0 : ∀ i j, 0 ≤ V2 i j := by
    intro i j; simp only [V2]; split_ifs <;> norm_num
  have hV1 : ∀ i, ∑ j : Fin 2, V2 i j = 1 := by
    intro i; simp only [V2]; fin_cases i <;> simp
  have hmr : ∀ (p : Fin 2 → ℝ) (i : Fin 2), minRatio V2 p i = p i := by
    intro p i
    obtain ⟨j, hj, he⟩ := mr_mem V2 p i (row_pos V2 hV0 hV1 i)
    have hji : i = j := by
      by_contra h; simp only [V2, h, if_false] at hj; exact lt_irrefl _ hj
    rw [he, ← hji]; simp [V2]
  have hobj : ∀ q p : Fin 2 → ℝ, obj V2 E2 q p =
      (p 1 - q 0 * Real.log (p 1)) + (p 0 - q 1 * Real.log (p 0)) := by
    intro q p
    unfold obj
    simp only [hmr, Fin.sum_univ_two, E2]
    simp
    ring
  have hs0 : ∀ q : Fin 2 → ℝ, swap2 q 0 = q 1 := fun q => rfl
  have hs1 : ∀ q : Fin 2 → ℝ, swap2 q 1 = q 0 := fun q => rfl
  refine ⟨hV0, hV1, ?_, ?_, ?_, ?_⟩
  · intro i j; simp only [E2]; split_ifs <;> norm_num
  · intro j; simp only [E2]; fin_cases j <;> simp [Fin.sum_univ_two]
  · intro q hq
    refine ⟨fun j => hq _, ?_, ?_⟩
    · intro p' hp'
      rw [hobj, hobj, hs0, hs1]
      have := (klem (q 0) (p' 1) (hq 0) (hp' 1)).1
      have := (klem (q 1) (p' 0) (hq 1) (hp' 0)).1
      linarith
    · intro p' hp' hle
      rw [hobj, hobj, hs0, hs1] at hle
      have k1 := klem (q 0) (p' 1) (hq 0) (hp' 1)
      have k2 := klem (q 1) (p' 0) (hq 1) (hp' 0)
      have a1 := k1.2 (by linarith [k2.1])
      have a2 := k2.2 (by linarith [k1.1])
      funext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; rw [a2, hs0]
      · simp only [Fin.mk_one, Fin.isValue]; rw [a1, hs1]
  · intro q hq ⟨L, hL⟩
    have hss : swap2 (swap2 q) = q := by
      funext j; fin_cases j <;> rfl
    have hev : ∀ t, swap2^[2 * t] q = q := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, hss]
    have hod : ∀ t, swap2^[2 * t + 1] q = swap2 q := by
      intro t
      rw [Function.iterate_succ_apply', hev]
    have m1 : StrictMono (fun t : ℕ => 2 * t) := fun a b h => by simp only; omega
    have m2 : StrictMono (fun t : ℕ => 2 * t + 1) := fun a b h => by simp only; omega
    have t1 := hL.comp m1.tendsto_atTop
    have t2 := hL.comp m2.tendsto_atTop
    have e1 : ((fun t => swap2^[t] q) ∘ fun t : ℕ => 2 * t) = fun _ => q := by
      funext t; exact hev t
    have e2 : ((fun t => swap2^[t] q) ∘ fun t : ℕ => 2 * t + 1) = fun _ => swap2 q := by
      funext t; exact hod t
    rw [e1] at t1
    rw [e2] at t2
    have u1 := tendsto_nhds_unique t1 tendsto_const_nhds
    have u2 := tendsto_nhds_unique t2 tendsto_const_nhds
    apply hq
    have := congrFun (u1.symm.trans u2) 0
    rw [this, hs0]

end OMA.X366

open OMA.X366 in
theorem OMA.solution : type_of% @OMA.S_mo_366817.main := by
  refine ⟨?_, two_part⟩
  intro n m hn hm V E f hV0 hV1 hE0 hE1 hf
  have hV := fun i => row_pos V hV0 hV1 i
  have hsum : ∀ q q' : Fin m → ℝ, (∀ j, q j ≤ q' j) →
      ∀ i, ∑ j, E i j * q j ≤ ∑ j, E i j * q' j :=
    fun q q' h i => Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hE0 i j))
  have hnn : ∀ q' : Fin m → ℝ, (∀ j, 0 ≤ q' j) → ∀ i, 0 ≤ ∑ j, E i j * q' j :=
    fun q' h i => Finset.sum_nonneg (fun j _ => mul_nonneg (hE0 i j) (h j))
  refine ⟨fun q hq => min_sum V E hV hE1 hm q _ hq (hf q hq),
    fun q c hq hc => min_homog V E hV f hf q c hq hc, ?_, ?_, ?_⟩
  · intro q q' p p' hq'0 hqq' hp hp'
    exact submod V E hV q q' p p' (hsum q q' hqq') (hnn q' hq'0) hp hp'
  · intro q q' hq hqq'
    have hq' : ∀ j, 0 < q' j := fun j => (hq j).trans_le (hqq' j)
    exact min_mono V E hV q q' _ _ (hsum q q' hqq') (hnn q' (fun j => (hq' j).le))
      (hf q hq) (hf q' hq')
  · intro ε hε hεE
    have hε1 : ε ≤ 1 := (hεE ⟨0, hn⟩ ⟨0, hm⟩).trans (E_le_one E hE0 hE1 _ _)
    exact ⟨hε1, fun q q' hq hq' hs hs' => contract hm V E hV hE0 hE1 f hf ε hε hεE hε1 q q' hq hq' hs hs',
      fun p0 hp0 hs0 => converge hm V E hV hE0 hE1 f hf ε hε hεE hε1 p0 hp0 hs0⟩
