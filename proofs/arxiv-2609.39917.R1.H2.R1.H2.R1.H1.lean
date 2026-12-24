import OMAReductions.R_arxiv_2609_39917_R1_H2_R1_H2_R1
import Mathlib

/-!
# Integral fibers with a difference representation of the kernel

This proof applies in arbitrary rank. Coupling finitely supported integer
distributions on a common ordered grid proves a simultaneous discrete
Prékopa–Leindler inequality. The curvature coefficients of n log n weight
counts of constant subintervals. Balanced rounding decreases their total.
Slicing gives the higher-dimensional inequality. An additive section and
the difference constraints then give the result for fibers.

The counting and rounding argument is shared with the rank-three proof.
The section and potential transport lemmas are due to codex 4e1cd5b1.
-/


namespace FlowGrid
open Finset
variable {k D : ℕ}

def balanced (x : Fin k → ℤ) (j : Fin k) : ℤ :=
  ((∑ i, x i) + (j.val : ℤ)) / (k : ℤ)

theorem balanced_mono (hk : 0 < k) {x y : Fin k → ℤ} (h : ∀ i, x i ≤ y i)
    (j : Fin k) : balanced x j ≤ balanced y j := by
  exact Int.ediv_le_ediv (by exact_mod_cast hk)
    (add_le_add_left (sum_le_sum (fun i _ => h i)) _)

/-- Increasing the total by one drops the first summand and appends that
same summand plus one. This remains true for negative totals. -/
private theorem sum_step (hk : 0 < k) (s : ℤ) :
    (∑ j : Fin k, (s + 1 + (j.val : ℤ)) / (k : ℤ)) =
    (∑ j : Fin k, (s + (j.val : ℤ)) / (k : ℤ)) + 1 := by
  cases k with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => (s + (j.val : ℤ)) / (↑(n+1) : ℤ))]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, add_zero]
    have aux (i : ℕ) : s + 1 + (i : ℤ) = s + ((i : ℤ) + 1) := by omega
    simp_rw [aux]
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
    omega

private theorem floor_sum (hk : 0 < k) (s : ℤ) :
    (∑ j : Fin k, (s + (j.val : ℤ)) / (k : ℤ)) = s := by
  induction s using Int.induction_on with
  | zero =>
    exact sum_eq_zero fun j _ => Int.ediv_eq_zero_of_lt (by omega) (by omega)
  | succ n ih => rw [sum_step hk, ih]
  | pred n ih =>
    have h := sum_step hk (-(n : ℤ)-1)
    rw [sub_add_cancel, ih] at h
    omega

theorem balanced_sum (hk : 0 < k) (x : Fin k → ℤ) :
    ∑ j, balanced x j = ∑ i, x i :=
  floor_sum hk _

theorem balanced_card (hk : 0 < k) {x y : Fin k → ℤ} (h : ∀ i, x i ≤ y i) :
    (univ.filter (fun j => balanced x j = balanced y j)).card ≤
    (univ.filter (fun i => x i = y i)).card := by
  have pos : 0 < (k : ℤ) := by exact_mod_cast hk
  by_cases small : (∑ i, y i) ≤ (∑ i, x i) + (k : ℤ)
  · have step (i : Fin k) : balanced y i ≤ balanced x i + 1 := by
      have u := Int.ediv_le_ediv pos (show (∑ j, y j) + (i.val : ℤ) ≤
          ((∑ j, x j) + (i.val : ℤ)) + (k : ℤ) by omega)
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self pos.ne'] at u
      exact u
    have comp : (∑ i, ((if balanced x i = balanced y i then (1:ℤ) else 0) +
            (balanced y i - balanced x i))) ≤
        ∑ i, ((if x i = y i then (1:ℤ) else 0) + (y i - x i)) := by
      refine sum_le_sum fun i _ => ?_
      have := step i
      have := h i
      split_ifs <;> omega
    simp only [sum_add_distrib, sum_sub_distrib, sum_boole, balanced_sum hk] at comp
    omega
  · have strict (i : Fin k) : balanced x i ≠ balanced y i := by
      have u := Int.ediv_le_ediv pos (show ((∑ j, x j) + (i.val : ℤ)) + (k : ℤ) ≤
          (∑ j, y j) + (i.val : ℤ) by omega)
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self pos.ne'] at u
      unfold balanced
      omega
    simp [strict]

end FlowGrid

namespace FlowGrid
open Finset
variable {D : ℕ}

def multiplicity (X : Fin D → ℤ) (t : ℤ) : ℕ :=
  (univ.filter (fun a => X a = t)).card

/-- Each fiber of a monotone sequence is an interval. Within a fiber
of size k there are exactly k - d starting positions for a step of d. -/
theorem block_count (X : Fin D → ℤ) (hx : Monotone X) (d : ℕ) :
    (∑ t ∈ univ.image X, (multiplicity X t - d)) =
      (univ.filter (fun p : Fin D × Fin D =>
        p.1.val + d = p.2.val ∧ X p.1 = X p.2)).card := by
  let P := univ.filter (fun p : Fin D × Fin D =>
    p.1.val + d = p.2.val ∧ X p.1 = X p.2)
  have hm : (P : Set (Fin D × Fin D)).MapsTo (fun p => X p.1) (univ.image X) := by
    intro p _
    exact mem_image_of_mem X (mem_univ p.1)
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro t ht
  let S := univ.filter (fun i => X i = t)
  have hs : S.Nonempty := by
    obtain ⟨i,hi,hit⟩ := mem_image.mp ht
    exact ⟨i, mem_filter.mpr ⟨hi,hit⟩⟩
  let l := S.min' hs
  let r := S.max' hs
  have xl : X l = t := (mem_filter.mp (S.min'_mem hs)).2
  have xr : X r = t := (mem_filter.mp (S.max'_mem hs)).2
  have fiber (i : Fin D) : X i = t ↔ l.val ≤ i.val ∧ i.val ≤ r.val := by
    constructor
    · intro h
      have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
      exact ⟨S.min'_le i hi, S.le_max' i hi⟩
    · rintro ⟨h₁,h₂⟩
      exact le_antisymm ((hx (show i ≤ r from h₂)).trans xr.le)
        (xl.ge.trans (hx (show l ≤ i from h₁)))
  have count : multiplicity X t = r.val + 1 - l.val := by
    change S.card = _
    rw [← card_range (r.val + 1 - l.val)]
    refine card_bij (fun i _ => i.val - l.val) ?_ ?_ ?_
    · intro i hi
      have := (fiber i).mp (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    · intro i hi j hj eq
      have := (fiber i).mp (mem_filter.mp hi).2
      have := (fiber j).mp (mem_filter.mp hj).2
      exact Fin.ext (by omega)
    · intro a ha
      have := mem_range.mp ha
      refine ⟨⟨l.val + a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · exact (fiber _).mpr (by simp only; omega)
      · simp
  rw [count, ← card_range (r.val + 1 - l.val - d)]
  symm
  have pairs (p : Fin D × Fin D) :
      p ∈ P.filter (fun p => X p.1 = t) ↔
        p.1.val + d = p.2.val ∧ l.val ≤ p.1.val ∧ p.2.val ≤ r.val := by
    simp only [P, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hd,he⟩,ht⟩
      exact ⟨hd, ((fiber _).mp ht).1, ((fiber _).mp (he.symm.trans ht)).2⟩
    · rintro ⟨hd,hl,hr⟩
      have a := (fiber p.1).mpr (by omega)
      have b := (fiber p.2).mpr (by omega)
      exact ⟨⟨hd, a.trans b.symm⟩,a⟩
  refine card_bij (fun p _ => p.1.val - l.val) ?_ ?_ ?_
  · intro p hp
    have := (pairs p).mp hp
    exact mem_range.mpr (by omega)
  · intro p hp q hq eq
    have := (pairs p).mp hp
    have := (pairs q).mp hq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro a ha
    have := mem_range.mp ha
    refine ⟨(⟨l.val + a, by omega⟩, ⟨l.val + a + d, by omega⟩), (pairs _).mpr ?_, ?_⟩
    · refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
      change l.val + a + d ≤ r.val
      omega
    · simp

end FlowGrid

namespace FlowGrid

open Finset

variable {D : ℕ}

theorem grid_exists (s : Finset ℤ) (f : ℤ → ℕ) (hpos : 0 < ∑ t ∈ s, f t)
    (hD : (∑ t ∈ s, f t) ∣ D) :
    ∃ X : Fin D → ℤ, Monotone X ∧ (∀ a, X a ∈ s ∧ 0 < f (X a)) ∧
      ∀ t ∈ s, (∑ u ∈ s, f u) * (univ.filter (fun a => X a = t)).card = D * f t := by
  let k := D / (∑ t ∈ s, f t)
  have hk : D = (∑ t ∈ s, f t) * k := by
    obtain ⟨c, hc⟩ := hD
    unfold k
    rw [hc, Nat.mul_div_cancel_left _ hpos]
  -- Give each value t exactly k * f t labels and sort by the value.
  let T := Σ t : s, Fin (k * f t.val)
  have hc : Fintype.card T = D := by
    unfold T
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.mul_sum, hk, mul_comm k, ← Finset.sum_attach s f]
    rfl
  let e : Fin D ≃ T := (Fintype.equivFinOfCardEq hc).symm
  let y (a : Fin D) : ℤ := (e a).1.val
  let E : Fin D ≃ T := (Tuple.sort y).trans e
  let X (a : Fin D) : ℤ := (E a).1.val
  refine ⟨X, Tuple.monotone_sort y, ?_, ?_⟩
  · intro a
    refine ⟨(E a).1.property, ?_⟩
    exact (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (E a).2.isLt))
  · intro t ht
    have hcard : (univ : Finset (Fin (k * f t))).card =
        (univ.filter (fun a => X a = t)).card := by
      apply Finset.card_bij (fun i _ => E.symm ⟨⟨t, ht⟩, i⟩)
      · intro i _
        exact mem_filter.mpr ⟨mem_univ _, by simp [X]⟩
      · intro i _ j _ hij
        exact eq_of_heq (Sigma.mk.inj (E.symm.injective hij)).2
      · intro a ha
        have h := (mem_filter.mp ha).2
        change (E a).1.val = t at h
        generalize hEa : E a = v at h
        obtain ⟨⟨u, hu⟩, i⟩ := v
        change u = t at h
        subst u
        exact ⟨i, mem_univ _, E.injective (by rw [E.apply_symm_apply, hEa])⟩
    rw [← hcard, card_univ, Fintype.card_fin, ← Nat.mul_assoc, ← hk]

end FlowGrid

namespace FlowGrid
open Finset
variable {k D : ℕ}

noncomputable def nlog (n : ℕ) : ℝ := n * Real.log (n : ℝ)

noncomputable def curvature (d : ℕ) : ℝ :=
  (nlog (d+2) - nlog (d+1)) - (nlog (d+1) - nlog d)

theorem nlog_expand {n : ℕ} (h : n ≤ D) :
    nlog n = ∑ d ∈ range D, ((n - (d+1) : ℕ) : ℝ) * curvature d := by
  have main (m : ℕ) : nlog m =
      ∑ d ∈ range m, ((m - (d+1) : ℕ) : ℝ) * curvature d := by
    induction m with
    | zero => simp [nlog]
    | succ m ih =>
      have hd : (∑ d ∈ range m, curvature d) = nlog (m+1) - nlog m := by
        have h := sum_range_sub (fun d => nlog (d+1) - nlog d) m
        simpa [curvature, show nlog 0 = 0 by simp [nlog],
          show nlog 1 = 0 by simp [nlog]] using h
      rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      calc
        nlog (m+1) = nlog m + ∑ d ∈ range m, curvature d := by rw [hd]; ring
        _ = _ := by
          rw [ih, ← sum_add_distrib]
          refine sum_congr rfl fun d hdm => ?_
          have := mem_range.mp hdm
          rw [show m+1-(d+1) = m-(d+1)+1 by omega, Nat.cast_add, Nat.cast_one]
          ring
  refine (main n).trans (sum_subset (range_mono h) ?_)
  intro d _ hd
  rw [mem_range] at hd
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ d+1), Nat.cast_zero, zero_mul]

theorem curvature_nonneg (d : ℕ) : 0 ≤ curvature d := by
  have h := Real.convexOn_mul_log.2
    (show (d : ℝ) ∈ Set.Ici 0 by rw [Set.mem_Ici]; positivity)
    (show ((d+2 : ℕ) : ℝ) ∈ Set.Ici 0 by rw [Set.mem_Ici]; positivity)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2 : ℝ) * d + 1/2 * ((d+2 : ℕ) : ℝ) = ((d+1 : ℕ) : ℝ) by
        push_cast; ring] at h
  unfold curvature nlog
  linarith


noncomputable def massLog (X : Fin D → ℤ) : ℝ :=
  ∑ t ∈ univ.image X, nlog (multiplicity X t)

def samePairs (X : Fin D → ℤ) (d : ℕ) : ℕ :=
  (univ.filter (fun p : Fin D × Fin D => p.1.val + d = p.2.val ∧ X p.1 = X p.2)).card

theorem mass_expand (X : Fin D → ℤ) (hx : Monotone X) :
    massLog X = ∑ d ∈ range D, (samePairs X (d+1) : ℝ) * curvature d := by
  unfold massLog
  have h (t : ℤ) : multiplicity X t ≤ D := by
    simpa [multiplicity] using card_filter_le univ (fun a => X a = t)
  simp_rw [fun t => nlog_expand (h t)]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, ← Nat.cast_sum, block_count X hx]
  rfl

theorem same_le (X Y : Fin k → Fin D → ℤ)
    (hc : ∀ a b : Fin D, a ≤ b →
      (univ.filter (fun i => Y i a = Y i b)).card ≤
      (univ.filter (fun i => X i a = X i b)).card) (d : ℕ) :
    ∑ i, samePairs (Y i) d ≤ ∑ i, samePairs (X i) d := by
  have count (Z : Fin D → ℤ) : samePairs Z d = ∑ p : Fin D × Fin D,
      if p.1.val + d = p.2.val ∧ Z p.1 = Z p.2 then 1 else 0 := by
    simp [samePairs, sum_boole]
  simp_rw [count]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  by_cases h : p.1.val + d = p.2.val
  · simpa [h, sum_boole] using hc p.1 p.2 (Fin.le_iff_val_le_val.mpr (by omega))
  · simp [h]

theorem mass_le (hk : 0 < k) (X : Fin k → Fin D → ℤ) (hx : ∀ i, Monotone (X i)) :
    ∑ j : Fin k, massLog (fun a => balanced (fun i => X i a) j) ≤ ∑ i, massLog (X i) := by
  let Y (j : Fin k) (a : Fin D) := balanced (fun i => X i a) j
  have hy (j) : Monotone (Y j) := by
    intro a b hab
    exact balanced_mono hk (x := fun i => X i a) (y := fun i => X i b) (fun i => hx i hab) j
  have he (d : ℕ) := same_le X Y (fun a b hab =>
    balanced_card hk (x := fun i => X i a) (y := fun i => X i b) (fun i => hx i hab)) d
  change ∑ j, massLog (Y j) ≤ _
  simp_rw [fun j => mass_expand (Y j) (hy j), fun i => mass_expand (X i) (hx i)]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he (d+1)) (curvature_nonneg d)

end FlowGrid

namespace FlowGrid
open Finset
variable {D : ℕ}

theorem in_log (T : Finset ℤ) (g : ℤ → ℕ) (X : Fin D → ℤ) (hD : 0 < D)
    (hx : ∀ a, X a ∈ T ∧ 0 < g (X a))
    (hm : ∀ t ∈ T, (∑ u ∈ T, g u) * (univ.filter (fun a => X a = t)).card = D * g t) :
    (∑ a, Real.log (g (X a) : ℝ)) = massLog X +
      D * (Real.log ((∑ t ∈ T, g t : ℕ) : ℝ) - Real.log (D : ℝ)) := by
  let S := ∑ t ∈ T, g t
  have term (a : Fin D) : Real.log (g (X a) : ℝ) =
      Real.log (multiplicity X (X a) : ℝ) + (Real.log (S : ℝ) - Real.log (D : ℝ)) := by
    have e : S * multiplicity X (X a) = D * g (X a) := hm _ (hx a).1
    have nz : S * multiplicity X (X a) ≠ 0 :=
      e.symm ▸ (Nat.mul_pos hD (hx a).2).ne'
    have hS : (S : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul nz
    have hM : (multiplicity X (X a) : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul nz
    have hG : (g (X a) : ℝ) ≠ 0 := by exact_mod_cast (hx a).2.ne'
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have he := congrArg (fun n : ℕ => Real.log (n : ℝ)) e
    simp only [Nat.cast_mul, Real.log_mul hS hM, Real.log_mul hD' hG] at he
    linarith
  have mass : (∑ a, Real.log (multiplicity X (X a) : ℝ)) = massLog X := by
    have maps : (↑(univ : Finset (Fin D)) : Set (Fin D)).MapsTo X (univ.image X) :=
      fun i _ => mem_image_of_mem X (mem_univ i)
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun t _ => ?_
    have he : (∑ a ∈ univ.filter (fun a => X a = t), Real.log (multiplicity X (X a) : ℝ)) =
        ∑ _a ∈ univ.filter (fun a => X a = t), Real.log (multiplicity X t : ℝ) := by
      exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    rw [he, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [term]
  rw [sum_add_distrib, mass, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

end FlowGrid

namespace FlowGrid
open Finset
variable {D : ℕ}

private theorem sum_output (X : Fin D → ℤ) (h : ℤ → ℝ) :
    (∑ a, h (X a)) = ∑ t ∈ univ.image X, (multiplicity X t : ℝ) * h t := by
  simp only [multiplicity, ← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp

private theorem log_cell {m g S d : ℝ} (hm : 0 < m) (hg : 0 < g) (hs : 0 < S)
    (hd : 0 < d) :
    m * Real.log g ≤ m * Real.log m + m * (Real.log S - Real.log d) + (d/S)*g - m := by
  have h := Real.log_le_sub_one_of_pos (show 0 < g*d/(m*S) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hg.ne' hd.ne',
    Real.log_mul hm.ne' hs.ne'] at h
  have z := mul_le_mul_of_nonneg_left h hm.le
  rw [mul_sub m (g*d/(m*S)), show m * (g*d/(m*S)) = (d/S)*g by field_simp] at z
  linarith

theorem out_log (T : Finset ℤ) (g : ℤ → ℕ) (X : Fin D → ℤ) (hD : 0 < D)
    (hx : ∀ a, X a ∈ T ∧ 0 < g (X a)) :
    (∑ a, Real.log (g (X a) : ℝ)) ≤
      massLog X + D * (Real.log ((∑ t ∈ T, g t : ℕ) : ℝ) - Real.log (D : ℝ)) := by
  let S : ℝ := ((∑ t ∈ T, g t : ℕ) : ℝ)
  let U := univ.image X
  have sub : U ⊆ T := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    exact (hx a).1
  have hs : 0 < S := by
    let a : Fin D := ⟨0,hD⟩
    have h := (hx a).2.trans_le (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (hx a).1)
    unfold S
    exact_mod_cast h
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have bound : ∑ t ∈ U, (g t : ℝ) ≤ S := by
    unfold S
    rw [Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg sub fun t _ _ => Nat.cast_nonneg _
  have aux : (D/S) * (∑ t ∈ U, (g t : ℝ)) ≤ D :=
    (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (D:ℝ)/S)).trans_eq
      (div_mul_cancel₀ _ hs.ne')
  have count : (∑ t ∈ U, (multiplicity X t : ℝ)) = D := by
    simpa [U] using (sum_output X (fun _ => 1)).symm
  rw [sum_output X (fun t => Real.log (g t : ℝ))]
  have cell (t : ℤ) (ht : t ∈ U) :
      (multiplicity X t : ℝ) * Real.log (g t : ℝ) ≤ nlog (multiplicity X t)
        + (multiplicity X t : ℝ) * (Real.log S - Real.log (D : ℝ))
        + ((D:ℝ)/S) * g t - multiplicity X t := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have hm : 0 < multiplicity X (X a) := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩
    exact log_cell (by exact_mod_cast hm) (by exact_mod_cast (hx a).2) hs hd
  refine (sum_le_sum cell).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, count]
  exact sub_le_iff_le_add.mpr (add_le_add_right aux _)

end FlowGrid

namespace FlowGrid
open Finset
variable {k D : ℕ}

theorem log_prod_mono (a b : Fin k → ℕ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    (∏ i, a i) ≤ (∏ i, b i) ↔
      (∑ i, Real.log (a i : ℝ)) ≤ ∑ i, Real.log (b i : ℝ) := by
  have ha' (i) : 0 < (a i : ℝ) := by exact_mod_cast ha i
  have hb' (i) : 0 < (b i : ℝ) := by exact_mod_cast hb i
  rw [← Real.log_prod (fun i _ => (ha' i).ne'), ← Real.log_prod (fun i _ => (hb' i).ne'),
    Real.log_le_log_iff (prod_pos (fun i _ => ha' i)) (prod_pos (fun i _ => hb' i))]
  norm_cast

theorem oneD (k : ℕ) (hk : 0 < k) (S T : Fin k → Finset ℤ) (f g : Fin k → ℤ → ℕ)
    (hh : ∀ x : Fin k → ℤ, (∀ i, x i ∈ S i ∧ 0 < f i (x i)) →
      (∀ j, balanced x j ∈ T j) ∧ (∏ i, f i (x i)) ≤ ∏ j, g j (balanced x j)) :
    (∏ i, ∑ t ∈ S i, f i t) ≤ ∏ j, ∑ t ∈ T j, g j t := by
  let F (i) := ∑ t ∈ S i, f i t
  let G (j) := ∑ t ∈ T j, g j t
  let D := ∏ i, F i
  change D ≤ ∏ j, G j
  by_cases hD : 0 < D
  case neg => exact le_trans (le_of_not_gt hD) (Nat.zero_le _)
  have hdiv (i) : F i ∣ D := dvd_prod_of_mem F (mem_univ i)
  have hF (i) : 0 < F i := Nat.pos_of_dvd_of_pos (hdiv i) hD
  choose X hx using fun i => grid_exists (S i) (f i) (hF i) (hdiv i)
  let Y (j : Fin k) (a : Fin D) := balanced (fun i => X i a) j
  have hfg (a : Fin D) : (∀ j, Y j a ∈ T j) ∧
      (∏ i, f i (X i a)) ≤ ∏ j, g j (Y j a) :=
    hh (fun i => X i a) (fun i => (hx i).2.1 a)
  have hy (j) (a : Fin D) : Y j a ∈ T j ∧ 0 < g j (Y j a) := by
    refine ⟨(hfg a).1 j, Nat.pos_of_dvd_of_pos
      (dvd_prod_of_mem (fun l => g l (Y l a)) (mem_univ j)) ?_⟩
    exact lt_of_lt_of_le (prod_pos fun i _ => ((hx i).2.1 a).2) (hfg a).2
  have hG (j) : 0 < G j := by
    let a : Fin D := ⟨0,hD⟩
    exact lt_of_lt_of_le (hy j a).2 (single_le_sum (f := g j)
      (fun _ _ => Nat.zero_le _) (hy j a).1)
  have comp : (∑ i, ∑ a, Real.log (f i (X i a) : ℝ)) ≤
      ∑ j, ∑ a, Real.log (g j (Y j a) : ℝ) := by
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    exact (log_prod_mono (fun i => f i (X i a)) (fun j => g j (Y j a))
      (fun i => ((hx i).2.1 a).2) (fun j => (hy j a).2)).mp (hfg a).2
  have inp (i) := in_log (S i) (f i) (X i) hD (hx i).2.1 (hx i).2.2
  have out (j) := out_log (T j) (g j) (Y j) hD (hy j)
  have hmain := comp.trans (sum_le_sum (s := univ) (fun j _ => out j))
  simp_rw [inp] at hmain
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hmain
  have hm : (∑ j, massLog (Y j)) ≤ ∑ i, massLog (X i) :=
    mass_le hk X (fun i => (hx i).1)
  apply (log_prod_mono F G hF hG).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by exact_mod_cast hD)
  unfold F G
  simp only [mul_sub] at hmain
  linarith only [hm, hmain]

end FlowGrid

namespace FlowGrid

open Finset

variable {k : ℕ}

private def tuSlice {d : ℕ} (s : Finset (Fin (d+1) → ℤ)) (t : ℤ) :
    Finset (Fin d → ℤ) :=
  (s.filter (fun x => x 0 = t)).image (fun x i => x i.succ)

private theorem mem_tuSlice {d : ℕ} {s : Finset (Fin (d+1) → ℤ)} {t : ℤ}
    {y : Fin d → ℤ} :
    y ∈ tuSlice s t ↔ ∃ x ∈ s, x 0 = t ∧ (fun i : Fin d => x i.succ) = y := by
  simp only [tuSlice, mem_image, mem_filter, and_assoc]

private theorem tuSlice_sum {d : ℕ} (s : Finset (Fin (d+1) → ℤ)) :
    (∑ t ∈ s.image (fun x => x 0), (tuSlice s t).card) = s.card := by
  rw [card_eq_sum_card_image (fun x => x 0) s]
  apply sum_congr rfl
  intro t _
  apply card_image_iff.mpr
  intro x hx y hy hxy
  funext i
  exact Fin.cases ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    (fun j => congrFun hxy j) i

variable (oneD : ∀ (k : ℕ), 0 < k → ∀ (S T : Fin k → Finset ℤ) (f g : Fin k → ℤ → ℕ),
    (∀ x : Fin k → ℤ, (∀ i, x i ∈ S i ∧ 0 < f i (x i)) →
      (∀ j, balanced x j ∈ T j) ∧ (∏ i, f i (x i)) ≤ ∏ j, g j (balanced x j)) →
    (∏ i, ∑ t ∈ S i, f i t) ≤ ∏ j, ∑ t ∈ T j, g j t)

include oneD

theorem multiD (d k : ℕ) (hk : 0 < k) (A B : Fin k → Finset (Fin d → ℤ))
    (hh : ∀ x : Fin k → Fin d → ℤ, (∀ i, x i ∈ A i) →
      ∀ j, (fun r => balanced (fun i => x i r) j) ∈ B j) :
    (∏ i, (A i).card) ≤ ∏ j, (B j).card := by
  induction d with
  | zero =>
    by_cases h : ∀ i, (A i).Nonempty
    · choose x hx using h
      apply prod_le_prod'
      intro i _
      have hA : (A i).card ≤ 1 := card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
      exact hA.trans (card_pos.mpr ⟨_, hh x hx i⟩)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hz : (A i).card = 0 := card_eq_zero.mpr hi
      rw [prod_eq_zero (mem_univ i) hz]
      exact Nat.zero_le _
  | succ d ih =>
    let S (i : Fin k) := (A i).image (fun x => x 0)
    let T (j : Fin k) := (B j).image (fun x => x 0)
    let f (i : Fin k) (t : ℤ) := (tuSlice (A i) t).card
    let g (j : Fin k) (t : ℤ) := (tuSlice (B j) t).card
    suffices h : (∏ i, ∑ t ∈ S i, f i t) ≤ ∏ j, ∑ t ∈ T j, g j t by
      simpa only [S, T, f, g, tuSlice_sum] using h
    apply oneD k hk S T f g
    intro x hx
    constructor
    · have h (i : Fin k) := mem_image.mp (hx i).1
      choose y hy ey using h
      intro j
      refine mem_image.mpr ⟨_, hh y hy j, ?_⟩
      rw [show (fun i => y i 0) = x by funext i; exact ey i]
    · apply ih (fun i => tuSlice (A i) (x i)) (fun j => tuSlice (B j) (balanced x j))
      intro y hy j
      have h (i : Fin k) := mem_tuSlice.mp (hy i)
      choose z hz ez using h
      refine mem_tuSlice.mpr ⟨_, hh z hz j, ?_, ?_⟩
      · rw [show (fun i => z i 0) = x by funext i; exact (ez i).1]
      · funext r
        rw [show (fun i => z i r.succ) = (fun i => y i r) by
          funext i
          exact congrFun (ez i).2 r]

end FlowGrid

namespace FlowGrid
def H1 : Prop :=
  ∀ (d k : ℕ), 0 < k →
    ∀ (A : Fin k → Finset (Fin d → ℤ)) (B : Finset (Fin d → ℤ)),
      (∀ x : Fin k → Fin d → ℤ, (∀ i, x i ∈ A i) →
        ∀ j : Fin k, (fun r => ((∑ i, x i r) + (j.val : ℤ)) / (k : ℤ)) ∈ B) →
      (∏ i, (A i).card) ≤ B.card ^ k
theorem main : H1 := by
  intro d k hk A B h
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    multiD oneD d k hk A (fun _ => B) h
end FlowGrid

namespace Cographic
open Finset Filter
open scoped ENNReal Topology
private theorem div_diff {k : ℕ} (hk : 0 < k) {u v c : ℤ}
    (h : 0 ≤ (k : ℤ)*c+u-v) (j : Fin k) :
    0 ≤ c + (((u+j.val)/k) - ((v+j.val)/k)) := by
  have pos : 0 < (k : ℤ) := by omega
  have le : v+j.val ≤ (u+j.val) + (k : ℤ)*c := by omega
  have h' := Int.ediv_le_ediv pos le
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt pos)] at h'
  omega

private theorem round_row {d k n : ℕ} (B : (Fin d → ℤ) →+ (Fin n → ℤ))
    (arcs : ∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ)
    (hk : 0 < k) (t : Fin k → Fin n → ℤ) (s : Fin n → ℤ)
    (mean : ∀ e, ∑ i, t i e = (k : ℤ)*s e)
    (x : Fin k → Fin d → ℤ) (hx : ∀ i e, 0 ≤ t i e + B (x i) e)
    (j : Fin k) (e : Fin n) :
    0 ≤ s e + B (fun r => ((∑ i, x i r)+(j.val : ℤ))/(k : ℤ)) e := by
  obtain ⟨u,v,h⟩ := arcs e
  have valid (i : Fin k) : 0 ≤ t i e + u.elim 0 (x i) - v.elim 0 (x i) := by
    rw [add_sub_assoc, ← h]
    exact hx i e
  have sum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => valid i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,mean] at sum
  have ev (w : Option (Fin d)) :
      w.elim 0 (fun r => ((∑ i, x i r)+(j.val : ℤ))/(k : ℤ)) =
        ((∑ i, w.elim 0 (x i))+(j.val : ℤ))/(k : ℤ) := by
    cases w with
    | none =>
      simpa using (Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ j.val)
        (by omega : (j.val : ℤ) < k)).symm
    | some r => rfl
  rw [h,ev,ev]
  exact div_diff hk sum j

private theorem section_of_identity {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (pivot : Fin m ↪ Fin n) (hid : M.submatrix id pivot = 1) :
    ∃ L : (Fin m → ℤ) →+ (Fin n → ℤ), ∀ z, M.mulVec (L z) = z := by
  let L : (Fin m → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun z e => ∑ i, if pivot i = e then z i else 0
      map_zero' := by ext; simp
      map_add' := by
        intro a b
        ext e
        simp [ite_add_ite,← Finset.sum_add_distrib] }
  refine ⟨L,?_⟩
  intro z
  ext i
  have eq (j : Fin m) : M i (pivot j) = if i=j then 1 else 0 := by
    have := congrFun (congrFun hid i) j
    simpa [Matrix.submatrix_apply,Matrix.one_apply] using this
  change (∑ e, M i e * (∑ j, if pivot j = e then z j else 0)) = z i
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [eq,ite_mul]

private theorem fiber_size {m n d : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (L : (Fin m → ℤ) →+ (Fin n → ℤ)) (hl : ∀ a, M.mulVec (L a) = a)
    (B : (Fin d → ℤ) →+ (Fin n → ℤ)) (inj : Function.Injective B)
    (ker : ∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y)
    (a : Fin m → ℤ) :
    ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard =
      ({z : Fin d → ℤ | ∀ e, 0 ≤ L a e + B z e} : Set _).encard := by
  let F (z : Fin d → ℤ) (e : Fin n) := (L a e + B z e).toNat
  have intF (z) (hz : ∀ e, 0 ≤ L a e + B z e) :
      (fun e => (F z e : ℤ)) = L a + B z := by
    funext e
    exact Int.toNat_of_nonneg (hz e)
  have same {s : Set (Fin d → ℤ)} {t : Set (Fin n → ℕ)} (h : Set.BijOn F s t) :
      t.encard = s.encard := h.image_eq ▸ h.injOn.encard_image
  apply same
  refine ⟨?_,?_,?_⟩
  · intro z hz
    change M.mulVec (fun e => (F z e : ℤ)) = a
    rw [intF z hz,Matrix.mulVec_add,hl,(ker (B z)).mpr ⟨z,rfl⟩,add_zero]
  · intro z hz w hw eq
    apply inj
    have := congrArg (fun y : Fin n → ℕ => fun e => (y e : ℤ)) eq
    rw [intF z hz,intF w hw] at this
    exact add_left_cancel this
  · intro y hy
    let x := fun e => (y e : ℤ)
    change M.mulVec x = a at hy
    obtain ⟨z,hz⟩ := (ker (x-L a)).mp (by rw [Matrix.mulVec_sub,hy,hl,sub_self])
    refine ⟨z,?_,?_⟩
    · intro e
      rw [hz, Pi.sub_apply]
      simp [x]
    · ext e
      simp [F,hz,x]

private theorem extend_pl (pl : FlowGrid.H1) {d k : ℕ} (hk : 0 < k)
    (A : Fin k → Set (Fin d → ℤ)) (C : Set (Fin d → ℤ))
    (hne : ∀ i, (A i).Nonempty)
    (h : ∀ x : Fin k → Fin d → ℤ, (∀ i, x i ∈ A i) →
      ∀ j : Fin k, (fun r => ((∑ i, x i r) + (j.val : ℤ)) / (k : ℤ)) ∈ C) :
    (∏ i, (A i).encard) ≤ C.encard ^ k := by
  classical
  by_cases hc : C.Finite
  swap
  · rw [Set.Infinite.encard_eq hc, ENat.top_pow (by omega : k ≠ 0)]
    exact le_top
  have bound (T : Fin k → Finset (Fin d → ℤ)) (hs : ∀ i, ↑(T i) ⊆ A i) :
      ∏ i, (T i).card ≤ hc.toFinset.card ^ k := by
    refine pl d k hk T hc.toFinset ?_
    intro x hx j
    exact hc.mem_toFinset.mpr (h x (fun i => hs i (hx i)) j)
  have finite (i : Fin k) : (A i).Finite := by
    by_contra inf
    obtain ⟨S,hS,cS⟩ := Set.Infinite.exists_subset_card_eq inf (hc.toFinset.card ^ k + 1)
    choose a ha using hne
    let T (j : Fin k) := if i=j then S else {a j}
    have hs (j) : ↑(T j) ⊆ A j := by
      by_cases eq : i = j
      · subst j
        simpa [T] using hS
      simp [T,eq,ha]
    have eq (j) : (T j).card = if i=j then S.card else 1 := by
      unfold T
      split <;> simp
    have := bound T hs
    simp [eq,cS] at this
  have b := bound (fun i => (finite i).toFinset) (fun i => by simp)
  simp_rw [hc.encard_eq_coe_toFinset_card, fun i => (finite i).encard_eq_coe_toFinset_card]
  exact_mod_cast b

private theorem equal_weights (pl : FlowGrid.H1) {m n d : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (L : (Fin m → ℤ) →+ (Fin n → ℤ)) (hl : ∀ a, M.mulVec (L a) = a)
    (B : (Fin d → ℤ) →+ (Fin n → ℤ)) (inj : Function.Injective B)
    (ker : ∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y)
    (arcs : ∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ) :
    let N (a : Fin m → ℤ) := ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard
    ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin m → ℤ) (b : Fin m → ℤ),
      (∀ i, N (a i) ≠ 0) → (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
      ∏ i, N (a i) ≤ N b ^ k := by
  intro N k hk a b hn he
  let S (v : Fin m → ℤ) := {z : Fin d → ℤ | ∀ e, 0 ≤ L v e + B z e}
  have eq (v) : N v = (S v).encard := fiber_size M L hl B inj ker v
  have sm : ∑ i, a i = k • b := by
    funext j
    rw [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul]
    exact he j
  have mean (e) : ∑ i, L (a i) e = (k : ℤ)*L b e := by
    have := congrFun (congrArg L sm) e
    rw [map_sum,map_nsmul] at this
    simpa only [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul] using this
  simp_rw [eq]
  refine extend_pl pl hk (fun i => S (a i)) (S b) (fun i => ?_) ?_
  · apply Set.encard_ne_zero.mp
    rw [← eq]
    exact hn i
  · intro x hx j e
    exact round_row B arcs hk (fun i => L (a i)) (L b) mean x hx j e


theorem cographic : OMA.R_arxiv_2609_39917_R1_H2_R1_H2_R1.H1 := by
  intro r n M hp hg k hk a b mean S C hs hc
  obtain ⟨d,B,inj,ker,arcs⟩ := hg
  obtain ⟨pivot,hid⟩ := hp
  obtain ⟨L,hl⟩ := section_of_identity M pivot hid
  let V (u : Fin r → ℤ) := {y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = u}
  by_cases hn : ∀ i, (S i).Nonempty
  swap
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (card_eq_zero.mpr hi)]
    exact Nat.zero_le _
  have sub (i) : (↑(S i) : Set (Fin n → ℕ)) ⊆ V (a i) := fun x hx => hs i x hx
  have ne (i) : (V (a i)).encard ≠ 0 :=
    Set.encard_ne_zero.mpr ((hn i).to_set.mono (sub i))
  have bound : ∏ i, (V (a i)).encard ≤ (V b).encard ^ k :=
    equal_weights FlowGrid.main M L hl B inj ker arcs k hk a b ne mean
  have ce : V b = (C : Set (Fin n → ℕ)) := Set.ext fun x => (hc x).symm
  have z : (∏ i, (↑(S i) : Set (Fin n → ℕ)).encard) ≤
      (↑C : Set (Fin n → ℕ)).encard ^ k := by
    rw [← ce]
    exact le_trans (prod_le_prod' fun i _ => Set.encard_mono (sub i)) bound
  have ecard (U : Finset (Fin n → ℕ)) :
      (U : Set (Fin n → ℕ)).encard = U.card := by
    simp
  simp only [ecard] at z
  exact_mod_cast z
end Cographic

theorem OMA.solution : OMA.R_arxiv_2609_39917_R1_H2_R1_H2_R1.H1 := Cographic.cographic
