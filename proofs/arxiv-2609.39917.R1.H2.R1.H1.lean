import OMAReductions.R_arxiv_2609_39917_R1_H2_R1
import Mathlib

/-!
# Rank three by integral potentials and simultaneous rounding

Leake and Mohammadi Yekta, https://arxiv.org/abs/2609.39917, Question 1.6.
For a family of integral demands with integral mean b, lift all demands
by the same additive section. In potential coordinates the inequalities
on the fibers are difference constraints. Take a simultaneous rounded
average of k arbitrary input potentials with the same offset j on every
coordinate, j ranging from 0 to k-1. Every such average obeys all the
inequalities for b, including those involving the anchored vertex.

The k-fold discrete summation inequality gives the exact product bound
for these fibers. We allow infinite fibers by applying the bound first to
arbitrary finite subsets. Clearing denominators and correcting moments
then gives the result for all weight functions in the statement.

The second Codex researcher supplied the proof in FlowGrid, and the Gemini
researcher supplied the proof in Rank3Cographic. The finite moment arguments use the work of @Ixionnyu
in PR 274115, cited below. The rank-three question comes from the
previous reduction to full row rank with an identity pivot.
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

/-!
# Cographic kernel duality for rank-3 totally unimodular matrices

Proves that every `3 × n` totally unimodular integer matrix `M` containing a `3 × 3`
identity pivot has a cographic kernel basis `B : (Fin d → ℤ) →+ (Fin n → ℤ)` where each
coordinate `B φ e` is a difference `u.elim 0 φ - v.elim 0 φ` of two potentials (one
anchored at `0`).

Proof structure:
1. Strong induction on `n`: peel off any zero column (isolated potential), any duplicate
   column (dual edge subdivision), or any negated duplicate column (negate + subdivide).
2. In the reduced base case (distinct nonzero columns modulo `±`, containing `I_3`), flip
   non-pivot columns to canonical form (first nonzero entry `+1`, among 10 vectors in
   `{-1, 0, 1}³`). Exhaustive verification over all `2¹⁰` subsets shows every TU subset
   embeds in one of 16 maximal `3 × 6` `K₄` matrices, each with an explicit `K₄`-dual
   potential map `B` of rank 3.
3. Contract unused non-pivot edges in the dual graph one by one to recover the exact kernel
   of the base matrix.
-/

namespace Rank3Cographic

open Matrix Finset

/-- Total unimodularity predicate matching the reduction hypothesis. -/
def IsTU {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) : Prop :=
  ∀ (k : ℕ) (rows : Fin k ↪ Fin 3) (cols : Fin k ↪ Fin n),
    (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)

/-- Target cographic kernel property for `M`. -/
def HasCographicKer {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) : Prop :=
  ∃ (d : ℕ) (B : (Fin d → ℤ) →+ (Fin n → ℤ)),
    Function.Injective B ∧
    (∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y) ∧
    (∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ)

private lemma isTU_submatrix {m n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (hM : IsTU M) (f : Fin m ↪ Fin n) : IsTU (M.submatrix id f) := by
  intro k rows cols
  rw [Matrix.submatrix_submatrix]
  exact hM k rows (cols.trans f)

private lemma isTU_entry {n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (hM : IsTU M) (r : Fin 3) (c : Fin n) : M r c ∈ ({-1, 0, 1} : Set ℤ) := by
  let rows : Fin 1 ↪ Fin 3 := ⟨fun _ => r, fun a b _ => Subsingleton.elim a b⟩
  let cols : Fin 1 ↪ Fin n := ⟨fun _ => c, fun a b _ => Subsingleton.elim a b⟩
  have h := hM 1 rows cols
  rw [Matrix.det_fin_one] at h
  exact h

private lemma isTU_det2 {n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (hM : IsTU M) {r₁ r₂ : Fin 3} (hr : r₁ ≠ r₂) {c₁ c₂ : Fin n} (hc : c₁ ≠ c₂) :
    M r₁ c₁ * M r₂ c₂ - M r₁ c₂ * M r₂ c₁ ∈ ({-1, 0, 1} : Set ℤ) := by
  let rows : Fin 2 ↪ Fin 3 :=
    ⟨![r₁, r₂], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  let cols : Fin 2 ↪ Fin n :=
    ⟨![c₁, c₂], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  have h := hM 2 rows cols
  rw [Matrix.det_fin_two] at h
  exact h

private lemma isTU_det3 {n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (hM : IsTU M) {c₀ c₁ c₂ : Fin n} (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    (M.submatrix id (⟨![c₀, c₁, c₂], fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all⟩ : Fin 3 ↪ Fin n)).det ∈ ({-1, 0, 1} : Set ℤ) :=
  hM 3 (Function.Embedding.refl (Fin 3)) _

private lemma isTU_neg_col {n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (hM : IsTU M) (c₀ : Fin n) :
    IsTU (Matrix.of fun r c => if c = c₀ then -M r c else M r c) := by
  intro k rows cols
  let N : Matrix (Fin 3) (Fin n) ℤ := Matrix.of fun r c => if c = c₀ then -M r c else M r c
  by_cases hmem : ∃ j : Fin k, cols j = c₀
  · obtain ⟨j₀, hj₀⟩ := hmem
    let D : Matrix (Fin k) (Fin k) ℤ := Matrix.diagonal fun j => if j = j₀ then (-1 : ℤ) else 1
    have heq : N.submatrix rows cols = M.submatrix rows cols * D := by
      ext i j
      rw [Matrix.mul_diagonal]
      by_cases hj : j = j₀
      · subst hj
        simp [N, hj₀]
      · have hne : cols j ≠ c₀ := fun h => hj (cols.injective (h.trans hj₀.symm))
        simp [N, hj, hne]
    have hD : D.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_ite_eq']
      simp
    rw [heq, Matrix.det_mul, hD, mul_neg_one]
    have h := hM k rows cols
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with h | h | h <;> omega
  · push Not at hmem
    have heq : N.submatrix rows cols = M.submatrix rows cols := by
      ext i j
      simp [N, hmem j]
    rw [heq]
    exact hM k rows cols

/-! ### Structural transformations preserving `HasCographicKer` -/

private lemma hasCographicKer_reindex {m n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (e : Fin m ≃ Fin n) (h : HasCographicKer (M.submatrix id e)) : HasCographicKer M := by
  obtain ⟨d, B, hinj, hker, hdiff⟩ := h
  let B' : (Fin d → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun φ j => B φ (e.symm j),
       map_zero' := by ext j; simp,
       map_add' := fun φ ψ => by ext j; simp }
  refine ⟨d, B', ?_, ?_, ?_⟩
  · intro φ ψ hEq
    apply hinj
    ext i
    have := congrFun hEq (e i)
    simpa [B'] using this
  · intro y
    have hmv : M.mulVec y = (M.submatrix id e).mulVec (y ∘ e) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact (Equiv.sum_comp e (fun j => M r j * y j)).symm
    rw [hmv, hker]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      ext j
      have := congrFun hz (e.symm j)
      simpa [B'] using this
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      ext i
      have := congrFun hz (e i)
      simpa [B'] using this
  · intro j
    obtain ⟨u, v, huv⟩ := hdiff (e.symm j)
    exact ⟨u, v, fun φ => huv φ⟩

private lemma hasCographicKer_neg_col {n : ℕ} {M : Matrix (Fin 3) (Fin n) ℤ}
    (c₀ : Fin n) (h : HasCographicKer M) :
    HasCographicKer (Matrix.of fun r c => if c = c₀ then -M r c else M r c) := by
  obtain ⟨d, B, hinj, hker, hdiff⟩ := h
  let N : Matrix (Fin 3) (Fin n) ℤ := Matrix.of fun r c => if c = c₀ then -M r c else M r c
  let flip : (Fin n → ℤ) → (Fin n → ℤ) := fun y c => if c = c₀ then -y c else y c
  have hflip_invol : ∀ y, flip (flip y) = y := by
    intro y; ext c; dsimp [flip]; split_ifs <;> simp
  have hmv : ∀ y, N.mulVec y = M.mulVec (flip y) := by
    intro y; ext r
    simp only [Matrix.mulVec, dotProduct, N, flip, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> ring
  let B' : (Fin d → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun φ => flip (B φ),
       map_zero' := by ext c; simp [flip],
       map_add' := fun φ ψ => by ext c; dsimp [flip]; split_ifs <;> simp [add_comm] }
  refine ⟨d, B', ?_, ?_, ?_⟩
  · intro φ ψ hEq
    apply hinj
    have := congrArg flip hEq
    simpa [B', hflip_invol] using this
  · intro y
    rw [hmv, hker]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      simpa [B', hflip_invol] using congrArg flip hz
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      simpa [B', hflip_invol] using congrArg flip hz
  · intro c
    obtain ⟨u, v, huv⟩ := hdiff c
    by_cases hc : c = c₀
    · subst hc
      refine ⟨v, u, fun φ => ?_⟩
      simp [B', flip, huv φ]
    · refine ⟨u, v, fun φ => ?_⟩
      simp [B', flip, hc, huv φ]

private lemma hasCographicKer_add_zero {n : ℕ} {M : Matrix (Fin 3) (Fin (n + 1)) ℤ}
    (hz : ∀ r, M r (Fin.last n) = 0)
    (h : HasCographicKer (M.submatrix id Fin.castSucc)) : HasCographicKer M := by
  obtain ⟨d, B, hinj, hker, hdiff⟩ := h
  let B' : (Fin (d + 1) → ℤ) →+ (Fin (n + 1) → ℤ) :=
    { toFun := fun φ => Fin.snoc (B (φ ∘ Fin.castSucc)) (φ (Fin.last d)),
       map_zero' := by
         ext i
         refine Fin.lastCases ?_ (fun j => ?_) i
         · simp
         · simp [Fin.snoc_castSucc, show (0 : Fin (d + 1) → ℤ) ∘ Fin.castSucc = 0 from rfl],
       map_add' := fun φ ψ => by
         ext i
         refine Fin.lastCases ?_ (fun j => ?_) i
         · simp
         · simp [Fin.snoc_castSucc, show (φ + ψ) ∘ Fin.castSucc = φ ∘ Fin.castSucc + ψ ∘ Fin.castSucc from rfl] }
  have hmv : ∀ y : Fin (n + 1) → ℤ, M.mulVec y = (M.submatrix id Fin.castSucc).mulVec (y ∘ Fin.castSucc) := by
    intro y; ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hz r, zero_mul, add_zero,
      Matrix.submatrix_apply, id_eq, Function.comp_apply]
  refine ⟨d + 1, B', ?_, ?_, ?_⟩
  · intro φ ψ hEq
    have hinit : B (φ ∘ Fin.castSucc) = B (ψ ∘ Fin.castSucc) := by
      ext j
      have := congrFun hEq j.castSucc
      simpa [B', Fin.snoc_castSucc] using this
    have hhead : φ ∘ Fin.castSucc = ψ ∘ Fin.castSucc := hinj hinit
    have hlast : φ (Fin.last d) = ψ (Fin.last d) := by
      have := congrFun hEq (Fin.last n)
      simpa [B'] using this
    ext k
    refine Fin.lastCases hlast (fun j => congrFun hhead j) k
  · intro y
    rw [hmv, hker]
    constructor
    · rintro ⟨z, hz'⟩
      refine ⟨Fin.snoc z (y (Fin.last n)), ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [B']
      · have hcomp : Fin.snoc z (y (Fin.last n)) ∘ Fin.castSucc = z := by
          ext k; simp [Fin.snoc_castSucc]
        simp [B', Fin.snoc_castSucc, hcomp, hz']
    · rintro ⟨φ, hφ⟩
      refine ⟨φ ∘ Fin.castSucc, ?_⟩
      ext j
      have := congrFun hφ j.castSucc
      simpa [B', Fin.snoc_castSucc] using this
  · intro e
    refine Fin.lastCases ?_ (fun j => ?_) e
    · refine ⟨some (Fin.last d), none, fun φ => ?_⟩
      simp [B']
    · obtain ⟨u, v, huv⟩ := hdiff j
      refine ⟨u.map Fin.castSucc, v.map Fin.castSucc, fun φ => ?_⟩
      have h1 : (u.map Fin.castSucc).elim 0 φ = u.elim 0 (φ ∘ Fin.castSucc) := by cases u <;> rfl
      have h2 : (v.map Fin.castSucc).elim 0 φ = v.elim 0 (φ ∘ Fin.castSucc) := by cases v <;> rfl
      simp [B', Fin.snoc_castSucc, h1, h2, huv]

private lemma hasCographicKer_add_dup {n : ℕ} {M : Matrix (Fin 3) (Fin (n + 1)) ℤ}
    (e₀ : Fin n) (hdup : ∀ r, M r (Fin.last n) = M r e₀.castSucc)
    (h : HasCographicKer (M.submatrix id Fin.castSucc)) : HasCographicKer M := by
  obtain ⟨d, B, hinj, hker, hdiff⟩ := h
  obtain ⟨u₀, v₀, huv₀⟩ := hdiff e₀
  let B'fun : (Fin (d + 1) → ℤ) → (Fin (n + 1) → ℤ) := fun φ =>
    Fin.snoc
      (Function.update (B (φ ∘ Fin.castSucc)) e₀ (u₀.elim 0 (φ ∘ Fin.castSucc) - φ (Fin.last d)))
      (φ (Fin.last d) - v₀.elim 0 (φ ∘ Fin.castSucc))
  have hB'_last : ∀ φ, B'fun φ (Fin.last n) = φ (Fin.last d) - v₀.elim 0 (φ ∘ Fin.castSucc) := fun φ => by
    simp only [B'fun, Fin.snoc_last]
  have hB'_e0 : ∀ φ, B'fun φ e₀.castSucc = u₀.elim 0 (φ ∘ Fin.castSucc) - φ (Fin.last d) := fun φ => by
    simp only [B'fun, Fin.snoc_castSucc, Function.update_self]
  have hB'_ne : ∀ (φ) (j : Fin n), j ≠ e₀ → B'fun φ j.castSucc = B (φ ∘ Fin.castSucc) j := fun φ j hj => by
    simp only [B'fun, Fin.snoc_castSucc, Function.update_of_ne hj]
  have helim_zero : ∀ o : Option (Fin d), o.elim (0 : ℤ) 0 = 0 := by intro o; cases o <;> rfl
  have helim_add : ∀ (o : Option (Fin d)) (a b : Fin d → ℤ),
      o.elim 0 (a + b) = o.elim 0 a + o.elim 0 b := by intro o a b; cases o <;> simp
  let B' : (Fin (d + 1) → ℤ) →+ (Fin (n + 1) → ℤ) :=
    { toFun := B'fun,
       map_zero' := by
         ext i
         refine Fin.lastCases ?_ (fun j => ?_) i
         · rw [hB'_last]; simp [helim_zero, show (0 : Fin (d + 1) → ℤ) ∘ Fin.castSucc = 0 from rfl]
         · by_cases hj : j = e₀
           · rw [hj, hB'_e0]; simp [helim_zero, show (0 : Fin (d + 1) → ℤ) ∘ Fin.castSucc = 0 from rfl]
           · rw [hB'_ne _ j hj]; simp [show (0 : Fin (d + 1) → ℤ) ∘ Fin.castSucc = 0 from rfl],
       map_add' := fun φ ψ => by
         ext i
         have hc : (φ + ψ) ∘ Fin.castSucc = φ ∘ Fin.castSucc + ψ ∘ Fin.castSucc := rfl
         refine Fin.lastCases ?_ (fun j => ?_) i
         · simp only [Pi.add_apply, hB'_last, hc, helim_add]; ring
         · by_cases hj : j = e₀
           · rw [hj]; simp only [Pi.add_apply, hB'_e0, hc, helim_add]; ring
           · simp only [Pi.add_apply, hB'_ne _ j hj, hc, map_add] }
  have hmv : ∀ y : Fin (n + 1) → ℤ,
      M.mulVec y =
        (M.submatrix id Fin.castSucc).mulVec
          (Function.update (y ∘ Fin.castSucc) e₀ (y e₀.castSucc + y (Fin.last n))) := by
    intro y; ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.submatrix_apply, id_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have hrest : ∑ j ∈ Finset.univ.erase e₀, M r j.castSucc * y j.castSucc =
        ∑ j ∈ Finset.univ.erase e₀,
          M r j.castSucc * Function.update (y ∘ Fin.castSucc) e₀ (y e₀.castSucc + y (Fin.last n)) j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ e₀ := (Finset.mem_erase.mp hj).1
      simp [Function.update_of_ne hne]
    rw [hrest, Function.update_self, hdup r]
    ring
  refine ⟨d + 1, B', ?_, ?_, ?_⟩
  · intro φ ψ hEq
    have hsum : B (φ ∘ Fin.castSucc) = B (ψ ∘ Fin.castSucc) := by
      ext j
      by_cases hj : j = e₀
      · rw [hj]
        have h1 : B'fun φ e₀.castSucc = B'fun ψ e₀.castSucc := congrFun hEq e₀.castSucc
        have h2 : B'fun φ (Fin.last n) = B'fun ψ (Fin.last n) := congrFun hEq (Fin.last n)
        rw [hB'_e0, hB'_e0] at h1
        rw [hB'_last, hB'_last] at h2
        rw [huv₀, huv₀]
        linarith
      · have h1 : B'fun φ j.castSucc = B'fun ψ j.castSucc := congrFun hEq j.castSucc
        rwa [hB'_ne _ j hj, hB'_ne _ j hj] at h1
    have hhead : φ ∘ Fin.castSucc = ψ ∘ Fin.castSucc := hinj hsum
    have hlast : φ (Fin.last d) = ψ (Fin.last d) := by
      have h1 : B'fun φ e₀.castSucc = B'fun ψ e₀.castSucc := congrFun hEq e₀.castSucc
      rw [hB'_e0, hB'_e0, hhead] at h1
      linarith
    ext k
    refine Fin.lastCases hlast (fun j => congrFun hhead j) k
  · intro y
    rw [hmv, hker]
    constructor
    · rintro ⟨z, hz⟩
      let ψ : ℤ := u₀.elim 0 z - y e₀.castSucc
      refine ⟨Fin.snoc z ψ, ?_⟩
      have hcomp : Fin.snoc z ψ ∘ Fin.castSucc = z := by ext k; simp [Fin.snoc_castSucc]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change B'fun (Fin.snoc z ψ) (Fin.last n) = y (Fin.last n)
        rw [hB'_last, Fin.snoc_last, hcomp]
        have he₀ : B z e₀ = y e₀.castSucc + y (Fin.last n) := by
          have := congrFun hz e₀
          simpa using this
        rw [huv₀] at he₀
        dsimp only [ψ]
        linarith
      · by_cases hj : j = e₀
        · rw [hj]
          change B'fun (Fin.snoc z ψ) e₀.castSucc = y e₀.castSucc
          rw [hB'_e0, hcomp, Fin.snoc_last]
          dsimp only [ψ]
          ring
        · change B'fun (Fin.snoc z ψ) j.castSucc = y j.castSucc
          rw [hB'_ne _ j hj, hcomp]
          have hj' := congrFun hz j
          simpa [Function.update_of_ne hj] using hj'
    · rintro ⟨φ, hφ⟩
      refine ⟨φ ∘ Fin.castSucc, ?_⟩
      ext j
      by_cases hj : j = e₀
      · rw [hj, Function.update_self]
        have h1 : B'fun φ e₀.castSucc = y e₀.castSucc := congrFun hφ e₀.castSucc
        have h2 : B'fun φ (Fin.last n) = y (Fin.last n) := congrFun hφ (Fin.last n)
        rw [hB'_e0] at h1
        rw [hB'_last] at h2
        rw [huv₀]
        linarith
      · rw [Function.update_of_ne hj]
        have h1 : B'fun φ j.castSucc = y j.castSucc := congrFun hφ j.castSucc
        rwa [hB'_ne _ j hj] at h1
  · intro e
    refine Fin.lastCases ?_ (fun j => ?_) e
    · refine ⟨some (Fin.last d), v₀.map Fin.castSucc, fun φ => ?_⟩
      have h2 : (v₀.map Fin.castSucc).elim 0 φ = v₀.elim 0 (φ ∘ Fin.castSucc) := by cases v₀ <;> rfl
      change B'fun φ (Fin.last n) = _
      rw [hB'_last, h2]
      rfl
    · by_cases hj : j = e₀
      · rw [hj]
        refine ⟨u₀.map Fin.castSucc, some (Fin.last d), fun φ => ?_⟩
        have h1 : (u₀.map Fin.castSucc).elim 0 φ = u₀.elim 0 (φ ∘ Fin.castSucc) := by cases u₀ <;> rfl
        change B'fun φ e₀.castSucc = _
        rw [hB'_e0, h1]
        rfl
      · obtain ⟨u, v, huv⟩ := hdiff j
        refine ⟨u.map Fin.castSucc, v.map Fin.castSucc, fun φ => ?_⟩
        have h1 : (u.map Fin.castSucc).elim 0 φ = u.elim 0 (φ ∘ Fin.castSucc) := by cases u <;> rfl
        have h2 : (v.map Fin.castSucc).elim 0 φ = v.elim 0 (φ ∘ Fin.castSucc) := by cases v <;> rfl
        change B'fun φ j.castSucc = _
        rw [hB'_ne _ j hj, h1, h2, huv]

/-- Dual vertex contraction: deleting a non-bridge column `last n` (whose potential edge
has `u₀ ≠ v₀`) contracts `u₀` and `v₀` in `Option (Fin d)`, preserving `HasCographicKer`. -/
private lemma hasCographicKer_del_last {n : ℕ} {M : Matrix (Fin 3) (Fin (n + 1)) ℤ}
    (h : HasCographicKer M)
    (hnb : ∃ y : Fin (n + 1) → ℤ, M.mulVec y = 0 ∧ y (Fin.last n) ≠ 0) :
    HasCographicKer (M.submatrix id Fin.castSucc) := by
  obtain ⟨d, B, hinj, hker, hdiff⟩ := h
  obtain ⟨u₀, v₀, huv₀⟩ := hdiff (Fin.last n)
  have hne : u₀ ≠ v₀ := by
    intro heq
    obtain ⟨y, hy0, hyne⟩ := hnb
    obtain ⟨φ, rfl⟩ := (hker y).mp hy0
    have := huv₀ φ
    rw [heq, sub_self] at this
    exact hyne this
  have hd_pos : 0 < d := by
    cases u₀ with
    | none => cases v₀ with | none => exact absurd rfl hne | some b => exact Nat.pos_of_ne_zero (Fin.pos b).ne'
    | some a => exact Nat.pos_of_ne_zero (Fin.pos a).ne'
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  -- Pick the coordinate `a : Fin (d' + 1)` to eliminate and the target `t : Option (Fin d')` it merges into.
  have hmerge : ∃ (a : Fin (d' + 1)) (t : Option (Fin d')),
      ∀ φ : Fin (d' + 1) → ℤ,
        (u₀.elim 0 φ = v₀.elim 0 φ) ↔
          φ = Fin.insertNth a (t.elim 0 (fun j => φ (a.succAbove j))) (fun j => φ (a.succAbove j)) := by
    cases u₀ with
    | none =>
      cases v₀ with
      | none => exact absurd rfl hne
      | some a =>
        refine ⟨a, none, fun φ => ?_⟩
        simp only [Option.elim_none, Option.elim_some]
        constructor
        · intro h0
          ext k
          refine Fin.succAboveCases a ?_ (fun j => ?_) k
          · simp [h0]
          · simp
        · intro heq
          have := congrFun heq a
          simpa using this.symm
    | some a =>
      cases v₀ with
      | none =>
        refine ⟨a, none, fun φ => ?_⟩
        simp only [Option.elim_none, Option.elim_some]
        constructor
        · intro h0
          ext k
          refine Fin.succAboveCases a ?_ (fun j => ?_) k
          · simp [h0]
          · simp
        · intro heq
          have := congrFun heq a
          simpa using this
      | some b =>
        have hab : a ≠ b := fun h => hne (congrArg some h)
        obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
        refine ⟨a, some b', fun φ => ?_⟩
        simp only [Option.elim_some]
        constructor
        · intro hEq
          ext k
          refine Fin.succAboveCases a ?_ (fun j => ?_) k
          · simp [hb', hEq]
          · simp
        · intro heq
          have := congrFun heq a
          simpa [hb'] using this
  obtain ⟨a, t, hmerge⟩ := hmerge
  let lift : (Fin d' → ℤ) →+ (Fin (d' + 1) → ℤ) :=
    { toFun := fun ψ => Fin.insertNth a (t.elim 0 ψ) ψ,
       map_zero' := by
         ext k
         refine Fin.succAboveCases a ?_ (fun j => ?_) k
         · cases t <;> simp
         · simp,
       map_add' := fun ψ₁ ψ₂ => by
         ext k
         refine Fin.succAboveCases a ?_ (fun j => ?_) k
         · cases t <;> simp
         · simp }
  have hopt_rep : ∀ o : Option (Fin (d' + 1)), ∃ o' : Option (Fin d'),
      ∀ ψ : Fin d' → ℤ, o.elim 0 (lift ψ) = o'.elim 0 ψ := by
    intro o
    cases o with
    | none => exact ⟨none, fun _ => rfl⟩
    | some k =>
      refine Fin.succAboveCases a ?_ (fun j => ?_) k
      · exact ⟨t, fun ψ => by simp [lift]⟩
      · exact ⟨some j, fun ψ => by simp [lift]⟩
  let B' : (Fin d' → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun ψ e => B (lift ψ) e.castSucc,
       map_zero' := by ext e; simp,
       map_add' := fun ψ₁ ψ₂ => by ext e; simp }
  have hlast0 : ∀ ψ : Fin d' → ℤ, B (lift ψ) (Fin.last n) = 0 := by
    intro ψ
    rw [huv₀]
    have hcomp : (fun j : Fin d' => lift ψ (a.succAbove j)) = ψ := by ext j; simp [lift]
    have hl : u₀.elim 0 (lift ψ) = v₀.elim 0 (lift ψ) := (hmerge (lift ψ)).mpr (by rw [hcomp]; rfl)
    omega
  refine ⟨d', B', ?_, ?_, ?_⟩
  · intro ψ₁ ψ₂ hEq
    have hfull : B (lift ψ₁) = B (lift ψ₂) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast0 ψ₁, hlast0 ψ₂]
      · exact congrFun hEq j
    have hl := hinj hfull
    ext j
    have := congrFun hl (a.succAbove j)
    simpa [lift] using this
  · intro y
    have hmv : (M.submatrix id Fin.castSucc).mulVec y = M.mulVec (Fin.snoc y 0) := by
      ext r
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc]
    rw [hmv, hker]
    constructor
    · rintro ⟨φ, hφ⟩
      have hfl : B φ (Fin.last n) = 0 := by
        have := congrFun hφ (Fin.last n)
        simpa using this
      rw [huv₀] at hfl
      have hEq : u₀.elim 0 φ = v₀.elim 0 φ := by omega
      have hφ_eq := (hmerge φ).mp hEq
      refine ⟨fun j => φ (a.succAbove j), ?_⟩
      ext e
      have he := congrFun hφ e.castSucc
      simp only [Fin.snoc_castSucc] at he
      simpa [B', lift, ← hφ_eq] using he
    · rintro ⟨ψ, hψ⟩
      refine ⟨lift ψ, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hlast0 ψ]
      · have := congrFun hψ j
        simpa [B', Fin.snoc_castSucc] using this
  · intro e
    obtain ⟨u, v, huv⟩ := hdiff e.castSucc
    obtain ⟨u', hu'⟩ := hopt_rep u
    obtain ⟨v', hv'⟩ := hopt_rep v
    exact ⟨u', v', fun ψ => by simpa [B', hu', hv'] using huv (lift ψ)⟩

/-! ### Finite classification of the 16 maximal `3 × 6` canonical TU matrices -/

private def canon10 : Fin 10 → Fin 3 → ℤ :=
  ![![(0 : ℤ), 1, -1],
    ![(0 : ℤ), 1, 1],
    ![(1 : ℤ), -1, -1],
    ![(1 : ℤ), -1, 0],
    ![(1 : ℤ), -1, 1],
    ![(1 : ℤ), 0, -1],
    ![(1 : ℤ), 0, 1],
    ![(1 : ℤ), 1, -1],
    ![(1 : ℤ), 1, 0],
    ![(1 : ℤ), 1, 1]]

private def maxTrip16 : Fin 16 → Fin 3 → Fin 10 :=
  ![![(0 : Fin 10), 3, 4],
    ![(0 : Fin 10), 3, 5],
    ![(0 : Fin 10), 4, 6],
    ![(0 : Fin 10), 5, 7],
    ![(0 : Fin 10), 6, 8],
    ![(0 : Fin 10), 7, 8],
    ![(1 : Fin 10), 2, 3],
    ![(1 : Fin 10), 2, 5],
    ![(1 : Fin 10), 3, 6],
    ![(1 : Fin 10), 5, 8],
    ![(1 : Fin 10), 6, 9],
    ![(1 : Fin 10), 8, 9],
    ![(2 : Fin 10), 3, 5],
    ![(3 : Fin 10), 4, 6],
    ![(5 : Fin 10), 7, 8],
    ![(6 : Fin 10), 8, 9]]

private def pairs16 : Fin 16 → Fin 6 → Option (Fin 3) × Option (Fin 3) :=
  ![![(some 0, some 1), (some 2, some 0), (none, some 2), (some 1, some 2), (none, some 0), (some 1, none)],
    ![(some 0, some 1), (some 2, some 0), (some 1, some 2), (none, some 2), (none, some 0), (some 1, none)],
    ![(some 0, some 1), (some 2, none), (some 0, some 2), (some 1, some 2), (some 1, none), (none, some 0)],
    ![(some 0, some 1), (none, some 2), (some 2, some 0), (some 2, some 1), (none, some 0), (some 1, none)],
    ![(some 0, some 1), (some 0, some 2), (some 2, some 1), (some 2, none), (some 1, none), (none, some 0)],
    ![(some 0, some 1), (some 0, some 2), (some 2, none), (some 2, some 1), (some 1, none), (none, some 0)],
    ![(some 0, some 1), (some 2, some 0), (some 2, none), (some 1, some 2), (some 1, none), (none, some 0)],
    ![(some 0, some 1), (some 2, none), (some 2, some 0), (some 1, some 2), (some 1, none), (none, some 0)],
    ![(some 0, some 1), (some 2, some 0), (some 2, some 1), (none, some 2), (none, some 0), (some 1, none)],
    ![(some 0, some 1), (some 0, some 2), (some 1, some 2), (some 2, none), (some 1, none), (none, some 0)],
    ![(some 0, some 1), (none, some 2), (some 0, some 2), (some 2, some 1), (none, some 0), (some 1, none)],
    ![(some 0, some 1), (some 0, some 2), (none, some 2), (some 2, some 1), (none, some 0), (some 1, none)],
    ![(some 0, some 1), (some 2, some 0), (some 1, none), (some 2, none), (none, some 0), (some 1, some 2)],
    ![(some 0, some 1), (some 2, some 0), (none, some 1), (none, some 0), (some 2, none), (some 1, some 2)],
    ![(some 0, some 1), (some 0, some 2), (some 1, none), (some 1, some 2), (some 2, none), (none, some 0)],
    ![(some 0, some 1), (some 0, some 2), (none, some 1), (some 1, some 2), (none, some 0), (some 2, none)]]

private def invBot16 : Fin 16 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![Matrix.of ![![(0 : ℤ), -1, 0], ![(0 : ℤ), 0, 1], ![(-1 : ℤ), 0, 1]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(0 : ℤ), 0, 1], ![(-1 : ℤ), 0, 0]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(0 : ℤ), 1, 0], ![(-1 : ℤ), 1, 0]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(0 : ℤ), 0, 1], ![(1 : ℤ), 0, 1]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(0 : ℤ), 1, 0], ![(1 : ℤ), 0, 0]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(0 : ℤ), 1, 0], ![(1 : ℤ), 1, 0]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(0 : ℤ), 1, 0], ![(-1 : ℤ), 1, 0]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(0 : ℤ), 1, 0], ![(-1 : ℤ), 1, 0]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(0 : ℤ), 0, 1], ![(-1 : ℤ), 0, 0]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(0 : ℤ), 1, 0], ![(1 : ℤ), 0, 0]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(0 : ℤ), 0, 1], ![(1 : ℤ), 0, 1]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(0 : ℤ), 0, 1], ![(1 : ℤ), 0, 1]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(1 : ℤ), 0, 1], ![(1 : ℤ), 0, 0]],
    Matrix.of ![![(-1 : ℤ), 0, 0], ![(0 : ℤ), 1, 1], ![(0 : ℤ), 1, 0]],
    Matrix.of ![![(0 : ℤ), 0, -1], ![(1 : ℤ), 1, 0], ![(0 : ℤ), 1, 0]],
    Matrix.of ![![(0 : ℤ), -1, 0], ![(1 : ℤ), 0, 1], ![(0 : ℤ), 0, 1]]]

private def col16 (t : Fin 16) (j : Fin 6) : Fin 3 → ℤ :=
  if hj : j.val < 3 then
    fun r => if r.val = j.val then 1 else 0
  else
    canon10 (maxTrip16 t ⟨j.val - 3, by omega⟩)

private def mat16 (t : Fin 16) : Matrix (Fin 3) (Fin 6) ℤ :=
  Matrix.of fun r j => col16 t j r

private def B16 (t : Fin 16) : (Fin 3 → ℤ) →+ (Fin 6 → ℤ) where
  toFun φ j := (pairs16 t j).1.elim 0 φ - (pairs16 t j).2.elim 0 φ
  map_zero' := by
    ext j
    generalize (pairs16 t j).1 = a
    generalize (pairs16 t j).2 = b
    cases a <;> cases b <;> simp
  map_add' φ ψ := by
    ext j
    dsimp only [Pi.add_apply]
    generalize (pairs16 t j).1 = a
    generalize (pairs16 t j).2 = b
    cases a <;> cases b <;> simp <;> ring

private def B16Mat (t : Fin 16) : Matrix (Fin 6) (Fin 3) ℤ :=
  Matrix.of fun j c =>
    (if (pairs16 t j).1 = some c then (1 : ℤ) else 0) -
    (if (pairs16 t j).2 = some c then (1 : ℤ) else 0)

private def B16Bot (t : Fin 16) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i c => B16Mat t ⟨i.val + 3, by omega⟩ c

private theorem B16_eq_mulVec (t : Fin 16) (φ : Fin 3 → ℤ) :
    B16 t φ = (B16Mat t).mulVec φ := by
  ext j
  simp only [B16, AddMonoidHom.coe_mk, ZeroHom.coe_mk, B16Mat, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_three]
  cases (pairs16 t j).1 with
  | none => cases (pairs16 t j).2 with | none => simp | some c => fin_cases c <;> simp
  | some a =>
    cases (pairs16 t j).2 with
    | none => fin_cases a <;> simp
    | some c => fin_cases a <;> fin_cases c <;> simp <;> ring

private theorem max16_checks :
    ∀ t : Fin 16,
      mat16 t * B16Mat t = 0 ∧
      B16Bot t * invBot16 t = 1 ∧
      invBot16 t * B16Bot t = 1 := by
  decide

private theorem hasCographicKer_mat16 (t : Fin 16) : HasCographicKer (mat16 t) := by
  obtain ⟨hMB, hBi, hiB⟩ := max16_checks t
  refine ⟨3, B16 t, ?_, ?_, ?_⟩
  · intro φ ψ hEq
    have hbot : (B16Bot t).mulVec φ = (B16Bot t).mulVec ψ := by
      ext i
      have h := congrFun hEq ⟨i.val + 3, by omega⟩
      rw [B16_eq_mulVec, B16_eq_mulVec] at h
      simpa [B16Bot, Matrix.mulVec, dotProduct] using h
    have h1 := congrArg (invBot16 t).mulVec hbot
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hiB, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  · intro y
    constructor
    · intro hy0
      let ybot : Fin 3 → ℤ := fun i => y ⟨i.val + 3, by omega⟩
      let φ : Fin 3 → ℤ := (invBot16 t).mulVec ybot
      refine ⟨φ, ?_⟩
      have hB0 : (mat16 t).mulVec (B16 t φ) = 0 := by
        rw [B16_eq_mulVec, Matrix.mulVec_mulVec, hMB, Matrix.zero_mulVec]
      have hbot_eq : ∀ i : Fin 3, B16 t φ ⟨i.val + 3, by omega⟩ = y ⟨i.val + 3, by omega⟩ := by
        intro i
        rw [B16_eq_mulVec]
        change (B16Bot t).mulVec ((invBot16 t).mulVec ybot) i = ybot i
        rw [Matrix.mulVec_mulVec, hBi, Matrix.one_mulVec]
      have h3 : B16 t φ 3 = y 3 := hbot_eq 0
      have h4 : B16 t φ 4 = y 4 := hbot_eq 1
      have h5 : B16 t φ 5 = y 5 := hbot_eq 2
      have htop : ∀ r : Fin 3, B16 t φ ⟨r.val, by omega⟩ = y ⟨r.val, by omega⟩ := by
        intro r
        have h1 := congrFun hB0 r
        have h2 := congrFun hy0 r
        simp only [Matrix.mulVec, dotProduct, mat16, col16, Matrix.of_apply, Pi.zero_apply,
          Fin.sum_univ_six, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, show (0 : ℕ) < 3 by decide,
          show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
          show ¬(3 < 3) by decide, show ¬(4 < 3) by decide, show ¬(5 < 3) by decide,
          ↓reduceDIte] at h1 h2
        rw [h3, h4, h5] at h1
        fin_cases r <;> simp at h1 h2 ⊢ <;> linarith
      ext j
      fin_cases j
      · exact htop 0
      · exact htop 1
      · exact htop 2
      · exact h3
      · exact h4
      · exact h5
    · rintro ⟨φ, rfl⟩
      rw [B16_eq_mulVec, Matrix.mulVec_mulVec, hMB, Matrix.zero_mulVec]
  · intro e
    exact ⟨(pairs16 t e).1, (pairs16 t e).2, fun _ => rfl⟩

/-! ### Exhaustive TU subset check on the 10 canonical non-pivot vectors -/

private def det3Vec (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private def isUnitOrZero (x : ℤ) : Bool := x == -1 || x == 0 || x == 1

private def pairTU (a b : Fin 3 → ℤ) : Bool :=
  isUnitOrZero (a 0 * b 1 - a 1 * b 0) &&
  isUnitOrZero (a 0 * b 2 - a 2 * b 0) &&
  isUnitOrZero (a 1 * b 2 - a 2 * b 1)

private def maskTU (mask : ℕ) : Bool :=
  (List.finRange 10).all fun i =>
    if (mask >>> i.val) % 2 == 0 then true else
    (List.finRange 10).all fun j =>
      if j.val ≤ i.val || (mask >>> j.val) % 2 == 0 then true else
      pairTU (canon10 i) (canon10 j) &&
      (List.finRange 10).all fun k =>
        if k.val ≤ j.val || (mask >>> k.val) % 2 == 0 then true else
        isUnitOrZero (det3Vec (canon10 i) (canon10 j) (canon10 k))

private def tripMask (t : Fin 16) : ℕ :=
  (1 <<< (maxTrip16 t 0).val) + (1 <<< (maxTrip16 t 1).val) + (1 <<< (maxTrip16 t 2).val)

private def maskCovered (mask : ℕ) : Bool :=
  (List.finRange 16).any fun t => (mask &&& tripMask t) == mask

private theorem all_masks_covered :
    (List.range 1024).all (fun mask => !maskTU mask || maskCovered mask) = true := by
  decide +kernel

private theorem canon10_classify (v : Fin 3 → ℤ)
    (hv : ∀ r, v r ∈ ({-1, 0, 1} : Set ℤ))
    (hpos : (v 0 = 1) ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1))
    (hnotI : (∀ r : Fin 3, v ≠ fun i => if i = r then 1 else 0)) :
    ∃ idx : Fin 10, canon10 idx = v := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals
    first
    | (exfalso; rcases hpos with hp | ⟨hp1, hp2⟩ | ⟨hp1, hp2, hp3⟩ <;> omega)
    | (exfalso; apply hnotI 0; ext i; fin_cases i <;> (simp [h0, h1, h2]; done))
    | (exfalso; apply hnotI 1; ext i; fin_cases i <;> (simp [h0, h1, h2]; done))
    | (exfalso; apply hnotI 2; ext i; fin_cases i <;> (simp [h0, h1, h2]; done))
    | (refine ⟨0, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨2, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨3, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨4, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨5, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨6, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨7, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨8, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))
    | (refine ⟨9, ?_⟩; ext i; fin_cases i <;> (simp [h0, h1, h2]; decide))

/-- Helper: deleting any subset of non-pivot columns `(3, 4, 5)` from a `3 × 6` matrix
whose first 3 columns are `I_3` preserves `HasCographicKer`. -/
private theorem hasCographicKer_sub_of_pivot {m : ℕ} {M : Matrix (Fin 3) (Fin (3 + m)) ℤ}
    (hpiv : ∀ i j : Fin 3, M i ⟨j.val, by omega⟩ = if i = j then 1 else 0)
    (h : HasCographicKer M) :
    ∀ (k : ℕ) (f : Fin k ↪ Fin m),
      HasCographicKer (M.submatrix id (fun j : Fin (3 + k) =>
        if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(f ⟨j.val - 3, by omega⟩).val + 3, by omega⟩)) := by
  induction m with
  | zero =>
    intro k f
    have hk : k = 0 := by
      by_contra hne
      exact Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hne⟩)
    subst hk
    have heq : M.submatrix id (fun j : Fin (3 + 0) =>
        if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(f ⟨j.val - 3, by omega⟩).val + 3, by omega⟩) = M := by
      ext r j
      simp
    rw [heq]
    exact h
  | succ m ih =>
    intro k f
    by_cases hfull : ∃ c : Fin (m + 1), c ∉ Set.range f
    · obtain ⟨c, hc⟩ := hfull
      -- Move column c + 3 to the last column, delete it via hasCographicKer_del_last, then apply ih!
      let eSwap : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap c (Fin.last m)
      let eBig : Fin (3 + m + 1) ≃ Fin (3 + (m + 1)) :=
        { toFun := fun j => if hj : j.val < 3 then ⟨j.val, by omega⟩
             else ⟨(eSwap ⟨j.val - 3, by omega⟩).val + 3, by omega⟩,
           invFun := fun j => if hj : j.val < 3 then ⟨j.val, by omega⟩
             else ⟨(eSwap.symm ⟨j.val - 3, by omega⟩).val + 3, by omega⟩,
           left_inv := fun j => by
             ext; by_cases hj : j.val < 3 <;> simp [hj]; omega,
           right_inv := fun j => by
             ext; by_cases hj : j.val < 3 <;> simp [hj]; omega }
      let Mswap : Matrix (Fin 3) (Fin (3 + m + 1)) ℤ := M.submatrix id eBig
      have hswap_cg : HasCographicKer Mswap :=
        hasCographicKer_reindex eBig.symm (by simpa [Mswap, Matrix.submatrix_submatrix] using h)
      have hnb : ∃ y : Fin (3 + m + 1) → ℤ, Mswap.mulVec y = 0 ∧ y (Fin.last (3 + m)) ≠ 0 := by
        let y : Fin (3 + m + 1) → ℤ := fun j =>
          if hj : j.val < 3 then -Mswap ⟨j.val, hj⟩ (Fin.last (3 + m))
          else if j = Fin.last (3 + m) then 1 else 0
        refine ⟨y, ?_, by simp [y]⟩
        ext r
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply]
        have hsum3 : ∑ j : Fin (3 + m), Mswap r j.castSucc * y j.castSucc =
            ∑ i : Fin 3, Mswap r ⟨i.val, by omega⟩ * y ⟨i.val, by omega⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (3 + m) => j.val < 3)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 + m) => ¬ j.val < 3),
              Mswap r j.castSucc * y j.castSucc = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hge := (Finset.mem_filter.mp hj).2
            have hne : j.castSucc ≠ Fin.last (3 + m) := Fin.castSucc_ne_last j
            simp [y, hge, hne]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin 3)) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_univ _
          · intro a _ b _ heq; ext; simpa using congrArg Fin.val heq
          · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
          · intro j hj; rfl
        rw [hsum3]
        have hMswap_piv : ∀ i : Fin 3, Mswap r ⟨i.val, by omega⟩ = if r = i then 1 else 0 := by
          intro i
          simp only [Mswap, Matrix.submatrix_apply, id_eq, eBig, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]
          exact hpiv r i
        simp only [hMswap_piv, y, Fin.isLt, ↓reduceDIte, Fin.eta]
        rw [Finset.sum_eq_single r]
        · simp [show ¬ (3 + m < 3) by omega]
        · intro i _ hir; simp [Ne.symm hir]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hdel : HasCographicKer (Mswap.submatrix id Fin.castSucc) :=
        hasCographicKer_del_last hswap_cg hnb
      have hpiv' : ∀ i j : Fin 3, (Mswap.submatrix id Fin.castSucc) i ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
        intro i j
        simp only [Matrix.submatrix_apply, id_eq, Mswap, eBig, Equiv.coe_fn_mk, Fin.val_castSucc, j.isLt, ↓reduceDIte]
        exact hpiv i j
      -- Embed f into Fin m via eSwap (since c is not in range f, eSwap (f i) != last m!)
      have hf_lt : ∀ i : Fin k, (eSwap (f i)).val < m := by
        intro i
        have hne : eSwap (f i) ≠ Fin.last m := by
          intro heq
          have : f i = c := by
            have := congrArg eSwap.symm heq
            simpa [eSwap] using this
          exact hc ⟨i, this⟩
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (eSwap (f i)).isLt) (fun h => hne (Fin.ext h))
      let f' : Fin k ↪ Fin m :=
        ⟨fun i => ⟨(eSwap (f i)).val, hf_lt i⟩, fun a b hab => by
          have hv := congrArg Fin.val hab
          dsimp only at hv
          have : eSwap (f a) = eSwap (f b) := Fin.ext hv
          exact f.injective (eSwap.injective this)⟩
      have hres := ih hpiv' hdel k f'
      have hmat_eq : (Mswap.submatrix id Fin.castSucc).submatrix id
          (fun j : Fin (3 + k) =>
            if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(f' ⟨j.val - 3, by omega⟩).val + 3, by omega⟩) =
          M.submatrix id (fun j : Fin (3 + k) =>
            if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(f ⟨j.val - 3, by omega⟩).val + 3, by omega⟩) := by
        ext r j
        by_cases hj : j.val < 3
        · simp [Mswap, eBig, hj]
        · simp only [Matrix.submatrix_apply, id_eq, Mswap, hj, ↓reduceDIte, Fin.val_castSucc,
            eBig, Equiv.coe_fn_mk, show ¬ ((f' ⟨j.val - 3, by omega⟩).val + 3 < 3) by omega]
          congr 1
          ext
          simp only [Nat.add_sub_cancel]
          have hfin : (⟨(f' ⟨j.val - 3, by omega⟩).val, by omega⟩ : Fin (m + 1)) =
              eSwap (f ⟨j.val - 3, by omega⟩) := Fin.ext rfl
          rw [hfin]
          simp [eSwap]
      rwa [hmat_eq] at hres
    · push Not at hfull
      -- f is surjective, hence an Equiv Fin k ≃ Fin (m + 1)
      have hsurj : Function.Surjective f := hfull
      let ef : Fin k ≃ Fin (m + 1) := Equiv.ofBijective f ⟨f.injective, hsurj⟩
      let eAll : Fin (3 + k) ≃ Fin (3 + (m + 1)) :=
        { toFun := fun j => if hj : j.val < 3 then ⟨j.val, by omega⟩
             else ⟨(ef ⟨j.val - 3, by omega⟩).val + 3, by omega⟩,
           invFun := fun j => if hj : j.val < 3 then ⟨j.val, by omega⟩
             else ⟨(ef.symm ⟨j.val - 3, by omega⟩).val + 3, by omega⟩,
           left_inv := fun j => by
             ext; by_cases hj : j.val < 3 <;> simp [hj]; omega,
           right_inv := fun j => by
             ext; by_cases hj : j.val < 3 <;> simp [hj]; omega }
      have hEq : (M.submatrix id (fun j : Fin (3 + k) =>
          if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(f ⟨j.val - 3, by omega⟩).val + 3, by omega⟩)).submatrix
          id eAll.symm = M := by
        ext r j
        simp only [Matrix.submatrix_apply, id_eq, eAll, Equiv.coe_fn_symm_mk]
        by_cases hj : j.val < 3
        · simp [hj]
        · simp only [hj, ↓reduceDIte, show ¬ ((ef.symm ⟨j.val - 3, by omega⟩).val + 3 < 3) by omega,
            Nat.add_sub_cancel]
          congr 1
          ext
          change (f ⟨(ef.symm ⟨j.val - 3, by omega⟩).val, by omega⟩).val + 3 = j.val
          have harg : (⟨(ef.symm ⟨j.val - 3, by omega⟩).val, by omega⟩ : Fin k) = ef.symm ⟨j.val - 3, by omega⟩ :=
            Fin.ext rfl
          rw [harg]
          have hef : f (ef.symm ⟨j.val - 3, by omega⟩) = ⟨j.val - 3, by omega⟩ := by
            change ef (ef.symm ⟨j.val - 3, by omega⟩) = _
            exact ef.apply_symm_apply _
          rw [hef]
          dsimp only
          omega
      exact hasCographicKer_reindex eAll.symm (by rwa [hEq])

/-! ### Base case: reduced TU matrix (no zero / dup / negated-dup columns) -/

private theorem base_case {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ)
    (hpiv : ∃ pivot : Fin 3 ↪ Fin n, M.submatrix id pivot = 1)
    (hTU : IsTU M)
    (hnozero : ∀ c : Fin n, ∃ r : Fin 3, M r c ≠ 0)
    (hnodup : ∀ c₁ c₂ : Fin n, c₁ ≠ c₂ → (∃ r, M r c₁ ≠ M r c₂) ∧ (∃ r, M r c₁ ≠ -M r c₂)) :
    HasCographicKer M := by
  obtain ⟨pivot, hpiv_eq⟩ := hpiv
  -- Reindex columns so pivot columns are 0, 1, 2
  have hn3 : 3 ≤ n := by
    have := Fintype.card_le_of_injective pivot pivot.injective
    simpa using this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn3
  let restSet : Finset (Fin (3 + m)) := Finset.univ.filter fun c => c ∉ Set.range pivot
  have hcard_rest : restSet.card = m := by
    have hcard_img : (Finset.univ.image pivot).card = 3 := by
      rw [Finset.card_image_of_injective _ pivot.injective]; simp
    have hdisj : Disjoint (Finset.univ.image pivot) restSet := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc1
      exact (Finset.mem_filter.mp hc2).2 ⟨i, rfl⟩
    have hunion : Finset.univ.image pivot ∪ restSet = Finset.univ := by
      ext c; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        restSet, Finset.mem_filter, Set.mem_range]
      tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_img] at hsum
    omega
  let eRest : Fin m ≃ restSet := (Fintype.equivFinOfCardEq (by simp [hcard_rest])).symm
  let eCol : Fin (3 + m) ≃ Fin (3 + m) :=
    Equiv.ofBijective
      (fun j => if hj : j.val < 3 then pivot ⟨j.val, hj⟩ else (eRest ⟨j.val - 3, by omega⟩).val)
      (by
        constructor
        · intro a b hab
          by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
          · simp only [ha, hb, ↓reduceDIte] at hab
            have := pivot.injective hab
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd ⟨⟨a.val, ha⟩, hab⟩ (Finset.mem_filter.mp (eRest ⟨b.val - 3, by omega⟩).prop).2
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ (Finset.mem_filter.mp (eRest ⟨a.val - 3, by omega⟩).prop).2
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hsub : eRest ⟨a.val - 3, by omega⟩ = eRest ⟨b.val - 3, by omega⟩ := Subtype.ext hab
            have hidx := congrArg Fin.val (eRest.injective hsub)
            dsimp only at hidx
            exact Fin.ext (by omega)
        · intro c
          by_cases hc : ∃ i : Fin 3, pivot i = c
          · obtain ⟨i, rfl⟩ := hc
            exact ⟨⟨i.val, by omega⟩, by simp [i.isLt]⟩
          · have hmem : c ∈ restSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
            let idx := eRest.symm ⟨c, hmem⟩
            refine ⟨⟨idx.val + 3, by omega⟩, ?_⟩
            simp [show ¬ (idx.val + 3 < 3) by omega, idx])
  apply hasCographicKer_reindex eCol
  let M1 := M.submatrix id eCol
  have hTU1 : IsTU M1 := isTU_submatrix hTU eCol.toEmbedding
  have hpiv1 : ∀ i j : Fin 3, M1 i ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
    intro i j
    have h1 : eCol ⟨j.val, by omega⟩ = pivot j := by
      change (if hj : j.val < 3 then pivot ⟨j.val, hj⟩ else _) = pivot j
      simp [j.isLt]
    have h2 := congrFun (congrFun hpiv_eq i) j
    simpa [M1, h1, Matrix.one_apply] using h2
  -- Flip signs of non-pivot columns so each has first nonzero entry +1
  have hflip_all : ∀ k : ℕ, k ≤ m →
      ∀ N : Matrix (Fin 3) (Fin (3 + m)) ℤ,
        IsTU N →
        (∀ i j : Fin 3, N i ⟨j.val, by omega⟩ = if i = j then 1 else 0) →
        (∀ c, ∃ r, N r c ≠ 0) →
        (∀ c₁ c₂, c₁ ≠ c₂ → (∃ r, N r c₁ ≠ N r c₂) ∧ (∃ r, N r c₁ ≠ -N r c₂)) →
        (∀ j : Fin m, j.val < k →
          N 0 ⟨j.val + 3, by omega⟩ = 1 ∨
          (N 0 ⟨j.val + 3, by omega⟩ = 0 ∧ N 1 ⟨j.val + 3, by omega⟩ = 1) ∨
          (N 0 ⟨j.val + 3, by omega⟩ = 0 ∧ N 1 ⟨j.val + 3, by omega⟩ = 0 ∧ N 2 ⟨j.val + 3, by omega⟩ = 1)) →
        HasCographicKer N := by
    intro k hk
    -- Backwards induction from m down to k via induction on (m - k)
    generalize hd : m - k = diff
    induction diff generalizing k with
    | zero =>
      intro N hTUN hpivN hnzN hndN hposN
      have hkm : k = m := by omega
      subst k
      -- Every non-pivot column j : Fin m maps to a unique canon10 index!
      have hex_idx : ∀ j : Fin m, ∃ idx : Fin 10, canon10 idx = fun r => N r ⟨j.val + 3, by omega⟩ := by
        intro j
        apply canon10_classify (fun r => N r ⟨j.val + 3, by omega⟩)
          (fun r => isTU_entry hTUN r _) (hposN j j.isLt)
        intro r hEq
        have hne : (⟨j.val + 3, by omega⟩ : Fin (3 + m)) ≠ ⟨r.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        obtain ⟨hnd1, _⟩ := hndN ⟨j.val + 3, by omega⟩ ⟨r.val, by omega⟩ hne
        obtain ⟨i, hi⟩ := hnd1
        apply hi
        rw [hpivN i r]
        have := congrFun hEq i
        simpa using this
      choose fIdx hfIdx using hex_idx
      have hfIdx_inj : Function.Injective fIdx := by
        intro a b hab
        by_contra hne
        have hne' : (⟨a.val + 3, by omega⟩ : Fin (3 + m)) ≠ ⟨b.val + 3, by omega⟩ := by
          intro h; apply hne; ext; have := congrArg Fin.val h; dsimp only at this; omega
        obtain ⟨⟨r, hr⟩, _⟩ := hndN _ _ hne'
        apply hr
        have ha := congrFun (hfIdx a) r
        have hb := congrFun (hfIdx b) r
        rw [hab] at ha
        exact ha.symm.trans hb
      -- Build bitmask of image of fIdx in Fin 10
      let S : Finset (Fin 10) := Finset.univ.image fIdx
      let mask : ℕ := ∑ i ∈ S, 1 <<< i.val
      have hbit : ∀ i : Fin 10, (mask >>> i.val) % 2 = if i ∈ S then 1 else 0 := by
        intro i
        have hsplit : mask = (∑ x ∈ S.filter (fun x => x.val < i.val), 2 ^ x.val) +
            (if i ∈ S then 2 ^ i.val else 0) +
            2 ^ (i.val + 1) * (∑ x ∈ S.filter (fun x => i.val < x.val), 2 ^ (x.val - (i.val + 1))) := by
          have hsh : mask = ∑ x ∈ S, 2 ^ x.val := by
            apply Finset.sum_congr rfl; intro x _; simp [Nat.shiftLeft_eq]
          rw [hsh, ← Finset.sum_filter_add_sum_filter_not S (fun x => x.val < i.val)]
          have hge : ∑ x ∈ S.filter (fun x => ¬ x.val < i.val), 2 ^ x.val =
              (if i ∈ S then 2 ^ i.val else 0) +
              ∑ x ∈ S.filter (fun x => i.val < x.val), 2 ^ x.val := by
            rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun x => ¬ x.val < i.val)) (fun x => x = i)]
            congr 1
            · by_cases hiS : i ∈ S
              · rw [if_pos hiS]
                have heq : (S.filter (fun x => ¬ x.val < i.val)).filter (fun x => x = i) = {i} := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨_, rfl⟩; rfl
                  · rintro rfl; exact ⟨⟨hiS, Nat.lt_irrefl _⟩, rfl⟩
                rw [heq, Finset.sum_singleton]
              · rw [if_neg hiS]
                have heq : (S.filter (fun x => ¬ x.val < i.val)).filter (fun x => x = i) = ∅ := by
                  ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                  rintro ⟨⟨hxS, _⟩, rfl⟩; exact hiS hxS
                rw [heq, Finset.sum_empty]
            · congr 1
              ext x; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨hxS, hge⟩, hne⟩; exact ⟨hxS, lt_of_le_of_ne (Nat.le_of_not_lt hge) (fun h => hne (Fin.ext h.symm))⟩
              · rintro ⟨hxS, hgt⟩; exact ⟨⟨hxS, by omega⟩, fun h => by subst h; exact Nat.lt_irrefl _ hgt⟩
          rw [hge, ← add_assoc, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          have hgt := (Finset.mem_filter.mp hx).2
          rw [← pow_add, Nat.add_sub_cancel' hgt]
        have hlo : (∑ x ∈ S.filter (fun x => x.val < i.val), 2 ^ x.val) < 2 ^ i.val := by
          calc
            ∑ x ∈ S.filter (fun x => x.val < i.val), 2 ^ x.val
                ≤ ∑ k ∈ Finset.range i.val, 2 ^ k := by
                  have hsub : (S.filter (fun x => x.val < i.val)).image Fin.val ⊆ Finset.range i.val := by
                    intro a ha
                    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
                  rw [← Finset.sum_image (f := fun k => 2 ^ k) (g := Fin.val) (fun _ _ _ _ h => Fin.ext h)]
                  exact Finset.sum_le_sum_of_subset hsub
            _ < 2 ^ i.val := by
                  have hgeom : (∑ k ∈ Finset.range i.val, 2 ^ k) + 1 = 2 ^ i.val := by
                    induction i.val with
                    | zero => simp
                    | succ r ih => rw [Finset.sum_range_succ, pow_succ]; omega
                  omega
        rw [Nat.shiftRight_eq_div_pow, hsplit]
        set A := ∑ x ∈ S.filter (fun x => x.val < i.val), 2 ^ x.val
        set C := ∑ x ∈ S.filter (fun x => i.val < x.val), 2 ^ (x.val - (i.val + 1))
        have hpos2 : 0 < 2 ^ i.val := by positivity
        rw [show A + (if i ∈ S then 2 ^ i.val else 0) + 2 ^ (i.val + 1) * C =
            A + 2 ^ i.val * ((if i ∈ S then 1 else 0) + 2 * C) by
              rw [pow_succ]; split_ifs <;> ring]
        rw [Nat.add_mul_div_left _ _ hpos2, Nat.div_eq_of_lt hlo, zero_add]
        split_ifs <;> omega
      have hmask_lt : mask < 1024 := by
        have hsh : mask = ∑ x ∈ S, 2 ^ x.val := by
          apply Finset.sum_congr rfl; intro x _; simp [Nat.shiftLeft_eq]
        rw [hsh]
        calc
          ∑ x ∈ S, 2 ^ x.val ≤ ∑ x : Fin 10, 2 ^ x.val :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          _ < 1024 := by decide
      have hmaskTU : maskTU mask = true := by
        unfold maskTU
        rw [List.all_eq_true]
        intro i _
        by_cases hbi : (mask >>> i.val) % 2 = 0
        · simp [hbi]
        · have hiS : i ∈ S := by
            have := hbit i
            split_ifs at this with hm
            · exact hm
            · exact absurd this hbi
          obtain ⟨ja, _, hja⟩ := Finset.mem_image.mp hiS
          simp only [show ((mask >>> i.val) % 2 == 0) = false from beq_false_of_ne hbi]
          rw [if_neg Bool.false_ne_true, List.all_eq_true]
          intro j _
          by_cases hskip : j.val ≤ i.val ∨ (mask >>> j.val) % 2 = 0
          · rcases hskip with hle | hbj
            · simp [Fin.le_def.mpr hle]
            · simp [hbj]
          · push Not at hskip
            obtain ⟨hij, hbj⟩ := hskip
            have hjS : j ∈ S := by
              have := hbit j
              split_ifs at this with hm
              · exact hm
              · exact absurd this hbj
            obtain ⟨jb, _, hjb⟩ := Finset.mem_image.mp hjS
            have hne_ab : (⟨ja.val + 3, by omega⟩ : Fin (3 + m)) ≠ ⟨jb.val + 3, by omega⟩ := by
              intro h; have hjeq : ja = jb := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
              subst hjeq; have := hja.symm.trans hjb; have := congrArg Fin.val this; omega
            have hpair : pairTU (canon10 i) (canon10 j) = true := by
              have hca : canon10 i = fun r => N r ⟨ja.val + 3, by omega⟩ := by rw [← hja, hfIdx]
              have hcb : canon10 j = fun r => N r ⟨jb.val + 3, by omega⟩ := by rw [← hjb, hfIdx]
              rw [hca, hcb]
              unfold pairTU isUnitOrZero
              have d01 := isTU_det2 hTUN (by decide : (0 : Fin 3) ≠ 1) hne_ab
              have d02 := isTU_det2 hTUN (by decide : (0 : Fin 3) ≠ 2) hne_ab
              have d12 := isTU_det2 hTUN (by decide : (1 : Fin 3) ≠ 2) hne_ab
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at d01 d02 d12
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rcases d01 with h | h | h
                · exact Or.inl (Or.inl (by linarith))
                · exact Or.inl (Or.inr (by linarith))
                · exact Or.inr (by linarith)
              · rcases d02 with h | h | h
                · exact Or.inl (Or.inl (by linarith))
                · exact Or.inl (Or.inr (by linarith))
                · exact Or.inr (by linarith)
              · rcases d12 with h | h | h
                · exact Or.inl (Or.inl (by linarith))
                · exact Or.inl (Or.inr (by linarith))
                · exact Or.inr (by linarith)
            simp only [show (decide (j.val ≤ i.val) || ((mask >>> j.val) % 2 == 0)) = false by
              simp [Nat.not_le.mpr hij, hbj], hpair, Bool.true_and]
            rw [if_neg Bool.false_ne_true, List.all_eq_true]
            intro l _
            by_cases hskip2 : l.val ≤ j.val ∨ (mask >>> l.val) % 2 = 0
            · rcases hskip2 with hle | hbl
              · simp [Fin.le_def.mpr hle]
              · simp [hbl]
            · push Not at hskip2
              obtain ⟨hjl, hbl⟩ := hskip2
              have hlS : l ∈ S := by
                have := hbit l
                split_ifs at this with hm
                · exact hm
                · exact absurd this hbl
              obtain ⟨jc, _, hjc⟩ := Finset.mem_image.mp hlS
              have hne_ac : (⟨ja.val + 3, by omega⟩ : Fin (3 + m)) ≠ ⟨jc.val + 3, by omega⟩ := by
                intro h; have hjeq : ja = jc := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
                subst hjeq; have := hja.symm.trans hjc; have := congrArg Fin.val this; omega
              have hne_bc : (⟨jb.val + 3, by omega⟩ : Fin (3 + m)) ≠ ⟨jc.val + 3, by omega⟩ := by
                intro h; have hjeq : jb = jc := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
                subst hjeq; have := hjb.symm.trans hjc; have := congrArg Fin.val this; omega
              simp only [show (decide (l.val ≤ j.val) || ((mask >>> l.val) % 2 == 0)) = false by
                simp [Nat.not_le.mpr hjl, hbl]]
              rw [if_neg Bool.false_ne_true]
              have hca : canon10 i = fun r => N r ⟨ja.val + 3, by omega⟩ := by rw [← hja, hfIdx]
              have hcb : canon10 j = fun r => N r ⟨jb.val + 3, by omega⟩ := by rw [← hjb, hfIdx]
              have hcc : canon10 l = fun r => N r ⟨jc.val + 3, by omega⟩ := by rw [← hjc, hfIdx]
              rw [hca, hcb, hcc]
              let cols3 : Fin 3 ↪ Fin (3 + m) :=
                ⟨![⟨ja.val + 3, by omega⟩, ⟨jb.val + 3, by omega⟩, ⟨jc.val + 3, by omega⟩],
                  fun a b hab => by
                    fin_cases a <;> fin_cases b
                    · rfl
                    · exact absurd hab hne_ab
                    · exact absurd hab hne_ac
                    · exact absurd hab hne_ab.symm
                    · rfl
                    · exact absurd hab hne_bc
                    · exact absurd hab hne_ac.symm
                    · exact absurd hab hne_bc.symm
                    · rfl⟩
              have d3 := hTUN 3 (Function.Embedding.refl (Fin 3)) cols3
              rw [Matrix.det_fin_three] at d3
              change (N 0 ⟨ja.val + 3, by omega⟩ * N 1 ⟨jb.val + 3, by omega⟩ * N 2 ⟨jc.val + 3, by omega⟩ -
                N 0 ⟨ja.val + 3, by omega⟩ * N 1 ⟨jc.val + 3, by omega⟩ * N 2 ⟨jb.val + 3, by omega⟩ -
                N 0 ⟨jb.val + 3, by omega⟩ * N 1 ⟨ja.val + 3, by omega⟩ * N 2 ⟨jc.val + 3, by omega⟩ +
                N 0 ⟨jb.val + 3, by omega⟩ * N 1 ⟨jc.val + 3, by omega⟩ * N 2 ⟨ja.val + 3, by omega⟩ +
                N 0 ⟨jc.val + 3, by omega⟩ * N 1 ⟨ja.val + 3, by omega⟩ * N 2 ⟨jb.val + 3, by omega⟩ -
                N 0 ⟨jc.val + 3, by omega⟩ * N 1 ⟨jb.val + 3, by omega⟩ * N 2 ⟨ja.val + 3, by omega⟩) ∈
                ({-1, 0, 1} : Set ℤ) at d3
              have hdet_eq :
                  (N 0 ⟨ja.val + 3, by omega⟩ * N 1 ⟨jb.val + 3, by omega⟩ * N 2 ⟨jc.val + 3, by omega⟩ -
                    N 0 ⟨ja.val + 3, by omega⟩ * N 1 ⟨jc.val + 3, by omega⟩ * N 2 ⟨jb.val + 3, by omega⟩ -
                    N 0 ⟨jb.val + 3, by omega⟩ * N 1 ⟨ja.val + 3, by omega⟩ * N 2 ⟨jc.val + 3, by omega⟩ +
                    N 0 ⟨jb.val + 3, by omega⟩ * N 1 ⟨jc.val + 3, by omega⟩ * N 2 ⟨ja.val + 3, by omega⟩ +
                    N 0 ⟨jc.val + 3, by omega⟩ * N 1 ⟨ja.val + 3, by omega⟩ * N 2 ⟨jb.val + 3, by omega⟩ -
                    N 0 ⟨jc.val + 3, by omega⟩ * N 1 ⟨jb.val + 3, by omega⟩ * N 2 ⟨ja.val + 3, by omega⟩) =
                  det3Vec (fun r => N r ⟨ja.val + 3, by omega⟩)
                          (fun r => N r ⟨jb.val + 3, by omega⟩)
                          (fun r => N r ⟨jc.val + 3, by omega⟩) := by
                unfold det3Vec; ring
              rw [hdet_eq] at d3
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at d3
              simp only [isUnitOrZero, Bool.or_eq_true, beq_iff_eq]
              rcases d3 with h | h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
      have hcov_all := List.all_eq_true.mp all_masks_covered mask (List.mem_range.mpr hmask_lt)
      simp only [hmaskTU, Bool.not_true, Bool.false_or] at hcov_all
      unfold maskCovered at hcov_all
      rw [List.any_eq_true] at hcov_all
      obtain ⟨t, _, ht_eq⟩ := hcov_all
      rw [beq_iff_eq] at ht_eq
      -- Every fIdx j is in {maxTrip16 t 0, maxTrip16 t 1, maxTrip16 t 2}!
      have hbit_trip : ∀ i : Fin 10, (tripMask t >>> i.val) % 2 = 1 → ∃ p : Fin 3, maxTrip16 t p = i := by
        have hcheck : ∀ (t : Fin 16) (i : Fin 10),
            ((tripMask t >>> i.val) % 2 == 1) → (maxTrip16 t 0 == i || maxTrip16 t 1 == i || maxTrip16 t 2 == i) = true := by
          decide
        intro i hi
        have hc := hcheck t i (beq_iff_eq.mpr hi)
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with (h0 | h1) | h2
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      have hex_pos : ∀ j : Fin m, ∃ p : Fin 3, maxTrip16 t p = fIdx j := by
        intro j
        apply hbit_trip (fIdx j)
        have hm1 : (mask >>> (fIdx j).val) % 2 = 1 := by
          rw [hbit (fIdx j), if_pos (Finset.mem_image_of_mem fIdx (Finset.mem_univ j))]
        have hand : ((mask &&& tripMask t) >>> (fIdx j).val) % 2 =
            ((mask >>> (fIdx j).val) % 2) &&& ((tripMask t >>> (fIdx j).val) % 2) := by
          have h1 : ∀ w : ℕ, w % 2 = w &&& 1 := fun w => by
            rw [show (1 : ℕ) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          rw [Nat.shiftRight_and_distrib, h1, h1, h1]
          calc
            (mask >>> (fIdx j).val &&& tripMask t >>> (fIdx j).val) &&& 1
                = (mask >>> (fIdx j).val &&& tripMask t >>> (fIdx j).val) &&& (1 &&& 1) := by simp
            _ = (mask >>> (fIdx j).val &&& 1) &&& (tripMask t >>> (fIdx j).val &&& 1) := by
                  rw [Nat.and_assoc, Nat.and_left_comm (tripMask t >>> (fIdx j).val) 1 1, ← Nat.and_assoc]
        rw [ht_eq, hm1] at hand
        have hlt2 : (tripMask t >>> (fIdx j).val) % 2 < 2 := Nat.mod_lt _ (by decide)
        interval_cases hval : (tripMask t >>> (fIdx j).val) % 2
        · simp at hand
        · rfl
      choose g hg using hex_pos
      have hg_inj : Function.Injective g := by
        intro a b hab
        apply hfIdx_inj
        rw [← hg a, ← hg b, hab]
      have hpiv16 : ∀ i j : Fin 3, mat16 t i ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
        intro i j
        simp [mat16, col16, j.isLt, Fin.ext_iff]
      have hsub := hasCographicKer_sub_of_pivot hpiv16 (hasCographicKer_mat16 t) m ⟨g, hg_inj⟩
      change HasCographicKer ((mat16 t).submatrix id fun j : Fin (3 + m) =>
          if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(g ⟨j.val - 3, by omega⟩).val + 3, by omega⟩) at hsub
      have hNeq : (mat16 t).submatrix id (fun j : Fin (3 + m) =>
          if hj : j.val < 3 then ⟨j.val, by omega⟩ else ⟨(g ⟨j.val - 3, by omega⟩).val + 3, by omega⟩) = N := by
        ext r j
        by_cases hj : j.val < 3
        · simp only [Matrix.submatrix_apply, id_eq, hj, ↓reduceDIte, mat16, col16, Matrix.of_apply]
          have hpn := hpivN r ⟨j.val, hj⟩
          have hj_eq : (⟨j.val, by omega⟩ : Fin (3 + m)) = j := Fin.ext rfl
          rw [hj_eq] at hpn
          rw [hpn]
          simp [Fin.ext_iff]
        · simp only [Matrix.submatrix_apply, id_eq, hj, ↓reduceDIte, mat16, col16, Matrix.of_apply,
            show ¬ ((g ⟨j.val - 3, by omega⟩).val + 3 < 3) by omega]
          have hsub3 : (g ⟨j.val - 3, by omega⟩).val + 3 - 3 = (g ⟨j.val - 3, by omega⟩).val := by omega
          have hfin : (⟨(g ⟨j.val - 3, by omega⟩).val + 3 - 3, by omega⟩ : Fin 3) = g ⟨j.val - 3, by omega⟩ :=
            Fin.ext hsub3
          rw [hfin, hg, hfIdx]
          have hj_eq : (⟨j.val - 3 + 3, by omega⟩ : Fin (3 + m)) = j := Fin.ext (by dsimp only; omega)
          exact congrArg (N r) hj_eq
      rwa [hNeq] at hsub
    | succ diff ih =>
      intro N hTUN hpivN hnzN hndN hposN
      let c : Fin (3 + m) := ⟨k + 3, by omega⟩
      have h0 := isTU_entry hTUN 0 c; have h1 := isTU_entry hTUN 1 c; have h2 := isTU_entry hTUN 2 c
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
      by_cases hgood : N 0 c = 1 ∨ (N 0 c = 0 ∧ N 1 c = 1) ∨ (N 0 c = 0 ∧ N 1 c = 0 ∧ N 2 c = 1)
      · exact ih (k + 1) (by omega) (by omega) N hTUN hpivN hnzN hndN (fun j hj => by
          by_cases hjk : j.val < k
          · exact hposN j hjk
          · have hjeq : j.val = k := by omega
            simpa [c, hjeq] using hgood)
      · -- Negate column c!
        let N' : Matrix (Fin 3) (Fin (3 + m)) ℤ := Matrix.of fun r j => if j = c then -N r j else N r j
        have hinv : Matrix.of (fun r j => if j = c then -N' r j else N' r j) = N := by
          ext r j; dsimp [N']; split_ifs <;> simp
        rw [← hinv]
        apply hasCographicKer_neg_col c
        refine ih (k + 1) (by omega) (by omega) N' (isTU_neg_col hTUN c) ?_ ?_ ?_ ?_
        · intro i j
          have hne : (⟨j.val, by omega⟩ : Fin (3 + m)) ≠ c := by
            intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega
          simp [N', hne, hpivN i j]
        · intro j
          obtain ⟨r, hr⟩ := hnzN j
          refine ⟨r, ?_⟩
          dsimp [N']; split_ifs <;> omega
        · intro c₁ c₂ hne
          obtain ⟨h1', h2'⟩ := hndN c₁ c₂ hne
          by_cases hc1 : c₁ = c <;> by_cases hc2 : c₂ = c
          · exact absurd (hc1.trans hc2.symm) hne
          · subst hc1
            refine ⟨?_, ?_⟩
            · obtain ⟨r, hr⟩ := h2'; refine ⟨r, ?_⟩; simp only [N', Matrix.of_apply, ↓reduceIte, hc2]; omega
            · obtain ⟨r, hr⟩ := h1'; refine ⟨r, ?_⟩; simp only [N', Matrix.of_apply, ↓reduceIte, hc2]; omega
          · subst hc2
            refine ⟨?_, ?_⟩
            · obtain ⟨r, hr⟩ := h2'; refine ⟨r, ?_⟩; simp only [N', Matrix.of_apply, ↓reduceIte, hc1]; omega
            · obtain ⟨r, hr⟩ := h1'; refine ⟨r, ?_⟩; simp only [N', Matrix.of_apply, ↓reduceIte, hc1]; omega
          · refine ⟨?_, ?_⟩
            · obtain ⟨r, hr⟩ := h1'; refine ⟨r, ?_⟩; simp [N', hc1, hc2, hr]
            · obtain ⟨r, hr⟩ := h2'; refine ⟨r, ?_⟩; simp [N', hc1, hc2, hr]
        · intro j hj
          by_cases hjk : j.val < k
          · have hne : (⟨j.val + 3, by omega⟩ : Fin (3 + m)) ≠ c := by
              intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega
            simpa [N', hne] using hposN j hjk
          · have hjeq : (⟨j.val + 3, by omega⟩ : Fin (3 + m)) = c := Fin.ext (by dsimp only [c]; omega)
            simp only [N', hjeq, Matrix.of_apply, ↓reduceIte]
            obtain ⟨r, hr⟩ := hnzN c
            have hnz' : N 0 c ≠ 0 ∨ N 1 c ≠ 0 ∨ N 2 c ≠ 0 := by
              fin_cases r
              · exact Or.inl hr
              · exact Or.inr (Or.inl hr)
              · exact Or.inr (Or.inr hr)
            rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
  exact hflip_all 0 (Nat.zero_le m) M1 hTU1 hpiv1
    (fun c => hnozero (eCol c))
    (fun c₁ c₂ hne => hnodup (eCol c₁) (eCol c₂) (fun h => hne (eCol.injective h)))
    (fun j hj => absurd hj (Nat.not_lt_zero _))

/-! ### Main induction over arbitrary `n` -/

theorem main_theorem :
    ∀ (n : ℕ) (M : Matrix (Fin 3) (Fin n) ℤ),
      (∃ pivot : Fin 3 ↪ Fin n, M.submatrix id pivot = 1) →
      IsTU M →
      HasCographicKer M := by
  intro n
  induction n with
  | zero =>
    intro M hpiv _
    obtain ⟨pivot, _⟩ := hpiv
    exact Fin.elim0 (pivot 0)
  | succ n ih =>
    intro M hpiv hTU
    obtain ⟨pivot, hpiv_eq⟩ := hpiv
    -- Case 1: there exists a zero column
    by_cases hzero : ∃ c : Fin (n + 1), ∀ r : Fin 3, M r c = 0
    · obtain ⟨c, hc0⟩ := hzero
      have hnotpiv : ∀ i : Fin 3, pivot i ≠ c := by
        intro i hi
        have h1 : M i (pivot i) = 1 := by
          have := congrFun (congrFun hpiv_eq i) i
          simpa using this
        rw [hi, hc0 i] at h1
        norm_num at h1
      let eSwap : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap c (Fin.last n)
      apply hasCographicKer_reindex eSwap
      let M' := M.submatrix id eSwap
      apply hasCographicKer_add_zero (fun r => by simp [eSwap, hc0 r])
      have hpiv_lt : ∀ i : Fin 3, (eSwap.symm (pivot i)).val < n := by
        intro i
        have hne : eSwap.symm (pivot i) ≠ Fin.last n := by
          intro h
          have : pivot i = c := by simpa [eSwap] using congrArg eSwap h
          exact hnotpiv i this
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (eSwap.symm (pivot i)).isLt) (fun h => hne (Fin.ext h))
      let piv' : Fin 3 ↪ Fin n :=
        ⟨fun i => ⟨(eSwap.symm (pivot i)).val, hpiv_lt i⟩, fun a b hab => by
          have hv := congrArg Fin.val hab
          dsimp only at hv
          have : eSwap.symm (pivot a) = eSwap.symm (pivot b) := Fin.ext hv
          exact pivot.injective (eSwap.symm.injective this)⟩
      refine ih (M'.submatrix id Fin.castSucc) ⟨piv', ?_⟩
        (isTU_submatrix (isTU_submatrix hTU eSwap.toEmbedding) Fin.castSuccEmb)
      ext r j
      simp only [Matrix.submatrix_apply, id_eq, M']
      have hcast : (piv' j).castSucc = eSwap.symm (pivot j) := Fin.ext rfl
      rw [hcast, Equiv.apply_symm_apply]
      exact congrFun (congrFun hpiv_eq r) j
    · push Not at hzero
      -- Case 2: two distinct columns are equal or opposite
      by_cases hdup : ∃ c₁ c₂ : Fin (n + 1), c₁ ≠ c₂ ∧ ((∀ r, M r c₁ = M r c₂) ∨ (∀ r, M r c₁ = -M r c₂))
      · obtain ⟨c₁, c₂, hne, hrel⟩ := hdup
        -- At least one of c₁, c₂ is NOT in range pivot!
        have hex_nonpiv : ∃ (a b : Fin (n + 1)), a ≠ b ∧ (∀ i : Fin 3, pivot i ≠ a) ∧
            ((∀ r, M r a = M r b) ∨ (∀ r, M r a = -M r b)) := by
          by_cases h1 : ∀ i : Fin 3, pivot i ≠ c₁
          · exact ⟨c₁, c₂, hne, h1, hrel⟩
          · push Not at h1
            obtain ⟨i₁, hi₁⟩ := h1
            have h2 : ∀ i : Fin 3, pivot i ≠ c₂ := by
              intro i₂ hi₂
              have hi12 : i₁ ≠ i₂ := fun h => hne (by rw [← hi₁, ← hi₂, h])
              have hM1 : M i₁ c₁ = 1 := by
                have := congrFun (congrFun hpiv_eq i₁) i₁
                simpa [hi₁] using this
              have hM2 : M i₁ c₂ = 0 := by
                have := congrFun (congrFun hpiv_eq i₁) i₂
                simpa [hi₂, hi12] using this
              rcases hrel with hEq | hNeg
              · have := hEq i₁; omega
              · have := hNeg i₁; omega
            refine ⟨c₂, c₁, hne.symm, h2, ?_⟩
            rcases hrel with hEq | hNeg
            · exact Or.inl (fun r => (hEq r).symm)
            · exact Or.inr (fun r => by have := hNeg r; omega)
        obtain ⟨a, b, hab, hnotpiv, hrel'⟩ := hex_nonpiv
        let eSwap : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap a (Fin.last n)
        apply hasCographicKer_reindex eSwap
        let M' := M.submatrix id eSwap
        have hTU' : IsTU M' := isTU_submatrix hTU eSwap.toEmbedding
        have hb_lt : (eSwap.symm b).val < n := by
          have hne' : eSwap.symm b ≠ Fin.last n := by
            intro h
            have : b = a := by simpa [eSwap] using congrArg eSwap h
            exact hab this.symm
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (eSwap.symm b).isLt) (fun h => hne' (Fin.ext h))
        let b' : Fin n := ⟨(eSwap.symm b).val, hb_lt⟩
        have hb'_eq : eSwap b'.castSucc = b := by
          have : b'.castSucc = eSwap.symm b := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
        have hpiv_lt : ∀ i : Fin 3, (eSwap.symm (pivot i)).val < n := by
          intro i
          have hne' : eSwap.symm (pivot i) ≠ Fin.last n := by
            intro h
            have : pivot i = a := by simpa [eSwap] using congrArg eSwap h
            exact hnotpiv i this
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (eSwap.symm (pivot i)).isLt) (fun h => hne' (Fin.ext h))
        let piv' : Fin 3 ↪ Fin n :=
          ⟨fun i => ⟨(eSwap.symm (pivot i)).val, hpiv_lt i⟩, fun x y hxy => by
            have hv := congrArg Fin.val hxy
            dsimp only at hv
            have : eSwap.symm (pivot x) = eSwap.symm (pivot y) := Fin.ext hv
            exact pivot.injective (eSwap.symm.injective this)⟩
        have hsub_cg : HasCographicKer (M'.submatrix id Fin.castSucc) := by
          refine ih (M'.submatrix id Fin.castSucc) ⟨piv', ?_⟩
            (isTU_submatrix hTU' Fin.castSuccEmb)
          ext r j
          simp only [Matrix.submatrix_apply, id_eq, M']
          have hcast : (piv' j).castSucc = eSwap.symm (pivot j) := Fin.ext rfl
          rw [hcast, Equiv.apply_symm_apply]
          exact congrFun (congrFun hpiv_eq r) j
        rcases hrel' with hEq | hNeg
        · exact hasCographicKer_add_dup b' (fun r => by simp [eSwap, hb'_eq, hEq r]) hsub_cg
        · -- Negate last column of M' to turn opposite into duplicate!
          let M'' : Matrix (Fin 3) (Fin (n + 1)) ℤ :=
            Matrix.of fun r c => if c = Fin.last n then -M' r c else M' r c
          have hinv : Matrix.of (fun r c => if c = Fin.last n then -M'' r c else M'' r c) = M' := by
            ext r c; dsimp [M'']; split_ifs <;> simp
          change HasCographicKer M'
          rw [← hinv]
          apply hasCographicKer_neg_col (Fin.last n)
          have hsub_eq : M''.submatrix id Fin.castSucc = M'.submatrix id Fin.castSucc := by
            ext r j
            simp [M'', Fin.castSucc_ne_last j]
          apply hasCographicKer_add_dup b'
          · intro r
            simp only [M'', Matrix.of_apply, ↓reduceIte, Fin.castSucc_ne_last b', M',
              Matrix.submatrix_apply, id_eq, eSwap, Equiv.swap_apply_right, hb'_eq]
            have := hNeg r
            omega
          · rwa [hsub_eq]
      · push Not at hdup
        exact base_case M ⟨pivot, hpiv_eq⟩ hTU hzero hdup

end Rank3Cographic

namespace FlowCounting

open Finset Filter
open scoped ENNReal Topology

/-- A k-fold discrete Prékopa-Leindler bound for common targets. -/
def H1 : Prop :=
  ∀ (d k : ℕ), 0 < k →
    ∀ (A : Fin k → Finset (Fin d → ℤ)) (B : Finset (Fin d → ℤ)),
      (∀ x : Fin k → Fin d → ℤ, (∀ i, x i ∈ A i) →
        ∀ j : Fin k, (fun r => ((∑ i, x i r) + (j.val : ℤ)) / (k : ℤ)) ∈ B) →
      (∏ i, (A i).card) ≤ B.card ^ k


/-- Parametrize the integer kernel by differences of potentials. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin 3) (Fin n) ℤ),
    (∃ pivot : Fin 3 ↪ Fin n, M.submatrix id pivot = 1) →
    (∀ (k : ℕ) (rows : Fin k ↪ Fin 3) (cols : Fin k ↪ Fin n),
      (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)) →
    ∃ (d : ℕ) (B : (Fin d → ℤ) →+ (Fin n → ℤ)),
      Function.Injective B ∧
      (∀ y, M.mulVec y = 0 ↔ ∃ z, B z = y) ∧
      (∀ e, ∃ u v : Option (Fin d), ∀ φ, B φ e = u.elim 0 φ - v.elim 0 φ)

section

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

private theorem extend_pl (pl : H1) {d k : ℕ} (hk : 0 < k)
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

private theorem equal_weights (pl : H1) {m n d : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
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

private theorem repeat_weights {m : ℕ} (N : (Fin m → ℤ) → ℕ∞)
    (equal : ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin m → ℤ) (b : Fin m → ℤ),
      (∀ i, N (a i) ≠ 0) → (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
      ∏ i, N (a i) ≤ N b ^ k)
    (T : Finset (Fin m → ℤ)) (k : (Fin m → ℤ) → ℕ) (b : Fin m → ℤ) (d : ℕ)
    (hd : 0 < d) (hn : ∀ a ∈ T, N a ≠ 0) (hs : ∑ a ∈ T, k a = d)
    (mean : ∀ j, ∑ a ∈ T, (k a : ℤ) * a j = (d : ℤ) * b j) :
    ∏ a ∈ T, N a ^ k a ≤ N b ^ d := by
  classical
  let I := Σ a : T, Fin (k a.val)
  have size : Fintype.card I = d := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin]
    exact (Finset.sum_attach T k).trans hs
  let e := Fintype.equivFinOfCardEq size
  let a (i : I) := i.1.val
  have sm (j : Fin m) : ∑ i : Fin d, a (e.symm i) j = (d : ℤ) * b j := by
    rw [e.symm.sum_comp (fun i => a i j)]
    change ∑ i : Σ t : T, Fin (k t.val), i.1.val j = _
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (Finset.sum_attach T (fun t => (k t : ℤ) * t j)).trans (mean j)
  have le := equal d hd (fun i => a (e.symm i)) b
    (fun i => hn _ (e.symm i).1.property) sm
  rw [e.symm.prod_comp (fun i => N (a i))] at le
  change ∏ i : Σ t : T, Fin (k t.val), N i.1.val ≤ _ at le
  rw [Fintype.prod_sigma] at le
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at le
  rwa [← Finset.prod_attach T (fun t => N t ^ k t)]

/- The following general lemmas on moment correction, interpolation and
clearing denominators are reused from the proof of @Ixionnyu in
https://github.com/lefttosolve2/open-math-agents/pull/274115
(reductions/arxiv-2609.39917.R2.lean), based on the finite simplex
observation of @aliuyar1234. We need no bound on the support size. -/

/-- Correct the moments off an arbitrary finite set without introducing any new atoms. -/
private lemma finite_moments {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : α → E) (w : α → ℝ) (b : E)
    (hw : ∀ a, 0 ≤ w a) (hs : HasSum (fun a => w a • v a) b) (S : Finset α) :
    ∃ (T : Finset α) (d : α → ℝ), S ⊆ T ∧ (∀ a ∈ S, d a = w a) ∧
      (∀ a ∈ T, 0 ≤ d a) ∧ (∀ a ∈ T, 0 < d a → 0 < w a) ∧
      ∑ a ∈ T, d a • v a = b := by
  classical
  let A := {a | 0 < w a ∧ a ∉ S}
  let J := Fin (Module.finrank ℝ (Submodule.span ℝ (v '' A)))
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (v '' A)
  choose e he heq using hf
  have inj : Function.Injective e := by
    intro i j hij
    apply hli.injective
    rw [← heq, ← heq, hij]
  let P := Submodule.span ℝ (Set.range f)
  let B := Module.Basis.span hli
  let c (j : J) := (B.coord j).comp P.subtype.leftInverse
  let D (t : Finset α) := b - ∑ a ∈ t, w a • v a
  have ht : Tendsto (fun t : Finset α => ∑ a ∈ t, w a • v a) atTop (𝓝 b) := hs
  have hD : Tendsto D atTop (𝓝 0) := by simpa [D] using ht.const_sub b
  have pos : ∀ᶠ t : Finset α in atTop, ∀ j : J, 0 < w (e j) + c j (D t) := by
    refine eventually_all.mpr fun j => ?_
    have hl := (((c j).continuous_of_finiteDimensional.tendsto 0).comp hD).const_add (w (e j))
    simp only [map_zero, add_zero, Function.comp_def] at hl
    exact hl.eventually (lt_mem_nhds (he j).1)
  obtain ⟨T, hp, hT⟩ := (pos.and (eventually_ge_atTop (S ∪ univ.image e))).exists
  obtain ⟨hS, hE⟩ := Finset.union_subset_iff.mp hT
  have hmem : D T ∈ P := by
    apply P.closed_of_finiteDimensional.mem_of_tendsto
      (ht.sub_const (∑ a ∈ T, w a • v a))
    filter_upwards [eventually_ge_atTop T] with t ht'
    rw [← sum_sdiff_eq_sub ht']
    refine P.sum_mem fun a ha => ?_
    rcases (hw a).eq_or_lt with hz | hz
    · simp [← hz]
    apply P.smul_mem
    rw [show P = _ from hspan]
    exact Submodule.subset_span ⟨a, ⟨hz, fun h => (mem_sdiff.mp ha).2 (hS h)⟩, rfl⟩
  let z (a : α) := if h : ∃ j, e j = a then c h.choose (D T) else 0
  have ze (j : J) : z (e j) = c j (D T) := by
    have hex : ∃ i, e i = e j := ⟨j, rfl⟩
    simp only [z, dif_pos hex, inj hex.choose_spec]
  have z0 {a : α} (ha : ¬ ∃ j, e j = a) : z a = 0 := dif_neg ha
  refine ⟨T, fun a => w a + z a, hS, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [z0 (a := a) (by rintro ⟨j, rfl⟩; exact (he j).2 ha), add_zero]
  · intro a _
    by_cases h : ∃ j, e j = a
    · obtain ⟨j, rfl⟩ := h
      simpa only [ze] using (hp j).le
    · simp only [z0 h, add_zero]
      exact hw a
  · intro a _
    by_cases h : ∃ j, e j = a
    · obtain ⟨j, rfl⟩ := h
      exact fun _ => (he j).1
    · simp only [z0 h, add_zero]
      exact id
  have hd : ∑ a ∈ T, z a • v a = D T := by
    rw [← sum_subset hE (by
      intro a _ ha
      rw [z0 (by simpa using ha), zero_smul]), sum_image inj.injOn]
    simp_rw [ze, heq]
    let x : P := ⟨D T, hmem⟩
    have hl : P.subtype.leftInverse (D T) = x :=
      LinearMap.leftInverse_apply_of_inj P.ker_subtype x
    simp only [c, LinearMap.comp_apply, hl, Module.Basis.coord_apply]
    simpa only [map_sum, map_smul, B, Module.Basis.span_apply, Submodule.subtype_apply]
      using congrArg P.subtype (B.sum_repr x)
  simp_rw [add_smul, sum_add_distrib, hd, D]
  abel

/-- Exact interpolation, including zero and infinite counts. -/
private lemma interpolate {α : Type} (T : Finset α) (N : α → ℝ≥0∞) (C : ℝ≥0∞)
    (w p q : α → ℝ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (hp : ∀ a ∈ T, 0 ≤ p a) (hq : ∀ a ∈ T, 0 ≤ q a)
    (hw : ∀ a, w a = p a * u + q a * v)
    (hP : ∏ a ∈ T, N a ^ p a ≤ C) (hQ : ∏ a ∈ T, N a ^ q a ≤ C) :
    ∏ a ∈ T, N a ^ w a ≤ C := by
  calc
    _ = ∏ a ∈ T, ((N a ^ p a) ^ u * (N a ^ q a) ^ v) := by
      refine prod_congr rfl fun a ha => ?_
      rw [hw, ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (hp a ha) hu)
        (mul_nonneg (hq a ha) hv), ENNReal.rpow_mul, ENNReal.rpow_mul]
    _ ≤ C ^ u * C ^ v := by
      rw [prod_mul_distrib, ENNReal.prod_rpow_of_nonneg hu, ENNReal.prod_rpow_of_nonneg hv]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hP hu) (ENNReal.rpow_le_rpow hQ hv)
    _ = C := by rw [← ENNReal.rpow_add_of_nonneg _ _ hu hv, hs, ENNReal.rpow_one]

/-- Move until the first coefficient reaches zero. -/
private lemma endpoint {α E : Type} [AddCommGroup E] [Module ℝ E]
    (T : Finset α) (v : α → ℝ × E) (w c : α → ℝ)
    (hw : ∀ a ∈ T, 0 < w a) (hc : ∑ a ∈ T, c a • v a = 0)
    (hs : ∑ a ∈ T, c a = 0) (hn : ∃ a ∈ T, c a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ T, 0 ≤ w a - t * c a) ∧
      (∃ a ∈ T, w a - t * c a = 0) ∧
      ∑ a ∈ T, (w a - t * c a) • v a = ∑ a ∈ T, w a • v a := by
  classical
  obtain ⟨i, hi, hci⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hs hn
  obtain ⟨x, hx, hmin⟩ := (T.filter fun a => 0 < c a).exists_min_image
    (fun a => w a / c a) ⟨i, mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨hxt, hcx⟩ := mem_filter.mp hx
  have ht := div_pos (hw x hxt) hcx
  refine ⟨_, ht, ?_, ⟨x, hxt, by rw [div_mul_cancel₀ _ hcx.ne', sub_self]⟩, ?_⟩
  · intro a ha
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (c a) with h | h
    · exact (le_div_iff₀ h).mp (hmin a (mem_filter.mpr ⟨ha, h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hw a ha).le
  · simp_rw [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hc, smul_zero, sub_zero]

/-- Recursion on the support. A dependent measure is the convex combination of
two measures with the same moments, each having lost at least one atom. -/
private lemma reduce_support {α E : Type} [AddCommGroup E] [Module ℝ E]
    (v : α → ℝ × E) (hv : ∀ a, (v a).1 = 1) (b : ℝ × E) (N : α → ℝ≥0∞) (C : ℝ≥0∞)
    (test : ∀ (T : Finset α) (w : α → ℝ), (∀ a ∈ T, 0 < w a) →
      (∀ a ∈ T, N a ≠ 0) → ∑ a ∈ T, w a • v a = b → LinearIndepOn ℝ v ↑T →
        ∏ a ∈ T, N a ^ w a ≤ C)
    (T : Finset α) (w : α → ℝ) (hw : ∀ a ∈ T, 0 ≤ w a)
    (hn : ∀ a ∈ T, 0 < w a → N a ≠ 0) (hs : ∑ a ∈ T, w a • v a = b) :
    ∏ a ∈ T, N a ^ w a ≤ C := by
  classical
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    have step (p : α → ℝ) (hp : ∀ a ∈ T, 0 ≤ p a) (hz : ∃ a ∈ T, p a = 0)
        (hnp : ∀ a ∈ T, 0 < p a → N a ≠ 0) (hsp : ∑ a ∈ T, p a • v a = b) :
        ∏ a ∈ T, N a ^ p a ≤ C := by
      obtain ⟨x, hx, hx0⟩ := hz
      rw [← prod_erase T (f := fun a => N a ^ p a) (a := x) (by simp [hx0])]
      exact ih _ (erase_ssubset hx) p (fun a ha => hp a (mem_of_mem_erase ha))
        (fun a ha => hnp a (mem_of_mem_erase ha))
        ((sum_erase T (a := x) (by rw [hx0, zero_smul])).trans hsp)
    by_cases hz : ∃ a ∈ T, w a = 0
    · exact step w hw hz hn hs
    have pos (a) (ha : a ∈ T) := (hw a ha).lt_of_ne (fun h => hz ⟨a, ha, h.symm⟩)
    have ne (a) (ha : a ∈ T) := hn a ha (pos a ha)
    by_cases li : LinearIndepOn ℝ v ↑T
    · exact test T w pos ne hs li
    rw [linearIndepOn_finset_iff] at li
    push Not at li
    obtain ⟨c, hc, x, hx, hcx⟩ := li
    have hc0 : ∑ a ∈ T, c a = 0 := by
      simpa [Prod.fst_sum, Prod.smul_fst, hv] using congrArg Prod.fst hc
    obtain ⟨t, ht, hp, hpz, hpm⟩ := endpoint T v w c pos hc hc0 ⟨x, hx, hcx⟩
    obtain ⟨u, hu, hq, hqz, hqm⟩ := endpoint T v w (fun a => -c a) pos
      (by simp only [neg_smul, sum_neg_distrib, hc, neg_zero])
      (by rw [sum_neg_distrib, hc0, neg_zero]) ⟨x, hx, neg_ne_zero.mpr hcx⟩
    have htu := add_pos ht hu
    refine interpolate T N C w _ _ (u / (t + u)) (t / (t + u))
      (div_pos hu htu).le (div_pos ht htu).le ?_ hp hq ?_
      (step (fun a => w a - t * c a) hp hpz (fun a ha _ => ne a ha) (hpm.trans hs))
      (step (fun a => w a - u * -c a) hq hqz (fun a ha _ => ne a ha) (hqm.trans hs))
    · rw [← add_div, add_comm u, div_self htu.ne']
    · intro a
      field_simp
      ring

/-- An independent mixture representing an integral point has rational weights.
Project all scalar equations by a ℚ-linear map fixing ℚ, then use uniqueness. -/
private lemma integer_weights {m : ℕ} (T : Finset (Fin m → ℤ)) (w : (Fin m → ℤ) → ℝ)
    (b : Fin m → ℤ) (hw : ∀ a ∈ T, 0 < w a)
    (hs : ∑ a ∈ T, w a • ((1 : ℝ), fun i => (a i : ℝ)) = (1, fun i => (b i : ℝ)))
    (hli : LinearIndepOn ℝ (fun a : Fin m → ℤ => ((1 : ℝ), fun i => (a i : ℝ))) ↑T) :
    ∃ (d : ℕ) (k : (Fin m → ℤ) → ℕ), 0 < d ∧
      (∀ a ∈ T, 0 < k a ∧ w a * d = (k a : ℝ)) ∧ ∑ a ∈ T, k a = d ∧
      ∀ i, ∑ a ∈ T, (k a : ℤ) * a i = (d : ℤ) * b i := by
  let L := Algebra.linearMap ℚ ℝ
  let R := L.leftInverse
  have hr : R 1 = 1 := by
    have hi : LinearMap.ker L = ⊥ :=
      LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
    simpa [R, L] using LinearMap.leftInverse_apply_of_inj hi 1
  have hm (x : ℝ) (z : ℤ) : R (x * z) = R x * z := by
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  have hw1 : ∑ a ∈ T, w a = 1 := by
    simpa [Prod.fst_sum, Prod.smul_mk] using congrArg Prod.fst hs
  have hw2 (i) : ∑ a ∈ T, w a * (a i : ℝ) = b i := by
    simpa [Prod.snd_sum, Finset.sum_apply, Prod.smul_mk] using congrFun (congrArg Prod.snd hs) i
  have rat (a) (ha : a ∈ T) : w a = (R (w a) : ℝ) := by
    refine (linearIndepOn_finset_iffₛ.mp hli w (fun x => (R (w x) : ℝ)) ?_ a ha)
    rw [hs]
    symm
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_one]
      rw [← Rat.cast_sum, ← map_sum, hw1, hr, Rat.cast_one]
    · ext i
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
      have h := congrArg R (hw2 i)
      have hrz : R (b i) = (b i : ℚ) := by simpa [hr] using hm 1 (b i)
      simp only [map_sum, hm, hrz] at h
      exact_mod_cast h
  let d := ∏ a ∈ T, (R (w a)).den
  have hd : 0 < d := prod_pos fun _ _ => Rat.den_pos _
  have aux : ∀ a ∈ T, ∃ k : ℕ, w a * d = (k : ℝ) := by
    intro a ha
    let x := R (w a)
    have hx : 0 < x := by exact_mod_cast (show (0 : ℝ) < (x : ℝ) from rat a ha ▸ hw a ha)
    obtain ⟨z, hz⟩ : x.den ∣ d := dvd_prod_of_mem _ ha
    refine ⟨x.num.toNat * z, ?_⟩
    have hn : (x.num.toNat : ℝ) = x.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hx).le
    rw [rat a ha, hz, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, hn]
    have hxden : (x.den : ℝ) ≠ 0 := by positivity
    change (x : ℝ) * _ * _ = _
    rw [Rat.cast_def, div_mul_cancel₀ _ hxden]
  choose! k hk using aux
  refine ⟨d, k, hd, fun a ha => ⟨?_, hk a ha⟩, ?_, ?_⟩
  · have h : (0 : ℝ) < k a := (hk a ha) ▸ mul_pos (hw a ha) (Nat.cast_pos.mpr hd)
    exact_mod_cast h
  · have h : ∑ a ∈ T, (k a : ℝ) = (d : ℝ) := by
      rw [sum_congr rfl fun a ha => (hk a ha).symm, ← sum_mul, hw1, one_mul]
    exact_mod_cast h
  · intro i
    have h : ∑ a ∈ T, (k a : ℝ) * a i = (d : ℝ) * b i := by
      rw [← hw2, mul_sum]
      exact sum_congr rfl fun a ha => by rw [← hk a ha]; ring
    exact_mod_cast h

/-- Return from the integral counting inequality to the geometric mean. -/
private lemma unscale {α : Type} (T : Finset α) (N : α → ℕ∞) (b : α)
    (w : α → ℝ) (k : α → ℕ) (d : ℕ) (hd : 0 < d)
    (hk : ∀ a ∈ T, w a * d = (k a : ℝ))
    (h : ∏ a ∈ T, N a ^ k a ≤ N b ^ d) :
    ∏ a ∈ T, (N a : ℝ≥0∞) ^ w a ≤ (N b : ℝ≥0∞) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (ENNReal.rpow_le_rpow_iff hd').mp
  rw [← ENNReal.prod_rpow_of_nonneg hd'.le, ENNReal.rpow_natCast]
  have h' : ENat.toENNRealRingHom (∏ a ∈ T, N a ^ k a) ≤ ENat.toENNRealRingHom (N b ^ d) :=
    ENat.toENNReal_le.mpr h
  rw [map_prod, map_pow] at h'
  refine le_trans (le_of_eq ?_) h'
  refine prod_congr rfl fun a ha => ?_
  rw [← ENNReal.rpow_mul, hk a ha, ENNReal.rpow_natCast, map_pow]
  rfl

/- End of the general moment lemmas. -/
private theorem arbitrary_weights {m : ℕ} (N : (Fin m → ℤ) → ℕ∞)
    (equal : ∀ (k : ℕ), 0 < k → ∀ (a : Fin k → Fin m → ℤ) (b : Fin m → ℤ),
      (∀ i, N (a i) ≠ 0) → (∀ j, ∑ i, a i j = (k : ℤ) * b j) →
      ∏ i, N (a i) ≤ N b ^ k)
    (w : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ) (hw : ∀ a, 0 ≤ w a)
    (hs : HasSum w 1) (hb : ∀ i, HasSum (fun a => w a * (a i : ℝ)) (b i : ℝ)) :
    let C := fun a => (N a : ℝ≥0∞)
    @ite ℝ≥0∞ (∃ a, 0 < w a ∧ C a = 0) (Classical.propDecidable _) 0
      (⨆ S : Finset (Fin m → ℤ), ∏ a ∈ S, C a ^ w a) ≤ C b := by
  classical
  intro C
  let v (a : Fin m → ℤ) := ((1 : ℝ), fun i => (a i : ℝ))
  split
  · exact bot_le
  rename_i h
  have hn (a) (ha : 0 < w a) : C a ≠ 0 := fun hz => h ⟨a, ha, hz⟩
  have hN (a) (ha : C a ≠ 0) : N a ≠ 0 := by simpa [C] using ha
  have test (T : Finset (Fin m → ℤ)) (p : (Fin m → ℤ) → ℝ)
      (hp : ∀ a ∈ T, 0 < p a) (hnp : ∀ a ∈ T, C a ≠ 0)
      (hsp : ∑ a ∈ T, p a • v a = v b) (hli : LinearIndepOn ℝ v ↑T) :
      ∏ a ∈ T, C a ^ p a ≤ C b := by
    obtain ⟨d,k,hd,hk,hsum,hmean⟩ := integer_weights T p b hp hsp hli
    exact unscale T N b p k d hd (fun a ha => (hk a ha).2)
      (repeat_weights N equal T k b d hd (fun a ha => hN a (hnp a ha)) hsum hmean)
  have hv : HasSum (fun a => w a • v a) (v b) := by
    have hb' : HasSum (fun (a : Fin m → ℤ) i => w a * (a i : ℝ)) (fun i => (b i : ℝ)) := Pi.hasSum.mpr hb
    simpa [v, Prod.smul_mk, Pi.smul_def] using hs.prodMk hb'
  refine iSup_le fun S => ?_
  obtain ⟨T, p, hST, heq, hp, hpos, hm⟩ := finite_moments v w (v b) hw hv S
  calc
    _ = ∏ a ∈ S, C a ^ p a :=
      prod_congr rfl fun a ha => by rw [heq a ha]
    _ ≤ ∏ a ∈ T, C a ^ p a := by
      refine prod_le_prod_of_subset_of_one_le' hST fun a ha _ => ?_
      rcases (hp a ha).eq_or_lt with hz | hz
      · rw [← hz, ENNReal.rpow_zero]
      have hge : 1 ≤ N a :=
        Order.one_le_iff_ne_zero.mpr (hN a (hn a (hpos a ha hz)))
      exact ENNReal.one_le_rpow (by simpa [C] using ENat.toENNReal_le.mpr hge) hz
    _ ≤ C b := reduce_support v (fun _ => rfl) (v b) C (C b) test T p hp
      (fun a ha ha' => hn a (hpos a ha ha')) hm


end

theorem main : H1 → H2 → OMA.R_arxiv_2609_39917_R1_H2_R1.H1 := by
  intro pl graph n M hp ht w b hw hs hb
  obtain ⟨d,B,inj,ker,arcs⟩ := graph n M hp ht
  obtain ⟨pivot,hid⟩ := hp
  obtain ⟨L,hl⟩ := section_of_identity M pivot hid
  let N (a : Fin 3 → ℤ) := ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard
  exact arbitrary_weights N (equal_weights pl M L hl B inj ker arcs) w b hw hs hb

end FlowCounting

theorem OMA.solution : OMA.R_arxiv_2609_39917_R1_H2_R1.H1 :=
  FlowCounting.main FlowGrid.main Rank3Cographic.main_theorem
