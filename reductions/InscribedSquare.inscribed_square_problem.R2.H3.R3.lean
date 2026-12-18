import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2
import Mathlib

/-!
# A finite grid criterion for the smooth annular square problem

Color the lattice at mesh 1/(4m) by membership in the domain. A separating
cycle in the dual grid is recorded by the lower left corners of its cells.
Its crossing parity is computed on the positive horizontal ray, with the
half-unit shift of the dual grid understood.

The two inputs involve only finite lattice configurations. The first is a
contour extraction lemma. The second is the quantitative obstruction, asking
for a square up to a fixed number of grid steps on a simple separating circuit.
The transfer does not assume that the digitized boundary is itself simple.
-/

namespace OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R3

open Filter Set Topology Metric
open scoped EuclideanGeometry Classical

/-- Extract one surrounding contour from a finite coloring. Both colors
occur within two steps of every recorded site on the contour. -/
def H1 : Prop :=
  let size (u : (ℤ × ℤ)) : ℤ := |u.1| + |u.2|
  let Circuit {n : ℕ} (p : Fin (n + 1) → (ℤ × ℤ)) : Prop :=
    Function.Injective p ∧ (∀ i, size (p (i + 1) - p i) = 1) ∧
      Odd (Finset.univ.filter (fun i =>
        0 ≤ (p i).1 ∧ ((p i).2 = -1 ∧ (p (i + 1)).2 = 0 ∨
          (p i).2 = 0 ∧ (p (i + 1)).2 = -1))).card
  ∀ S : Finset (ℤ × ℤ), 0 ∈ S →
    ∃ (n : ℕ) (p : Fin (n + 1) → (ℤ × ℤ)), Circuit p ∧
      ∀ i, (∃ u ∈ S, size (u - p i) ≤ 2) ∧ (∃ v ∉ S, size (v - p i) ≤ 2)

/-- A uniform square estimate in integer annuli. Only the aspect ratio
controls the loss K, both in side length and in vertex accuracy. -/
def H2 : Prop :=
  let size (u : (ℤ × ℤ)) : ℤ := |u.1| + |u.2|
  let Circuit {n : ℕ} (p : Fin (n + 1) → (ℤ × ℤ)) : Prop :=
    Function.Injective p ∧ (∀ i, size (p (i + 1) - p i) = 1) ∧
      Odd (Finset.univ.filter (fun i =>
        0 ≤ (p i).1 ∧ ((p i).2 = -1 ∧ (p (i + 1)).2 = 0 ∨
          (p i).2 = 0 ∧ (p (i + 1)).2 = -1))).card
  ∀ B : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ m : ℕ, 0 < m →
    ∀ (n : ℕ) (p : Fin (n + 1) → (ℤ × ℤ)), Circuit p →
      (∀ i, (m : ℤ) ≤ size (p i) ∧ size (p i) ≤ (B : ℤ) * m) →
      ∃ a b : (ℤ × ℤ), (m : ℤ) ≤ (K : ℤ) * size b ∧
        let d : (ℤ × ℤ) := (-b.2, b.1)
        ∀ z ∈ [a, a + b, a + b + d, a + d], ∃ i, size (z - p i) ≤ K

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_square_problem_R2.H3 := by
  intro extract estimate
  let size (u : (ℤ × ℤ)) : ℤ := |u.1| + |u.2|
  let Circuit {n : ℕ} (p : Fin (n + 1) → (ℤ × ℤ)) : Prop :=
    Function.Injective p ∧ (∀ i, size (p (i + 1) - p i) = 1) ∧
      Odd (Finset.univ.filter (fun i =>
        0 ≤ (p i).1 ∧ ((p i).2 = -1 ∧ (p (i + 1)).2 = 0 ∨
          (p i).2 = 0 ∧ (p (i + 1)).2 = -1))).card

  let grid (h : ℝ) (u : (ℤ × ℤ)) : ℝ² :=
    !₂[(u.1 : ℝ) * h, (u.2 : ℝ) * h]

  have grid_add (h : ℝ) (u v : (ℤ × ℤ)) :
      grid h (u + v) = grid h u + grid h v := by
    ext i
    fin_cases i <;> simp [grid, add_mul]

  have lengths {h : ℝ} (hh : 0 < h) (u : (ℤ × ℤ)) :
      ‖grid h u‖ ≤ (size u : ℝ) * h ∧ (size u : ℝ) * h ≤ 2 * ‖grid h u‖ := by
    have eq : (size u : ℝ) * h = ‖(grid h u) 0‖ + ‖(grid h u) 1‖ := by
      simp [size, grid, Real.norm_eq_abs, abs_of_pos hh, add_mul]
    rw [eq]
    constructor
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (norm_nonneg ((grid h u) 0)) (norm_nonneg ((grid h u) 1))]
    · linarith [PiLp.norm_apply_le (grid h u) 0, PiLp.norm_apply_le (grid h u) 1]

  have step_bound {h : ℝ} (hh : 0 < h) {u v : (ℤ × ℤ)} {k : ℤ}
      (huv : size (u - v) ≤ k) : dist (grid h u) (grid h v) ≤ (k : ℝ) * h := by
    have eq : grid h u - grid h v = grid h (u - v) := by
      rw [sub_eq_iff_eq_add, ← grid_add, sub_add_cancel]
    rw [dist_eq_norm, eq]
    exact (lengths hh _).1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast huv) hh.le)

  /- A ball containing samples of both colors meets the true boundary. -/
  have meets {V : Set ℝ²} (hV : IsOpen V) {x u v : ℝ²} {r : ℝ}
      (hu : u ∈ V) (hv : v ∉ V) (du : dist u x ≤ r) (dv : dist v x ≤ r) :
      ∃ y ∈ frontier V, dist y x ≤ r := by
    by_contra! bad
    have sep (z : ℝ²) (hz : dist z x ≤ r) (hn : z ∉ V) : z ∈ (closure V)ᶜ :=
      fun hc => (bad z ⟨hc, fun hi => hn (interior_subset hi)⟩).not_ge hz
    have cover : closedBall x r ⊆ V ∪ (closure V)ᶜ := by
      intro z hz
      exact or_iff_not_imp_left.mpr (sep z (mem_closedBall.mp hz))
    obtain ⟨y, _, hy, hy'⟩ := (convex_closedBall x r).isPreconnected V (closure V)ᶜ
      hV isClosed_closure.isOpen_compl cover ⟨u, mem_closedBall.mpr du, hu⟩
        ⟨v, mem_closedBall.mpr dv, sep v dv hv⟩
    exact hy' (subset_closure hy)

  /- Rasterization at scale h. The outer radius fixes B once and for all,
  independently of the mesh and the shape of the boundary. -/
  have contour {V : Set ℝ²} (hV : IsOpen V)
      (hin : ball (0 : ℝ²) 1 ⊆ V) {R : ℝ} (hout : V ⊆ ball (0 : ℝ²) R)
      {B m : ℕ} (hB : 8 * R + 4 < (B : ℝ))
      {h : ℝ} (hh : 0 < h) (hm : (m : ℝ) * h = 1 / 4) (hle : h ≤ 1 / 4) :
      ∃ (n : ℕ) (p : Fin (n + 1) → (ℤ × ℤ)), Circuit p ∧
        (∀ i, (m : ℤ) ≤ size (p i) ∧ size (p i) ≤ (B : ℤ) * m) ∧
        ∀ i, ∃ y ∈ frontier V, dist y (grid h (p i)) ≤ 2 * h := by
    have outer (u : (ℤ × ℤ)) (hu : grid h u ∈ V) : ‖grid h u‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hout hu
    let L : ℤ := (B : ℤ) * m
    have hL : (L : ℝ) * h = (B : ℝ) / 4 := by
      simp only [L, Int.cast_mul, Int.cast_natCast, mul_assoc, hm]
      ring
    let S := (Finset.Icc (-L, -L) (L, L)).filter (fun u : (ℤ × ℤ) => grid h u ∈ V)
    have mem (u : (ℤ × ℤ)) : u ∈ S ↔ grid h u ∈ V := by
      refine ⟨fun hu => (Finset.mem_filter.mp hu).2, fun hu => Finset.mem_filter.mpr ⟨?_, hu⟩⟩
      have hsz : size u ≤ L := by
        have : (size u : ℝ) ≤ (L : ℝ) := (mul_le_mul_iff_left₀ hh).mp
          (by linarith [(lengths hh u).2, outer u hu])
        exact_mod_cast this
      have h₁ := abs_le.mp (show |u.1| ≤ L from
        (le_add_of_nonneg_right (abs_nonneg u.2)).trans hsz)
      have h₂ := abs_le.mp (show |u.2| ≤ L from
        (le_add_of_nonneg_left (abs_nonneg u.1)).trans hsz)
      exact Finset.mem_Icc.mpr ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
    have hg : grid h 0 = 0 := by ext i; fin_cases i <;> simp [grid]
    obtain ⟨n, p, hp, hc⟩ := extract S ((mem 0).mpr (hin (by rw [hg]; exact mem_ball_self one_pos)))
    have near (i : Fin (n + 1)) : ∃ y ∈ frontier V, dist y (grid h (p i)) ≤ 2 * h := by
      obtain ⟨⟨u, hu, du⟩, v, hv, dv⟩ := hc i
      exact meets hV ((mem u).mp hu) (mt (mem v).mpr hv)
        (by simpa using step_bound hh du) (by simpa using step_bound hh dv)
    refine ⟨n, p, hp, fun i => ?_, near⟩
    obtain ⟨y, hy, dy⟩ := near i
    have lo : 1 ≤ ‖y‖ := by
      by_contra! hlt
      apply hy.2
      rw [hV.interior_eq]
      exact hin (mem_ball.mpr (by rwa [dist_zero_right]))
    have hi : ‖y‖ ≤ R := by
      have hy' := closure_minimal (hout.trans ball_subset_closedBall) isClosed_closedBall hy.1
      simpa only [mem_closedBall, dist_zero_right] using hy'
    have d := abs_le.mp ((abs_norm_sub_norm_le y (grid h (p i))).trans
      (show ‖y - grid h (p i)‖ ≤ 2 * h by rwa [← dist_eq_norm]))
    have low : (m : ℝ) ≤ (size (p i) : ℝ) := (mul_le_mul_iff_left₀ hh).mp
      (by linarith [(lengths hh (p i)).1])
    have high : (size (p i) : ℝ) ≤ (L : ℝ) := (mul_le_mul_iff_left₀ hh).mp
      (by linarith [(lengths hh (p i)).2])
    exact ⟨by exact_mod_cast low, show size (p i) ≤ L by exact_mod_cast high⟩

  let turn (b : ℝ²) : ℝ² := !₂[-b 1, b 0]

  have continuous_turn : Continuous turn := by
    change Continuous (fun b : ℝ² => WithLp.toLp 2 (![-b 1, b 0] : Fin 2 → ℝ))
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

  /- A uniform lower bound survives passage to a subsequence. The orientation
  is retained by taking the limit of the side vector and its quarter-turn. -/
  have limit_square (α : Circle → ℝ²) (hα : Continuous α) (c : ℝ)
      (approx : ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ², c ≤ ‖b‖ ∧
        ∀ z ∈ [a, a + b, a + b + turn b, a + turn b], ∃ t, dist z (α t) ≤ ε) :
      ∃ a b : ℝ², c ≤ ‖b‖ ∧ a ∈ range α ∧ a + b ∈ range α ∧
        a + b + turn b ∈ range α ∧ a + turn b ∈ range α := by
    let e (n : ℕ) := 1 / ((n : ℝ) + 1)
    have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose a b length near using fun n => approx (e n) (by unfold e; positivity)
    let z (n : ℕ) : Fin 4 → ℝ² :=
      ![a n, a n + b n, a n + b n + turn (b n), a n + turn (b n)]
    have hit (n : ℕ) (i : Fin 4) : ∃ t, dist (z n i) (α t) ≤ e n := by
      apply near n
      fin_cases i <;> simp [z]
    choose t ht using hit
    obtain ⟨s, φ, hφ, hs⟩ := CompactSpace.tendsto_subseq t
    have hz (i : Fin 4) : Tendsto (fun n => z (φ n) i) atTop (𝓝 (α (s i))) := by
      have ht' := (hα.tendsto (s i)).comp (hs.apply_nhds i)
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hzero := squeeze_zero (fun _ => dist_nonneg) (fun n => ht (φ n) i)
        (he.comp hφ.tendsto_atTop)
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun n => dist_triangle (z (φ n) i) (α (t (φ n) i)) (α (s i)))
        (by simpa [Function.comp_def] using hzero.add (tendsto_iff_dist_tendsto_zero.mp ht'))
    have ha : Tendsto (fun n => a (φ n)) atTop (𝓝 (α (s 0))) := hz 0
    have hab : Tendsto (fun n => a (φ n) + b (φ n)) atTop (𝓝 (α (s 1))) := hz 1
    let w := α (s 1) - α (s 0)
    have hb : Tendsto (fun n => b (φ n)) atTop (𝓝 w) := by
      simpa only [add_sub_cancel_left] using hab.sub ha
    have hd := (continuous_turn.tendsto w).comp hb
    refine ⟨α (s 0), w, ge_of_tendsto' hb.norm (fun n => length (φ n)), ⟨s 0, rfl⟩,
      ⟨s 1, (add_sub_cancel _ _).symm⟩, ⟨s 2, ?_⟩, ⟨s 3, ?_⟩⟩
    · exact tendsto_nhds_unique (hz 2) ((ha.add hb).add hd)
    · exact tendsto_nhds_unique (hz 3) (ha.add hd)

  intro R _
  obtain ⟨B, hB⟩ := exists_nat_gt (8 * R + 4)
  obtain ⟨K, hK, solve⟩ := estimate B
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  refine ⟨1 / (8 * (K : ℝ)), by positivity, ?_⟩
  intro α V hα hV _ _ hf hin hout
  apply limit_square α hα.isEmbedding.continuous
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (((K : ℝ) + 2) / ε)
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm₁ : 0 < m := by exact_mod_cast hm'
  have hm₂ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm₁)
  let h : ℝ := 1 / (4 * (m : ℝ))
  have hh : 0 < h := by unfold h; positivity
  have scale : (m : ℝ) * h = 1 / 4 := by unfold h; field_simp
  have small : h ≤ 1 / 4 := by nlinarith
  have error : ((K : ℝ) + 2) * h ≤ ε := by
    have bound := (div_lt_iff₀ hε).mp hm
    unfold h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n, p, hp, bounds, near⟩ := contour hV hin hout hB hh scale small
  obtain ⟨a, b, len, close⟩ := solve m hm₁ n p hp bounds
  let d : (ℤ × ℤ) := (-b.2, b.1)
  have rot : grid h d = turn (grid h b) := by
    ext i
    fin_cases i <;> simp [grid, d, turn]
  have long : 1 / (8 * (K : ℝ)) ≤ ‖grid h b‖ := by
    have hlen : (m : ℝ) ≤ (K : ℝ) * (size b : ℝ) := by exact_mod_cast len
    have hu := (mul_le_mul_of_nonneg_right hlen hh.le)
    rw [scale, mul_assoc] at hu
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (lengths hh b).2 hKr.le]
  have hit (z : (ℤ × ℤ)) (hz : z ∈ [a, a + b, a + b + d, a + d]) :
      ∃ t, dist (grid h z) (α t) ≤ ε := by
    obtain ⟨i, hi⟩ := close z hz
    obtain ⟨y, hy, dy⟩ := near i
    rw [hf] at hy
    obtain ⟨t, rfl⟩ := hy
    refine ⟨t, (dist_triangle_right _ _ (grid h (p i))).trans ?_⟩
    have hu : dist (grid h z) (grid h (p i)) ≤ (K : ℝ) * h := by
      simpa only [Int.cast_natCast] using step_bound hh hi
    linarith
  refine ⟨grid h a, grid h b, long, ?_⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hit a (by simp)
  · simpa only [grid_add] using hit (a + b) (by simp)
  · simpa only [grid_add, rot] using hit (a + b + d) (by simp)
  · simpa only [grid_add, rot] using hit (a + d) (by simp)

end OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R3
