import OMAStatements.S_mo_155708

/-!
# Disproof of MathOverflow 155708 (Separating unit disks by circles)

We prove `¬ (type_of% @OMA.S_mo_155708.main)`: for every `D > 2`, there exists `n ≥ 2` and
a `D`-separated configuration of `2 * n` points in `ℝ²` that cannot be bisected by any circle
avoiding the open unit disks around the points.

## Proof outline
1. Fix `D > 2` and consider the integer-scaled triangular lattice
   `lat D i j = ((40 * i + 20 * j) * D, 35 * j * D)`. Distinct lattice sites are at distance
   at least `40 * D`.
2. Around each lattice site in an `M × M` grid (with `M = 112 * t`, `2 * n = M²`), choose a
   point independently from the finite `1/4`-grid `offsetSet D ⊂ B(0, 19.5 * D)`. Any two points
   from distinct cells are automatically at distance at least `40 * D - 39 * D = D`.
3. Any bisecting circle `C(o, r)` encloses `n = M² / 2` points at pairwise distance `≥ D`,
   forcing `r ≥ 2000 * D` by integer-box packing.
4. By discrete grid isoperimetry on the inner `(M - 4) × (M - 4)` subgrid, `C(o, r)` separates
   at least `M / 4` boundary edges from distinct rows (or columns). By the intermediate value
   theorem, each boundary edge crosses `C(o, r)`, and a local triangular-projection identity
   gives a lattice site within distance `18 * D` of `C(o, r)`. Each hit site arises from at
   most `4` boundary edges, yielding at least `M / 16` distinct hit lattice sites.
5. Approximate every eligible circle uniformly on `B(0, L)` (`L = 100 * D * M`) within `1/4`
   by a finite explicit net `netFinset L` of size at most `(20 * L)^6`, using a cubic grid of
   circles for `r ≤ 2 * L + 5 * L²` and a trig-free net of lines for `r > 2 * L + 5 * L²`.
6. Each hit site of a net function `f` has at least one offset in `offsetSet D` with
   `|f(x)| ≤ 1/2`, so the fraction of configurations avoiding a fixed net function with
   `≥ M / 16` hit sites is at most `((N₀ - 1) / N₀)^(M / 16)`. For `M = 112 * t` with `t`
   large enough, Bernoulli's inequality shows `(20 * L)^6 * ((N₀ - 1) / N₀)^(7 * t) < 1`,
   leaving a configuration that no circle can separate.
-/

namespace MO155708

open scoped Classical
open OMA.S_mo_155708

/-! ### Section 1: Elementary 2D Euclidean helpers -/

noncomputable def mkPt (x y : ℝ) : Point :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma norm_sq_eq (v : Point) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

lemma dist_sq_eq (p q : Point) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

def dot2 (p q : Point) : ℝ := p 0 * q 0 + p 1 * q 1

lemma abs_dot2_le (p q : Point) : |dot2 p q| ≤ ‖p‖ * ‖q‖ := by
  have h1 : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg p) (norm_nonneg q)
  rw [← sq_le_sq₀ (abs_nonneg _) h1, sq_abs, mul_pow, norm_sq_eq, norm_sq_eq]
  unfold dot2
  nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0)]

lemma abs_coord0_le_norm (v : Point) : |v 0| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg v), sq_abs, norm_sq_eq]
  nlinarith [sq_nonneg (v 1)]

lemma abs_coord1_le_norm (v : Point) : |v 1| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg v), sq_abs, norm_sq_eq]
  nlinarith [sq_nonneg (v 0)]

lemma norm_le_of_sq_le {v : Point} {c : ℝ} (hc : 0 ≤ c) (h : v 0 ^ 2 + v 1 ^ 2 ≤ c ^ 2) :
    ‖v‖ ≤ c := by
  rw [← sq_le_sq₀ (norm_nonneg v) hc, norm_sq_eq]
  exact h

lemma le_norm_of_le_sq {v : Point} {c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2) :
    c ≤ ‖v‖ := by
  rw [← sq_le_sq₀ hc (norm_nonneg v), norm_sq_eq]
  exact h

lemma dist_le_of_sq_le {p q : Point} {c : ℝ} (hc : 0 ≤ c)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ c ^ 2) : dist p q ≤ c := by
  rw [← sq_le_sq₀ dist_nonneg hc, dist_sq_eq]
  exact h

lemma le_dist_of_le_sq {p q : Point} {c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) : c ≤ dist p q := by
  rw [← sq_le_sq₀ hc dist_nonneg, dist_sq_eq]
  exact h

/-! ### Section 2: Triangular lattice and discrete offset grid -/

noncomputable def lat (D : ℝ) (i j : ℤ) : Point :=
  mkPt ((40 * (i : ℝ) + 20 * (j : ℝ)) * D) ((35 * (j : ℝ)) * D)

lemma lat_sep_int {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    (1600 : ℤ) ≤ 400 * (2 * a + b) ^ 2 + 1225 * b ^ 2 := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := h.resolve_right (by omega)
    have ha2 : (1 : ℤ) ≤ a ^ 2 := by rcases lt_or_gt_of_ne ha with h1 | h1 <;> nlinarith
    nlinarith
  · by_cases hb2 : (4 : ℤ) ≤ b ^ 2
    · nlinarith [sq_nonneg (2 * a + b)]
    · have hb1 : b = 1 ∨ b = -1 := by
        have : b ^ 2 ≤ 3 := by omega
        have : -2 < b ∧ b < 2 := by constructor <;> nlinarith
        omega
      have hab : 2 * a + b ≠ 0 := by omega
      have hab2 : (1 : ℤ) ≤ (2 * a + b) ^ 2 := by rcases lt_or_gt_of_ne hab with h1 | h1 <;> nlinarith
      have hb1sq : b ^ 2 = 1 := by rcases hb1 with rfl | rfl <;> norm_num
      nlinarith

lemma lat_sep {D : ℝ} (hD : 0 < D) {i1 j1 i2 j2 : ℤ} (h : (i1, j1) ≠ (i2, j2)) :
    40 * D ≤ dist (lat D i1 j1) (lat D i2 j2) := by
  have hab : i1 - i2 ≠ 0 ∨ j1 - j2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Prod.ext (sub_eq_zero.mp hc.1) (sub_eq_zero.mp hc.2))
  have hint := lat_sep_int hab
  have hreal : (1600 : ℝ) ≤ 400 * (2 * ((i1 - i2 : ℤ) : ℝ) + ((j1 - j2 : ℤ) : ℝ)) ^ 2 +
      1225 * ((j1 - j2 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hint
  apply le_dist_of_le_sq (by linarith)
  simp only [lat, mkPt_zero, mkPt_one]
  push_cast at hreal
  have hident :
      ((40 * (i1 : ℝ) + 20 * (j1 : ℝ)) * D - (40 * (i2 : ℝ) + 20 * (j2 : ℝ)) * D) ^ 2 +
      ((35 * (j1 : ℝ)) * D - (35 * (j2 : ℝ)) * D) ^ 2 =
      D ^ 2 * (400 * (2 * ((i1 : ℝ) - (i2 : ℝ)) + ((j1 : ℝ) - (j2 : ℝ))) ^ 2 +
        1225 * ((j1 : ℝ) - (j2 : ℝ)) ^ 2) := by ring
  rw [hident]
  nlinarith [sq_nonneg D]

noncomputable def gridPt (s : ℤ × ℤ) : Point :=
  mkPt ((s.1 : ℝ) / 4) ((s.2 : ℝ) / 4)

noncomputable def offsetK (D : ℝ) : ℕ := Nat.ceil (80 * D)

noncomputable def offsetSet (D : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(offsetK D : ℤ)) (offsetK D : ℤ)) ×ˢ
   (Finset.Icc (-(offsetK D : ℤ)) (offsetK D : ℤ))).filter (fun s => ‖gridPt s‖ ≤ 19.5 * D)

lemma offsetSet_norm_le {D : ℝ} {s : ℤ × ℤ} (hs : s ∈ offsetSet D) :
    ‖gridPt s‖ ≤ 19.5 * D :=
  (Finset.mem_filter.mp hs).2

lemma offsetSet_card_ge_two {D : ℝ} (hD : 2 < D) : 2 ≤ (offsetSet D).card := by
  have hK : (1 : ℤ) ≤ (offsetK D : ℤ) := by
    have : (1 : ℝ) ≤ (offsetK D : ℝ) := le_trans (by linarith) (Nat.le_ceil (80 * D))
    exact_mod_cast this
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ offsetSet D := by
    simp only [offsetSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    apply norm_le_of_sq_le (by linarith)
    simp only [gridPt, mkPt_zero, mkPt_one]
    nlinarith
  have h1 : ((1 : ℤ), (0 : ℤ)) ∈ offsetSet D := by
    simp only [offsetSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    apply norm_le_of_sq_le (by linarith)
    simp only [gridPt, mkPt_zero, mkPt_one]
    norm_num
    nlinarith
  have hne : ((0 : ℤ), (0 : ℤ)) ≠ ((1 : ℤ), (0 : ℤ)) := by decide
  have hlt : 1 < (offsetSet D).card := Finset.one_lt_card.mpr ⟨_, h0, _, h1, hne⟩
  omega

lemma offsetSet_cover {D : ℝ} (hD : 2 < D) (v : Point) (hv : ‖v‖ ≤ 19 * D) :
    ∃ s ∈ offsetSet D, ‖gridPt s - v‖ ≤ 1 / 4 := by
  let p : ℤ := ⌊4 * v 0 + 1 / 2⌋
  let q : ℤ := ⌊4 * v 1 + 1 / 2⌋
  have hp_lo : (p : ℝ) ≤ 4 * v 0 + 1 / 2 := Int.floor_le _
  have hp_hi : 4 * v 0 + 1 / 2 < (p : ℝ) + 1 := Int.lt_floor_add_one _
  have hq_lo : (q : ℝ) ≤ 4 * v 1 + 1 / 2 := Int.floor_le _
  have hq_hi : 4 * v 1 + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist : ‖gridPt (p, q) - v‖ ≤ 1 / 4 := by
    apply norm_le_of_sq_le (by norm_num)
    change ((p : ℝ) / 4 - v 0) ^ 2 + ((q : ℝ) / 4 - v 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2
    nlinarith
  have hv0 : |v 0| ≤ 19 * D := le_trans (abs_coord0_le_norm v) hv
  have hv1 : |v 1| ≤ 19 * D := le_trans (abs_coord1_le_norm v) hv
  have hK : 80 * D ≤ (offsetK D : ℝ) := Nat.le_ceil _
  have hp_mem : p ∈ Finset.Icc (-(offsetK D : ℤ)) (offsetK D : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : -(offsetK D : ℝ) ≤ (p : ℝ) := by
      have := (abs_le.mp hv0).1; linarith
    have h2 : (p : ℝ) ≤ (offsetK D : ℝ) := by
      have := (abs_le.mp hv0).2; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hq_mem : q ∈ Finset.Icc (-(offsetK D : ℤ)) (offsetK D : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : -(offsetK D : ℝ) ≤ (q : ℝ) := by
      have := (abs_le.mp hv1).1; linarith
    have h2 : (q : ℝ) ≤ (offsetK D : ℝ) := by
      have := (abs_le.mp hv1).2; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hnorm : ‖gridPt (p, q)‖ ≤ 19.5 * D := by
    have htri : ‖gridPt (p, q)‖ ≤ ‖gridPt (p, q) - v‖ + ‖v‖ := by
      simpa using norm_add_le (gridPt (p, q) - v) v
    linarith
  refine ⟨(p, q), ?_, hdist⟩
  simp only [offsetSet, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hp_mem, hq_mem⟩, hnorm⟩

lemma lat_offset_sep {D : ℝ} (hD : 2 < D) {i1 j1 i2 j2 : ℤ} (h : (i1, j1) ≠ (i2, j2))
    {s1 s2 : ℤ × ℤ} (hs1 : s1 ∈ offsetSet D) (hs2 : s2 ∈ offsetSet D) :
    D ≤ dist (lat D i1 j1 + gridPt s1) (lat D i2 j2 + gridPt s2) := by
  have hlat := lat_sep (by linarith : 0 < D) h
  have h1 : ‖gridPt s1‖ ≤ 19.5 * D := offsetSet_norm_le hs1
  have h2 : ‖gridPt s2‖ ≤ 19.5 * D := offsetSet_norm_le hs2
  have htri1 : dist (lat D i1 j1) (lat D i2 j2) ≤
      dist (lat D i1 j1) (lat D i1 j1 + gridPt s1) +
      dist (lat D i1 j1 + gridPt s1) (lat D i2 j2) := dist_triangle _ _ _
  have htri2 : dist (lat D i1 j1 + gridPt s1) (lat D i2 j2) ≤
      dist (lat D i1 j1 + gridPt s1) (lat D i2 j2 + gridPt s2) +
      dist (lat D i2 j2 + gridPt s2) (lat D i2 j2) := dist_triangle _ _ _
  have hd1 : dist (lat D i1 j1) (lat D i1 j1 + gridPt s1) = ‖gridPt s1‖ := by
    rw [dist_eq_norm]; simp
  have hd2 : dist (lat D i2 j2 + gridPt s2) (lat D i2 j2) = ‖gridPt s2‖ := by
    rw [dist_eq_norm]; simp
  linarith

/-! ### Section 3: Radius lower bound by integer-box packing -/

lemma radius_lower_bound {D : ℝ} (hD : 2 < D) {n : ℕ} (hn : 8002 ^ 2 < n)
    {x : Fin (2 * n) → Point} (hsep : ∀ i j, i ≠ j → D ≤ dist (x i) (x j))
    {o : Point} {r : ℝ} {inside : Finset (Fin (2 * n))}
    (hr : 0 < r) (hcard : inside.card = n)
    (hin : ∀ i ∈ inside, dist (x i) o + 1 ≤ r) :
    2000 * D ≤ r := by
  have hD0 : 0 < D := by linarith
  let f : Fin (2 * n) → ℤ × ℤ := fun i => (⌊2 * (x i 0) / D⌋, ⌊2 * (x i 1) / D⌋)
  let aMin : ℤ := ⌊2 * (o 0 - r) / D⌋
  let aMax : ℤ := ⌊2 * (o 0 + r) / D⌋
  let bMin : ℤ := ⌊2 * (o 1 - r) / D⌋
  let bMax : ℤ := ⌊2 * (o 1 + r) / D⌋
  let box : Finset (ℤ × ℤ) := Finset.Icc aMin aMax ×ˢ Finset.Icc bMin bMax
  have hmaps : ∀ i ∈ inside, f i ∈ box := by
    intro i hi
    have hdi : dist (x i) o ≤ r := by linarith [hin i hi]
    have h0 : |x i 0 - o 0| ≤ r := by
      have hsub := abs_coord0_le_norm (x i - o)
      rw [← dist_eq_norm] at hsub
      exact le_trans hsub hdi
    have h1 : |x i 1 - o 1| ≤ r := by
      have hsub := abs_coord1_le_norm (x i - o)
      rw [← dist_eq_norm] at hsub
      exact le_trans hsub hdi
    simp only [box, f, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩⟩
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h0).1]) hD0.le
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h0).2]) hD0.le
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h1).1]) hD0.le
    · exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h1).2]) hD0.le
  have hinj : Set.InjOn f inside := by
    intro i _ j _ hfeq
    by_contra hij
    have h1 : ⌊2 * (x i 0) / D⌋ = ⌊2 * (x j 0) / D⌋ := congrArg Prod.fst hfeq
    have h2 : ⌊2 * (x i 1) / D⌋ = ⌊2 * (x j 1) / D⌋ := congrArg Prod.snd hfeq
    have h0a : (2 * (x i 0) / D) - (2 * (x j 0) / D) < 1 := by
      have := Int.lt_floor_add_one (2 * (x i 0) / D)
      have := Int.floor_le (2 * (x j 0) / D)
      rw [h1] at *; linarith
    have h0b : (2 * (x j 0) / D) - (2 * (x i 0) / D) < 1 := by
      have := Int.lt_floor_add_one (2 * (x j 0) / D)
      have := Int.floor_le (2 * (x i 0) / D)
      rw [← h1] at *; linarith
    have h1a : (2 * (x i 1) / D) - (2 * (x j 1) / D) < 1 := by
      have := Int.lt_floor_add_one (2 * (x i 1) / D)
      have := Int.floor_le (2 * (x j 1) / D)
      rw [h2] at *; linarith
    have h1b : (2 * (x j 1) / D) - (2 * (x i 1) / D) < 1 := by
      have := Int.lt_floor_add_one (2 * (x j 1) / D)
      have := Int.floor_le (2 * (x i 1) / D)
      rw [← h2] at *; linarith
    have hx0 : |x i 0 - x j 0| < D / 2 := by
      rw [abs_lt]
      have ha : (2 * (x i 0 - x j 0)) / D < 1 := by
        have : (2 * (x i 0 - x j 0)) / D = 2 * (x i 0) / D - 2 * (x j 0) / D := by ring
        linarith
      have hb : (2 * (x j 0 - x i 0)) / D < 1 := by
        have : (2 * (x j 0 - x i 0)) / D = 2 * (x j 0) / D - 2 * (x i 0) / D := by ring
        linarith
      rw [div_lt_one hD0] at ha hb
      constructor <;> linarith
    have hx1 : |x i 1 - x j 1| < D / 2 := by
      rw [abs_lt]
      have ha : (2 * (x i 1 - x j 1)) / D < 1 := by
        have : (2 * (x i 1 - x j 1)) / D = 2 * (x i 1) / D - 2 * (x j 1) / D := by ring
        linarith
      have hb : (2 * (x j 1 - x i 1)) / D < 1 := by
        have : (2 * (x j 1 - x i 1)) / D = 2 * (x j 1) / D - 2 * (x i 1) / D := by ring
        linarith
      rw [div_lt_one hD0] at ha hb
      constructor <;> linarith
    have hsq : dist (x i) (x j) ^ 2 < D ^ 2 := by
      rw [dist_sq_eq]
      have s0 : (x i 0 - x j 0) ^ 2 < (D / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (x i 0 - x j 0)]) hx0
      have s1 : (x i 1 - x j 1) ^ 2 < (D / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (x i 1 - x j 1)]) hx1
      nlinarith
    have hge : D ^ 2 ≤ dist (x i) (x j) ^ 2 := by
      exact sq_le_sq' (by linarith [hsep i j hij]) (hsep i j hij)
    linarith
  have hcle : n ≤ box.card := by
    rw [← hcard]
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have ha_le : ((Finset.Icc aMin aMax).card : ℝ) ≤ 4 * r / D + 2 := by
    have hle : aMin ≤ aMax := Int.floor_mono
      (div_le_div_of_nonneg_right (by linarith) hD0.le)
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ aMax + 1 - aMin := by omega
    have hcast : ((aMax + 1 - aMin).toNat : ℝ) = ((aMax + 1 - aMin : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    push_cast
    have h1 : (aMax : ℝ) ≤ 2 * (o 0 + r) / D := Int.floor_le _
    have h2 : 2 * (o 0 - r) / D < (aMin : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : 2 * (o 0 + r) / D - 2 * (o 0 - r) / D = 4 * r / D := by ring
    linarith
  have hb_le : ((Finset.Icc bMin bMax).card : ℝ) ≤ 4 * r / D + 2 := by
    have hle : bMin ≤ bMax := Int.floor_mono
      (div_le_div_of_nonneg_right (by linarith) hD0.le)
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ bMax + 1 - bMin := by omega
    have hcast : ((bMax + 1 - bMin).toNat : ℝ) = ((bMax + 1 - bMin : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    push_cast
    have h1 : (bMax : ℝ) ≤ 2 * (o 1 + r) / D := Int.floor_le _
    have h2 : 2 * (o 1 - r) / D < (bMin : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : 2 * (o 1 + r) / D - 2 * (o 1 - r) / D = 4 * r / D := by ring
    linarith
  have hbox_le : (n : ℝ) ≤ (4 * r / D + 2) ^ 2 := by
    have h1 : (n : ℝ) ≤ (box.card : ℝ) := by exact_mod_cast hcle
    have h2 : (box.card : ℝ) = ((Finset.Icc aMin aMax).card : ℝ) *
        ((Finset.Icc bMin bMax).card : ℝ) := by
      simp only [box, Finset.card_product, Nat.cast_mul]
    rw [h2] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.Icc aMin aMax).card,
               Nat.cast_nonneg (α := ℝ) (Finset.Icc bMin bMax).card]
  by_contra hlt
  push Not at hlt
  have hrD : 4 * r / D < 8000 := by
    rw [div_lt_iff₀ hD0]; linarith
  have hn_real : (8002 : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 ≤ 4 * r / D + 2 := by positivity
  nlinarith

/-! ### Section 4: Local triangular-projection and circle-curvature hitting lemma -/

lemma unit_proj_middle_le_35 (ux uy : ℝ) (hu : ux ^ 2 + uy ^ 2 = 1) :
    (|40 * ux| ≤ 35 ∧ |20 * ux + 35 * uy| ≤ 35) ∨
    (|40 * ux| ≤ 35 ∧ |-20 * ux + 35 * uy| ≤ 35) ∨
    (|20 * ux + 35 * uy| ≤ 35 ∧ |-20 * ux + 35 * uy| ≤ 35) := by
  have hab_core : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 →
      (40 * a ≤ 35 ∧ |20 * a - 35 * b| ≤ 35) ∨
      (20 * a + 35 * b ≤ 35 ∧ |20 * a - 35 * b| ≤ 35) := by
    intro a b ha hb h1
    have hb1 : b ≤ 1 := by nlinarith
    have ha1 : a ≤ 1 := by nlinarith
    have hdiff : |20 * a - 35 * b| ≤ 35 := by
      rw [abs_le]; constructor <;> linarith
    by_cases hcmp : 4 * a ≤ 7 * b
    · left
      refine ⟨?_, hdiff⟩
      have h65 : 65 * a ^ 2 ≤ 49 := by nlinarith
      nlinarith
    · right
      refine ⟨?_, hdiff⟩
      push Not at hcmp
      have hsq : (20 * a + 35 * b) ^ 2 ≤ 35 ^ 2 := by
        have hid : 35 ^ 2 * (a ^ 2 + b ^ 2) - (20 * a + 35 * b) ^ 2 =
            25 * a * (33 * a - 56 * b) := by ring
        have hpos : 0 ≤ 25 * a * (33 * a - 56 * b) := by nlinarith
        nlinarith
      nlinarith
  have h1 : |ux| ^ 2 + |uy| ^ 2 = 1 := by simp [sq_abs, hu]
  rcases hab_core |ux| |uy| (abs_nonneg _) (abs_nonneg _) h1 with ⟨h40, hdm⟩ | ⟨hdp, hdm⟩
  · have h40' : |40 * ux| ≤ 35 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]; exact h40
    rcases le_or_gt 0 ux with hux | hux <;> rcases le_or_gt 0 uy with huy | huy
    · rw [abs_of_nonneg hux, abs_of_nonneg huy] at hdm
      right; left
      refine ⟨h40', ?_⟩
      have : |-20 * ux + 35 * uy| = |20 * ux - 35 * uy| := by
        rw [← abs_neg]; congr 1; ring
      rw [this]; exact hdm
    · rw [abs_of_nonneg hux, abs_of_neg huy] at hdm
      left
      refine ⟨h40', ?_⟩
      have : |20 * ux + 35 * uy| = |20 * ux - 35 * (-uy)| := by congr 1; ring
      rw [this]; exact hdm
    · rw [abs_of_neg hux, abs_of_nonneg huy] at hdm
      left
      refine ⟨h40', ?_⟩
      have : |20 * ux + 35 * uy| = |20 * (-ux) - 35 * uy| := by
        rw [← abs_neg]; congr 1; ring
      rw [this]; exact hdm
    · rw [abs_of_neg hux, abs_of_neg huy] at hdm
      right; left
      refine ⟨h40', ?_⟩
      have : |-20 * ux + 35 * uy| = |20 * (-ux) - 35 * (-uy)| := by congr 1; ring
      rw [this]; exact hdm
  · right; right
    rcases le_or_gt 0 ux with hux | hux <;> rcases le_or_gt 0 uy with huy | huy
    · rw [abs_of_nonneg hux, abs_of_nonneg huy] at hdp hdm
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg (by linarith)]; exact hdp
      · have : |-20 * ux + 35 * uy| = |20 * ux - 35 * uy| := by
          rw [← abs_neg]; congr 1; ring
        rw [this]; exact hdm
    · rw [abs_of_nonneg hux, abs_of_neg huy] at hdp hdm
      refine ⟨?_, ?_⟩
      · have : |20 * ux + 35 * uy| = |20 * ux - 35 * (-uy)| := by congr 1; ring
        rw [this]; exact hdm
      · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_neg hux, abs_of_nonneg huy] at hdp hdm
      refine ⟨?_, ?_⟩
      · have : |20 * ux + 35 * uy| = |20 * (-ux) - 35 * uy| := by
          rw [← abs_neg]; congr 1; ring
        rw [this]; exact hdm
      · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg hux, abs_of_neg huy] at hdp hdm
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have : |-20 * ux + 35 * uy| = |20 * (-ux) - 35 * (-uy)| := by congr 1; ring
        rw [this]; exact hdm

lemma three_gap_hit {t1 t2 t3 B : ℝ}
    (hmin : t1 ≤ 0 ∨ t2 ≤ 0 ∨ t3 ≤ 0) (hmax : 0 ≤ t1 ∨ 0 ≤ t2 ∨ 0 ≤ t3)
    (h2 : (|t1 - t2| ≤ 2 * B ∧ |t2 - t3| ≤ 2 * B) ∨
          (|t1 - t2| ≤ 2 * B ∧ |t3 - t1| ≤ 2 * B) ∨
          (|t2 - t3| ≤ 2 * B ∧ |t3 - t1| ≤ 2 * B)) :
    |t1| ≤ B ∨ |t2| ≤ B ∨ |t3| ≤ B := by
  have hord : ∀ a b c : ℝ, a ≤ b → b ≤ c → a ≤ 0 → 0 ≤ c →
      ((|a - b| ≤ 2 * B ∧ |b - c| ≤ 2 * B) ∨
       (|a - b| ≤ 2 * B ∧ |c - a| ≤ 2 * B) ∨
       (|b - c| ≤ 2 * B ∧ |c - a| ≤ 2 * B)) →
      |a| ≤ B ∨ |b| ≤ B ∨ |c| ≤ B := by
    intro a b c hab hbc ha0 hc0 hpair
    have h1 : b - a ≤ 2 * B ∧ c - b ≤ 2 * B := by
      rcases hpair with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
      · rw [abs_le] at p q; constructor <;> linarith
    rcases le_or_gt 0 b with hb | hb
    · rcases le_or_gt b B with hbb | hbb
      · right; left; rw [abs_of_nonneg hb]; exact hbb
      · left; rw [abs_of_nonpos ha0]; linarith
    · rcases le_or_gt (-b) B with hbb | hbb
      · right; left; rw [abs_of_neg hb]; exact hbb
      · right; right; rw [abs_of_nonneg hc0]; linarith
  have hsym : ∀ x y : ℝ, |x - y| = |y - x| := fun x y => abs_sub_comm x y
  rcases le_total t1 t2 with h12 | h21 <;>
  rcases le_total t2 t3 with h23 | h32 <;>
  rcases le_total t1 t3 with h13 | h31
  · -- t1 ≤ t2 ≤ t3
    have ha : t1 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t3 := by rcases hmax with h | h | h <;> linarith
    exact hord t1 t2 t3 h12 h23 ha hc h2
  · -- impossible (t1 ≤ t2 ≤ t3 ∧ t3 ≤ t1 → t1 = t2 = t3)
    have ha : t1 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t3 := by rcases hmax with h | h | h <;> linarith
    exact hord t1 t2 t3 h12 h23 ha hc h2
  · -- t1 ≤ t3 ≤ t2
    have ha : t1 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t2 := by rcases hmax with h | h | h <;> linarith
    have h2' : (|t1 - t3| ≤ 2 * B ∧ |t3 - t2| ≤ 2 * B) ∨
        (|t1 - t3| ≤ 2 * B ∧ |t2 - t1| ≤ 2 * B) ∨
        (|t3 - t2| ≤ 2 * B ∧ |t2 - t1| ≤ 2 * B) := by
      rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · right; right; rw [hsym t3 t2, hsym t2 t1]; exact ⟨q, p⟩
      · right; left; rw [hsym t1 t3, hsym t2 t1]; exact ⟨q, p⟩
      · left; rw [hsym t1 t3, hsym t3 t2]; exact ⟨q, p⟩
    rcases hord t1 t3 t2 h13 h32 ha hc h2' with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · -- t3 ≤ t1 ≤ t2
    have ha : t3 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t2 := by rcases hmax with h | h | h <;> linarith
    have h2' : (|t3 - t1| ≤ 2 * B ∧ |t1 - t2| ≤ 2 * B) ∨
        (|t3 - t1| ≤ 2 * B ∧ |t2 - t3| ≤ 2 * B) ∨
        (|t1 - t2| ≤ 2 * B ∧ |t2 - t3| ≤ 2 * B) := by
      rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · right; right; exact ⟨p, q⟩
      · left; exact ⟨q, p⟩
      · right; left; exact ⟨q, p⟩
    rcases hord t3 t1 t2 h31 h12 ha hc h2' with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · -- t2 ≤ t1 ≤ t3
    have ha : t2 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t3 := by rcases hmax with h | h | h <;> linarith
    have h2' : (|t2 - t1| ≤ 2 * B ∧ |t1 - t3| ≤ 2 * B) ∨
        (|t2 - t1| ≤ 2 * B ∧ |t3 - t2| ≤ 2 * B) ∨
        (|t1 - t3| ≤ 2 * B ∧ |t3 - t2| ≤ 2 * B) := by
      rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · right; left; rw [hsym t2 t1, hsym t3 t2]; exact ⟨p, q⟩
      · left; rw [hsym t2 t1, hsym t1 t3]; exact ⟨p, q⟩
      · right; right; rw [hsym t1 t3, hsym t3 t2]; exact ⟨q, p⟩
    rcases hord t2 t1 t3 h21 h13 ha hc h2' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · -- t2 ≤ t3 ≤ t1
    have ha : t2 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t1 := by rcases hmax with h | h | h <;> linarith
    have h2' : (|t2 - t3| ≤ 2 * B ∧ |t3 - t1| ≤ 2 * B) ∨
        (|t2 - t3| ≤ 2 * B ∧ |t1 - t2| ≤ 2 * B) ∨
        (|t3 - t1| ≤ 2 * B ∧ |t1 - t2| ≤ 2 * B) := by
      rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · right; left; exact ⟨q, p⟩
      · right; right; exact ⟨q, p⟩
      · left; exact ⟨p, q⟩
    rcases hord t2 t3 t1 h23 h31 ha hc h2' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · -- t3 ≤ t2 ≤ t1
    have ha : t3 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t1 := by rcases hmax with h | h | h <;> linarith
    have h2' : (|t3 - t2| ≤ 2 * B ∧ |t2 - t1| ≤ 2 * B) ∨
        (|t3 - t2| ≤ 2 * B ∧ |t1 - t3| ≤ 2 * B) ∨
        (|t2 - t1| ≤ 2 * B ∧ |t1 - t3| ≤ 2 * B) := by
      rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · left; rw [hsym t3 t2, hsym t2 t1]; exact ⟨q, p⟩
      · right; right; rw [hsym t2 t1, hsym t1 t3]; exact ⟨p, q⟩
      · right; left; rw [hsym t3 t2, hsym t1 t3]; exact ⟨p, q⟩
    rcases hord t3 t2 t1 h32 h21 ha hc h2' with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · -- t3 ≤ t2 ≤ t1 (duplicate branch)
    have ha : t3 ≤ 0 := by rcases hmin with h | h | h <;> linarith
    have hc : 0 ≤ t1 := by rcases hmax with h | h | h <;> linarith
    have h2' : (|t3 - t2| ≤ 2 * B ∧ |t2 - t1| ≤ 2 * B) ∨
        (|t3 - t2| ≤ 2 * B ∧ |t1 - t3| ≤ 2 * B) ∨
        (|t2 - t1| ≤ 2 * B ∧ |t1 - t3| ≤ 2 * B) := by
      rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      · left; rw [hsym t3 t2, hsym t2 t1]; exact ⟨q, p⟩
      · right; right; rw [hsym t2 t1, hsym t1 t3]; exact ⟨p, q⟩
      · right; left; rw [hsym t3 t2, hsym t1 t3]; exact ⟨p, q⟩
    rcases hord t3 t2 t1 h32 h21 ha hc h2' with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

lemma circle_curvature_bound {D : ℝ} (hD : 0 < D) {o p z : Point} {r : ℝ}
    (hr : 2000 * D ≤ r) (hp : dist p o = r)
    (hdz : dist z p ≤ 41 * D)
    (hproj : |dot2 (z - p) ((1 / r) • (p - o))| ≤ 17.5 * D) :
    |dist z o - r| ≤ 18 * D := by
  have hr0 : 0 < r := by linarith
  have hpsq : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
    rw [← dist_sq_eq, hp]
  have hzpsq : (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 ≤ (41 * D) ^ 2 := by
    rw [← dist_sq_eq]; exact sq_le_sq' (by linarith [dist_nonneg (x := z) (y := p)]) hdz
  have hdot : |(z 0 - p 0) * (p 0 - o 0) + (z 1 - p 1) * (p 1 - o 1)| ≤ 17.5 * D * r := by
    have hmul : dot2 (z - p) ((1 / r) • (p - o)) =
        ((z 0 - p 0) * (p 0 - o 0) + (z 1 - p 1) * (p 1 - o 1)) / r := by
      simp only [dot2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hr0.ne']
    rw [hmul, abs_div, abs_of_pos hr0, div_le_iff₀ hr0] at hproj
    exact hproj
  have hdot_le := abs_le.mp hdot
  have hzo_sq : dist z o ^ 2 = ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) +
      2 * ((z 0 - p 0) * (p 0 - o 0) + (z 1 - p 1) * (p 1 - o 1)) +
      ((z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2) := by
    rw [dist_sq_eq]; ring
  have hlo_sq : (r - 18 * D) ^ 2 ≤ dist z o ^ 2 := by
    rw [hzo_sq, hpsq]
    nlinarith [sq_nonneg (z 0 - p 0), sq_nonneg (z 1 - p 1)]
  have hhi_sq : dist z o ^ 2 ≤ (r + 18 * D) ^ 2 := by
    rw [hzo_sq, hpsq]
    nlinarith
  have hlo : r - 18 * D ≤ dist z o := by
    rw [← sq_le_sq₀ (by linarith) dist_nonneg]; exact hlo_sq
  have hhi : dist z o ≤ r + 18 * D := by
    rw [← sq_le_sq₀ dist_nonneg (by linarith)]; exact hhi_sq
  rw [abs_le]
  constructor <;> linarith

lemma local_circle_hit_tri {D : ℝ} (hD : 0 < D) {o p : Point} {r : ℝ}
    (hr : 2000 * D ≤ r) (hp : dist p o = r)
    {a b : ℝ} (hp0 : p 0 = (40 * a + 20 * b) * D) (hp1 : p 1 = (35 * b) * D)
    {i0 j0 i1 j1 i2 j2 i3 j3 : ℤ} {l1 l2 l3 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hsum : l1 + l2 + l3 = 1)
    (haeq : l1 * (i1 : ℝ) + l2 * (i2 : ℝ) + l3 * (i3 : ℝ) = a)
    (hbeq : l1 * (j1 : ℝ) + l2 * (j2 : ℝ) + l3 * (j3 : ℝ) = b)
    (hi1 : i1 = i0 ∨ i1 = i0 + 1) (hj1 : j1 = j0 ∨ j1 = j0 + 1)
    (hi2 : i2 = i0 ∨ i2 = i0 + 1) (hj2 : j2 = j0 ∨ j2 = j0 + 1)
    (hi3 : i3 = i0 ∨ i3 = i0 + 1) (hj3 : j3 = j0 ∨ j3 = j0 + 1)
    (heq : let u : Point := (1 / r) • (p - o)
      |dot2 (lat D i1 j1 - lat D i2 j2) u| = |40 * u 0| * D ∧
      |dot2 (lat D i2 j2 - lat D i3 j3) u| = |-20 * u 0 + 35 * u 1| * D ∧
      |dot2 (lat D i3 j3 - lat D i1 j1) u| = |20 * u 0 + 35 * u 1| * D)
    (hdp : dist (lat D i1 j1) p ≤ 41 * D ∧ dist (lat D i2 j2) p ≤ 41 * D ∧
      dist (lat D i3 j3) p ≤ 41 * D) :
    ∃ i j : ℤ, (i = i0 ∨ i = i0 + 1) ∧ (j = j0 ∨ j = j0 + 1) ∧
      |dist (lat D i j) o - r| ≤ 18 * D := by
  have hr0 : 0 < r := by linarith
  let u : Point := (1 / r) • (p - o)
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hpsq : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_eq, hp]
    simp only [u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hr0.ne']
    linarith
  have hmid := unit_proj_middle_le_35 (u 0) (u 1) hu
  let t1 := dot2 (lat D i1 j1 - p) u
  let t2 := dot2 (lat D i2 j2 - p) u
  let t3 := dot2 (lat D i3 j3 - p) u
  have hcomb : l1 * t1 + l2 * t2 + l3 * t3 = 0 := by
    simp only [t1, t2, t3, dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one, hp0, hp1]
    have hx : l1 * ((40 * (i1 : ℝ) + 20 * (j1 : ℝ)) * D - (40 * a + 20 * b) * D) +
              l2 * ((40 * (i2 : ℝ) + 20 * (j2 : ℝ)) * D - (40 * a + 20 * b) * D) +
              l3 * ((40 * (i3 : ℝ) + 20 * (j3 : ℝ)) * D - (40 * a + 20 * b) * D) = 0 := by
      linear_combination (40 * D) * haeq + (20 * D) * hbeq - (40 * a + 20 * b) * D * hsum
    have hy : l1 * ((35 * (j1 : ℝ)) * D - (35 * b) * D) +
              l2 * ((35 * (j2 : ℝ)) * D - (35 * b) * D) +
              l3 * ((35 * (j3 : ℝ)) * D - (35 * b) * D) = 0 := by
      linear_combination (35 * D) * hbeq - (35 * b) * D * hsum
    linear_combination u 0 * hx + u 1 * hy
  have hmin : t1 ≤ 0 ∨ t2 ≤ 0 ∨ t3 ≤ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    have hm1 : 0 ≤ l1 * t1 := mul_nonneg hl1 h1.le
    have hm2 : 0 ≤ l2 * t2 := mul_nonneg hl2 h2.le
    have hm3 : 0 ≤ l3 * t3 := mul_nonneg hl3 h3.le
    by_cases h1p : 0 < l1
    · have : 0 < l1 * t1 := mul_pos h1p h1; linarith
    · by_cases h2p : 0 < l2
      · have : 0 < l2 * t2 := mul_pos h2p h2; linarith
      · have h3p : 0 < l3 := by linarith
        have : 0 < l3 * t3 := mul_pos h3p h3; linarith
  have hmax : 0 ≤ t1 ∨ 0 ≤ t2 ∨ 0 ≤ t3 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    have hm1 : l1 * t1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl1 h1.le
    have hm2 : l2 * t2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl2 h2.le
    have hm3 : l3 * t3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl3 h3.le
    by_cases h1p : 0 < l1
    · have : l1 * t1 < 0 := mul_neg_of_pos_of_neg h1p h1; linarith
    · by_cases h2p : 0 < l2
      · have : l2 * t2 < 0 := mul_neg_of_pos_of_neg h2p h2; linarith
      · have h3p : 0 < l3 := by linarith
        have : l3 * t3 < 0 := mul_neg_of_pos_of_neg h3p h3; linarith
  have hd12 : |t1 - t2| = |40 * u 0| * D := by
    have : t1 - t2 = dot2 (lat D i1 j1 - lat D i2 j2) u := by
      simp only [t1, t2, dot2, PiLp.sub_apply]; ring
    rw [this]; exact heq.1
  have hd23 : |t2 - t3| = |-20 * u 0 + 35 * u 1| * D := by
    have : t2 - t3 = dot2 (lat D i2 j2 - lat D i3 j3) u := by
      simp only [t2, t3, dot2, PiLp.sub_apply]; ring
    rw [this]; exact heq.2.1
  have hd31 : |t3 - t1| = |20 * u 0 + 35 * u 1| * D := by
    have : t3 - t1 = dot2 (lat D i3 j3 - lat D i1 j1) u := by
      simp only [t3, t1, dot2, PiLp.sub_apply]; ring
    rw [this]; exact heq.2.2
  have hmul35 : ∀ x : ℝ, x ≤ 35 → x * D ≤ 2 * (17.5 * D) := fun x hx => by
    have : x * D ≤ 35 * D := mul_le_mul_of_nonneg_right hx hD.le
    linarith
  have hgap : (|t1 - t2| ≤ 2 * (17.5 * D) ∧ |t2 - t3| ≤ 2 * (17.5 * D)) ∨
      (|t1 - t2| ≤ 2 * (17.5 * D) ∧ |t3 - t1| ≤ 2 * (17.5 * D)) ∨
      (|t2 - t3| ≤ 2 * (17.5 * D) ∧ |t3 - t1| ≤ 2 * (17.5 * D)) := by
    rw [hd12, hd23, hd31]
    rcases hmid with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact Or.inr (Or.inl ⟨hmul35 _ p1, hmul35 _ p2⟩)
    · exact Or.inl ⟨hmul35 _ p1, hmul35 _ p2⟩
    · exact Or.inr (Or.inr ⟨hmul35 _ p2, hmul35 _ p1⟩)
  rcases three_gap_hit hmin hmax hgap with h1 | h2 | h3
  · exact ⟨i1, j1, hi1, hj1, circle_curvature_bound hD hr hp hdp.1 h1⟩
  · exact ⟨i2, j2, hi2, hj2, circle_curvature_bound hD hr hp hdp.2.1 h2⟩
  · exact ⟨i3, j3, hi3, hj3, circle_curvature_bound hD hr hp hdp.2.2 h3⟩

lemma tri_quad_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    1600 * x ^ 2 + 1600 * x * y + 1625 * y ^ 2 ≤ 1681 ∧
    1600 * (1 - x) ^ 2 - 1600 * (1 - x) * y + 1625 * y ^ 2 ≤ 1681 ∧
    1625 * (1 - y) ^ 2 - 1600 * (1 - y) * x + 1600 * x ^ 2 ≤ 1681 := by
  have h1 : 0 ≤ 1 - x - y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hxy2 : (x + y) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]
  · nlinarith [sq_nonneg (1 - x - y), sq_nonneg y, mul_nonneg h1 hy]
  · nlinarith [sq_nonneg (1 - x - y), sq_nonneg x, mul_nonneg h1 hx]

lemma local_circle_hit {D : ℝ} (hD : 0 < D) {o p : Point} {r : ℝ}
    (hr : 2000 * D ≤ r) (hp : dist p o = r) :
    ∃ i j : ℤ,
      (i = ⌊(p 0 - 20 * D * (p 1 / (35 * D))) / (40 * D)⌋ ∨
       i = ⌊(p 0 - 20 * D * (p 1 / (35 * D))) / (40 * D)⌋ + 1) ∧
      (j = ⌊p 1 / (35 * D)⌋ ∨ j = ⌊p 1 / (35 * D)⌋ + 1) ∧
      |dist (lat D i j) o - r| ≤ 18 * D := by
  let b : ℝ := p 1 / (35 * D)
  let a : ℝ := (p 0 - 20 * D * b) / (40 * D)
  let i0 : ℤ := ⌊a⌋
  let j0 : ℤ := ⌊b⌋
  let α : ℝ := a - (i0 : ℝ)
  let β : ℝ := b - (j0 : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le a)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le b)
  have hβ1 : β < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one b)
  let u : Point := (1 / r) • (p - o)
  have hp0 : p 0 = (40 * a + 20 * b) * D := by
    simp only [a]; field_simp [hD.ne']; ring
  have hp1 : p 1 = (35 * b) * D := by
    simp only [b]; field_simp [hD.ne']
  -- Split on lower vs upper triangle in the fundamental parallelogram
  by_cases hab : α + β ≤ 1
  · -- Lower triangle: (i0, j0), (i0 + 1, j0), (i0, j0 + 1)
    apply local_circle_hit_tri hD hr hp hp0 hp1
      (i0 := i0) (j0 := j0) (i1 := i0) (j1 := j0) (i2 := i0 + 1) (j2 := j0)
      (i3 := i0) (j3 := j0 + 1) (l1 := 1 - α - β) (l2 := α) (l3 := β)
      (by linarith) hα0 hβ0 (by ring)
    · push_cast; simp only [α]; ring
    · push_cast; simp only [β]; ring
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine ⟨?_, ?_, ?_⟩
      · simp only [dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one]; push_cast
        have : ((40 * (i0 : ℝ) + 20 * (j0 : ℝ)) * D -
                (40 * ((i0 : ℝ) + 1) + 20 * (j0 : ℝ)) * D) * u 0 +
               ((35 * (j0 : ℝ)) * D - (35 * (j0 : ℝ)) * D) * u 1 = -(40 * u 0) * D := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos hD]
      · simp only [dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one]; push_cast
        have : ((40 * ((i0 : ℝ) + 1) + 20 * (j0 : ℝ)) * D -
                (40 * (i0 : ℝ) + 20 * ((j0 : ℝ) + 1)) * D) * u 0 +
               ((35 * (j0 : ℝ)) * D - (35 * ((j0 : ℝ) + 1)) * D) * u 1 =
               -(-20 * u 0 + 35 * u 1) * D := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos hD]
      · simp only [dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one]; push_cast
        have : ((40 * (i0 : ℝ) + 20 * ((j0 : ℝ) + 1)) * D -
                (40 * (i0 : ℝ) + 20 * (j0 : ℝ)) * D) * u 0 +
               ((35 * ((j0 : ℝ) + 1)) * D - (35 * (j0 : ℝ)) * D) * u 1 =
               (20 * u 0 + 35 * u 1) * D := by ring
        rw [this, abs_mul, abs_of_pos hD]
    · refine ⟨?_, ?_, ?_⟩
      · apply dist_le_of_sq_le (by linarith)
        simp only [lat, mkPt_zero, mkPt_one, hp0, hp1]
        have h1 : (40 * (i0 : ℝ) + 20 * (j0 : ℝ)) * D - (40 * a + 20 * b) * D =
            -(40 * α + 20 * β) * D := by simp only [α, β]; ring
        have h2 : (35 * (j0 : ℝ)) * D - (35 * b) * D = -(35 * β) * D := by simp only [β]; ring
        rw [h1, h2]
        have : (-(40 * α + 20 * β) * D) ^ 2 + (-(35 * β) * D) ^ 2 =
            D ^ 2 * (1600 * α ^ 2 + 1600 * α * β + 1625 * β ^ 2) := by ring
        rw [this]
        have : 1600 * α ^ 2 + 1600 * α * β + 1625 * β ^ 2 ≤ 1681 * (α + β) ^ 2 := by
          nlinarith [sq_nonneg α, sq_nonneg β, mul_nonneg hα0 hβ0]
        have : (α + β) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg D]
      · apply dist_le_of_sq_le (by linarith)
        simp only [lat, mkPt_zero, mkPt_one, hp0, hp1]; push_cast
        have h1 : (40 * ((i0 : ℝ) + 1) + 20 * (j0 : ℝ)) * D - (40 * a + 20 * b) * D =
            (40 * (1 - α) - 20 * β) * D := by simp only [α, β]; ring
        have h2 : (35 * (j0 : ℝ)) * D - (35 * b) * D = -(35 * β) * D := by simp only [β]; ring
        rw [h1, h2]
        have : ((40 * (1 - α) - 20 * β) * D) ^ 2 + (-(35 * β) * D) ^ 2 =
            D ^ 2 * (1600 * (1 - α) ^ 2 - 1600 * (1 - α) * β + 1625 * β ^ 2) := by ring
        rw [this]
        have h1a : 0 ≤ 1 - α - β := by linarith
        have : 1600 * (1 - α) ^ 2 - 1600 * (1 - α) * β + 1625 * β ^ 2 ≤ 1681 := by
          have : 1 - α = (1 - α - β) + β := by ring
          nlinarith [sq_nonneg (1 - α - β), sq_nonneg β, mul_nonneg h1a hβ0]
        nlinarith [sq_nonneg D]
      · apply dist_le_of_sq_le (by linarith)
        simp only [lat, mkPt_zero, mkPt_one, hp0, hp1]; push_cast
        have h1 : (40 * (i0 : ℝ) + 20 * ((j0 : ℝ) + 1)) * D - (40 * a + 20 * b) * D =
            (20 * (1 - β) - 40 * α) * D := by simp only [α, β]; ring
        have h2 : (35 * ((j0 : ℝ) + 1)) * D - (35 * b) * D = (35 * (1 - β)) * D := by
          simp only [β]; ring
        rw [h1, h2]
        have : ((20 * (1 - β) - 40 * α) * D) ^ 2 + ((35 * (1 - β)) * D) ^ 2 =
            D ^ 2 * (1625 * (1 - β) ^ 2 - 1600 * (1 - β) * α + 1600 * α ^ 2) := by ring
        rw [this]
        have h1b : 0 ≤ 1 - α - β := by linarith
        have : 1625 * (1 - β) ^ 2 - 1600 * (1 - β) * α + 1600 * α ^ 2 ≤ 1681 := by
          nlinarith [sq_nonneg (1 - α - β), sq_nonneg α, mul_nonneg h1b hα0]
        nlinarith [sq_nonneg D]
  · -- Upper triangle: (i0 + 1, j0 + 1), (i0, j0 + 1), (i0 + 1, j0)
    push Not at hab
    let α' : ℝ := 1 - α
    let β' : ℝ := 1 - β
    have hα'0 : 0 ≤ α' := by linarith
    have hβ'0 : 0 ≤ β' := by linarith
    have hab' : α' + β' ≤ 1 := by simp only [α', β']; linarith
    apply local_circle_hit_tri hD hr hp hp0 hp1
      (i0 := i0) (j0 := j0) (i1 := i0 + 1) (j1 := j0 + 1) (i2 := i0) (j2 := j0 + 1)
      (i3 := i0 + 1) (j3 := j0) (l1 := 1 - α' - β') (l2 := α') (l3 := β')
      (by linarith) hα'0 hβ'0 (by ring)
    · push_cast; simp only [α', β', α]; ring
    · push_cast; simp only [α', β', β]; ring
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · refine ⟨?_, ?_, ?_⟩
      · simp only [dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one]; push_cast
        have : ((40 * ((i0 : ℝ) + 1) + 20 * ((j0 : ℝ) + 1)) * D -
                (40 * (i0 : ℝ) + 20 * ((j0 : ℝ) + 1)) * D) * u 0 +
               ((35 * ((j0 : ℝ) + 1)) * D - (35 * ((j0 : ℝ) + 1)) * D) * u 1 =
               (40 * u 0) * D := by ring
        rw [this, abs_mul, abs_of_pos hD]
      · simp only [dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one]; push_cast
        have : ((40 * (i0 : ℝ) + 20 * ((j0 : ℝ) + 1)) * D -
                (40 * ((i0 : ℝ) + 1) + 20 * (j0 : ℝ)) * D) * u 0 +
               ((35 * ((j0 : ℝ) + 1)) * D - (35 * (j0 : ℝ)) * D) * u 1 =
               (-20 * u 0 + 35 * u 1) * D := by ring
        rw [this, abs_mul, abs_of_pos hD]
      · simp only [dot2, PiLp.sub_apply, lat, mkPt_zero, mkPt_one]; push_cast
        have : ((40 * ((i0 : ℝ) + 1) + 20 * (j0 : ℝ)) * D -
                (40 * ((i0 : ℝ) + 1) + 20 * ((j0 : ℝ) + 1)) * D) * u 0 +
               ((35 * (j0 : ℝ)) * D - (35 * ((j0 : ℝ) + 1)) * D) * u 1 =
               -(20 * u 0 + 35 * u 1) * D := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos hD]
    · have hq := tri_quad_le hα'0 hβ'0 hab'
      refine ⟨?_, ?_, ?_⟩
      · apply dist_le_of_sq_le (by linarith)
        simp only [lat, mkPt_zero, mkPt_one, hp0, hp1]; push_cast
        have h1 : (40 * ((i0 : ℝ) + 1) + 20 * ((j0 : ℝ) + 1)) * D - (40 * a + 20 * b) * D =
            (40 * α' + 20 * β') * D := by simp only [α', β', α, β]; ring
        have h2 : (35 * ((j0 : ℝ) + 1)) * D - (35 * b) * D = (35 * β') * D := by
          simp only [β', β]; ring
        rw [h1, h2]
        have heq : ((40 * α' + 20 * β') * D) ^ 2 + ((35 * β') * D) ^ 2 =
            D ^ 2 * (1600 * α' ^ 2 + 1600 * α' * β' + 1625 * β' ^ 2) := by ring
        rw [heq]
        have : D ^ 2 * (1600 * α' ^ 2 + 1600 * α' * β' + 1625 * β' ^ 2) ≤ D ^ 2 * 1681 :=
          mul_le_mul_of_nonneg_left hq.1 (sq_nonneg D)
        linarith
      · apply dist_le_of_sq_le (by linarith)
        simp only [lat, mkPt_zero, mkPt_one, hp0, hp1]; push_cast
        have h1 : (40 * (i0 : ℝ) + 20 * ((j0 : ℝ) + 1)) * D - (40 * a + 20 * b) * D =
            (-40 * (1 - α') + 20 * β') * D := by simp only [α', β', α, β]; ring
        have h2 : (35 * ((j0 : ℝ) + 1)) * D - (35 * b) * D = (35 * β') * D := by
          simp only [β', β]; ring
        rw [h1, h2]
        have heq : ((-40 * (1 - α') + 20 * β') * D) ^ 2 + ((35 * β') * D) ^ 2 =
            D ^ 2 * (1600 * (1 - α') ^ 2 - 1600 * (1 - α') * β' + 1625 * β' ^ 2) := by ring
        rw [heq]
        have : D ^ 2 * (1600 * (1 - α') ^ 2 - 1600 * (1 - α') * β' + 1625 * β' ^ 2) ≤ D ^ 2 * 1681 :=
          mul_le_mul_of_nonneg_left hq.2.1 (sq_nonneg D)
        linarith
      · apply dist_le_of_sq_le (by linarith)
        simp only [lat, mkPt_zero, mkPt_one, hp0, hp1]; push_cast
        have h1 : (40 * ((i0 : ℝ) + 1) + 20 * (j0 : ℝ)) * D - (40 * a + 20 * b) * D =
            (-20 * (1 - β') + 40 * α') * D := by simp only [α', β', α, β]; ring
        have h2 : (35 * (j0 : ℝ)) * D - (35 * b) * D = -(35 * (1 - β')) * D := by
          simp only [β', β]; ring
        rw [h1, h2]
        have heq : ((-20 * (1 - β') + 40 * α') * D) ^ 2 + (-(35 * (1 - β')) * D) ^ 2 =
            D ^ 2 * (1625 * (1 - β') ^ 2 - 1600 * (1 - β') * α' + 1600 * α' ^ 2) := by ring
        rw [heq]
        have : D ^ 2 * (1625 * (1 - β') ^ 2 - 1600 * (1 - β') * α' + 1600 * α' ^ 2) ≤ D ^ 2 * 1681 :=
          mul_le_mul_of_nonneg_left hq.2.2 (sq_nonneg D)
        linarith

/-! ### Section 5: Discrete grid isoperimetry and hit-cell counting -/

lemma exists_adj_change {m : ℕ} (P : Fin m → Prop) (h1 : ∃ i, P i) (h2 : ∃ i, ¬ P i) :
    ∃ i : Fin m, ∃ hi : i.val + 1 < m, (P i ∧ ¬ P ⟨i.val + 1, hi⟩) ∨ (¬ P i ∧ P ⟨i.val + 1, hi⟩) := by
  by_contra hno
  push Not at hno
  have hall : ∀ k : ℕ, (hk : k < m) → (P ⟨k, hk⟩ ↔ P ⟨0, by rcases h1 with ⟨i, _⟩; exact Nat.zero_lt_of_lt i.isLt⟩) := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk0 : k < m := Nat.lt_of_succ_lt hk
      have hstep := hno ⟨k, hk0⟩ hk
      have hiff : P ⟨k, hk0⟩ ↔ P ⟨k + 1, hk⟩ := by tauto
      exact hiff.symm.trans (ih hk0)
  rcases h1 with ⟨⟨i1, hi1⟩, hp1⟩
  rcases h2 with ⟨⟨i2, hi2⟩, hp2⟩
  exact hp2 ((hall i2 hi2).mpr ((hall i1 hi1).mp hp1))

lemma grid_mixed_rows_or_cols {m : ℕ} (blue : Fin m × Fin m → Prop) [DecidablePred blue] :
    min (Finset.univ.filter blue).card (Finset.univ.filter (fun z => ¬ blue z)).card ≤
      m * (Finset.univ.filter (fun j : Fin m =>
        (∃ i : Fin m, blue (i, j)) ∧ (∃ i : Fin m, ¬ blue (i, j)))).card ∨
    m ≤ (Finset.univ.filter (fun i : Fin m =>
        (∃ j : Fin m, blue (i, j)) ∧ (∃ j : Fin m, ¬ blue (i, j)))).card := by
  let b := (Finset.univ.filter blue).card
  let r := (Finset.univ.filter (fun z => ¬ blue z)).card
  let mixRows := Finset.univ.filter (fun j : Fin m =>
    (∃ i : Fin m, blue (i, j)) ∧ (∃ i : Fin m, ¬ blue (i, j)))
  let mixCols := Finset.univ.filter (fun i : Fin m =>
    (∃ j : Fin m, blue (i, j)) ∧ (∃ j : Fin m, ¬ blue (i, j)))
  change min b r ≤ m * mixRows.card ∨ m ≤ mixCols.card
  by_cases hB : ∃ j : Fin m, ∀ i : Fin m, blue (i, j)
  · by_cases hR : ∃ j : Fin m, ∀ i : Fin m, ¬ blue (i, j)
    · right
      rcases hB with ⟨jB, hjB⟩
      rcases hR with ⟨jR, hjR⟩
      have hsub : mixCols = Finset.univ := by
        ext i
        simp only [mixCols, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨jB, hjB i⟩, ⟨jR, hjR i⟩⟩
      rw [hsub, Finset.card_univ, Fintype.card_fin]
    · left
      push Not at hR
      have hsub : Finset.univ.filter (fun z : Fin m × Fin m => ¬ blue z) ⊆
          (Finset.univ : Finset (Fin m)) ×ˢ mixRows := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mixRows, Finset.mem_filter]
        exact ⟨hR z.2, ⟨z.1, hz⟩⟩
      have hle : r ≤ ((Finset.univ : Finset (Fin m)) ×ˢ mixRows).card := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
      exact le_trans (min_le_right b r) hle
  · left
    push Not at hB
    have hsub : Finset.univ.filter blue ⊆ (Finset.univ : Finset (Fin m)) ×ˢ mixRows := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mixRows, Finset.mem_filter]
      exact ⟨⟨z.1, hz⟩, hB z.2⟩
    have hle : b ≤ ((Finset.univ : Finset (Fin m)) ×ˢ mixRows).card := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    exact le_trans (min_le_left b r) hle

lemma edge_hits_lattice {D : ℝ} (hD : 2 < D) {M : ℕ} {o : Point} {r : ℝ}
    (hr : 2000 * D ≤ r)
    {i j di dj : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hiM : i + 3 ≤ M) (hjM : j + 3 ≤ M)
    (hdi : di ≤ 1) (hdj : dj ≤ 1)
    {s1 s2 : ℤ × ℤ} (hs1 : s1 ∈ offsetSet D) (hs2 : s2 ∈ offsetSet D)
    (hcross : (dist (lat D i j + gridPt s1) o ≤ r ∧ r ≤ dist (lat D (i + di : ℕ) (j + dj : ℕ) + gridPt s2) o) ∨
              (dist (lat D (i + di : ℕ) (j + dj : ℕ) + gridPt s2) o ≤ r ∧ r ≤ dist (lat D i j + gridPt s1) o)) :
    ∃ z : Fin M × Fin M,
      i - 1 ≤ z.1.val ∧ z.1.val ≤ i + 2 ∧
      j - 1 ≤ z.2.val ∧ z.2.val ≤ j + 2 ∧
      |dist (lat D z.1.val z.2.val) o - r| ≤ 18 * D := by
  have hD0 : 0 < D := by linarith
  let x1 : Point := lat D i j + gridPt s1
  let x2 : Point := lat D (i + di : ℕ) (j + dj : ℕ) + gridPt s2
  let g : ℝ → ℝ := fun t => dist ((1 - t) • x1 + t • x2) o
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).dist continuous_const
  have hg0 : g 0 = dist x1 o := by simp [g]
  have hg1 : g 1 = dist x2 o := by simp [g]
  have hmem : r ∈ Set.Icc (g 0) (g 1) ∨ r ∈ Set.Icc (g 1) (g 0) := by
    rw [hg0, hg1]; exact hcross
  have ⟨t, ht, hgt⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = r := by
    rcases hmem with hm | hm
    · exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hm
    · exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hm
  let p : Point := (1 - t) • x1 + t • x2
  have hp : dist p o = r := hgt
  have hhit := local_circle_hit hD0 hr hp
  rcases hhit with ⟨i', j', hi', hj', hdist'⟩
  -- Bound the lattice coordinates (a, b) of p relative to (i, j)
  let d : Point := (1 - t) • gridPt s1 + t • gridPt s2
  have hd_norm : ‖d‖ ≤ 19.5 * D := by
    have h1 : ‖gridPt s1‖ ≤ 19.5 * D := offsetSet_norm_le hs1
    have h2 : ‖gridPt s2‖ ≤ 19.5 * D := offsetSet_norm_le hs2
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    calc ‖d‖ ≤ ‖(1 - t) • gridPt s1‖ + ‖t • gridPt s2‖ := norm_add_le _ _
      _ = (1 - t) * ‖gridPt s1‖ + t * ‖gridPt s2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * (19.5 * D) + t * (19.5 * D) := by nlinarith
      _ = 19.5 * D := by ring
  have hd0 : |d 0| ≤ 19.5 * D := le_trans (abs_coord0_le_norm d) hd_norm
  have hd1 : |d 1| ≤ 19.5 * D := le_trans (abs_coord1_le_norm d) hd_norm
  have hp0_eq : p 0 = (40 * ((i : ℝ) + t * (di : ℝ)) + 20 * ((j : ℝ) + t * (dj : ℝ))) * D + d 0 := by
    simp only [p, x1, x2, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lat, mkPt_zero]
    push_cast; ring
  have hp1_eq : p 1 = (35 * ((j : ℝ) + t * (dj : ℝ))) * D + d 1 := by
    simp only [p, x1, x2, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lat, mkPt_one]
    push_cast; ring
  let b_val : ℝ := p 1 / (35 * D)
  let a_val : ℝ := (p 0 - 20 * D * b_val) / (40 * D)
  have hb_eq : b_val = (j : ℝ) + t * (dj : ℝ) + d 1 / (35 * D) := by
    simp only [b_val, hp1_eq]; field_simp [hD0.ne']
  have ha_eq : a_val = (i : ℝ) + t * (di : ℝ) + (d 0 - 20 * d 1 / 35) / (40 * D) := by
    simp only [a_val, hp0_eq, hb_eq]; field_simp [hD0.ne']; ring
  have hdi_le : (di : ℝ) ≤ 1 := by exact_mod_cast hdi
  have hdj_le : (dj : ℝ) ≤ 1 := by exact_mod_cast hdj
  have hb_lo : ((j : ℤ) - 1 : ℤ) < b_val := by
    push_cast
    rw [hb_eq]
    have : -1 < d 1 / (35 * D) := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 35 * D)]
      linarith [(abs_le.mp hd1).1]
    have : 0 ≤ t * (dj : ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg dj)
    linarith
  have hb_hi : b_val < ((j : ℤ) + 2 : ℤ) := by
    push_cast
    rw [hb_eq]
    have : d 1 / (35 * D) < 1 := by
      rw [div_lt_one (by linarith : (0 : ℝ) < 35 * D)]
      linarith [(abs_le.mp hd1).2]
    have : t * (dj : ℝ) ≤ 1 := by nlinarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) dj]
    linarith
  have ha_lo : ((i : ℤ) - 1 : ℤ) < a_val := by
    push_cast
    rw [ha_eq]
    have hnum : -(40 * D) < d 0 - 20 * d 1 / 35 := by
      linarith [(abs_le.mp hd0).1, (abs_le.mp hd1).2]
    have : -1 < (d 0 - 20 * d 1 / 35) / (40 * D) := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 40 * D)]; linarith
    have : 0 ≤ t * (di : ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) di)
    linarith
  have ha_hi : a_val < ((i : ℤ) + 2 : ℤ) := by
    push_cast
    rw [ha_eq]
    have hnum : d 0 - 20 * d 1 / 35 < 40 * D := by
      linarith [(abs_le.mp hd0).2, (abs_le.mp hd1).1]
    have : (d 0 - 20 * d 1 / 35) / (40 * D) < 1 := by
      rw [div_lt_one (by linarith : (0 : ℝ) < 40 * D)]; linarith
    have : t * (di : ℝ) ≤ 1 := by nlinarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) di]
    linarith
  have hi0_lo : (i : ℤ) - 1 ≤ ⌊a_val⌋ := Int.le_floor.mpr ha_lo.le
  have hi0_hi : ⌊a_val⌋ ≤ (i : ℤ) + 1 := by
    have : ⌊a_val⌋ < (i : ℤ) + 2 := Int.floor_lt.mpr ha_hi
    omega
  have hj0_lo : (j : ℤ) - 1 ≤ ⌊b_val⌋ := Int.le_floor.mpr hb_lo.le
  have hj0_hi : ⌊b_val⌋ ≤ (j : ℤ) + 1 := by
    have : ⌊b_val⌋ < (j : ℤ) + 2 := Int.floor_lt.mpr hb_hi
    omega
  change i' = ⌊a_val⌋ ∨ i' = ⌊a_val⌋ + 1 at hi'
  change j' = ⌊b_val⌋ ∨ j' = ⌊b_val⌋ + 1 at hj'
  have hi'_range : (i : ℤ) - 1 ≤ i' ∧ i' ≤ (i : ℤ) + 2 := by
    rcases hi' with rfl | rfl <;> omega
  have hj'_range : (j : ℤ) - 1 ≤ j' ∧ j' ≤ (j : ℤ) + 2 := by
    rcases hj' with rfl | rfl <;> omega
  have hi'_nn : 0 ≤ i' := by omega
  have hj'_nn : 0 ≤ j' := by omega
  let iNat : ℕ := i'.toNat
  let jNat : ℕ := j'.toNat
  have hiNat_eq : (iNat : ℤ) = i' := Int.toNat_of_nonneg hi'_nn
  have hjNat_eq : (jNat : ℤ) = j' := Int.toNat_of_nonneg hj'_nn
  have hiNat_lt : iNat < M := by omega
  have hjNat_lt : jNat < M := by omega
  have hi_lo_nat : i - 1 ≤ iNat := by omega
  have hi_hi_nat : iNat ≤ i + 2 := by omega
  have hj_lo_nat : j - 1 ≤ jNat := by omega
  have hj_hi_nat : jNat ≤ j + 2 := by omega
  refine ⟨(⟨iNat, hiNat_lt⟩, ⟨jNat, hjNat_lt⟩), hi_lo_nat, hi_hi_nat, hj_lo_nat, hj_hi_nat, ?_⟩
  simpa only [hiNat_eq, hjNat_eq] using hdist'

lemma hit_cells_lower_bound {D : ℝ} (hD : 2 < D) {M : ℕ} (hM : 100 ≤ M)
    (ω : Fin M × Fin M → {s : ℤ × ℤ // s ∈ offsetSet D})
    {o : Point} {r : ℝ} (hr : 2000 * D ≤ r)
    {inside : Finset (Fin M × Fin M)} (hcard : 2 * inside.card = M * M)
    (hin : ∀ z ∈ inside, dist (lat D z.1.val z.2.val + gridPt (ω z).1) o + 1 ≤ r)
    (hout : ∀ z ∉ inside, r + 1 ≤ dist (lat D z.1.val z.2.val + gridPt (ω z).1) o) :
    M / 16 ≤ (Finset.univ.filter (fun z : Fin M × Fin M =>
      |dist (lat D z.1.val z.2.val) o - r| ≤ 18 * D)).card := by
  let m : ℕ := M - 4
  have hm_eq : m + 4 = M := by omega
  let emb : Fin m × Fin m → Fin M × Fin M :=
    fun z => (⟨z.1.val + 2, by omega⟩, ⟨z.2.val + 2, by omega⟩)
  let blue : Fin m × Fin m → Prop := fun z => emb z ∈ inside
  let hitSet : Finset (Fin M × Fin M) :=
    Finset.univ.filter (fun z : Fin M × Fin M =>
      |dist (lat D z.1.val z.2.val) o - r| ≤ 18 * D)
  change M / 16 ≤ hitSet.card
  -- Count blue and red cells in the inner m × m subgrid
  have hemb_inj : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let innerImg : Finset (Fin M × Fin M) := Finset.univ.image emb
  have hinner_card : innerImg.card = m * m := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
  have hcompl_card : (Finset.univ \ innerImg).card = M * M - m * m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, hinner_card]
  have hb_eq : (Finset.univ.filter blue).card = (inside ∩ innerImg).card := by
    refine Finset.card_bij (fun z _ => emb z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blue] at hz
      exact Finset.mem_inter.mpr ⟨hz, Finset.mem_image_of_mem emb (Finset.mem_univ z)⟩
    · intro a _ b _ h; exact hemb_inj h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      rcases Finset.mem_image.mp hw2 with ⟨z, _, rfl⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hw1⟩, rfl⟩
  have hr_eq : (Finset.univ.filter (fun z => ¬ blue z)).card =
      ((Finset.univ \ inside) ∩ innerImg).card := by
    refine Finset.card_bij (fun z _ => emb z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blue] at hz
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩, Finset.mem_image_of_mem emb (Finset.mem_univ z)⟩
    · intro a _ b _ h; exact hemb_inj h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      rcases Finset.mem_image.mp hw2 with ⟨z, _, rfl⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hw1).2⟩, rfl⟩
  have houtside_card : 2 * (Finset.univ \ inside).card = M * M := by
    have h1 : (Finset.univ \ inside).card = M * M - inside.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
    omega
  have hsub_le : ∀ A : Finset (Fin M × Fin M), A.card ≤ (A ∩ innerImg).card + (M * M - m * m) := by
    intro A
    have h1 : A ⊆ (A ∩ innerImg) ∪ (Finset.univ \ innerImg) := by
      intro x hx
      by_cases hx2 : x ∈ innerImg
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩)
    calc A.card ≤ ((A ∩ innerImg) ∪ (Finset.univ \ innerImg)).card := Finset.card_le_card h1
      _ ≤ (A ∩ innerImg).card + (Finset.univ \ innerImg).card := Finset.card_union_le _ _
      _ = (A ∩ innerImg).card + (M * M - m * m) := by rw [hcompl_card]
  have hdiff_mm : M * M - m * m ≤ 8 * M := by
    have h1 : M * M = m * m + 8 * m + 16 := by rw [← hm_eq]; ring
    omega
  have hb_ge : M * M / 4 ≤ (Finset.univ.filter blue).card := by
    have h1 := hsub_le inside
    rw [← hb_eq] at h1
    have : 4 * (M * M - m * m) ≤ M * M := by nlinarith
    omega
  have hr_ge : M * M / 4 ≤ (Finset.univ.filter (fun z => ¬ blue z)).card := by
    have h1 := hsub_le (Finset.univ \ inside)
    rw [← hr_eq] at h1
    have : 4 * (M * M - m * m) ≤ M * M := by nlinarith
    omega
  -- Apply grid isoperimetry to the inner m × m subgrid
  rcases grid_mixed_rows_or_cols blue with hrows | hcols
  · -- At least M / 4 mixed rows
    set mixRows := Finset.univ.filter (fun j : Fin m =>
      (∃ i : Fin m, blue (i, j)) ∧ (∃ i : Fin m, ¬ blue (i, j)))
    have hrows_ge : M / 4 ≤ mixRows.card := by
      have hmin : M * M / 4 ≤ min (Finset.univ.filter blue).card
          (Finset.univ.filter (fun z => ¬ blue z)).card := le_min hb_ge hr_ge
      have h1 : M * M / 4 ≤ m * mixRows.card := by
        convert le_trans hmin hrows
      have h2 : M * M / 4 ≤ M * mixRows.card := le_trans h1 (Nat.mul_le_mul_right _ (by omega))
      have h3 : M * (M / 4) ≤ M * M / 4 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
        have : 4 * (M / 4) ≤ M := Nat.mul_div_le M 4
        nlinarith
      have h4 : M * (M / 4) ≤ M * mixRows.card := le_trans h3 h2
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    have hex_hit : ∀ j : Fin m, j ∈ mixRows →
        ∃ z ∈ hitSet, j.val + 1 ≤ z.2.val ∧ z.2.val ≤ j.val + 4 := by
      intro j hj
      have hjlt : j.val < m := j.isLt
      simp only [mixRows, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases exists_adj_change (fun i : Fin m => blue (i, j)) hj.1 hj.2 with ⟨i, hi, hch⟩
      have hilt : i.val < m := i.isLt
      have hcross : (dist (lat D (i.val + 2 : ℕ) (j.val + 2 : ℕ) + gridPt (ω (emb (i, j))).1) o ≤ r ∧
          r ≤ dist (lat D ((i.val + 2) + 1 : ℕ) ((j.val + 2) + 0 : ℕ) +
            gridPt (ω (emb (⟨i.val + 1, hi⟩, j))).1) o) ∨
          (dist (lat D ((i.val + 2) + 1 : ℕ) ((j.val + 2) + 0 : ℕ) +
            gridPt (ω (emb (⟨i.val + 1, hi⟩, j))).1) o ≤ r ∧
          r ≤ dist (lat D (i.val + 2 : ℕ) (j.val + 2 : ℕ) + gridPt (ω (emb (i, j))).1) o) := by
        have hlat_eq : lat D ((i.val + 2) + 1 : ℕ) ((j.val + 2) + 0 : ℕ) =
            lat D (i.val + 1 + 2 : ℕ) (j.val + 2 : ℕ) := by
          rw [show ((i.val + 2) + 1 : ℕ) = i.val + 1 + 2 by omega,
              show ((j.val + 2) + 0 : ℕ) = j.val + 2 by omega]
        rw [hlat_eq]
        rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have d1 := hin (emb (i, j)) h1
          have d2 := hout (emb (⟨i.val + 1, hi⟩, j)) h2
          simp only [emb] at d1 d2
          exact ⟨by linarith, by linarith⟩
        · right
          have d1 := hout (emb (i, j)) h1
          have d2 := hin (emb (⟨i.val + 1, hi⟩, j)) h2
          simp only [emb] at d1 d2
          exact ⟨by linarith, by linarith⟩
      rcases edge_hits_lattice hD hr (M := M) (i := i.val + 2) (j := j.val + 2) (di := 1) (dj := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ω (emb (i, j))).2 (ω (emb (⟨i.val + 1, hi⟩, j))).2 hcross with
        ⟨z, _, _, hzj1, hzj2, hzd⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzd⟩, by omega, by omega⟩
    let φ : Fin m → Fin M × Fin M := fun j =>
      if h : j ∈ mixRows then (hex_hit j h).choose else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hφ_mem : ∀ j ∈ mixRows, φ j ∈ hitSet := by
      intro j hj; simp only [φ, dif_pos hj]; exact (hex_hit j hj).choose_spec.1
    have hφ_fiber : ∀ z ∈ hitSet, (mixRows.filter (fun j => φ j = z)).card ≤ 4 := by
      intro z _
      have hsub : (mixRows.filter (fun j => φ j = z)).image Fin.val ⊆
          Finset.Icc (z.2.val - 4) (z.2.val - 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        rcases Finset.mem_filter.mp hj with ⟨hjm, hφj⟩
        have hspec := (hex_hit j hjm).choose_spec
        simp only [φ, dif_pos hjm] at hφj
        rw [hφj] at hspec
        rw [Finset.mem_Icc]
        omega
      calc (mixRows.filter (fun j => φ j = z)).card
          = ((mixRows.filter (fun j => φ j = z)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc (z.2.val - 4) (z.2.val - 1)).card := Finset.card_le_card hsub
        _ ≤ 4 := by rw [Nat.card_Icc]; omega
    have hmul : mixRows.card ≤ 4 * hitSet.card := by
      calc mixRows.card
          = ∑ z ∈ hitSet, (mixRows.filter (fun j => φ j = z)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext j
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun hj => ⟨φ j, hφ_mem j hj, hj, rfl⟩, fun ⟨_, _, hj, _⟩ => hj⟩
            · intro a _ b _ hab
              exact Finset.disjoint_left.mpr fun j hj1 hj2 =>
                hab ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
        _ ≤ ∑ _z ∈ hitSet, 4 := Finset.sum_le_sum hφ_fiber
        _ = 4 * hitSet.card := by simp [mul_comm]
    omega
  · -- At least m mixed columns
    set mixCols := Finset.univ.filter (fun i : Fin m =>
      (∃ j : Fin m, blue (i, j)) ∧ (∃ j : Fin m, ¬ blue (i, j)))
    have hcols' : m ≤ mixCols.card := by convert hcols
    have hcols_ge : M / 4 ≤ mixCols.card := by omega
    have hex_hit : ∀ i : Fin m, i ∈ mixCols →
        ∃ z ∈ hitSet, i.val + 1 ≤ z.1.val ∧ z.1.val ≤ i.val + 4 := by
      intro i hi
      have hilt : i.val < m := i.isLt
      simp only [mixCols, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases exists_adj_change (fun j : Fin m => blue (i, j)) hi.1 hi.2 with ⟨j, hj, hch⟩
      have hjlt : j.val < m := j.isLt
      have hcross : (dist (lat D (i.val + 2 : ℕ) (j.val + 2 : ℕ) + gridPt (ω (emb (i, j))).1) o ≤ r ∧
          r ≤ dist (lat D ((i.val + 2) + 0 : ℕ) ((j.val + 2) + 1 : ℕ) +
            gridPt (ω (emb (i, ⟨j.val + 1, hj⟩))).1) o) ∨
          (dist (lat D ((i.val + 2) + 0 : ℕ) ((j.val + 2) + 1 : ℕ) +
            gridPt (ω (emb (i, ⟨j.val + 1, hj⟩))).1) o ≤ r ∧
          r ≤ dist (lat D (i.val + 2 : ℕ) (j.val + 2 : ℕ) + gridPt (ω (emb (i, j))).1) o) := by
        have hlat_eq : lat D ((i.val + 2) + 0 : ℕ) ((j.val + 2) + 1 : ℕ) =
            lat D (i.val + 2 : ℕ) (j.val + 1 + 2 : ℕ) := by
          rw [show ((i.val + 2) + 0 : ℕ) = i.val + 2 by omega,
              show ((j.val + 2) + 1 : ℕ) = j.val + 1 + 2 by omega]
        rw [hlat_eq]
        rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have d1 := hin (emb (i, j)) h1
          have d2 := hout (emb (i, ⟨j.val + 1, hj⟩)) h2
          simp only [emb] at d1 d2
          exact ⟨by linarith, by linarith⟩
        · right
          have d1 := hout (emb (i, j)) h1
          have d2 := hin (emb (i, ⟨j.val + 1, hj⟩)) h2
          simp only [emb] at d1 d2
          exact ⟨by linarith, by linarith⟩
      rcases edge_hits_lattice hD hr (M := M) (i := i.val + 2) (j := j.val + 2) (di := 0) (dj := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ω (emb (i, j))).2 (ω (emb (i, ⟨j.val + 1, hj⟩))).2 hcross with
        ⟨z, hzi1, hzi2, _, _, hzd⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzd⟩, by omega, by omega⟩
    let φ : Fin m → Fin M × Fin M := fun i =>
      if h : i ∈ mixCols then (hex_hit i h).choose else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hφ_mem : ∀ i ∈ mixCols, φ i ∈ hitSet := by
      intro i hi; simp only [φ, dif_pos hi]; exact (hex_hit i hi).choose_spec.1
    have hφ_fiber : ∀ z ∈ hitSet, (mixCols.filter (fun i => φ i = z)).card ≤ 4 := by
      intro z _
      have hsub : (mixCols.filter (fun i => φ i = z)).image Fin.val ⊆
          Finset.Icc (z.1.val - 4) (z.1.val - 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨him, hφi⟩
        have hspec := (hex_hit i him).choose_spec
        simp only [φ, dif_pos him] at hφi
        rw [hφi] at hspec
        rw [Finset.mem_Icc]
        omega
      calc (mixCols.filter (fun i => φ i = z)).card
          = ((mixCols.filter (fun i => φ i = z)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc (z.1.val - 4) (z.1.val - 1)).card := Finset.card_le_card hsub
        _ ≤ 4 := by rw [Nat.card_Icc]; omega
    have hmul : mixCols.card ≤ 4 * hitSet.card := by
      calc mixCols.card
          = ∑ z ∈ hitSet, (mixCols.filter (fun i => φ i = z)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext i
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun hi => ⟨φ i, hφ_mem i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
            · intro a _ b _ hab
              exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
                hab ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
        _ ≤ ∑ _z ∈ hitSet, 4 := Finset.sum_le_sum hφ_fiber
        _ = 4 * hitSet.card := by simp [mul_comm]
    omega

/-! ### Section 6: Explicit finite `1/4`-net (circles and trig-free lines) -/

structure NetFn where
  f : Point → ℝ
  lip : ∀ p q : Point, |f p - f q| ≤ dist p q
  zero_near : ∀ z : Point, ∀ R : ℝ, 0 ≤ R → |f z| ≤ R → ∃ q : Point, dist q z ≤ R ∧ f q = 0

noncomputable def circleNetFn (o' : Point) (r' : ℝ) (hr' : 0 < r') : NetFn where
  f p := dist p o' - r'
  lip p q := by
    have : (dist p o' - r') - (dist q o' - r') = dist p o' - dist q o' := by ring
    rw [this]
    exact abs_dist_sub_le p q o'
  zero_near z R _ hR := by
    by_cases hz : z = o'
    · rw [hz] at hR ⊢
      refine ⟨o' + mkPt r' 0, ?_, ?_⟩
      · have hd : dist (o' + mkPt r' 0) o' = r' := by
          rw [dist_eq_norm]; simp only [add_sub_cancel_left]
          have hsq : ‖mkPt r' 0‖ ^ 2 = r' ^ 2 := by rw [norm_sq_eq]; simp
          nlinarith [norm_nonneg (mkPt r' 0)]
        rw [hd]
        simpa [dist_self, abs_neg, abs_of_pos hr'] using hR
      · have hd : dist (o' + mkPt r' 0) o' = r' := by
          rw [dist_eq_norm]; simp only [add_sub_cancel_left]
          have hsq : ‖mkPt r' 0‖ ^ 2 = r' ^ 2 := by rw [norm_sq_eq]; simp
          nlinarith [norm_nonneg (mkPt r' 0)]
        linarith
    · have hd0 : 0 < dist z o' := dist_pos.mpr hz
      let q : Point := o' + (r' / dist z o') • (z - o')
      have hqo : dist q o' = r' := by
        rw [dist_eq_norm]
        simp only [q, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hr' hd0).le]
        rw [← dist_eq_norm]
        exact div_mul_cancel₀ r' hd0.ne'
      have hqz : dist q z = |dist z o' - r'| := by
        rw [dist_eq_norm]
        have hsub : q - z = (r' / dist z o' - 1) • (z - o') := by
          simp only [q]; rw [sub_smul, one_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        calc |r' / dist z o' - 1| * dist z o'
            = |r' / dist z o' - 1| * |dist z o'| := by rw [abs_of_pos hd0]
          _ = |(r' / dist z o' - 1) * dist z o'| := (abs_mul _ _).symm
          _ = |r' - dist z o'| := by rw [sub_mul, div_mul_cancel₀ _ hd0.ne', one_mul]
          _ = |dist z o' - r'| := abs_sub_comm _ _
      exact ⟨q, by rw [hqz]; exact hR, by linarith⟩

noncomputable def lineNetFn (u' : Point) (hu' : ‖u'‖ = 1) (t' : ℝ) : NetFn where
  f p := t' - dot2 p u'
  lip p q := by
    have : (t' - dot2 p u') - (t' - dot2 q u') = dot2 (q - p) u' := by
      simp only [dot2, PiLp.sub_apply]; ring
    rw [this]
    have := abs_dot2_le (q - p) u'
    rw [hu', mul_one, ← dist_eq_norm, dist_comm] at this
    exact this
  zero_near z R _ hR := by
    let c : ℝ := t' - dot2 z u'
    let q : Point := z + c • u'
    refine ⟨q, ?_, ?_⟩
    · rw [dist_eq_norm]
      simp only [q, add_sub_cancel_left, norm_smul, hu', mul_one, Real.norm_eq_abs]
      exact hR
    · have husq : u' 0 ^ 2 + u' 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu']; norm_num
      have hdot : dot2 q u' = dot2 z u' + c * (u' 0 ^ 2 + u' 1 ^ 2) := by
        simp only [q, dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdot, husq, mul_one]
      simp only [c]; ring

lemma normalize_lip {x y : Point} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ≤ 2 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hdecomp : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), Real.norm_eq_abs]
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖x‖ := by
        have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
          field_simp [hx0.ne', hy0.ne']
        rw [hsub, abs_div, abs_of_pos (mul_pos hx0 hy0)]
        field_simp [hx0.ne', hy0.ne']
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ / 1 := by
        have hinv : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
        have h1 : ‖x‖⁻¹ * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        have h2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
        have h3 : |‖y‖ - ‖x‖| / ‖x‖ ≤ ‖x - y‖ / 1 := by
          rw [div_one]
          exact le_trans (div_le_self (abs_nonneg _) hx) h2
        linarith
    _ = 2 * ‖x - y‖ := by ring

noncomputable def rawDir (Ku : ℕ) (side : Fin 4) (k : ℤ) : Point :=
  let s : ℝ := (k : ℝ) / (Ku : ℝ)
  match side with
  | ⟨0, _⟩ => mkPt 1 s
  | ⟨1, _⟩ => mkPt (-1) s
  | ⟨2, _⟩ => mkPt s 1
  | ⟨3, _⟩ => mkPt s (-1)

lemma one_le_norm_rawDir (Ku : ℕ) (side : Fin 4) (k : ℤ) : 1 ≤ ‖rawDir Ku side k‖ := by
  apply le_norm_of_le_sq (by norm_num)
  fin_cases side <;> simp only [rawDir, mkPt_zero, mkPt_one] <;> nlinarith [sq_nonneg ((k : ℝ) / (Ku : ℝ))]

noncomputable def unitDir (Ku : ℕ) (side : Fin 4) (k : ℤ) : Point :=
  ‖rawDir Ku side k‖⁻¹ • rawDir Ku side k

lemma norm_unitDir (Ku : ℕ) (side : Fin 4) (k : ℤ) : ‖unitDir Ku side k‖ = 1 := by
  have h1 : 0 < ‖rawDir Ku side k‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_rawDir Ku side k)
  simp only [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1.le)]
  exact inv_mul_cancel₀ h1.ne'

lemma unitDir_approx {Ku : ℕ} (hKu : 1 ≤ Ku) (u : Point) (hu : ‖u‖ = 1) :
    ∃ (side : Fin 4) (k : ℤ), k ∈ Finset.Icc (-(Ku : ℤ)) (Ku : ℤ) ∧
      ‖u - unitDir Ku side k‖ ≤ 1 / (Ku : ℝ) := by
  have hKu_pos : (0 : ℝ) < (Ku : ℝ) := by exact_mod_cast (by omega : 0 < Ku)
  have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu]; norm_num
  have hround : ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      ∃ k : ℤ, k ∈ Finset.Icc (-(Ku : ℤ)) (Ku : ℤ) ∧ |s - (k : ℝ) / (Ku : ℝ)| ≤ 1 / (2 * (Ku : ℝ)) := by
    intro s hs1 hs2
    let k : ℤ := ⌊(Ku : ℝ) * s + 1 / 2⌋
    have hk1 : (k : ℝ) ≤ (Ku : ℝ) * s + 1 / 2 := Int.floor_le _
    have hk2 : (Ku : ℝ) * s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hk_lo : -(Ku : ℤ) ≤ k := by
      exact Int.le_floor.mpr (by push_cast; nlinarith)
    have hk_hi : k ≤ (Ku : ℤ) := by
      have : (Ku : ℝ) * s + 1 / 2 < ((Ku : ℤ) + 1 : ℤ) := by push_cast; nlinarith
      have : k < (Ku : ℤ) + 1 := Int.floor_lt.mpr this
      omega
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
    rw [abs_le]
    have hmul1 : -1 / 2 ≤ (Ku : ℝ) * s - (k : ℝ) := by linarith
    have hmul2 : (Ku : ℝ) * s - (k : ℝ) ≤ 1 / 2 := by linarith
    have hdiv : s - (k : ℝ) / (Ku : ℝ) = ((Ku : ℝ) * s - (k : ℝ)) / (Ku : ℝ) := by
      field_simp [hKu_pos.ne']
    rw [hdiv]
    constructor
    · rw [le_div_iff₀ hKu_pos]; field_simp [hKu_pos.ne']; linarith
    · rw [div_le_iff₀ hKu_pos]; field_simp [hKu_pos.ne']; linarith
  by_cases hcmp : |u 1| ≤ |u 0|
  · have hu0_ne : u 0 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hcmp
      have h1 : u 1 = 0 := abs_eq_zero.mp (le_antisymm hcmp (abs_nonneg _))
      nlinarith
    have hs_abs : |u 1 / u 0| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hu0_ne)]; exact hcmp
    rcases hround (u 1 / u 0) (abs_le.mp hs_abs).1 (abs_le.mp hs_abs).2 with ⟨k, hk, hdiff⟩
    rcases lt_or_gt_of_ne hu0_ne with hu0_neg | hu0_pos
    · -- side 1: (-1, -u1/u0) = (-u0)⁻¹ • u
      rcases hround (-(u 1 / u 0)) (by linarith [(abs_le.mp hs_abs).2])
          (by linarith [(abs_le.mp hs_abs).1]) with ⟨k', hk', hdiff'⟩
      refine ⟨1, k', hk', ?_⟩
      let x : Point := mkPt (-1) (-(u 1 / u 0))
      have hx_norm : 1 ≤ ‖x‖ := by
        apply le_norm_of_le_sq (by norm_num); simp only [x, mkPt_zero, mkPt_one]; nlinarith
      have hxu : ‖x‖⁻¹ • x = u := by
        have hx_eq : x = (-u 0)⁻¹ • u := by
          ext i; fin_cases i
          · change (-1 : ℝ) = (-u 0)⁻¹ * u 0; field_simp [hu0_neg.ne]
          · change -(u 1 / u 0) = (-u 0)⁻¹ * u 1; field_simp [hu0_neg.ne]
        rw [hx_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ -u 0)),
            inv_inv, smul_smul, mul_inv_cancel₀ (by linarith : -u 0 ≠ 0), one_smul]
      rw [← hxu]
      have hlip := normalize_lip hx_norm (one_le_norm_rawDir Ku 1 k')
      have hxy : ‖x - rawDir Ku 1 k'‖ ≤ 1 / (2 * (Ku : ℝ)) := by
        apply norm_le_of_sq_le (by positivity)
        change (-1 - (-1 : ℝ)) ^ 2 + (-(u 1 / u 0) - (k' : ℝ) / (Ku : ℝ)) ^ 2 ≤ (1 / (2 * (Ku : ℝ))) ^ 2
        rw [sub_self, zero_pow two_ne_zero, zero_add, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (-(u 1 / u 0) - (k' : ℝ) / (Ku : ℝ))]) hdiff'
      calc ‖‖x‖⁻¹ • x - unitDir Ku 1 k'‖
          ≤ 2 * ‖x - rawDir Ku 1 k'‖ := hlip
        _ ≤ 2 * (1 / (2 * (Ku : ℝ))) := by linarith
        _ = 1 / (Ku : ℝ) := by ring
    · -- side 0: (1, u1/u0) = (u0)⁻¹ • u
      refine ⟨0, k, hk, ?_⟩
      let x : Point := mkPt 1 (u 1 / u 0)
      have hx_norm : 1 ≤ ‖x‖ := by
        apply le_norm_of_le_sq (by norm_num); simp only [x, mkPt_zero, mkPt_one]; nlinarith
      have hxu : ‖x‖⁻¹ • x = u := by
        have hx_eq : x = (u 0)⁻¹ • u := by
          ext i; fin_cases i
          · change (1 : ℝ) = (u 0)⁻¹ * u 0; field_simp [hu0_pos.ne']
          · change u 1 / u 0 = (u 0)⁻¹ * u 1; field_simp [hu0_pos.ne']
        rw [hx_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hu0_pos.le),
            inv_inv, smul_smul, mul_inv_cancel₀ hu0_pos.ne', one_smul]
      rw [← hxu]
      have hlip := normalize_lip hx_norm (one_le_norm_rawDir Ku 0 k)
      have hxy : ‖x - rawDir Ku 0 k‖ ≤ 1 / (2 * (Ku : ℝ)) := by
        apply norm_le_of_sq_le (by positivity)
        change (1 - (1 : ℝ)) ^ 2 + (u 1 / u 0 - (k : ℝ) / (Ku : ℝ)) ^ 2 ≤ (1 / (2 * (Ku : ℝ))) ^ 2
        rw [sub_self, zero_pow two_ne_zero, zero_add, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (u 1 / u 0 - (k : ℝ) / (Ku : ℝ))]) hdiff
      calc ‖‖x‖⁻¹ • x - unitDir Ku 0 k‖
          ≤ 2 * ‖x - rawDir Ku 0 k‖ := hlip
        _ ≤ 2 * (1 / (2 * (Ku : ℝ))) := by linarith
        _ = 1 / (Ku : ℝ) := by ring
  · push Not at hcmp
    have hu1_ne : u 1 ≠ 0 := by
      intro h1; rw [h1, abs_zero] at hcmp; linarith [abs_nonneg (u 0)]
    have hs_abs : |u 0 / u 1| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hu1_ne)]; exact hcmp.le
    rcases lt_or_gt_of_ne hu1_ne with hu1_neg | hu1_pos
    · -- side 3: (-u0/u1, -1) = (-u1)⁻¹ • u
      rcases hround (-(u 0 / u 1)) (by linarith [(abs_le.mp hs_abs).2])
          (by linarith [(abs_le.mp hs_abs).1]) with ⟨k', hk', hdiff'⟩
      refine ⟨3, k', hk', ?_⟩
      let x : Point := mkPt (-(u 0 / u 1)) (-1)
      have hx_norm : 1 ≤ ‖x‖ := by
        apply le_norm_of_le_sq (by norm_num); simp only [x, mkPt_zero, mkPt_one]; nlinarith
      have hxu : ‖x‖⁻¹ • x = u := by
        have hx_eq : x = (-u 1)⁻¹ • u := by
          ext i; fin_cases i
          · change -(u 0 / u 1) = (-u 1)⁻¹ * u 0; field_simp [hu1_neg.ne]
          · change (-1 : ℝ) = (-u 1)⁻¹ * u 1; field_simp [hu1_neg.ne]
        rw [hx_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ -u 1)),
            inv_inv, smul_smul, mul_inv_cancel₀ (by linarith : -u 1 ≠ 0), one_smul]
      rw [← hxu]
      have hlip := normalize_lip hx_norm (one_le_norm_rawDir Ku 3 k')
      have hxy : ‖x - rawDir Ku 3 k'‖ ≤ 1 / (2 * (Ku : ℝ)) := by
        apply norm_le_of_sq_le (by positivity)
        change (-(u 0 / u 1) - (k' : ℝ) / (Ku : ℝ)) ^ 2 + (-1 - (-1 : ℝ)) ^ 2 ≤ (1 / (2 * (Ku : ℝ))) ^ 2
        rw [sub_self, zero_pow two_ne_zero, add_zero, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (-(u 0 / u 1) - (k' : ℝ) / (Ku : ℝ))]) hdiff'
      calc ‖‖x‖⁻¹ • x - unitDir Ku 3 k'‖
          ≤ 2 * ‖x - rawDir Ku 3 k'‖ := hlip
        _ ≤ 2 * (1 / (2 * (Ku : ℝ))) := by linarith
        _ = 1 / (Ku : ℝ) := by ring
    · -- side 2: (u0/u1, 1) = (u1)⁻¹ • u
      rcases hround (u 0 / u 1) (abs_le.mp hs_abs).1 (abs_le.mp hs_abs).2 with ⟨k, hk, hdiff⟩
      refine ⟨2, k, hk, ?_⟩
      let x : Point := mkPt (u 0 / u 1) 1
      have hx_norm : 1 ≤ ‖x‖ := by
        apply le_norm_of_le_sq (by norm_num); simp only [x, mkPt_zero, mkPt_one]; nlinarith
      have hxu : ‖x‖⁻¹ • x = u := by
        have hx_eq : x = (u 1)⁻¹ • u := by
          ext i; fin_cases i
          · change u 0 / u 1 = (u 1)⁻¹ * u 0; field_simp [hu1_pos.ne']
          · change (1 : ℝ) = (u 1)⁻¹ * u 1; field_simp [hu1_pos.ne']
        rw [hx_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hu1_pos.le),
            inv_inv, smul_smul, mul_inv_cancel₀ hu1_pos.ne', one_smul]
      rw [← hxu]
      have hlip := normalize_lip hx_norm (one_le_norm_rawDir Ku 2 k)
      have hxy : ‖x - rawDir Ku 2 k‖ ≤ 1 / (2 * (Ku : ℝ)) := by
        apply norm_le_of_sq_le (by positivity)
        change (u 0 / u 1 - (k : ℝ) / (Ku : ℝ)) ^ 2 + (1 - (1 : ℝ)) ^ 2 ≤ (1 / (2 * (Ku : ℝ))) ^ 2
        rw [sub_self, zero_pow two_ne_zero, add_zero, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (u 0 / u 1 - (k : ℝ) / (Ku : ℝ))]) hdiff
      calc ‖‖x‖⁻¹ • x - unitDir Ku 2 k‖
          ≤ 2 * ‖x - rawDir Ku 2 k‖ := hlip
        _ ≤ 2 * (1 / (2 * (Ku : ℝ))) := by linarith
        _ = 1 / (Ku : ℝ) := by ring

noncomputable def netRmax (L : ℝ) : ℕ := Nat.ceil (2 * L + 5 * L ^ 2)
noncomputable def netB1 (L : ℝ) : ℕ := Nat.ceil (12 * ((netRmax L : ℝ) + L)) + 1
noncomputable def netKu (L : ℝ) : ℕ := Nat.ceil (40 * L) + 1
noncomputable def netKt (L : ℝ) : ℕ := Nat.ceil (20 * L) + 1

abbrev NetCode := (ℤ × ℤ × ℤ) ⊕ (Fin 4 × ℤ × ℤ)

noncomputable def netFinset1 (L : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  let B := (netB1 L : ℤ)
  Finset.Icc (-B) B ×ˢ (Finset.Icc (-B) B ×ˢ Finset.Icc 1 B)

noncomputable def netFinset2 (L : ℝ) : Finset (Fin 4 × ℤ × ℤ) :=
  let Ku := (netKu L : ℤ)
  let Kt := (netKt L : ℤ)
  Finset.univ ×ˢ (Finset.Icc (-Ku) Ku ×ˢ Finset.Icc (-Kt) Kt)

noncomputable def netFinset (L : ℝ) : Finset NetCode :=
  (netFinset1 L).disjSum (netFinset2 L)

noncomputable def evalNet (L : ℝ) (γ : NetCode) : NetFn :=
  match γ with
  | Sum.inl (a, b, c) =>
      if h : (0 : ℝ) < (c : ℝ) / 12 then
        circleNetFn (mkPt ((a : ℝ) / 12) ((b : ℝ) / 12)) ((c : ℝ) / 12) h
      else
        circleNetFn (mkPt 0 0) 1 zero_lt_one
  | Sum.inr (side, k, j) =>
      lineNetFn (unitDir (netKu L) side k) (norm_unitDir (netKu L) side k) ((j : ℝ) / 20)

lemma netFinset_card_le {L : ℝ} (hL : 20 ≤ L) :
    ((netFinset L).card : ℝ) ≤ (20 * L) ^ 6 := by
  have hL0 : 0 < L := by linarith
  have hRmax : (netRmax L : ℝ) ≤ 6 * L ^ 2 := by
    simp only [netRmax]
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * L + 5 * L ^ 2)
    nlinarith
  have hB1 : (netB1 L : ℝ) ≤ 85 * L ^ 2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 12 * ((netRmax L : ℝ) + L))
    simp only [netB1, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hKu : (netKu L : ℝ) ≤ 42 * L := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 40 * L)
    simp only [netKu, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hKt : (netKt L : ℝ) ≤ 22 * L := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * L)
    simp only [netKt, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hc1 : ((netFinset1 L).card : ℝ) ≤ (171 * L ^ 2) ^ 2 * (85 * L ^ 2) := by
    simp only [netFinset1, Finset.card_product, Int.card_Icc, Nat.cast_mul]
    have hnn1 : (0 : ℤ) ≤ (netB1 L : ℤ) + 1 - -(netB1 L : ℤ) := by omega
    have hnn2 : (0 : ℤ) ≤ (netB1 L : ℤ) + 1 - 1 := by omega
    have hcast1 : (((netB1 L : ℤ) + 1 - -(netB1 L : ℤ)).toNat : ℝ) =
        (((netB1 L : ℤ) + 1 - -(netB1 L : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn1
    have hcast2 : (((netB1 L : ℤ) + 1 - 1).toNat : ℝ) =
        (((netB1 L : ℤ) + 1 - 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn2
    rw [hcast1, hcast2]
    push_cast
    have h2b : (netB1 L : ℝ) + 1 - -(netB1 L : ℝ) ≤ 171 * L ^ 2 := by nlinarith
    have hb0 : 0 ≤ (netB1 L : ℝ) := Nat.cast_nonneg _
    have hsq : ((netB1 L : ℝ) + 1 - -(netB1 L : ℝ)) ^ 2 ≤ (171 * L ^ 2) ^ 2 :=
      sq_le_sq' (by linarith) h2b
    have hmul : ((netB1 L : ℝ) + 1 - -(netB1 L : ℝ)) * ((netB1 L : ℝ) + 1 - -(netB1 L : ℝ)) *
        ((netB1 L : ℝ) + 1 - 1) ≤ (171 * L ^ 2) ^ 2 * (85 * L ^ 2) := by
      nlinarith
    nlinarith
  have hc2 : ((netFinset2 L).card : ℝ) ≤ 4 * (85 * L) * (45 * L) := by
    simp only [netFinset2, Finset.card_product, Finset.card_univ, Fintype.card_fin,
               Int.card_Icc, Nat.cast_mul, Nat.cast_ofNat]
    have hnn1 : (0 : ℤ) ≤ (netKu L : ℤ) + 1 - -(netKu L : ℤ) := by omega
    have hnn2 : (0 : ℤ) ≤ (netKt L : ℤ) + 1 - -(netKt L : ℤ) := by omega
    have hcast1 : (((netKu L : ℤ) + 1 - -(netKu L : ℤ)).toNat : ℝ) =
        (((netKu L : ℤ) + 1 - -(netKu L : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn1
    have hcast2 : (((netKt L : ℤ) + 1 - -(netKt L : ℤ)).toNat : ℝ) =
        (((netKt L : ℤ) + 1 - -(netKt L : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn2
    rw [hcast1, hcast2]
    push_cast
    have hku0 : 0 ≤ (netKu L : ℝ) := Nat.cast_nonneg _
    have hkt0 : 0 ≤ (netKt L : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum : ((netFinset L).card : ℝ) = ((netFinset1 L).card : ℝ) + ((netFinset2 L).card : ℝ) := by
    simp only [netFinset, Finset.card_disjSum, Nat.cast_add]
  rw [hsum]
  have hL4 : (20 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  have hL2 : 0 ≤ L ^ 2 := by positivity
  have hL6 : 0 ≤ L ^ 6 := by positivity
  have hc2' : 4 * (85 * L) * (45 * L) ≤ L ^ 6 := by
    have : 4 * (85 * L) * (45 * L) = 15300 * L ^ 2 := by ring
    have : L ^ 6 = L ^ 4 * L ^ 2 := by ring
    nlinarith
  have hc1' : (171 * L ^ 2) ^ 2 * (85 * L ^ 2) = 2485485 * L ^ 6 := by ring
  have hrhs : (20 * L) ^ 6 = 64000000 * L ^ 6 := by ring
  linarith

lemma net_approx {L : ℝ} (hL : 20 ≤ L) {o : Point} {r : ℝ}
    (hr : 1 ≤ r) (hclose : |‖o‖ - r| ≤ L) :
    ∃ γ ∈ netFinset L, ∀ p : Point, ‖p‖ ≤ L →
      |(evalNet L γ).f p - (dist p o - r)| ≤ 1 / 4 := by
  have hL0 : 0 < L := by linarith
  by_cases hcase : r ≤ (netRmax L : ℝ)
  · -- Case 1: cubic grid on (o 0, o 1, r)
    let a : ℤ := ⌊12 * o 0 + 1 / 2⌋
    let b : ℤ := ⌊12 * o 1 + 1 / 2⌋
    let c : ℤ := ⌊12 * r + 1 / 2⌋
    have ha_lo : (a : ℝ) ≤ 12 * o 0 + 1 / 2 := Int.floor_le _
    have ha_hi : 12 * o 0 + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_lo : (b : ℝ) ≤ 12 * o 1 + 1 / 2 := Int.floor_le _
    have hb_hi : 12 * o 1 + 1 / 2 < (b : ℝ) + 1 := Int.lt_floor_add_one _
    have hc_lo : (c : ℝ) ≤ 12 * r + 1 / 2 := Int.floor_le _
    have hc_hi : 12 * r + 1 / 2 < (c : ℝ) + 1 := Int.lt_floor_add_one _
    have ho_le : ‖o‖ ≤ (netRmax L : ℝ) + L := by linarith [(abs_le.mp hclose).2]
    have hB1_ge : 12 * ((netRmax L : ℝ) + L) + 1 ≤ (netB1 L : ℝ) := by
      simp only [netB1, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (12 * ((netRmax L : ℝ) + L))]
    have ha_mem : a ∈ Finset.Icc (-(netB1 L : ℤ)) (netB1 L : ℤ) := by
      rw [Finset.mem_Icc]
      have h0 := abs_le.mp (le_trans (abs_coord0_le_norm o) ho_le)
      have h1 : -(netB1 L : ℝ) ≤ (a : ℝ) := by linarith
      have h2 : (a : ℝ) ≤ (netB1 L : ℝ) := by linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hb_mem : b ∈ Finset.Icc (-(netB1 L : ℤ)) (netB1 L : ℤ) := by
      rw [Finset.mem_Icc]
      have h0 := abs_le.mp (le_trans (abs_coord1_le_norm o) ho_le)
      have h1 : -(netB1 L : ℝ) ≤ (b : ℝ) := by linarith
      have h2 : (b : ℝ) ≤ (netB1 L : ℝ) := by linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hc_mem : c ∈ Finset.Icc (1 : ℤ) (netB1 L : ℤ) := by
      rw [Finset.mem_Icc]
      have h1 : (1 : ℝ) ≤ (c : ℝ) := by linarith
      have h2 : (c : ℝ) ≤ (netB1 L : ℝ) := by linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hc_pos : (0 : ℝ) < (c : ℝ) / 12 := by
      have : (1 : ℤ) ≤ c := (Finset.mem_Icc.mp hc_mem).1
      have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast this
      linarith
    refine ⟨Sum.inl (a, b, c), ?_, ?_⟩
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr ⟨ha_mem, Finset.mem_product.mpr ⟨hb_mem, hc_mem⟩⟩)
    · intro p _
      simp only [evalNet, dif_pos hc_pos, circleNetFn]
      let o' : Point := mkPt ((a : ℝ) / 12) ((b : ℝ) / 12)
      have hoo' : dist o' o ≤ 1 / 12 := by
        apply dist_le_of_sq_le (by norm_num)
        simp only [o', mkPt_zero, mkPt_one]
        nlinarith
      have hrr' : |(c : ℝ) / 12 - r| ≤ 1 / 24 := by
        rw [abs_le]; constructor <;> linarith
      have htri : |dist p o' - dist p o| ≤ dist o' o := by
        rw [dist_comm p o', dist_comm p o]; exact abs_dist_sub_le o' o p
      have hsub : (dist p o' - (c : ℝ) / 12) - (dist p o - r) =
          (dist p o' - dist p o) - ((c : ℝ) / 12 - r) := by ring
      rw [hsub]
      calc |(dist p o' - dist p o) - ((c : ℝ) / 12 - r)|
          ≤ |dist p o' - dist p o| + |(c : ℝ) / 12 - r| := abs_sub _ _
        _ ≤ 1 / 12 + 1 / 24 := by linarith
        _ ≤ 1 / 4 := by norm_num
  · -- Case 2: large radius r > 2 * L + 5 * L², approximate by a line
    push Not at hcase
    have hr_big : 2 * L + 5 * L ^ 2 < r := lt_of_le_of_lt (Nat.le_ceil _) hcase
    have ho_pos : 0 < ‖o‖ := by nlinarith [(abs_le.mp hclose).1]
    let u : Point := ‖o‖⁻¹ • o
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ho_pos.le)]
      exact inv_mul_cancel₀ ho_pos.ne'
    let t : ℝ := ‖o‖ - r
    have ht_abs : |t| ≤ L := hclose
    have hKu1 : 1 ≤ netKu L := by simp only [netKu]; omega
    rcases unitDir_approx hKu1 u hu with ⟨side, k, hk_mem, hu_approx⟩
    have hKu_ge : 40 * L ≤ (netKu L : ℝ) := by
      simp only [netKu, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (40 * L)]
    have hu_le : ‖u - unitDir (netKu L) side k‖ ≤ 1 / (40 * L) := by
      have hinv : 1 / (netKu L : ℝ) ≤ 1 / (40 * L) :=
        one_div_le_one_div_of_le (by linarith) hKu_ge
      exact le_trans hu_approx hinv
    let j : ℤ := ⌊20 * t + 1 / 2⌋
    have hj_lo : (j : ℝ) ≤ 20 * t + 1 / 2 := Int.floor_le _
    have hj_hi : 20 * t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hKt_ge : 20 * L + 1 ≤ (netKt L : ℝ) := by
      simp only [netKt, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (20 * L)]
    have hj_mem : j ∈ Finset.Icc (-(netKt L : ℤ)) (netKt L : ℤ) := by
      rw [Finset.mem_Icc]
      have ht_bd := abs_le.mp ht_abs
      have h1 : -(netKt L : ℝ) ≤ (j : ℝ) := by linarith
      have h2 : (j : ℝ) ≤ (netKt L : ℝ) := by linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    refine ⟨Sum.inr (side, k, j), ?_, ?_⟩
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hk_mem, hj_mem⟩⟩)
    · intro p hp
      simp only [evalNet, lineNetFn]
      -- Step 2a: |(dist p o - r) - (t - dot2 p u)| ≤ 1 / 10
      let A : ℝ := r + t - dot2 p u
      have hdot_le : |dot2 p u| ≤ L := by
        have := abs_dot2_le p u
        rw [hu, mul_one] at this
        exact le_trans this hp
      have hA_big : 5 * L ^ 2 < A := by
        simp only [A]
        linarith [(abs_le.mp ht_abs).1, (abs_le.mp hdot_le).2]
      have hA_pos : 0 < A := by nlinarith
      have hpo_sq : dist p o ^ 2 = A ^ 2 + (‖p‖ ^ 2 - dot2 p u ^ 2) := by
        have ho_eq : o = (r + t) • u := by
          simp only [t, u, add_sub_cancel, smul_smul, mul_inv_cancel₀ ho_pos.ne', one_smul]
        have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu]; norm_num
        rw [dist_sq_eq, norm_sq_eq]
        have ho0 : o 0 = (r + t) * u 0 := by rw [ho_eq]; rfl
        have ho1 : o 1 = (r + t) * u 1 := by rw [ho_eq]; rfl
        rw [ho0, ho1]
        simp only [A, dot2]
        linear_combination (r + t) ^ 2 * husq
      have hB_nn : 0 ≤ ‖p‖ ^ 2 - dot2 p u ^ 2 := by
        have := abs_dot2_le p u
        rw [hu, mul_one] at this
        rw [← sq_abs (dot2 p u)]
        have : |dot2 p u| ^ 2 ≤ ‖p‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (dot2 p u)]) this
        linarith
      have hB_le : ‖p‖ ^ 2 - dot2 p u ^ 2 ≤ L ^ 2 := by
        have : ‖p‖ ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [norm_nonneg p]) hp
        nlinarith [sq_nonneg (dot2 p u)]
      have hpo_lo : A ≤ dist p o := by
        rw [← sq_le_sq₀ hA_pos.le dist_nonneg, hpo_sq]; linarith
      have hpo_hi : dist p o ≤ A + 1 / 10 := by
        rw [← sq_le_sq₀ dist_nonneg (by linarith), hpo_sq]
        nlinarith
      have hstep1 : |(dist p o - r) - (t - dot2 p u)| ≤ 1 / 10 := by
        have : (dist p o - r) - (t - dot2 p u) = dist p o - A := by simp only [A]; ring
        rw [this, abs_le]; constructor <;> linarith
      -- Step 2b: |(j/20 - dot2 p u') - (t - dot2 p u)| ≤ 1 / 20
      let u' := unitDir (netKu L) side k
      have ht_err : |(j : ℝ) / 20 - t| ≤ 1 / 40 := by
        rw [abs_le]; constructor <;> linarith
      have hu_err : |dot2 p u - dot2 p u'| ≤ 1 / 40 := by
        have heq : dot2 p u - dot2 p u' = dot2 p (u - u') := by
          simp only [dot2, PiLp.sub_apply]; ring
        rw [heq]
        calc |dot2 p (u - u')| ≤ ‖p‖ * ‖u - u'‖ := abs_dot2_le p (u - u')
          _ ≤ L * (1 / (40 * L)) :=
              mul_le_mul hp hu_le (norm_nonneg _) hL0.le
          _ = 1 / 40 := by field_simp [hL0.ne']
      have hstep2 : |((j : ℝ) / 20 - dot2 p u') - (t - dot2 p u)| ≤ 1 / 20 := by
        have : ((j : ℝ) / 20 - dot2 p u') - (t - dot2 p u) =
            ((j : ℝ) / 20 - t) + (dot2 p u - dot2 p u') := by ring
        rw [this]
        calc |((j : ℝ) / 20 - t) + (dot2 p u - dot2 p u')|
            ≤ |(j : ℝ) / 20 - t| + |dot2 p u - dot2 p u'| := abs_add_le _ _
          _ ≤ 1 / 40 + 1 / 40 := by linarith
          _ = 1 / 20 := by norm_num
      have htri : ((j : ℝ) / 20 - dot2 p u') - (dist p o - r) =
          (((j : ℝ) / 20 - dot2 p u') - (t - dot2 p u)) - ((dist p o - r) - (t - dot2 p u)) := by ring
      rw [htri]
      calc |(((j : ℝ) / 20 - dot2 p u') - (t - dot2 p u)) - ((dist p o - r) - (t - dot2 p u))|
          ≤ |((j : ℝ) / 20 - dot2 p u') - (t - dot2 p u)| +
            |(dist p o - r) - (t - dot2 p u)| := abs_sub _ _
        _ ≤ 1 / 20 + 1 / 10 := by linarith
        _ ≤ 1 / 4 := by norm_num

/-! ### Section 7: Finite probabilistic counting and main disproof -/

lemma cell_norm_le {D : ℝ} (hD : 2 < D) {M : ℕ} (hM : 2 ≤ M)
    (z : Fin M × Fin M) (s : ℤ × ℤ) (hs : s ∈ offsetSet D) :
    ‖lat D z.1.val z.2.val‖ ≤ 100 * D * M ∧
    ‖lat D z.1.val z.2.val + gridPt s‖ ≤ 100 * D * M := by
  have hD0 : 0 < D := by linarith
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hi : (z.1.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast z.1.isLt.le
  have hj : (z.2.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast z.2.isLt.le
  have hlat : ‖lat D z.1.val z.2.val‖ ≤ 80 * D * M := by
    apply norm_le_of_sq_le (by positivity)
    simp only [lat, mkPt_zero, mkPt_one]
    push_cast
    have h1 : (40 * (z.1.val : ℝ) + 20 * (z.2.val : ℝ)) * D ≤ 60 * D * M := by nlinarith
    have h1n : 0 ≤ (40 * (z.1.val : ℝ) + 20 * (z.2.val : ℝ)) * D := by positivity
    have h2 : (35 * (z.2.val : ℝ)) * D ≤ 35 * D * M := by nlinarith
    have h2n : 0 ≤ (35 * (z.2.val : ℝ)) * D := by positivity
    have hs1 : ((40 * (z.1.val : ℝ) + 20 * (z.2.val : ℝ)) * D) ^ 2 ≤ (60 * D * M) ^ 2 :=
      sq_le_sq' (by linarith) h1
    have hs2 : ((35 * (z.2.val : ℝ)) * D) ^ 2 ≤ (35 * D * M) ^ 2 :=
      sq_le_sq' (by linarith) h2
    have hdm : 0 ≤ (D * M) ^ 2 := by positivity
    nlinarith
  have hpt : ‖gridPt s‖ ≤ 19.5 * D := offsetSet_norm_le hs
  refine ⟨by nlinarith, ?_⟩
  calc ‖lat D z.1.val z.2.val + gridPt s‖
      ≤ ‖lat D z.1.val z.2.val‖ + ‖gridPt s‖ := norm_add_le _ _
    _ ≤ 80 * D * M + 19.5 * D := by linarith
    _ ≤ 100 * D * M := by nlinarith

lemma bernoulli_union_contra {D : ℝ} {N₀ a t : ℕ}
    (ha : 1 ≤ a) (ha_eq : (a : ℝ) = (N₀ : ℝ) - 1) (ht : 1 ≤ t)
    (ht_big : (a : ℝ) ^ 7 * (224000 * D) ^ 6 < (t : ℝ))
    {G : ℝ} (hG_le : G ≤ (224000 * D * (t : ℝ)) ^ 6)
    (h1_le : (1 : ℝ) ≤ G * ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t)) : False := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hinv_ge : (-2 : ℝ) ≤ 1 / (a : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
    linarith
  have hbern1 : 1 + (t : ℝ) / (a : ℝ) ≤ (1 + 1 / (a : ℝ)) ^ t := by
    have := one_add_mul_le_pow hinv_ge t
    have hmul : (t : ℝ) * (1 / (a : ℝ)) = (t : ℝ) / (a : ℝ) := by ring
    linarith
  have hbern2 : ((t : ℝ) / (a : ℝ)) ^ 7 < ((1 + 1 / (a : ℝ)) ^ t) ^ 7 := by
    have hlt : (t : ℝ) / (a : ℝ) < (1 + 1 / (a : ℝ)) ^ t := by linarith
    exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have hratio_inv : (1 + 1 / (a : ℝ)) = (N₀ : ℝ) / (a : ℝ) := by
    field_simp [ha_pos.ne']; linarith
  have hpow_eq : ((1 + 1 / (a : ℝ)) ^ t) ^ 7 = ((N₀ : ℝ) / (a : ℝ)) ^ (7 * t) := by
    rw [← pow_mul, mul_comm, hratio_inv]
  rw [hpow_eq] at hbern2
  have hprod_one : ((N₀ : ℝ) / (a : ℝ)) ^ (7 * t) * ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t) = 1 := by
    rw [← mul_pow]; field_simp [hN0_pos.ne', ha_pos.ne']; rw [one_pow]
  have hle_net : ((N₀ : ℝ) / (a : ℝ)) ^ (7 * t) ≤ (224000 * D * (t : ℝ)) ^ 6 := by
    have hpos_pow : 0 < ((N₀ : ℝ) / (a : ℝ)) ^ (7 * t) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1_le hpos_pow.le
    rw [mul_one, ← mul_assoc, mul_comm (((N₀ : ℝ) / (a : ℝ)) ^ (7 * t)) G,
        mul_assoc, hprod_one, mul_one] at hmul
    exact le_trans hmul hG_le
  have hlt_final : ((t : ℝ) / (a : ℝ)) ^ 7 < (224000 * D * (t : ℝ)) ^ 6 :=
    lt_of_lt_of_le hbern2 hle_net
  have hcontra : (224000 * D * (t : ℝ)) ^ 6 < ((t : ℝ) / (a : ℝ)) ^ 7 := by
    rw [div_pow, lt_div_iff₀ (pow_pos ha_pos 7), mul_pow]
    have hmul : (224000 * D) ^ 6 * (t : ℝ) ^ 6 * (a : ℝ) ^ 7 =
        ((a : ℝ) ^ 7 * (224000 * D) ^ 6) * (t : ℝ) ^ 6 := by ring
    rw [hmul]
    have ht7 : (t : ℝ) ^ 7 = (t : ℝ) * (t : ℝ) ^ 6 := by ring
    rw [ht7]
    exact mul_lt_mul_of_pos_right ht_big (pow_pos ht_pos 6)
  linarith

lemma disproof_main : ¬ (∃ D : ℝ, 2 < D ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ x : Fin (2 * n) → Point,
      (∀ i j, i ≠ j → D ≤ dist (x i) (x j)) → CircleSeparates n x) := by
  rintro ⟨D, hD, hAll⟩
  have hD0 : 0 < D := by linarith
  let S₀ : Finset (ℤ × ℤ) := offsetSet D
  let N₀ : ℕ := S₀.card
  have hN0_ge2 : 2 ≤ N₀ := offsetSet_card_ge_two hD
  let a : ℕ := N₀ - 1
  have ha_pos : 1 ≤ a := by omega
  have ha_real : (a : ℝ) = (N₀ : ℝ) - 1 := by
    have : 1 ≤ N₀ := by omega
    simp only [a, Nat.cast_sub this, Nat.cast_one]
  -- Choose M = 112 * t large enough that the union bound is strictly less than 1
  let t : ℕ := max 1000 (Nat.ceil ((a : ℝ) ^ 7 * (224000 * D) ^ 6) + 1)
  have ht_ge1000 : 1000 ≤ t := le_max_left _ _
  have ht_big : (a : ℝ) ^ 7 * (224000 * D) ^ 6 < (t : ℝ) := by
    have h1 : Nat.ceil ((a : ℝ) ^ 7 * (224000 * D) ^ 6) + 1 ≤ t := le_max_right _ _
    have h2 : (Nat.ceil ((a : ℝ) ^ 7 * (224000 * D) ^ 6) : ℝ) + 1 ≤ (t : ℝ) := by
      exact_mod_cast h1
    linarith [Nat.le_ceil ((a : ℝ) ^ 7 * (224000 * D) ^ 6)]
  let M : ℕ := 112 * t
  let n : ℕ := 56 * 112 * t * t
  have h2n : 2 * n = M * M := by dsimp [M, n]; ring
  have hn_ge2 : 2 ≤ n := by dsimp [n]; nlinarith
  have hn_big : 8002 ^ 2 < n := by dsimp [n]; nlinarith
  have hM_ge100 : 100 ≤ M := by dsimp [M]; omega
  let L : ℝ := 100 * D * M
  have hL_ge20 : 20 ≤ L := by
    have hM_r : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge100
    dsimp [L]; nlinarith
  let e : Fin (2 * n) ≃ Fin M × Fin M := (finCongr h2n).trans finProdFinEquiv.symm
  -- Space of all configurations Ω = (Fin M × Fin M) → S₀
  let Cell := Fin M × Fin M
  let Off := {s : ℤ × ℤ // s ∈ S₀}
  let Ω := Cell → Off
  have hcard_Off : Fintype.card Off = N₀ := Fintype.card_coe S₀
  have hcard_Cell : Fintype.card Cell = M * M := by
    simp only [Cell, Fintype.card_prod, Fintype.card_fin]
  have hcard_Ω : Fintype.card Ω = N₀ ^ (M * M) := by
    simp only [Ω, Fintype.card_fun, hcard_Off, hcard_Cell]
  -- Define hit cells and bad events for each net element γ
  let hitCells (γ : NetCode) : Finset Cell :=
    Finset.univ.filter (fun z : Cell => |(evalNet L γ).f (lat D z.1.val z.2.val)| ≤ 18.5 * D)
  let avoidOff (γ : NetCode) (z : Cell) : Finset Off :=
    Finset.univ.filter (fun s : Off => 1 / 2 < |(evalNet L γ).f (lat D z.1.val z.2.val + gridPt s.1)|)
  let Bad (γ : NetCode) : Finset Ω := Fintype.piFinset (avoidOff γ)
  let goodNet : Finset NetCode := (netFinset L).filter (fun γ => 7 * t ≤ (hitCells γ).card)
  -- Every ω ∈ Ω must belong to Bad γ for some γ ∈ goodNet
  have hcover : (Finset.univ : Finset Ω) ⊆ goodNet.biUnion Bad := by
    intro ω _
    let x : Fin (2 * n) → Point := fun k =>
      let z := e k
      lat D z.1.val z.2.val + gridPt (ω z).1
    have hsep : ∀ i j : Fin (2 * n), i ≠ j → D ≤ dist (x i) (x j) := by
      intro i j hij
      have heij : e i ≠ e j := fun h => hij (e.injective h)
      have hz_ne : ((e i).1.val, (e i).2.val) ≠ ((e j).1.val, (e j).2.val) := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact heij (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      have hz_int : (((e i).1.val : ℤ), ((e i).2.val : ℤ)) ≠
          (((e j).1.val : ℤ), ((e j).2.val : ℤ)) := by
        intro h
        simp only [Prod.mk.injEq, Int.ofNat_inj] at h
        exact hz_ne (Prod.ext h.1 h.2)
      exact lat_offset_sep hD hz_int (ω (e i)).2 (ω (e j)).2
    rcases hAll n hn_ge2 x hsep with ⟨o, r, inside, hr_pos, hcard_in, hin, hout⟩
    have hr_big : 2000 * D ≤ r := radius_lower_bound hD hn_big hsep hr_pos hcard_in hin
    -- Show |‖o‖ - r| ≤ L using one point inside and one point outside
    have hclose : |‖o‖ - r| ≤ L := by
      have hne_in : inside.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h; rw [h, Finset.card_empty] at hcard_in; omega
      have hne_out : (Finset.univ \ inside).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have h1 : (Finset.univ \ inside).card = 0 := by rw [h, Finset.card_empty]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            hcard_in] at h1
        omega
      rcases hne_in with ⟨i1, hi1⟩
      rcases hne_out with ⟨i2, hi2⟩
      have hi2_not : i2 ∉ inside := (Finset.mem_sdiff.mp hi2).2
      have hx1 : ‖x i1‖ ≤ L := (cell_norm_le hD (by omega) (e i1) (ω (e i1)).1 (ω (e i1)).2).2
      have hx2 : ‖x i2‖ ≤ L := (cell_norm_le hD (by omega) (e i2) (ω (e i2)).1 (ω (e i2)).2).2
      have hd1 : dist (x i1) o ≤ r := by linarith [hin i1 hi1]
      have hd2 : r ≤ dist (x i2) o := by linarith [hout i2 hi2_not]
      have h1 : ‖o‖ ≤ r + L := by
        have htri : ‖o‖ ≤ ‖x i1 - o‖ + ‖x i1‖ := by
          have : o = -(x i1 - o) + x i1 := by abel
          calc ‖o‖ = ‖-(x i1 - o) + x i1‖ := by rw [← this]
            _ ≤ ‖-(x i1 - o)‖ + ‖x i1‖ := norm_add_le _ _
            _ = ‖x i1 - o‖ + ‖x i1‖ := by rw [norm_neg]
        rw [← dist_eq_norm] at htri; linarith
      have h2 : r ≤ ‖o‖ + L := by
        have htri : ‖x i2 - o‖ ≤ ‖x i2‖ + ‖o‖ := norm_sub_le _ _
        rw [← dist_eq_norm] at htri; linarith
      rw [abs_le]; constructor <;> linarith
    rcases net_approx hL_ge20 (by linarith : (1 : ℝ) ≤ r) hclose with ⟨γ, hγ_mem, hγ_approx⟩
    -- Transfer `inside` to `Fin M × Fin M` via `e`
    let insideC : Finset Cell := inside.map e.toEmbedding
    have hcard_inC : 2 * insideC.card = M * M := by
      rw [Finset.card_map, hcard_in, h2n]
    have hinC : ∀ z ∈ insideC, dist (lat D z.1.val z.2.val + gridPt (ω z).1) o + 1 ≤ r := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨k, hk, rfl⟩
      exact hin k hk
    have houtC : ∀ z ∉ insideC, r + 1 ≤ dist (lat D z.1.val z.2.val + gridPt (ω z).1) o := by
      intro z hz
      have hnot : e.symm z ∉ inside := by
        intro hmem
        apply hz
        exact Finset.mem_map.mpr ⟨e.symm z, hmem, by simp⟩
      simpa [x] using hout (e.symm z) hnot
    have hhit_true := hit_cells_lower_bound hD hM_ge100 ω hr_big hcard_inC hinC houtC
    -- Every true hit cell is in hitCells γ
    have hhit_sub : Finset.univ.filter (fun z : Cell => |dist (lat D z.1.val z.2.val) o - r| ≤ 18 * D) ⊆
        hitCells γ := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [hitCells, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnorm : ‖lat D z.1.val z.2.val‖ ≤ L :=
        (cell_norm_le hD (by omega) z (ω z).1 (ω z).2).1
      have hap := hγ_approx (lat D z.1.val z.2.val) hnorm
      have htri : |(evalNet L γ).f (lat D z.1.val z.2.val)| ≤
          |(evalNet L γ).f (lat D z.1.val z.2.val) - (dist (lat D z.1.val z.2.val) o - r)| +
          |dist (lat D z.1.val z.2.val) o - r| := by
        have := abs_add_le ((evalNet L γ).f (lat D z.1.val z.2.val) -
          (dist (lat D z.1.val z.2.val) o - r)) (dist (lat D z.1.val z.2.val) o - r)
        simpa using this
      linarith
    have hhit_ge : 7 * t ≤ (hitCells γ).card := by
      have : M / 16 = 7 * t := by dsimp [M]; omega
      rw [← this]
      exact le_trans hhit_true (Finset.card_le_card hhit_sub)
    -- And ω ∈ Bad γ
    have hω_bad : ω ∈ Bad γ := by
      dsimp only [Bad]
      rw [Fintype.mem_piFinset]
      intro z
      simp only [avoidOff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnorm : ‖lat D z.1.val z.2.val + gridPt (ω z).1‖ ≤ L :=
        (cell_norm_le hD (by omega) z (ω z).1 (ω z).2).2
      have hap := hγ_approx (lat D z.1.val z.2.val + gridPt (ω z).1) hnorm
      have hge1 : 1 ≤ |dist (lat D z.1.val z.2.val + gridPt (ω z).1) o - r| := by
        by_cases hz : z ∈ insideC
        · have := hinC z hz; rw [abs_of_nonpos (by linarith)]; linarith
        · have := houtC z hz; rw [abs_of_nonneg (by linarith)]; linarith
      have htri : |dist (lat D z.1.val z.2.val + gridPt (ω z).1) o - r| ≤
          |(evalNet L γ).f (lat D z.1.val z.2.val + gridPt (ω z).1) -
            (dist (lat D z.1.val z.2.val + gridPt (ω z).1) o - r)| +
          |(evalNet L γ).f (lat D z.1.val z.2.val + gridPt (ω z).1)| := by
        have := abs_add_le ((dist (lat D z.1.val z.2.val + gridPt (ω z).1) o - r) -
          (evalNet L γ).f (lat D z.1.val z.2.val + gridPt (ω z).1))
          ((evalNet L γ).f (lat D z.1.val z.2.val + gridPt (ω z).1))
        rw [abs_sub_comm] at this
        simpa using this
      linarith
    exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ_mem, hhit_ge⟩, hω_bad⟩
  -- Bound |Bad γ| for every γ ∈ goodNet
  have hbad_card : ∀ γ ∈ goodNet,
      ((Bad γ).card : ℝ) ≤ ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t) * ((N₀ : ℝ) ^ (M * M)) := by
    intro γ hγ
    have hhit_ge : 7 * t ≤ (hitCells γ).card := (Finset.mem_filter.mp hγ).2
    have hcard_eq : (Bad γ).card = ∏ z : Cell, (avoidOff γ z).card :=
      Fintype.card_piFinset (avoidOff γ)
    -- For every z ∈ hitCells γ, at least one offset lands in {|f| ≤ 1/2}, so |avoidOff γ z| ≤ a
    have hcell_le : ∀ z ∈ hitCells γ, (avoidOff γ z).card ≤ a := by
      intro z hz
      have hfz : |(evalNet L γ).f (lat D z.1.val z.2.val)| ≤ 18.5 * D :=
        (Finset.mem_filter.mp hz).2
      rcases (evalNet L γ).zero_near (lat D z.1.val z.2.val) (18.5 * D) (by positivity) hfz with
        ⟨q, hqz, hfq⟩
      have hv : ‖q - lat D z.1.val z.2.val‖ ≤ 19 * D := by
        rw [← dist_eq_norm]; linarith
      rcases offsetSet_cover hD (q - lat D z.1.val z.2.val) hv with ⟨s, hs, hsq⟩
      let sOff : Off := ⟨s, hs⟩
      have hs_not : sOff ∉ avoidOff γ z := by
        simp only [avoidOff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        have hlip := (evalNet L γ).lip (lat D z.1.val z.2.val + gridPt s) q
        rw [hfq, sub_zero] at hlip
        have hd : dist (lat D z.1.val z.2.val + gridPt s) q =
            ‖gridPt s - (q - lat D z.1.val z.2.val)‖ := by
          rw [dist_eq_norm]; congr 1; abel
        rw [hd] at hlip
        linarith
      have hsub : avoidOff γ z ⊆ Finset.univ.erase sOff := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hs_not (h ▸ hx), Finset.mem_univ x⟩
      have hle : (avoidOff γ z).card ≤ (Finset.univ.erase sOff).card := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_Off] at hle
      exact hle
    have hcell_all : ∀ z : Cell, (avoidOff γ z).card ≤ N₀ := by
      intro z
      calc (avoidOff γ z).card ≤ (Finset.univ : Finset Off).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N₀ := by rw [Finset.card_univ, hcard_Off]
    have hprod_nat : (Bad γ).card ≤ a ^ (hitCells γ).card * N₀ ^ (M * M - (hitCells γ).card) := by
      rw [hcard_eq, ← Finset.prod_mul_prod_compl (hitCells γ)]
      have h1 : ∏ z ∈ hitCells γ, (avoidOff γ z).card ≤ ∏ _z ∈ hitCells γ, a :=
        Finset.prod_le_prod' hcell_le
      have h2 : ∏ z ∈ (hitCells γ)ᶜ, (avoidOff γ z).card ≤ ∏ _z ∈ (hitCells γ)ᶜ, N₀ :=
        Finset.prod_le_prod' (fun z _ => hcell_all z)
      rw [Finset.prod_const] at h1
      rw [Finset.prod_const] at h2
      have hcc : (hitCells γ)ᶜ.card = M * M - (hitCells γ).card := by
        rw [Finset.card_compl, hcard_Cell]
      rw [hcc] at h2
      exact Nat.mul_le_mul h1 h2
    have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
    have hhit_le_MM : (hitCells γ).card ≤ M * M := by
      calc (hitCells γ).card ≤ (Finset.univ : Finset Cell).card := Finset.card_le_card (Finset.subset_univ _)
        _ = M * M := by rw [Finset.card_univ, hcard_Cell]
    have hreal : ((Bad γ).card : ℝ) ≤
        ((a : ℝ) / (N₀ : ℝ)) ^ (hitCells γ).card * ((N₀ : ℝ) ^ (M * M)) := by
      have h1 : ((Bad γ).card : ℝ) ≤ (a : ℝ) ^ (hitCells γ).card *
          (N₀ : ℝ) ^ (M * M - (hitCells γ).card) := by exact_mod_cast hprod_nat
      have hpow : (N₀ : ℝ) ^ (M * M) =
          (N₀ : ℝ) ^ (hitCells γ).card * (N₀ : ℝ) ^ (M * M - (hitCells γ).card) := by
        rw [← pow_add, Nat.add_sub_of_le hhit_le_MM]
      rw [div_pow, hpow]
      have : (a : ℝ) ^ (hitCells γ).card / (N₀ : ℝ) ^ (hitCells γ).card *
          ((N₀ : ℝ) ^ (hitCells γ).card * (N₀ : ℝ) ^ (M * M - (hitCells γ).card)) =
          (a : ℝ) ^ (hitCells γ).card * (N₀ : ℝ) ^ (M * M - (hitCells γ).card) := by
        field_simp [hN0_pos.ne']
      linarith
    have hratio_le : (a : ℝ) / (N₀ : ℝ) ≤ 1 := by
      rw [div_le_one hN0_pos]; linarith
    have hratio_nn : 0 ≤ (a : ℝ) / (N₀ : ℝ) := by positivity
    have hpow_dec : ((a : ℝ) / (N₀ : ℝ)) ^ (hitCells γ).card ≤ ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t) :=
      pow_le_pow_of_le_one hratio_nn hratio_le hhit_ge
    calc ((Bad γ).card : ℝ)
        ≤ ((a : ℝ) / (N₀ : ℝ)) ^ (hitCells γ).card * ((N₀ : ℝ) ^ (M * M)) := hreal
      _ ≤ ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t) * ((N₀ : ℝ) ^ (M * M)) :=
          mul_le_mul_of_nonneg_right hpow_dec (by positivity)
  -- Apply the union bound over goodNet
  have hunion : ((Fintype.card Ω) : ℝ) ≤
      ((goodNet.card : ℝ) * ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t)) * ((N₀ : ℝ) ^ (M * M)) := by
    have h1 : Fintype.card Ω ≤ (goodNet.biUnion Bad).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card hcover
    have h2 : (goodNet.biUnion Bad).card ≤ ∑ γ ∈ goodNet, (Bad γ).card :=
      Finset.card_biUnion_le
    have h3 : ((Fintype.card Ω) : ℝ) ≤ ∑ γ ∈ goodNet, ((Bad γ).card : ℝ) := by
      exact_mod_cast le_trans h1 h2
    have h4 : ∑ γ ∈ goodNet, ((Bad γ).card : ℝ) ≤
        ∑ _γ ∈ goodNet, (((a : ℝ) / (N₀ : ℝ)) ^ (7 * t) * ((N₀ : ℝ) ^ (M * M))) :=
      Finset.sum_le_sum hbad_card
    simp only [Finset.sum_const, nsmul_eq_mul] at h4
    linarith
  rw [hcard_Ω, Nat.cast_pow] at hunion
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hpow_pos : (0 : ℝ) < (N₀ : ℝ) ^ (M * M) := pow_pos hN0_pos _
  have h1_le : (1 : ℝ) ≤ (goodNet.card : ℝ) * ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t) := by
    have hmul : (1 : ℝ) * (N₀ : ℝ) ^ (M * M) ≤
        ((goodNet.card : ℝ) * ((a : ℝ) / (N₀ : ℝ)) ^ (7 * t)) * ((N₀ : ℝ) ^ (M * M)) := by
      simpa only [one_mul] using hunion
    exact le_of_mul_le_mul_right hmul hpow_pos
  have hgood_le : (goodNet.card : ℝ) ≤ (20 * L) ^ 6 := by
    have : goodNet.card ≤ (netFinset L).card := Finset.card_le_card (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast this) (netFinset_card_le hL_ge20)
  have h20L : 20 * L = 224000 * D * (t : ℝ) := by
    dsimp [L, M]; push_cast; ring
  rw [h20L] at hgood_le
  exact bernoulli_union_contra ha_pos ha_real (by omega) ht_big hgood_le h1_le

end MO155708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155708.main) :=
  MO155708.disproof_main
