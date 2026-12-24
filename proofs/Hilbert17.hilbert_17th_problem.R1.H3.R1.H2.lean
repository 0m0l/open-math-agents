import OMAReductions.R_Hilbert17_hilbert_17th_problem_R1_H3_R1
import Mathlib


lemma q1 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y : K} (h : |x - y| < |y|) : 0 < x * y := by
  have z87 : (x - y) ^ 2 < y ^ 2 := by
    simpa [sq_abs] using sq_lt_sq.mpr h
  nlinarith [sq_nonneg x]

lemma q2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y : K} (h : 0 < x * y) : (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  have z116 : y ≠ 0 := by
    intro hy
    rw [hy, mul_zero] at h
    exact lt_irrefl 0 h
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hx : x < 0 := neg_of_mul_pos_left h hy.le
    exact ⟨⟨fun h1 => absurd h1 (not_lt.mpr hx.le), fun h2 => absurd h2 (not_lt.mpr hy.le)⟩,
      ⟨fun _ => hy, fun _ => hx⟩⟩
  · exact absurd rfl z116
  · have hx : 0 < x := pos_of_mul_pos_left h hy.le
    exact ⟨⟨fun _ => hy, fun _ => hx⟩,
      ⟨fun h1 => absurd h1 (not_lt.mpr hx.le), fun h2 => absurd h2 (not_lt.mpr hy.le)⟩⟩

lemma q3 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Polynomial K) (hp : p ≠ 0) :
    ∃ M : K, ∀ x : K, M < x →
      (0 < p.eval x ↔ 0 < p.leadingCoeff) ∧ (p.eval x < 0 ↔ p.leadingCoeff < 0) := by
  by_cases hn : p.natDegree = 0
  · refine ⟨0, fun x _ => ?_⟩
    have z94 : p = Polynomial.C p.leadingCoeff := by
      simpa [Polynomial.leadingCoeff, hn] using Polynomial.eq_C_of_natDegree_eq_zero hn
    have z105 : p.eval x = p.leadingCoeff := by
      conv_lhs => rw [z94]
      simp
    rw [z105]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have z66 : 0 < p.natDegree := Nat.pos_of_ne_zero hn
    set n := p.natDegree
    set a := p.leadingCoeff
    have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    set S : K := ∑ i ∈ Finset.range n, |p.coeff i|
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨1 + S / |a|, fun x hx => ?_⟩
    have z30 : 0 < |a| := abs_pos.mpr ha
    have z85 : 1 < x := by
      have : 0 ≤ S / |a| := div_nonneg hS z30.le
      linarith
    have z6 : 0 < x := lt_trans zero_lt_one z85
    have z101 : S < |a| * x := by
      have z40 : S / |a| < x := by linarith
      simpa [mul_comm] using (div_lt_iff₀ z30).mp z40
    have z79 : p.eval x = (∑ i ∈ Finset.range n, p.coeff i * x ^ i) + a * x ^ n := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      rfl
    have z57 : ∀ i ∈ Finset.range n, x ^ i ≤ x ^ (n - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact pow_le_pow_right₀ z85.le (Nat.le_sub_one_of_lt hi)
    have z95 : |p.eval x - a * x ^ n| < |a * x ^ n| := by
      have z98 : p.eval x - a * x ^ n = ∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
        rw [z79]
        ring
      rw [z98]
      calc
        |∑ i ∈ Finset.range n, p.coeff i * x ^ i|
            ≤ ∑ i ∈ Finset.range n, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range n, |p.coeff i| * x ^ i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_mul, abs_pow, abs_of_pos z6]
        _ ≤ ∑ i ∈ Finset.range n, |p.coeff i| * x ^ (n - 1) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          exact mul_le_mul_of_nonneg_left (z57 i hi) (abs_nonneg _)
        _ = S * x ^ (n - 1) := by rw [← Finset.sum_mul]
        _ < (|a| * x) * x ^ (n - 1) := by
          exact mul_lt_mul_of_pos_right z101 (pow_pos z6 _)
        _ = |a| * (x ^ 1 * x ^ (n - 1)) := by rw [pow_one]; ring
        _ = |a| * x ^ n := by
          rw [← pow_add, Nat.add_sub_cancel' z66]
        _ = |a * x ^ n| := by
          rw [abs_mul, abs_pow, abs_of_pos z6]
    have z29 : 0 < p.eval x * (a * x ^ n) := q1 z95
    have z2 : 0 < x ^ n := pow_pos z6 n
    have z82 : 0 < p.eval x * a := by
      have : p.eval x * (a * x ^ n) = (p.eval x * a) * x ^ n := by ring
      rw [this] at z29
      exact pos_of_mul_pos_left z29 z2.le
    exact q2 z82

lemma q4 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Polynomial K) (m : ℕ) (hzero : ∀ i < m, p.coeff i = 0) (z19 : p.coeff m ≠ 0) :
    ∃ δ : K, 0 < δ ∧ ∀ t : K, t ≠ 0 → |t| < δ → 0 < p.eval t * (p.coeff m * t ^ m) := by
  set N := p.natDegree
  have z117 : m ≤ N := Polynomial.le_natDegree_of_ne_zero z19
  set S : K := ∑ i ∈ Finset.Ico (m + 1) (N + 1), |p.coeff i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have z53 : 0 < |p.coeff m| := abs_pos.mpr z19
  refine ⟨min 1 (|p.coeff m| / (S + 1)), lt_min zero_lt_one (div_pos z53 (by linarith)), ?_⟩
  intro t z112 ht
  have z50 : |t| ≤ 1 := (lt_of_lt_of_le ht (min_le_left _ _)).le
  have z113 : S * |t| < |p.coeff m| := by
    have z40 : |t| < |p.coeff m| / (S + 1) := lt_of_lt_of_le ht (min_le_right _ _)
    have h1 : (S + 1) * |t| < |p.coeff m| := (lt_div_iff₀' (by linarith)).mp z40
    have h2 : S * |t| ≤ (S + 1) * |t| := by nlinarith [abs_nonneg t]
    exact lt_of_le_of_lt h2 h1
  have z69 : p.eval t - p.coeff m * t ^ m = ∑ i ∈ Finset.Ico (m + 1) (N + 1), p.coeff i * t ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    have h1 : ∑ i ∈ Finset.range (N + 1), p.coeff i * t ^ i =
        (∑ i ∈ Finset.range (m + 1), p.coeff i * t ^ i) +
        ∑ i ∈ Finset.Ico (m + 1) (N + 1), p.coeff i * t ^ i := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    have h2 : ∑ i ∈ Finset.range (m + 1), p.coeff i * t ^ i = p.coeff m * t ^ m := by
      rw [Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range m, p.coeff i * t ^ i = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [hzero i hi, zero_mul]
      rw [h0, zero_add]
    rw [h1, h2]
    ring
  have z2 : 0 < |t| ^ m := pow_pos (abs_pos.mpr z112) m
  have z61 : |p.eval t - p.coeff m * t ^ m| < |p.coeff m * t ^ m| := by
    rw [z69]
    calc
      |∑ i ∈ Finset.Ico (m + 1) (N + 1), p.coeff i * t ^ i|
          ≤ ∑ i ∈ Finset.Ico (m + 1) (N + 1), |p.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.Ico (m + 1) (N + 1), |p.coeff i| * |t| ^ i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ Finset.Ico (m + 1) (N + 1), |p.coeff i| * (|t| ^ m * |t|) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Finset.mem_Ico] at hi
        have z80 : i = m + 1 + (i - (m + 1)) := by omega
        have z67 : |t| ^ i ≤ |t| ^ m * |t| := by
          conv_lhs => rw [z80, pow_add, pow_add, pow_one]
          have z58 : |t| ^ (i - (m + 1)) ≤ 1 := pow_le_one₀ (abs_nonneg t) z50
          calc
            |t| ^ m * |t| * |t| ^ (i - (m + 1))
                ≤ |t| ^ m * |t| * 1 := mul_le_mul_of_nonneg_left z58 (mul_nonneg (pow_nonneg (abs_nonneg t) m) (abs_nonneg t))
            _ = |t| ^ m * |t| := mul_one _
        exact mul_le_mul_of_nonneg_left z67 (abs_nonneg _)
      _ = (S * |t|) * |t| ^ m := by rw [← Finset.sum_mul]; ring
      _ < |p.coeff m| * |t| ^ m := mul_lt_mul_of_pos_right z113 z2
      _ = |p.coeff m * t ^ m| := by rw [abs_mul, abs_pow]
  exact q1 z61

lemma q5 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : Polynomial K) (a : K) (hf : f ≠ 0) (hfa : f.eval a = 0) :
    ∃ δ : K, 0 < δ ∧ ∀ t : K, 0 < t → t < δ →
      0 < f.eval (a + t) * f.derivative.eval (a + t) ∧
      f.eval (a - t) * f.derivative.eval (a - t) < 0 := by
  set g : Polynomial K := f.comp (Polynomial.X + Polynomial.C a)
  have hg : g ≠ 0 := by
    intro h0
    have z48 : g.comp (Polynomial.X - Polynomial.C a) = f := by
      dsimp [g]
      rw [Polynomial.comp_assoc]
      simp
    rw [h0, Polynomial.zero_comp] at z48
    exact hf z48.symm
  have z63 : ∃ i, g.coeff i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hg (Polynomial.ext (fun i => by simpa using hnone i))
  classical
  set k := Nat.find z63
  have z18 : g.coeff k ≠ 0 := Nat.find_spec z63
  have z35 : ∀ i < k, g.coeff i = 0 := fun i hi => by
    by_contra hne
    exact Nat.find_min z63 hi hne
  have z36 : 1 ≤ k := by
    by_contra h0
    have z110 : k = 0 := by omega
    have z106 : g.eval 0 = 0 := by
      dsimp [g]
      simpa [Polynomial.eval_comp] using hfa
    have z54 : g.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact z106
    rw [z110] at z18
    exact z18 z54
  set m := k - 1
  have z49 : k = m + 1 := by omega
  have z16 : ∀ j < m, g.derivative.coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_derivative]
    have z109 : j + 1 < k := by omega
    rw [z35 (j + 1) z109, zero_mul]
  have z56 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have z21 : (m : K) + 1 = (k : K) := by exact_mod_cast z49.symm
  have z39 : g.derivative.coeff m ≠ 0 := by
    rw [Polynomial.coeff_derivative, z21, ← z49]
    exact mul_ne_zero z18 z56
  obtain ⟨δ₁, hδ₁, h1⟩ := q4 g k z35 z18
  obtain ⟨δ₂, hδ₂, h2⟩ := q4 g.derivative m z16 z39
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t z0 z51 => ?_⟩
  have z50 : |t| < δ₁ := by
    rw [abs_of_pos z0]
    exact lt_of_lt_of_le z51 (min_le_left _ _)
  have z88 : |t| < δ₂ := by
    rw [abs_of_pos z0]
    exact lt_of_lt_of_le z51 (min_le_right _ _)
  have z92 : |-t| < δ₁ := by simpa [abs_neg] using z50
  have z93 : |-t| < δ₂ := by simpa [abs_neg] using z88
  have z20 : g.derivative = f.derivative.comp (Polynomial.X + Polynomial.C a) := by
    dsimp [g]
    rw [Polynomial.derivative_comp]
    simp
  have z33 : g.eval t = f.eval (a + t) := by
    dsimp [g]
    rw [Polynomial.eval_comp]
    simp [add_comm]
  have z26 : g.derivative.eval t = f.derivative.eval (a + t) := by
    rw [z20, Polynomial.eval_comp]
    simp [add_comm]
  have z34 : g.eval (-t) = f.eval (a - t) := by
    dsimp [g]
    rw [Polynomial.eval_comp]
    simp [sub_eq_neg_add]
  have z27 : g.derivative.eval (-t) = f.derivative.eval (a - t) := by
    rw [z20, Polynomial.eval_comp]
    simp [sub_eq_neg_add]
  have z43 : 0 < g.eval t * (g.coeff k * t ^ k) := h1 t z0.ne' z50
  have z37 : 0 < g.derivative.eval t * (g.derivative.coeff m * t ^ m) := h2 t z0.ne' z88
  have z32 : g.derivative.coeff m = g.coeff k * (k : K) := by
    rw [Polynomial.coeff_derivative, z21, ← z49]
  have z12 : 0 < f.eval (a + t) * f.derivative.eval (a + t) := by
    rw [← z33, ← z26]
    have z83 : 0 < (g.eval t * (g.coeff k * t ^ k)) * (g.derivative.eval t * (g.derivative.coeff m * t ^ m)) :=
      mul_pos z43 z37
    have z25 : 0 < g.coeff k * t ^ k * (g.derivative.coeff m * t ^ m) := by
      rw [z32]
      have z28 : (0 : K) < k := Nat.cast_pos.mpr z36
      have z87 : 0 < (g.coeff k) ^ 2 := sq_pos_of_ne_zero z18
      have z99 : 0 < t ^ k := pow_pos z0 k
      have z100 : 0 < t ^ m := pow_pos z0 m
      have : g.coeff k * t ^ k * (g.coeff k * (k : K) * t ^ m) = (g.coeff k) ^ 2 * (k : K) * t ^ k * t ^ m := by ring
      rw [this]
      exact mul_pos (mul_pos (mul_pos z87 z28) z99) z100
    have z15 : 0 < (g.eval t * g.derivative.eval t) * (g.coeff k * t ^ k * (g.derivative.coeff m * t ^ m)) := by
      have : (g.eval t * (g.coeff k * t ^ k)) * (g.derivative.eval t * (g.derivative.coeff m * t ^ m)) =
          (g.eval t * g.derivative.eval t) * (g.coeff k * t ^ k * (g.derivative.coeff m * t ^ m)) := by ring
      rwa [← this]
    exact pos_of_mul_pos_left z15 z25.le
  have z46 : 0 < g.eval (-t) * (g.coeff k * (-t) ^ k) := h1 (-t) (neg_ne_zero.mpr z0.ne') z92
  have z38 : 0 < g.derivative.eval (-t) * (g.derivative.coeff m * (-t) ^ m) := h2 (-t) (neg_ne_zero.mpr z0.ne') z93
  have z11 : f.eval (a - t) * f.derivative.eval (a - t) < 0 := by
    rw [← z34, ← z27]
    have z83 : 0 < (g.eval (-t) * (g.coeff k * (-t) ^ k)) * (g.derivative.eval (-t) * (g.derivative.coeff m * (-t) ^ m)) :=
      mul_pos z46 z38
    have z24 : g.coeff k * (-t) ^ k * (g.derivative.coeff m * (-t) ^ m) < 0 := by
      have z68 : (-t) ^ k = (-t) ^ m * (-t) := by rw [z49, pow_succ]
      rw [z32, z68]
      have z28 : (0 : K) < k := Nat.cast_pos.mpr z36
      have z96 : 0 < (g.coeff k) ^ 2 := sq_pos_of_ne_zero z18
      have z97 : 0 < ((-t) ^ m) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero m (neg_ne_zero.mpr z0.ne'))
      have z91 : (-t) < 0 := neg_lt_zero.mpr z0
      have : g.coeff k * ((-t) ^ m * (-t)) * (g.coeff k * (k : K) * (-t) ^ m) =
          (g.coeff k) ^ 2 * (k : K) * ((-t) ^ m) ^ 2 * (-t) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos z96 z28) z97) z91
    have z15 : 0 < (g.eval (-t) * g.derivative.eval (-t)) * (g.coeff k * (-t) ^ k * (g.derivative.coeff m * (-t) ^ m)) := by
      have : (g.eval (-t) * (g.coeff k * (-t) ^ k)) * (g.derivative.eval (-t) * (g.derivative.coeff m * (-t) ^ m)) =
          (g.eval (-t) * g.derivative.eval (-t)) * (g.coeff k * (-t) ^ k * (g.derivative.coeff m * (-t) ^ m)) := by ring
      rwa [← this]
    exact neg_of_mul_pos_left z15 z24.le
  exact ⟨z12, z11⟩

lemma q6 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hIVT : ∀ (p : Polynomial K) {a b : K}, a < b → p.eval a < 0 → 0 < p.eval b →
      ∃ c : K, a < c ∧ c < b ∧ p.eval c = 0)
    (r : Polynomial K) {u v : K} (huv : u < v) (hruv : r.eval u = r.eval v)
    (hpos : ∀ c : K, u < c → c < v → 0 < r.derivative.eval c) : False := by
  set h : Polynomial K := r - Polynomial.C (r.eval u)
  have z107 : h.eval u = 0 := by simp [h]
  have z108 : h.eval v = 0 := by simp [h, hruv]
  have z7 : h.derivative = r.derivative := by simp [h]
  have z1 : h ≠ 0 := by
    intro h0
    have z104 : r.derivative = 0 := by rw [← z7, h0, Polynomial.derivative_zero]
    have hm : 0 < r.derivative.eval ((u + v) / 2) := hpos ((u + v) / 2) (by linarith) (by linarith)
    rw [z104, Polynomial.eval_zero] at hm
    exact lt_irrefl 0 hm
  obtain ⟨δ, hδ_pos, hloc_u⟩ := q5 h u z1 z107
  set t₀ := min (δ / 2) ((v - u) / 2)
  have z22 : 0 < t₀ := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr huv))
  have z70 : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  set a₀ := u + t₀
  have z72 : u < a₀ := lt_add_of_pos_right u z22
  have z60 : a₀ < v := by
    have : t₀ ≤ (v - u) / 2 := min_le_right _ _
    linarith
  have z17 : 0 < h.eval a₀ := by
    have z29 : 0 < h.eval a₀ * h.derivative.eval a₀ := (hloc_u t₀ z22 z70).1
    have z62 : 0 < h.derivative.eval a₀ := by rw [z7]; exact hpos a₀ z72 z60
    exact pos_of_mul_pos_left z29 z62.le
  classical
  set S : Finset K := h.roots.toFinset.filter (fun x => a₀ < x ∧ x ≤ v)
  have z74 : v ∈ S := by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots z1]
    exact ⟨z108, z60, le_rfl⟩
  have z47 : S.Nonempty := ⟨v, z74⟩
  set w := S.min' z47
  have z5 : w ∈ S := Finset.min'_mem S z47
  have z59 : h.eval w = 0 := by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots z1] at z5
    exact z5.1
  have z90 : a₀ < w := (Finset.mem_filter.mp z5).2.1
  have z76 : w ≤ v := (Finset.mem_filter.mp z5).2.2
  have z75 : ∀ x : K, a₀ ≤ x → x < w → 0 < h.eval x := by
    intro x z102 z52
    rcases eq_or_lt_of_le z102 with rfl | z31
    · exact z17
    · by_contra hxle
      have z84 : h.eval x ≠ 0 := by
        intro z114
        have z115 : x ∈ S := by
          rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots z1]
          exact ⟨z114, z31, le_trans z52.le z76⟩
        have z8 : w ≤ x := Finset.min'_le S x z115
        exact not_lt.mpr z8 z52
      have z77 : h.eval x < 0 := lt_of_le_of_ne (not_lt.mp hxle) z84
      obtain ⟨c, hac, hcx, hc0⟩ := hIVT (-h) z31 (by simpa using z17) (by simpa using z77)
      have z103 : c ∈ S := by
        rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots z1]
        refine ⟨?_, hac, le_trans (lt_trans hcx z52).le z76⟩
        simpa using hc0
      have z8 : w ≤ c := Finset.min'_le S c z103
      exact not_lt.mpr z8 (lt_trans hcx z52)
  obtain ⟨ε, hε_pos, hloc_w⟩ := q5 h w z1 z59
  set t₁ := min (ε / 2) ((w - a₀) / 2)
  have z23 : 0 < t₁ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr z90))
  have z71 : t₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  set y := w - t₁
  have z86 : a₀ < y := by
    have : t₁ ≤ (w - a₀) / 2 := min_le_right _ _
    linarith
  have z89 : y < w := sub_lt_self w z23
  have z78 : 0 < h.eval y := z75 y z86.le z89
  have z55 : 0 < h.derivative.eval y := by
    rw [z7]
    exact hpos y (lt_trans z72 z86) (lt_of_lt_of_le z89 z76)
  have z41 : h.eval y * h.derivative.eval y < 0 := (hloc_w t₁ z23 z71).2
  exact lt_irrefl 0 (lt_trans (mul_pos z78 z55) z41)

lemma q7 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hIVT : ∀ (p : Polynomial K) {a b : K}, a < b → p.eval a < 0 → 0 < p.eval b →
      ∃ c : K, a < c ∧ c < b ∧ p.eval c = 0)
    (r : Polynomial K) {u v : K} (huv : u < v) (hruv : r.eval u = r.eval v) :
    ∃ c : K, u < c ∧ c < v ∧ r.derivative.eval c = 0 := by
  by_contra hno
  push Not at hno
  set m := (u + v) / 2
  have z73 : u < m := by dsimp [m]; linarith
  have z65 : m < v := by dsimp [m]; linarith
  have z81 : r.derivative.eval m ≠ 0 := hno m z73 z65
  rcases lt_trichotomy (r.derivative.eval m) 0 with z9 | z111 | z10
  · have z42 : ∀ c : K, u < c → c < v → r.derivative.eval c < 0 := by
      intro c z4 z3
      rcases lt_trichotomy c m with z19 | rfl | z64
      · by_contra hge
        have z14 : 0 < r.derivative.eval c := lt_of_le_of_ne (not_lt.mp hge) (hno c z4 z3).symm
        obtain ⟨z, hcz, hzm, hz0⟩ := hIVT (-r.derivative) z19 (by simpa using z14) (by simpa using z9)
        exact hno z (lt_trans z4 hcz) (lt_trans hzm z65) (by simpa using hz0)
      · exact z9
      · by_contra hge
        have z14 : 0 < r.derivative.eval c := lt_of_le_of_ne (not_lt.mp hge) (hno c z4 z3).symm
        obtain ⟨z, hmz, hzc, hz0⟩ := hIVT r.derivative z64 z9 z14
        exact hno z (lt_trans z73 hmz) (lt_trans hzc z3) hz0
    have z45 : ∀ c : K, u < c → c < v → 0 < (-r).derivative.eval c := by
      intro c z4 z3
      rw [Polynomial.derivative_neg, Polynomial.eval_neg]
      exact neg_pos.mpr (z42 c z4 z3)
    exact q6 hIVT (-r) huv (by simp [hruv]) z45
  · exact z81 z111
  · have z44 : ∀ c : K, u < c → c < v → 0 < r.derivative.eval c := by
      intro c z4 z3
      rcases lt_trichotomy c m with z19 | rfl | z64
      · by_contra z8
        have z13 : r.derivative.eval c < 0 := lt_of_le_of_ne (not_lt.mp z8) (hno c z4 z3)
        obtain ⟨z, hcz, hzm, hz0⟩ := hIVT r.derivative z19 z13 z10
        exact hno z (lt_trans z4 hcz) (lt_trans hzm z65) hz0
      · exact z10
      · by_contra z8
        have z13 : r.derivative.eval c < 0 := lt_of_le_of_ne (not_lt.mp z8) (hno c z4 z3)
        obtain ⟨z, hmz, hzc, hz0⟩ := hIVT (-r.derivative) z64 (by simpa using z10) (by simpa using z13)
        exact hno z (lt_trans z73 hmz) (lt_trans hzc z3) (by simpa using hz0)
    exact q6 hIVT r huv hruv z44


theorem OMA.solution : OMA.R_Hilbert17_hilbert_17th_problem_R1_H3_R1.H2 := by
  intro K _ _ _ z1
  refine ⟨?_, q3⟩
  intro p u v z3
  set r : Polynomial K := Polynomial.C (v - u) * p - Polynomial.C (p.eval v - p.eval u) * Polynomial.X
  have z2 : r.eval u = r.eval v := by
    dsimp [r]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  obtain ⟨c, huc, hcv, hc0⟩ := q7 z1 r z3 z2
  refine ⟨c, huc, hcv, ?_⟩
  have z0 : r.derivative = Polynomial.C (v - u) * p.derivative - Polynomial.C (p.eval v - p.eval u) := by
    dsimp [r]
    simp
  rw [z0] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hc0
  linarith
