import OMAStatements.S_mse2253197_frieze_column_minimax
import Mathlib

/-!
# Proof of `mse2253197-frieze-column-minimax`

We prove that for every `m ≥ 2`, the maximum over all positive integer friezes `a` of height `m`
of the least column maximum `min_{j ≥ 1} max_{1 ≤ i ≤ m} a i j` equals `Nat.fib ((m + 1) / 2)`.

Key ingredients:
1. Binary tree triangulations `Tri t` of `(t + 2)`-gons with 2D coordinate vectors satisfying
   the Plücker identity (`det2_plucker`), yielding positive friezes of height `t + 1`.
2. A two-variable Fibonacci linear bound on `Tri t` and a tree-centroid theorem giving a column
   bounded by `Nat.fib ((t + 2) / 2)` for every triangulation.
3. A bijection between positive friezes of height `m` and `Tri (m - 1)` via anti-periodicity
   (`frieze_has_vec`) and ear removal (`exists_one_row2`, `exists_tri_of_vec`).
4. The alternating zigzag triangulation `zig (m - 1)` matching the upper bound via d'Ocagne's
   identity (`zig_lower`).

Source: https://math.stackexchange.com/questions/2253197/a-conjecture-about-special-linear-group-and-fibonacci-number
-/

open OMA.S_mse2253197_frieze_column_minimax

namespace FriezeColumnMinimax

/-! ### 1. 2D determinant, Plücker identity, and Fibonacci identities -/

private def det2 (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

private lemma det2_self (p : ℤ × ℤ) : det2 p p = 0 := by simp [det2]; ring
private lemma det2_swap (p q : ℤ × ℤ) : det2 q p = -det2 p q := by simp [det2]; ring
private lemma det2_neg_left (p q : ℤ × ℤ) : det2 (-p) q = -det2 p q := by simp [det2]; ring
private lemma det2_neg_right (p q : ℤ × ℤ) : det2 p (-q) = -det2 p q := by simp [det2]; ring
private lemma det2_add_right (p q r : ℤ × ℤ) : det2 p (q + r) = det2 p q + det2 p r := by
  simp [det2]; ring
private lemma det2_smul_right (c : ℤ) (p q : ℤ × ℤ) : det2 p (c • q) = c * det2 p q := by
  simp [det2]; ring
private lemma det2_plucker (p q r s : ℤ × ℤ) :
    det2 p r * det2 q s - det2 p s * det2 q r = det2 p q * det2 r s := by
  simp [det2]; ring

private lemma det2_basis (p q w : ℤ × ℤ) (h : det2 p q = 1) :
    w = det2 w q • p + det2 p w • q := by
  have h' : p.1 * q.2 - p.2 * q.1 = 1 := h
  apply Prod.ext
  · change w.1 = (w.1 * q.2 - w.2 * q.1) * p.1 + (p.1 * w.2 - p.2 * w.1) * q.1
    linear_combination -w.1 * h'
  · change w.2 = (w.1 * q.2 - w.2 * q.1) * p.2 + (p.1 * w.2 - p.2 * w.1) * q.2
    linear_combination -w.2 * h'

private lemma fib_step_int (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib n := by
  have h := Nat.fib_add_two (n := n)
  omega

/-- d'Ocagne's identity: `F_a * F_{b+1} - F_{a+1} * F_b = (-1)^b * F_{a - b}` for `b ≤ a`. -/
private lemma fib_docagne_abs (a b : ℕ) (h : b ≤ a) :
    |(Nat.fib a : ℤ) * Nat.fib (b + 1) - Nat.fib (a + 1) * Nat.fib b| = Nat.fib (a - b) := by
  induction b generalizing a with
  | zero => simp [abs_of_nonneg (show (0 : ℤ) ≤ Nat.fib a from Nat.cast_nonneg _)]
  | succ b ih =>
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have heq : (Nat.fib (a' + 1) : ℤ) * Nat.fib (b + 2) - Nat.fib (a' + 2) * Nat.fib (b + 1) =
        -((Nat.fib a' : ℤ) * Nat.fib (b + 1) - Nat.fib (a' + 1) * Nat.fib b) := by
      rw [fib_step_int b, fib_step_int a']; ring
    rw [heq, abs_neg, ih a' (by omega), show a' + 1 - (b + 1) = a' - b by omega]

/-- Product-sum identity for `|det2 (F_a, F_{a+1}) (F_b, F_{b+1})|`. -/
private lemma fib_pair_det_abs (a b : ℕ) :
    |det2 ((Nat.fib a : ℤ), Nat.fib (a + 1)) (Nat.fib b, Nat.fib (b + 1))| =
      Nat.fib (if b ≤ a then a - b else b - a) := by
  simp only [det2]
  split_ifs with h
  · exact fib_docagne_abs a b h
  · rw [show (Nat.fib a : ℤ) * Nat.fib (b + 1) - Nat.fib (a + 1) * Nat.fib b =
        -((Nat.fib b : ℤ) * Nat.fib (a + 1) - Nat.fib (b + 1) * Nat.fib a) by ring, abs_neg]
    exact fib_docagne_abs b a (by omega)

/-- Sum-of-indices identity: `F_a * F_{b+1} + F_{a+1} * F_b = F_{a + b + 1}` (wait: `F_a F_b + F_{a+1} F_{b+1} = F_{a+b+1}`!). -/
private lemma fib_add_pair (a b : ℕ) :
    (Nat.fib a : ℤ) * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1) = Nat.fib (a + b + 1) := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have h1 := ih a
    have h2 := ih (a + 1)
    have hr : (Nat.fib a : ℤ) * Nat.fib (b + 1) + Nat.fib (a + 1) * Nat.fib (b + 2) =
        (Nat.fib (a + 1) : ℤ) * Nat.fib b + Nat.fib (a + 2) * Nat.fib (b + 1) := by
      rw [fib_step_int b, fib_step_int a]; ring
    rw [hr, h2, show a + 1 + b + 1 = a + (b + 1) + 1 by omega]

/-! ### 2. Triangulations of convex polygons and Conway–Coxeter coordinates -/

private inductive Tri : ℕ → Type
  | edge : Tri 0
  | node {k1 k2 : ℕ} (L : Tri k1) (R : Tri k2) : Tri (k1 + k2 + 1)

namespace Tri

private def coord : ∀ {t : ℕ}, Tri t → ℕ → ℤ × ℤ
  | _, .edge, 0 => (1, 0)
  | _, .edge, _ => (0, 1)
  | _, .node (k1 := k1) L R, w =>
      if w ≤ k1 + 1 then
        let p := L.coord w
        (p.1 + p.2, p.2)
      else
        let q := R.coord (w - (k1 + 1))
        (q.1, q.1 + q.2)

private lemma coord_cast {a b : ℕ} (h : a = b) (T : Tri a) (w : ℕ) :
    (h ▸ T).coord w = T.coord w := by
  subst h; rfl

private def coordExt {t : ℕ} (T : Tri t) (w : ℕ) : ℤ × ℤ :=
  if Even (w / (t + 2)) then T.coord (w % (t + 2)) else -T.coord (w % (t + 2))

private def det {t : ℕ} (T : Tri t) (u v : ℕ) : ℤ := det2 (T.coord u) (T.coord v)
private def detExt {t : ℕ} (T : Tri t) (u v : ℕ) : ℤ := det2 (T.coordExt u) (T.coordExt v)

private lemma coord_zero {t : ℕ} (T : Tri t) : T.coord 0 = (1, 0) := by
  induction T with
  | edge => rfl
  | node L R ihL _ => simp [coord, ihL]

private lemma coord_last {t : ℕ} (T : Tri t) : T.coord (t + 1) = (0, 1) := by
  induction T with
  | edge => rfl
  | @node k1 k2 L R _ ihR =>
    simp only [coord, show ¬(k1 + k2 + 1 + 1 ≤ k1 + 1) by omega, ↓reduceIte]
    have hsub : k1 + k2 + 1 + 1 - (k1 + 1) = k2 + 1 := by omega
    rw [hsub, ihR]; simp

private lemma coord_node_left {k1 k2 : ℕ} (L : Tri k1) (R : Tri k2) {w : ℕ} (hw : w ≤ k1 + 1) :
    (node L R).coord w = ((L.coord w).1 + (L.coord w).2, (L.coord w).2) := by
  simp [coord, hw]

private lemma coord_node_right {k1 k2 : ℕ} (L : Tri k1) (R : Tri k2) {w : ℕ}
    (hw1 : k1 + 1 ≤ w) :
    (node L R).coord w =
      ((R.coord (w - (k1 + 1))).1, (R.coord (w - (k1 + 1))).1 + (R.coord (w - (k1 + 1))).2) := by
  by_cases h : w = k1 + 1
  · subst h; simp [coord, L.coord_last, R.coord_zero]
  · simp [coord, show ¬(w ≤ k1 + 1) by omega]

private lemma coord_nonneg {t : ℕ} (T : Tri t) (w : ℕ) :
    0 ≤ (T.coord w).1 ∧ 0 ≤ (T.coord w).2 := by
  induction T generalizing w with
  | edge => rcases w with _ | _ <;> simp [coord]
  | @node k1 k2 L R ihL ihR =>
    by_cases hle : w ≤ k1 + 1
    · rw [coord_node_left L R hle]; have h := ihL w; constructor <;> omega
    · rw [coord_node_right L R (by omega)]; have h := ihR (w - (k1 + 1)); constructor <;> omega

private lemma coord_pos {t : ℕ} (T : Tri t) {w : ℕ} (h1 : 1 ≤ w) (h2 : w ≤ t) :
    0 < (T.coord w).1 ∧ 0 < (T.coord w).2 := by
  induction T generalizing w with
  | edge => omega
  | @node k1 k2 L R ihL ihR =>
    by_cases hle : w ≤ k1 + 1
    · rw [coord_node_left L R hle]
      by_cases heq : w = k1 + 1
      · subst heq; rw [L.coord_last]; omega
      · have h := ihL h1 (by omega); constructor <;> omega
    · rw [coord_node_right L R (by omega)]
      have h := ihR (w := w - (k1 + 1)) (by omega) (by omega)
      constructor <;> omega

private lemma det_adj {t : ℕ} (T : Tri t) {u : ℕ} (hu : u ≤ t) :
    T.det u (u + 1) = 1 := by
  induction T generalizing u with
  | edge =>
    have : u = 0 := by omega
    subst this; decide
  | @node k1 k2 L R ihL ihR =>
    unfold det
    by_cases h1 : u < k1 + 1
    · rw [coord_node_left L R (by omega), coord_node_left L R (by omega)]
      have h := ihL (u := u) (by omega)
      simp only [det, det2] at h ⊢; linarith
    · by_cases h2 : u = k1 + 1
      · subst h2
        rw [coord_node_right L R le_rfl, coord_node_right L R (by omega)]
        have hsub : k1 + 1 + 1 - (k1 + 1) = 1 := by omega
        simp only [Nat.sub_self, hsub]
        have h := ihR (u := 0) (by omega)
        simp only [det, det2] at h ⊢; linarith
      · rw [coord_node_right L R (by omega), coord_node_right L R (by omega)]
        have hsub : u + 1 - (k1 + 1) = (u - (k1 + 1)) + 1 := by omega
        rw [hsub]
        have h := ihR (u := u - (k1 + 1)) (by omega)
        simp only [det, det2] at h ⊢; linarith

private lemma det_pos {t : ℕ} (T : Tri t) {u v : ℕ} (huv : u < v) (hv : v ≤ t + 1) :
    0 < T.det u v := by
  induction T generalizing u v with
  | edge =>
    have : u = 0 ∧ v = 1 := by omega
    rw [this.1, this.2]; decide
  | @node k1 k2 L R ihL ihR =>
    unfold det
    by_cases hvL : v ≤ k1 + 1
    · rw [coord_node_left L R (by omega), coord_node_left L R hvL]
      have h := ihL huv hvL
      simp only [det, det2] at h ⊢; linarith
    · by_cases huR : k1 + 1 ≤ u
      · rw [coord_node_right L R huR, coord_node_right L R (by omega)]
        have h := ihR (u := u - (k1 + 1)) (v := v - (k1 + 1)) (by omega) (by omega)
        simp only [det, det2] at h ⊢; linarith
      · rw [coord_node_left L R (by omega), coord_node_right L R (by omega)]
        simp only [det2]
        have hp := L.coord_nonneg u
        have hq := R.coord_nonneg (v - (k1 + 1))
        rcases eq_or_lt_of_le (show v - (k1 + 1) ≤ k2 + 1 by omega) with hveq | hvlt
        · rw [hveq, R.coord_last]
          rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu1
          · rw [L.coord_zero]; norm_num
          · have hp1 := L.coord_pos hu1 (by omega); nlinarith
        · have hq1 := R.coord_pos (w := v - (k1 + 1)) (by omega) (by omega)
          rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu1
          · rw [L.coord_zero]; simp; linarith
          · have hp1 := L.coord_pos hu1 (by omega); nlinarith

private lemma coordExt_add_period {t : ℕ} (T : Tri t) (w : ℕ) :
    T.coordExt (w + (t + 2)) = -T.coordExt w := by
  unfold coordExt
  rw [Nat.add_mod_right, Nat.add_div_right w (by omega)]
  by_cases h : Even (w / (t + 2))
  · have h' : ¬ Even (w / (t + 2) + 1) := by rwa [Nat.even_add_one, not_not]
    simp [h, h']
  · have h' : Even (w / (t + 2) + 1) := by rwa [Nat.even_add_one]
    simp [h, h']

private lemma detExt_add_period_left {t : ℕ} (T : Tri t) (u v : ℕ) :
    T.detExt (u + (t + 2)) v = -T.detExt u v := by
  simp [detExt, coordExt_add_period, det2_neg_left]

private lemma detExt_add_period_right {t : ℕ} (T : Tri t) (u v : ℕ) :
    T.detExt u (v + (t + 2)) = -T.detExt u v := by
  simp [detExt, coordExt_add_period, det2_neg_right]

private lemma detExt_shift {t : ℕ} (T : Tri t) (u v : ℕ) :
    T.detExt (u + (t + 2)) (v + (t + 2)) = T.detExt u v := by
  rw [detExt_add_period_left, detExt_add_period_right, neg_neg]

private lemma detExt_eq_det {t : ℕ} (T : Tri t) {u v : ℕ} (hu : u ≤ t + 1) (hv : v ≤ t + 1) :
    T.detExt u v = T.det u v := by
  unfold detExt det coordExt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  simp

private lemma detExt_shift_mul {t : ℕ} (T : Tri t) (u v k : ℕ) :
    T.detExt (u + k * (t + 2)) (v + k * (t + 2)) = T.detExt u v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show u + (k + 1) * (t + 2) = (u + k * (t + 2)) + (t + 2) by ring,
        show v + (k + 1) * (t + 2) = (v + k * (t + 2)) + (t + 2) by ring,
        detExt_shift, ih]

private lemma detExt_red {t : ℕ} (T : Tri t) (u i : ℕ) :
    T.detExt u (u + i) = T.detExt (u % (t + 2)) (u % (t + 2) + i) := by
  set n := t + 2
  set r := u % n
  set k := u / n
  have h1 : u = r + k * n := by have h := Nat.div_add_mod u n; dsimp only [r, k]; linarith
  have h2 : u + i = (r + i) + k * n := by linarith
  rw [h2, h1]
  exact T.detExt_shift_mul r (r + i) k

private lemma detExt_pos {t : ℕ} (T : Tri t) (u i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ t + 1) :
    0 < T.detExt u (u + i) := by
  rw [T.detExt_red]
  set r := u % (t + 2)
  have hr : r < t + 2 := Nat.mod_lt u (by omega)
  by_cases hle : r + i < t + 2
  · rw [T.detExt_eq_det (by omega) (by omega)]
    exact T.det_pos (by omega) (by omega)
  · rw [show r + i = (r + i - (t + 2)) + (t + 2) by omega,
        T.detExt_add_period_right, T.detExt_eq_det (by omega) (by omega)]
    unfold det; rw [det2_swap, neg_neg]
    exact T.det_pos (by omega) (by omega)

private lemma detExt_one {t : ℕ} (T : Tri t) (u : ℕ) : T.detExt u (u + 1) = 1 := by
  rw [T.detExt_red]
  set r := u % (t + 2)
  have hr : r < t + 2 := Nat.mod_lt u (by omega)
  by_cases hlt : r < t + 1
  · rw [T.detExt_eq_det (by omega) (by omega)]
    exact T.det_adj (by omega)
  · have hr_eq : r = t + 1 := by omega
    rw [hr_eq, show t + 1 + 1 = 0 + (t + 2) by omega, T.detExt_add_period_right,
        T.detExt_eq_det (by omega) (by omega)]
    simp [det, T.coord_last, T.coord_zero, det2]

private lemma detExt_m {t : ℕ} (T : Tri t) (u : ℕ) : T.detExt u (u + (t + 1)) = 1 := by
  have h := T.detExt_one (u + (t + 1))
  rw [show u + (t + 1) + 1 = u + (t + 2) by omega, T.detExt_add_period_right] at h
  unfold detExt at h ⊢
  rw [det2_swap] at h; linarith

private def toFrieze {t : ℕ} (T : Tri t) (i j : ℕ) : ℤ :=
  T.detExt (j - 1) (j - 1 + i)

private lemma isPosFrieze_toFrieze {t : ℕ} (T : Tri t) :
    IsPosFrieze (t + 1) T.toFrieze := by
  refine ⟨fun i j hi1 hi2 _ => T.detExt_pos (j - 1) i hi1 hi2,
    fun j _ => ⟨T.detExt_one (j - 1), T.detExt_m (j - 1)⟩, ?_⟩
  intro i j hi1 hi2 _
  unfold toFrieze
  rw [show j + 1 - 1 = j - 1 + 1 by omega,
      show j - 1 + 1 + (i - 1) = j - 1 + i by omega,
      show j - 1 + 1 + i = j - 1 + (i + 1) by omega]
  have hp := det2_plucker (T.coordExt (j - 1)) (T.coordExt (j - 1 + 1))
    (T.coordExt (j - 1 + i)) (T.coordExt (j - 1 + (i + 1)))
  have ha : T.detExt (j - 1) (j - 1 + 1) = 1 := T.detExt_one (j - 1)
  have hb : T.detExt (j - 1 + i) (j - 1 + (i + 1)) = 1 := by
    simpa [show j - 1 + i + 1 = j - 1 + (i + 1) by omega] using T.detExt_one (j - 1 + i)
  simp only [detExt] at ha hb ⊢
  rw [ha, hb] at hp; linarith

/-! ### 3. Fibonacci linear bound and centroid lemma -/

private lemma linear_bound {t : ℕ} (T : Tri t) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {w : ℕ} (hw : w ≤ t + 1) :
    x * (T.coord w).1 + y * (T.coord w).2 ≤
      max x y * (Nat.fib (t + 1) : ℤ) + min x y * (Nat.fib t : ℤ) := by
  induction T generalizing x y w with
  | edge => rcases w with _ | w <;> simp [coord]
  | @node k1 k2 L R ihL ihR =>
    by_cases hle : w ≤ k1 + 1
    · rw [coord_node_left L R hle]
      have hrw : x * ((L.coord w).1 + (L.coord w).2) + y * (L.coord w).2 =
          x * (L.coord w).1 + (x + y) * (L.coord w).2 := by ring
      rw [hrw]
      have hih := ihL x (x + y) hx (by linarith) hle
      rw [max_eq_right (by linarith), min_eq_left (by linarith)] at hih
      have hsum : (x + y) * (Nat.fib (k1 + 1) : ℤ) + x * (Nat.fib k1 : ℤ) =
          x * (Nat.fib (k1 + 2) : ℤ) + y * (Nat.fib (k1 + 1) : ℤ) := by
        rw [fib_step_int k1]; ring
      rw [hsum] at hih
      have h1 : (Nat.fib (k1 + 2) : ℤ) ≤ Nat.fib (k1 + k2 + 2) := by
        exact_mod_cast Nat.fib_mono (by omega : k1 + 2 ≤ k1 + k2 + 2)
      have h2 : (Nat.fib (k1 + 1) : ℤ) ≤ Nat.fib (k1 + k2 + 1) := by
        exact_mod_cast Nat.fib_mono (by omega : k1 + 1 ≤ k1 + k2 + 1)
      have h3 : (Nat.fib (k1 + 1) : ℤ) ≤ Nat.fib (k1 + 2) := by
        exact_mod_cast Nat.fib_mono (by omega : k1 + 1 ≤ k1 + 2)
      by_cases hyx : y ≤ x
      · rw [max_eq_left hyx, min_eq_right hyx]; nlinarith
      · have hxy : x ≤ y := le_of_not_ge hyx
        rw [max_eq_right hxy, min_eq_left hxy]; nlinarith
    · rw [coord_node_right L R (by omega)]
      have hrw : x * (R.coord (w - (k1 + 1))).1 +
          y * ((R.coord (w - (k1 + 1))).1 + (R.coord (w - (k1 + 1))).2) =
          (x + y) * (R.coord (w - (k1 + 1))).1 + y * (R.coord (w - (k1 + 1))).2 := by ring
      rw [hrw]
      have hih := ihR (x + y) y (by linarith) hy (w := w - (k1 + 1)) (by omega)
      rw [max_eq_left (by linarith), min_eq_right (by linarith)] at hih
      have hsum : (x + y) * (Nat.fib (k2 + 1) : ℤ) + y * (Nat.fib k2 : ℤ) =
          x * (Nat.fib (k2 + 1) : ℤ) + y * (Nat.fib (k2 + 2) : ℤ) := by
        rw [fib_step_int k2]; ring
      rw [hsum] at hih
      have h1 : (Nat.fib (k2 + 2) : ℤ) ≤ Nat.fib (k1 + k2 + 2) := by
        exact_mod_cast Nat.fib_mono (by omega : k2 + 2 ≤ k1 + k2 + 2)
      have h2 : (Nat.fib (k2 + 1) : ℤ) ≤ Nat.fib (k1 + k2 + 1) := by
        exact_mod_cast Nat.fib_mono (by omega : k2 + 1 ≤ k1 + k2 + 1)
      have h3 : (Nat.fib (k2 + 1) : ℤ) ≤ Nat.fib (k2 + 2) := by
        exact_mod_cast Nat.fib_mono (by omega : k2 + 1 ≤ k2 + 2)
      by_cases hyx : y ≤ x
      · rw [max_eq_left hyx, min_eq_right hyx]; nlinarith
      · have hxy : x ≤ y := le_of_not_ge hyx
        rw [max_eq_right hxy, min_eq_left hxy]; nlinarith

private lemma coord_1_le_fib {t : ℕ} (T : Tri t) {w : ℕ} (hw : w ≤ t + 1) :
    (T.coord w).1 ≤ Nat.fib (t + 1) := by
  simpa using T.linear_bound 1 0 (by norm_num) (by norm_num) hw

private lemma coord_2_le_fib {t : ℕ} (T : Tri t) {w : ℕ} (hw : w ≤ t + 1) :
    (T.coord w).2 ≤ Nat.fib (t + 1) := by
  simpa using T.linear_bound 0 1 (by norm_num) (by norm_num) hw

private lemma coord_sum_le_fib {t : ℕ} (T : Tri t) {w : ℕ} (hw : w ≤ t + 1) :
    (T.coord w).1 + (T.coord w).2 ≤ Nat.fib (t + 2) := by
  have h := T.linear_bound 1 1 (by norm_num) (by norm_num) hw
  have hfib := fib_step_int t
  simp only [max_self, min_self, one_mul] at h; linarith

private def CoveredBy (p0 p1 p2 : ℤ × ℤ) {tA tB tC : ℕ}
    (A : Tri tA) (B : Tri tB) (C : Tri tC) (S : Set (ℤ × ℤ)) : Prop :=
  ∀ q : ℤ × ℤ, q ∈ S ↔
    (∃ w ≤ tA + 1, q = (A.coord w).1 • p0 + (A.coord w).2 • p1 ∨
                   q = -((A.coord w).1 • p0 + (A.coord w).2 • p1)) ∨
    (∃ w ≤ tB + 1, q = (B.coord w).1 • p1 + (B.coord w).2 • p2 ∨
                   q = -((B.coord w).1 • p1 + (B.coord w).2 • p2)) ∨
    (∃ w ≤ tC + 1, q = (C.coord w).1 • p2 + (C.coord w).2 • (-p0) ∨
                   q = -((C.coord w).1 • p2 + (C.coord w).2 • (-p0)))

private lemma mem_p1_of_covered {p0 p1 p2 : ℤ × ℤ} {tA tB tC : ℕ}
    {A : Tri tA} {B : Tri tB} {C : Tri tC} {S : Set (ℤ × ℤ)}
    (hcov : CoveredBy p0 p1 p2 A B C S) : p1 ∈ S := by
  rw [hcov]; right; left; exact ⟨0, by omega, Or.inl (by simp [B.coord_zero])⟩

private lemma covered_rotate {p0 p1 p2 : ℤ × ℤ} {tA tB tC : ℕ}
    (A : Tri tA) (B : Tri tB) (C : Tri tC) {S : Set (ℤ × ℤ)}
    (hcov : CoveredBy p0 p1 p2 A B C S) :
    CoveredBy p1 p2 (-p0) B C A S := by
  intro q; rw [hcov q]
  constructor
  · rintro (⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩)
    · right; right; exact ⟨w, hw, Or.inr (by rw [h]; ext <;> simp <;> ring)⟩
    · right; right; exact ⟨w, hw, Or.inl (by rw [h]; ext <;> simp <;> ring)⟩
    · left; exact ⟨w, hw, Or.inl h⟩
    · left; exact ⟨w, hw, Or.inr h⟩
    · right; left; exact ⟨w, hw, Or.inl h⟩
    · right; left; exact ⟨w, hw, Or.inr h⟩
  · rintro (⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩)
    · right; left; exact ⟨w, hw, Or.inl h⟩
    · right; left; exact ⟨w, hw, Or.inr h⟩
    · right; right; exact ⟨w, hw, Or.inl h⟩
    · right; right; exact ⟨w, hw, Or.inr h⟩
    · left; exact ⟨w, hw, Or.inr (by rw [h]; ext <;> simp <;> ring)⟩
    · left; exact ⟨w, hw, Or.inl (by rw [h]; ext <;> simp <;> ring)⟩

private lemma covered_step_A {p0 p1 p2 : ℤ × ℤ} {k1 k2 tB tC : ℕ}
    (L : Tri k1) (R : Tri k2) (B : Tri tB) (C : Tri tC) {S : Set (ℤ × ℤ)}
    (hrel : p1 = p0 + p2)
    (hcov : CoveredBy p0 p1 p2 (node L R) B C S) :
    CoveredBy p0 (p0 + p1) p1 L R (node B C) S := by
  intro q; rw [hcov q]
  constructor
  · rintro (⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩)
    · by_cases hle : w ≤ k1 + 1
      · left; exact ⟨w, hle, Or.inl (by rw [h, coord_node_left L R hle]; ext <;> simp <;> ring)⟩
      · right; left; exact ⟨w - (k1 + 1), by omega,
          Or.inl (by rw [h, coord_node_right L R (by omega)]; ext <;> simp <;> ring)⟩
    · by_cases hle : w ≤ k1 + 1
      · left; exact ⟨w, hle, Or.inr (by rw [h, coord_node_left L R hle]; ext <;> simp <;> ring)⟩
      · right; left; exact ⟨w - (k1 + 1), by omega,
          Or.inr (by rw [h, coord_node_right L R (by omega)]; ext <;> simp <;> ring)⟩
    · right; right; exact ⟨w, by omega,
        Or.inl (by rw [h, coord_node_left B C hw, hrel]; ext <;> simp <;> ring)⟩
    · right; right; exact ⟨w, by omega,
        Or.inr (by rw [h, coord_node_left B C hw, hrel]; ext <;> simp <;> ring)⟩
    · right; right; exact ⟨w + (tB + 1), by omega, Or.inl (by
        rw [h, coord_node_right B C (by omega), show w + (tB + 1) - (tB + 1) = w by omega, hrel]
        ext <;> simp <;> ring)⟩
    · right; right; exact ⟨w + (tB + 1), by omega, Or.inr (by
        rw [h, coord_node_right B C (by omega), show w + (tB + 1) - (tB + 1) = w by omega, hrel]
        ext <;> simp <;> ring)⟩
  · rintro (⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩)
    · left; exact ⟨w, by omega, Or.inl (by rw [h, coord_node_left L R hw]; ext <;> simp <;> ring)⟩
    · left; exact ⟨w, by omega, Or.inr (by rw [h, coord_node_left L R hw]; ext <;> simp <;> ring)⟩
    · left; exact ⟨w + (k1 + 1), by omega, Or.inl (by
        rw [h, coord_node_right L R (by omega), show w + (k1 + 1) - (k1 + 1) = w by omega]
        ext <;> simp <;> ring)⟩
    · left; exact ⟨w + (k1 + 1), by omega, Or.inr (by
        rw [h, coord_node_right L R (by omega), show w + (k1 + 1) - (k1 + 1) = w by omega]
        ext <;> simp <;> ring)⟩
    · by_cases hle : w ≤ tB + 1
      · right; left; exact ⟨w, hle,
          Or.inl (by rw [h, coord_node_left B C hle, hrel]; ext <;> simp <;> ring)⟩
      · right; right; exact ⟨w - (tB + 1), by omega,
          Or.inl (by rw [h, coord_node_right B C (by omega), hrel]; ext <;> simp <;> ring)⟩
    · by_cases hle : w ≤ tB + 1
      · right; left; exact ⟨w, hle,
          Or.inr (by rw [h, coord_node_left B C hle, hrel]; ext <;> simp <;> ring)⟩
      · right; right; exact ⟨w - (tB + 1), by omega,
          Or.inr (by rw [h, coord_node_right B C (by omega), hrel]; ext <;> simp <;> ring)⟩

private lemma det_bound_from_covered {p0 p1 p2 : ℤ × ℤ} {tA tB tC N : ℕ}
    (A : Tri tA) (B : Tri tB) (C : Tri tC) {S : Set (ℤ × ℤ)}
    (hsum : tA + tB + tC + 1 = N)
    (h01 : det2 p0 p1 = 1) (h12 : det2 p1 p2 = 1) (_h02 : det2 p0 p2 = 1)
    (hA : tA ≤ N / 2) (hB : tB ≤ N / 2) (hC : 3 * tC ≤ N - 1)
    (hcov : CoveredBy p0 p1 p2 A B C S) :
    ∀ q ∈ S, |det2 p1 q| ≤ Nat.fib ((N + 2) / 2) := by
  intro q hq
  have hC_fib : Nat.fib (tC + 2) ≤ Nat.fib ((N + 2) / 2) := by
    by_cases hC0 : tC = 0
    · subst hC0
      have := Nat.fib_mono (show 1 ≤ (N + 2) / 2 by omega)
      simpa using this
    · exact Nat.fib_mono (by omega)
  have hA_fib : Nat.fib (tA + 1) ≤ Nat.fib ((N + 2) / 2) := Nat.fib_mono (by omega)
  have hB_fib : Nat.fib (tB + 1) ≤ Nat.fib ((N + 2) / 2) := Nat.fib_mono (by omega)
  have hneg : ∀ r : ℤ × ℤ, |det2 p1 (-r)| = |det2 p1 r| := fun r => by
    rw [det2_neg_right, abs_neg]
  rw [hcov] at hq
  rcases hq with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl | rfl⟩
  · have hd : det2 p1 ((A.coord w).1 • p0 + (A.coord w).2 • p1) = -(A.coord w).1 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_swap, h01, det2_self]; ring
    rw [hd, abs_neg, abs_of_nonneg (A.coord_nonneg w).1]
    exact le_trans (A.coord_1_le_fib hw) (by exact_mod_cast hA_fib)
  · rw [hneg]
    have hd : det2 p1 ((A.coord w).1 • p0 + (A.coord w).2 • p1) = -(A.coord w).1 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_swap, h01, det2_self]; ring
    rw [hd, abs_neg, abs_of_nonneg (A.coord_nonneg w).1]
    exact le_trans (A.coord_1_le_fib hw) (by exact_mod_cast hA_fib)
  · have hd : det2 p1 ((B.coord w).1 • p1 + (B.coord w).2 • p2) = (B.coord w).2 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, h12]; ring
    rw [hd, abs_of_nonneg (B.coord_nonneg w).2]
    exact le_trans (B.coord_2_le_fib hw) (by exact_mod_cast hB_fib)
  · rw [hneg]
    have hd : det2 p1 ((B.coord w).1 • p1 + (B.coord w).2 • p2) = (B.coord w).2 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, h12]; ring
    rw [hd, abs_of_nonneg (B.coord_nonneg w).2]
    exact le_trans (B.coord_2_le_fib hw) (by exact_mod_cast hB_fib)
  · have hd : det2 p1 ((C.coord w).1 • p2 + (C.coord w).2 • (-p0)) =
        (C.coord w).1 + (C.coord w).2 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_neg_right, det2_swap p0 p1, h12, h01]
      ring
    rw [hd, abs_of_nonneg (by have := C.coord_nonneg w; omega)]
    exact le_trans (C.coord_sum_le_fib hw) (by exact_mod_cast hC_fib)
  · rw [hneg]
    have hd : det2 p1 ((C.coord w).1 • p2 + (C.coord w).2 • (-p0)) =
        (C.coord w).1 + (C.coord w).2 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_neg_right, det2_swap p0 p1, h12, h01]
      ring
    rw [hd, abs_of_nonneg (by have := C.coord_nonneg w; omega)]
    exact le_trans (C.coord_sum_le_fib hw) (by exact_mod_cast hC_fib)

private lemma exists_centroid_trip (N : ℕ) (S : Set (ℤ × ℤ)) :
    ∀ (r : ℕ) {tA tB tC : ℕ} (p0 p1 p2 : ℤ × ℤ) (A : Tri tA) (B : Tri tB) (C : Tri tC),
      tA + tB + tC + 1 = N →
      tC ≤ N / 2 →
      det2 p0 p1 = 1 → det2 p1 p2 = 1 → det2 p0 p2 = 1 →
      CoveredBy p0 p1 p2 A B C S →
      max tA tB ≤ r →
      ∃ p ∈ S, ∀ q ∈ S, |det2 p q| ≤ Nat.fib ((N + 2) / 2) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro tA tB tC p0 p1 p2 A B C hsum hC_le h01 h12 h02 hcov hmax
    have hrel : p1 = p0 + p2 := by
      have := det2_basis p0 p2 p1 h02
      rw [h12, h01] at this; simpa using this
    by_cases hA_gt : N / 2 < tA
    · cases A with
      | edge => omega
      | @node k1 k2 L R =>
        have hcov' := covered_step_A L R B C hrel hcov
        have h0d : det2 p0 (p0 + p1) = 1 := by rw [det2_add_right, det2_self, h01]; ring
        have hd1 : det2 (p0 + p1) p1 = 1 := by
          rw [det2_swap, det2_add_right, det2_self, det2_swap p0 p1, h01]; ring
        exact ih (max k1 k2) (by omega) p0 (p0 + p1) p1 L R (node B C)
          (by omega) (by omega) h0d hd1 h01 hcov' le_rfl
    · by_cases hB_gt : N / 2 < tB
      · have hcov_r := covered_rotate A B C hcov
        have h12r : det2 p2 (-p0) = 1 := by rw [det2_neg_right, det2_swap, h02]; ring
        have h02r : det2 p1 (-p0) = 1 := by rw [det2_neg_right, det2_swap, h01]; ring
        have hrel_r : p2 = p1 + (-p0) := by
          have := det2_basis p1 (-p0) p2 h02r
          rw [h12r, h12] at this; simpa using this
        cases B with
        | edge => omega
        | @node k1 k2 L R =>
          have hcov' := covered_step_A L R C A hrel_r hcov_r
          have h1d : det2 p1 (p1 + p2) = 1 := by rw [det2_add_right, det2_self, h12]; ring
          have hd2 : det2 (p1 + p2) p2 = 1 := by
            rw [det2_swap, det2_add_right, det2_self, det2_swap p1 p2, h12]; ring
          exact ih (max k1 k2) (by omega) p1 (p1 + p2) p2 L R (node C A)
            (by omega) (by omega) h1d hd2 h12 hcov' le_rfl
      · have hA_le : tA ≤ N / 2 := by omega
        have hB_le : tB ≤ N / 2 := by omega
        by_cases hC_min : tC ≤ tA ∧ tC ≤ tB
        · exact ⟨p1, mem_p1_of_covered hcov,
            det_bound_from_covered A B C hsum h01 h12 h02 hA_le hB_le (by omega) hcov⟩
        · by_cases hA_min : tA ≤ tB
          · have hA_min' : tA ≤ tC := by omega
            have hcov_r := covered_rotate A B C hcov
            have h12r : det2 p2 (-p0) = 1 := by rw [det2_neg_right, det2_swap, h02]; ring
            have h02r : det2 p1 (-p0) = 1 := by rw [det2_neg_right, det2_swap, h01]; ring
            exact ⟨p2, mem_p1_of_covered hcov_r,
              det_bound_from_covered B C A (by omega) h12 h12r h02r hB_le hC_le (by omega) hcov_r⟩
          · have hB_min' : tB ≤ tC := by omega
            have hcov_rr := covered_rotate B C A (covered_rotate A B C hcov)
            have h01r : det2 p2 (-p0) = 1 := by rw [det2_neg_right, det2_swap, h02]; ring
            have h12r : det2 (-p0) (-p1) = 1 := by rw [det2_neg_left, det2_neg_right, h01]; ring
            have h02r : det2 p2 (-p1) = 1 := by rw [det2_neg_right, det2_swap, h12]; ring
            exact ⟨-p0, mem_p1_of_covered hcov_rr,
              det_bound_from_covered C A B (by omega) h01r h12r h02r hC_le hA_le (by omega) hcov_rr⟩

private lemma exists_small_col {t : ℕ} (ht : 1 ≤ t) (T : Tri t) :
    ∃ j, 1 ≤ j ∧ ∀ i, 1 ≤ i → i ≤ t + 1 → T.toFrieze i j ≤ Nat.fib ((t + 2) / 2) := by
  cases T with
  | edge => omega
  | @node k1 k2 L R =>
    set N := k1 + k2 + 1
    set p0 : ℤ × ℤ := (1, 0)
    set p1 : ℤ × ℤ := (1, 1)
    set p2 : ℤ × ℤ := (0, 1)
    set S : Set (ℤ × ℤ) :=
      {q | ∃ w ≤ N + 1, q = (node L R).coord w ∨ q = -(node L R).coord w}
    have hcov : CoveredBy p0 p1 p2 L R edge S := by
      intro q
      constructor
      · rintro ⟨w, hw, h | h⟩
        · by_cases hle : w ≤ k1 + 1
          · left; exact ⟨w, hle, Or.inl (by
              rw [h, coord_node_left L R hle]; ext <;> simp [p0, p1] <;> ring)⟩
          · right; left; exact ⟨w - (k1 + 1), by omega, Or.inl (by
              rw [h, coord_node_right L R (by omega)]; ext <;> simp [p1, p2] <;> ring)⟩
        · by_cases hle : w ≤ k1 + 1
          · left; exact ⟨w, hle, Or.inr (by
              rw [h, coord_node_left L R hle]; ext <;> simp [p0, p1] <;> ring)⟩
          · right; left; exact ⟨w - (k1 + 1), by omega, Or.inr (by
              rw [h, coord_node_right L R (by omega)]; ext <;> simp [p1, p2] <;> ring)⟩
      · rintro (⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩ | ⟨w, hw, h | h⟩)
        · exact ⟨w, by omega, Or.inl (by
            rw [h, coord_node_left L R hw]; ext <;> simp [p0, p1] <;> ring)⟩
        · exact ⟨w, by omega, Or.inr (by
            rw [h, coord_node_left L R hw]; ext <;> simp [p0, p1] <;> ring)⟩
        · exact ⟨w + (k1 + 1), by omega, Or.inl (by
            rw [h, coord_node_right L R (by omega), show w + (k1 + 1) - (k1 + 1) = w by omega]
            ext <;> simp [p1, p2] <;> ring)⟩
        · exact ⟨w + (k1 + 1), by omega, Or.inr (by
            rw [h, coord_node_right L R (by omega), show w + (k1 + 1) - (k1 + 1) = w by omega]
            ext <;> simp [p1, p2] <;> ring)⟩
        · rcases w with _ | w
          · exact ⟨N + 1, le_rfl, Or.inl (by
              rw [h, (node L R).coord_last]; simp [coord, p2])⟩
          · exact ⟨0, by omega, Or.inr (by
              rw [h, (node L R).coord_zero]; simp [coord, p0])⟩
        · rcases w with _ | w
          · exact ⟨N + 1, le_rfl, Or.inr (by
              rw [h, (node L R).coord_last]; simp [coord, p2])⟩
          · exact ⟨0, by omega, Or.inl (by
              rw [h, (node L R).coord_zero]; simp [coord, p0])⟩
    have h01 : det2 p0 p1 = 1 := by decide
    have h12 : det2 p1 p2 = 1 := by decide
    have h02 : det2 p0 p2 = 1 := by decide
    obtain ⟨p, hpS, hpB⟩ := exists_centroid_trip N S (max k1 k2) p0 p1 p2 L R edge
      (by omega) (Nat.zero_le _) h01 h12 h02 hcov le_rfl
    obtain ⟨u, hu, hu_eq⟩ := hpS
    refine ⟨u + 1, by omega, ?_⟩
    intro i hi1 hi2
    have hpos := (node L R).detExt_pos u i hi1 hi2
    have heq_abs : |(node L R).toFrieze i (u + 1)| = (node L R).toFrieze i (u + 1) :=
      abs_of_pos hpos
    rw [← heq_abs]
    unfold toFrieze
    have hvec : (node L R).coordExt (u + 1 - 1) = (node L R).coord u := by
      rw [Nat.add_sub_cancel]
      unfold coordExt
      have hlt : u < N + 2 := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]; simp
    have hq_in_S : (node L R).coordExt (u + 1 - 1 + i) ∈ S := by
      unfold coordExt
      have hmod : (u + 1 - 1 + i) % (N + 2) ≤ N + 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      refine ⟨(u + 1 - 1 + i) % (N + 2), hmod, ?_⟩
      change (if Even ((u + 1 - 1 + i) / (N + 2)) then (node L R).coord ((u + 1 - 1 + i) % (N + 2))
        else -(node L R).coord ((u + 1 - 1 + i) % (N + 2))) = _ ∨ _
      by_cases he : Even ((u + 1 - 1 + i) / (N + 2))
      · left; rw [if_pos he]
      · right; rw [if_neg he]
    have hp_abs : |det2 ((node L R).coord u) ((node L R).coordExt (u + 1 - 1 + i))| =
        |det2 p ((node L R).coordExt (u + 1 - 1 + i))| := by
      rcases hu_eq with rfl | rfl
      · rfl
      · rw [det2_neg_left, abs_neg]
    unfold detExt
    rw [hvec, hp_abs]
    exact hpB _ hq_in_S

/-! ### 4. Lower bound: the zigzag (snake) triangulation via `mirror` -/

private def mirror : ∀ {t : ℕ}, Tri t → Tri t
  | _, .edge => .edge
  | _, .node (k1 := k1) (k2 := k2) L R =>
      (show k2 + k1 + 1 = k1 + k2 + 1 by omega) ▸ .node (mirror R) (mirror L)

private lemma coord_mirror {t : ℕ} (T : Tri t) {w : ℕ} (hw : w ≤ t + 1) :
    (T.mirror).coord w = ((T.coord (t + 1 - w)).2, (T.coord (t + 1 - w)).1) := by
  induction T generalizing w with
  | edge => rcases w with _ | _ | _ <;> first | decide | omega
  | @node k1 k2 L R ihL ihR =>
    simp only [mirror]
    rw [coord_cast]
    by_cases hle : w ≤ k2 + 1
    · rw [coord_node_left (mirror R) (mirror L) hle, ihR hle]
      rw [coord_node_right L R (by omega)]
      have hsub : k1 + k2 + 1 + 1 - w - (k1 + 1) = k2 + 1 - w := by omega
      rw [hsub]; ext <;> simp <;> ring
    · rw [coord_node_right (mirror R) (mirror L) (by omega), ihL (by omega)]
      rw [coord_node_left L R (by omega)]
      have hsub : k1 + 1 - (w - (k2 + 1)) = k1 + k2 + 1 + 1 - w := by omega
      rw [hsub]; ext <;> simp <;> ring

private def zig : ∀ t : ℕ, Tri t
  | 0 => .edge
  | t + 1 => (show 0 + t + 1 = t + 1 by omega) ▸ .node .edge (mirror (zig t))

private lemma zig_coord : ∀ t w : ℕ, 1 ≤ w → w ≤ t + 1 →
    (zig t).coord w =
      if w ≤ (t + 1) / 2 then ((Nat.fib (2 * w - 1) : ℤ), (Nat.fib (2 * w) : ℤ))
      else ((Nat.fib (2 * (t + 2 - w) - 2) : ℤ), (Nat.fib (2 * (t + 2 - w) - 1) : ℤ)) := by
  intro t
  induction t with
  | zero =>
    intro w h1 h2; have : w = 1 := by omega
    subst this; simp [zig, coord]
  | succ t ih =>
    intro w h1 h2
    simp only [zig]
    rw [coord_cast]
    rcases eq_or_lt_of_le h1 with rfl | hw_gt
    · rw [coord_node_left edge (mirror (zig t)) (by omega)]
      split_ifs with hcond
      · simp [coord]
      · omega
    · rw [coord_node_right edge (mirror (zig t)) (by omega)]
      rw [coord_mirror (zig t) (by omega)]
      have hsub : t + 1 - (w - 1) = t + 2 - w := by omega
      rw [hsub]
      by_cases hw_last : w = t + 2
      · subst hw_last
        simp only [Nat.sub_self, (zig t).coord_zero, show ¬(t + 2 ≤ (t + 1 + 1) / 2) by omega,
          ↓reduceIte]
        simp
      · rw [ih (t + 2 - w) (by omega) (by omega)]
        by_cases hcond : w ≤ (t + 1 + 1) / 2
        · rw [if_pos hcond]
          have hcond2 : ¬(t + 2 - w ≤ (t + 1) / 2) := by omega
          rw [if_neg hcond2]
          have he : t + 2 - (t + 2 - w) = w := by omega
          rw [he]
          apply Prod.ext
          · simp
          · simp only
            have hstep := fib_step_int (2 * w - 2)
            rw [show 2 * w - 2 + 2 = 2 * w by omega, show 2 * w - 2 + 1 = 2 * w - 1 by omega] at hstep
            linarith
        · rw [if_neg hcond]
          have hcond2 : t + 2 - w ≤ (t + 1) / 2 := by omega
          rw [if_pos hcond2]
          apply Prod.ext
          · simp only
            congr 2; omega
          · simp only
            have hstep := fib_step_int (2 * (t + 2 - w) - 1)
            rw [show 2 * (t + 2 - w) - 1 + 2 = 2 * (t + 1 + 2 - w) - 1 by omega,
                show 2 * (t + 2 - w) - 1 + 1 = 2 * (t + 2 - w) by omega] at hstep
            have he : 2 * (t + 1 + 2 - w) - 2 = 2 * (t + 2 - w) := by omega
            linarith

private lemma zig_lower {t : ℕ} (ht : 1 ≤ t) :
    ∀ j, 1 ≤ j → ∃ i, 1 ≤ i ∧ i ≤ t + 1 ∧
      (Nat.fib ((t + 2) / 2) : ℤ) ≤ (zig t).toFrieze i j := by
  set h := (t + 2) / 2
  have hbound : ∀ u, u ≤ t + 1 → ∃ v, v ≤ t + 1 ∧ v ≠ u ∧
      (Nat.fib h : ℤ) ≤ |det2 ((zig t).coord u) ((zig t).coord v)| := by
    intro u hu
    rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu1
    · refine ⟨h, by omega, by omega, ?_⟩
      rw [(zig t).coord_zero, zig_coord t h (by omega) (by omega)]
      simp only [det2, one_mul, zero_mul, sub_zero]
      split_ifs with hcond
      · rw [abs_of_nonneg (show (0 : ℤ) ≤ Nat.fib (2 * h) from Nat.cast_nonneg _)]
        have : Nat.fib h ≤ Nat.fib (2 * h) := Nat.fib_mono (by omega)
        exact_mod_cast this
      · rw [abs_of_nonneg (show (0 : ℤ) ≤ Nat.fib (2 * (t + 2 - h) - 1) from Nat.cast_nonneg _)]
        have : Nat.fib h ≤ Nat.fib (2 * (t + 2 - h) - 1) := Nat.fib_mono (by omega)
        exact_mod_cast this
    · -- Compare `v = 0` and `v = h`!
      by_cases h0 : (Nat.fib h : ℤ) ≤ |det2 ((zig t).coord u) ((zig t).coord 0)|
      · exact ⟨0, by omega, by omega, h0⟩
      · refine ⟨h, by omega, ?_, ?_⟩
        · intro heq; subst heq
          apply h0
          rw [(zig t).coord_zero, zig_coord t h (by omega) (by omega)]
          simp only [det2, mul_zero, mul_one, zero_sub, abs_neg]
          split_ifs with hcond
          · rw [abs_of_nonneg (show (0 : ℤ) ≤ Nat.fib (2 * h) from Nat.cast_nonneg _)]
            have : Nat.fib h ≤ Nat.fib (2 * h) := Nat.fib_mono (by omega)
            exact_mod_cast this
          · rw [abs_of_nonneg (show (0 : ℤ) ≤ Nat.fib (2 * (t + 2 - h) - 1) from Nat.cast_nonneg _)]
            have : Nat.fib h ≤ Nat.fib (2 * (t + 2 - h) - 1) := Nat.fib_mono (by omega)
            exact_mod_cast this
        · have h0_lt : ((zig t).coord u).2 < Nat.fib h := by
            rw [(zig t).coord_zero] at h0
            simp only [det2, mul_zero, mul_one, zero_sub, abs_neg,
              abs_of_nonneg ((zig t).coord_nonneg u).2] at h0
            omega
          have hu_eq := zig_coord t u hu1 hu
          have hh_eq := zig_coord t h (by omega) (by omega)
          by_cases ht1 : t = 1
          · subst ht1
            have : u = 1 ∨ u = 2 := by omega
            rcases this with rfl | rfl
            · have hc1 : (zig 1).coord 1 = (1, 1) := by
                have := zig_coord 1 1 (by omega) (by omega); simpa using this
              exfalso; apply h0; rw [hc1, (zig 1).coord_zero]; norm_num [h, det2]
            · have hc2 : (zig 1).coord 2 = (0, 1) := (zig 1).coord_last
              have hc1 : (zig 1).coord 1 = (1, 1) := by
                have := zig_coord 1 1 (by omega) (by omega); simpa using this
              rw [hc2, hc1]; norm_num [h, det2]
          · rw [hu_eq, hh_eq]
            by_cases hu_low : u ≤ (t + 1) / 2
            · rw [if_pos hu_low]
              rw [if_pos hu_low] at hu_eq
              have h2u : ((zig t).coord u).2 = Nat.fib (2 * u) := by rw [hu_eq]
              have hlt_fib : Nat.fib (2 * u) < Nat.fib h := by exact_mod_cast (h2u ▸ h0_lt)
              have h2u_lt : 2 * u < h := by
                by_contra hge; exact not_lt_of_ge (Nat.fib_mono (by omega)) hlt_fib
              rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · rw [if_neg (by omega)]
                have heq := fib_pair_det_abs (2 * u - 1) (2 * (k + k + 2 - h) - 2)
                rw [show 2 * u - 1 + 1 = 2 * u by omega,
                    show 2 * (k + k + 2 - h) - 2 + 1 = 2 * (k + k + 2 - h) - 1 by omega] at heq
                rw [heq]
                have : Nat.fib h ≤ Nat.fib (if 2 * (k + k + 2 - h) - 2 ≤ 2 * u - 1
                  then 2 * u - 1 - (2 * (k + k + 2 - h) - 2)
                  else 2 * (k + k + 2 - h) - 2 - (2 * u - 1)) := Nat.fib_mono (by split_ifs <;> omega)
                exact_mod_cast this
              · rw [if_pos (by omega)]
                have heq := fib_pair_det_abs (2 * u - 1) (2 * h - 1)
                rw [show 2 * u - 1 + 1 = 2 * u by omega, show 2 * h - 1 + 1 = 2 * h by omega] at heq
                rw [heq]
                have : Nat.fib h ≤ Nat.fib (if 2 * h - 1 ≤ 2 * u - 1
                  then 2 * u - 1 - (2 * h - 1) else 2 * h - 1 - (2 * u - 1)) :=
                  Nat.fib_mono (by split_ifs <;> omega)
                exact_mod_cast this
            · rw [if_neg hu_low]
              rw [if_neg hu_low] at hu_eq
              have h2u : ((zig t).coord u).2 = Nat.fib (2 * (t + 2 - u) - 1) := by rw [hu_eq]
              have hlt_fib : Nat.fib (2 * (t + 2 - u) - 1) < Nat.fib h := by
                exact_mod_cast (h2u ▸ h0_lt)
              have h2u_lt : 2 * (t + 2 - u) - 1 < h := by
                by_contra hge; exact not_lt_of_ge (Nat.fib_mono (by omega)) hlt_fib
              rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · rw [if_neg (by omega)]
                have heq := fib_pair_det_abs (2 * (k + k + 2 - u) - 2) (2 * (k + k + 2 - h) - 2)
                rw [show 2 * (k + k + 2 - u) - 2 + 1 = 2 * (k + k + 2 - u) - 1 by omega,
                    show 2 * (k + k + 2 - h) - 2 + 1 = 2 * (k + k + 2 - h) - 1 by omega] at heq
                rw [heq]
                have : Nat.fib h ≤ Nat.fib (if 2 * (k + k + 2 - h) - 2 ≤ 2 * (k + k + 2 - u) - 2
                  then 2 * (k + k + 2 - u) - 2 - (2 * (k + k + 2 - h) - 2)
                  else 2 * (k + k + 2 - h) - 2 - (2 * (k + k + 2 - u) - 2)) :=
                  Nat.fib_mono (by split_ifs <;> omega)
                exact_mod_cast this
              · rw [if_pos (by omega)]
                have heq := fib_pair_det_abs (2 * (2 * k + 1 + 2 - u) - 2) (2 * h - 1)
                rw [show 2 * (2 * k + 1 + 2 - u) - 2 + 1 = 2 * (2 * k + 1 + 2 - u) - 1 by omega,
                    show 2 * h - 1 + 1 = 2 * h by omega] at heq
                rw [heq]
                have : Nat.fib h ≤ Nat.fib (if 2 * h - 1 ≤ 2 * (2 * k + 1 + 2 - u) - 2
                  then 2 * (2 * k + 1 + 2 - u) - 2 - (2 * h - 1)
                  else 2 * h - 1 - (2 * (2 * k + 1 + 2 - u) - 2)) :=
                  Nat.fib_mono (by split_ifs <;> omega)
                exact_mod_cast this
  intro j hj
  set u := (j - 1) % (t + 2)
  have hu : u ≤ t + 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  obtain ⟨v, hv, hne, hge⟩ := hbound u hu
  set i := if u < v then v - u else v + (t + 2) - u
  have hi1 : 1 ≤ i := by dsimp [i]; split_ifs <;> omega
  have hi2 : i ≤ t + 1 := by dsimp [i]; split_ifs <;> omega
  refine ⟨i, hi1, hi2, ?_⟩
  unfold toFrieze
  rw [(zig t).detExt_red]
  have hpos := (zig t).detExt_pos u i hi1 hi2
  rw [← abs_of_pos hpos]
  by_cases hlt : u < v
  · rw [show u + i = v by dsimp [i]; rw [if_pos hlt]; omega]
    rw [(zig t).detExt_eq_det hu hv]
    exact hge
  · rw [show u + i = v + (t + 2) by dsimp [i]; rw [if_neg hlt]; omega,
        (zig t).detExt_add_period_right, abs_neg, (zig t).detExt_eq_det hu hv]
    exact hge

/-! ### 5. Every positive integer frieze comes from a triangulation -/

private lemma exists_one_row2 {m : ℕ} (hm : 3 ≤ m) {a : ℕ → ℕ → ℤ} (ha : IsPosFrieze m a) :
    ∃ j, 1 ≤ j ∧ a 2 j = 1 := by
  by_contra hno
  push Not at hno
  have hge2 : ∀ j, 1 ≤ j → 2 ≤ a 2 j := fun j hj => by
    have hpos := ha.1 2 j (by omega) (by omega) hj
    have hne := hno j hj
    omega
  have hinc : ∀ i, 2 ≤ i → i ≤ m → ∀ j, 1 ≤ j →
      a (i - 1) j < a i j ∧ a (i - 1) (j + 1) < a i j := by
    intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base =>
      intro j hj
      have h1 : a 1 j = 1 := (ha.2.1 j hj).1
      have h2 : a 1 (j + 1) = 1 := (ha.2.1 (j + 1) (by omega)).1
      have hg := hge2 j hj
      change a 1 j < a 2 j ∧ a 1 (j + 1) < a 2 j
      omega
    | succ k hk ih =>
      have hk_le : k ≤ m := by omega
      intro j hj
      have ⟨hL1, hL2⟩ := ih hk_le j hj
      have ⟨hR1, hR2⟩ := ih hk_le (j + 1) (by omega)
      have hrule := ha.2.2 k j hk (by omega) hj
      have hz_pos := ha.1 (k - 1) (j + 1) (by omega) (by omega) (by omega)
      have hx_ge2 : 2 ≤ a k j := by
        have := ha.1 (k - 1) j (by omega) (by omega) hj; omega
      have hy_ge2 : 2 ≤ a k (j + 1) := by
        have := ha.1 (k - 1) (j + 1) (by omega) (by omega) (by omega); omega
      rw [show k + 1 - 1 = k by omega]
      constructor <;> nlinarith
  have hm_inc := (hinc m (by omega) le_rfl 1 le_rfl).1
  have hm_one := (ha.2.1 1 le_rfl).2
  have hm_pos := ha.1 (m - 1) 1 (by omega) (by omega) le_rfl
  omega

private def vecSeq (c : ℕ → ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | k + 1 =>
    let p := vecSeq c k
    (p.2, c (k + 1) • p.2 - p.1)

private lemma vecSeq_adj (c : ℕ → ℤ) (k : ℕ) :
    det2 (vecSeq c k).1 (vecSeq c k).2 = 1 := by
  induction k with
  | zero => simp [vecSeq, det2]
  | succ k ih =>
    simp only [vecSeq, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at ih ⊢
    linarith

private lemma frieze_has_vec {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ → ℤ} (ha : IsPosFrieze m a) :
    ∃ v : ℕ → ℤ × ℤ,
      (∀ k, det2 (v k) (v (k + 1)) = 1) ∧
      (∀ k, v (k + (m + 1)) = -v k) ∧
      (∀ u i, 1 ≤ i → i ≤ m → det2 (v u) (v (u + i)) = a i (u + 1)) := by
  let ae : ℕ → ℕ → ℤ := fun i j => if i = 0 ∨ i = m + 1 then 0 else a i j
  have hrule : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j →
      ae i j * ae i (j + 1) - ae (i - 1) (j + 1) * ae (i + 1) j = 1 := by
    intro i j hi1 hi2 hj
    by_cases h1 : i = 1
    · subst h1
      have hne1 : ¬(1 = 0 ∨ 1 = m + 1) := by omega
      simp only [ae, hne1, Nat.sub_self, true_or, ↓reduceIte, zero_mul, sub_zero]
      rw [(ha.2.1 j hj).1, (ha.2.1 (j + 1) (by omega)).1]; norm_num
    · by_cases h2 : i = m
      · subst h2
        have hnem : ¬(i = 0 ∨ i = i + 1) := by omega
        have hne_m : ¬(i - 1 = 0 ∨ i - 1 = i + 1) := by omega
        simp only [ae, hnem, hne_m, or_true, ↓reduceIte, mul_zero, sub_zero]
        rw [(ha.2.1 j hj).2, (ha.2.1 (j + 1) (by omega)).2]; norm_num
      · have hne0 : ¬(i = 0 ∨ i = m + 1) := by omega
        have hne1 : ¬(i - 1 = 0 ∨ i - 1 = m + 1) := by omega
        have hne2 : ¬(i + 1 = 0 ∨ i + 1 = m + 1) := by omega
        simp only [ae, hne0, hne1, hne2, ↓reduceIte]
        exact ha.2.2 i j (by omega) (by omega) hj
  have hrec : ∀ i, 1 ≤ i → i ≤ m → ∀ j, 1 ≤ j →
      ae (i + 1) j = a 2 (j + i - 1) * ae i j - ae (i - 1) j := by
    intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base =>
      intro j hj
      by_cases hm2 : m = 2
      · subst hm2
        simp [ae, (ha.2.1 j hj).1, (ha.2.1 j hj).2]
      · have hne1 : ¬(1 = 0 ∨ 1 = m + 1) := by omega
        have hne2 : ¬(2 = 0 ∨ 2 = m + 1) := by omega
        simp only [ae, hne1, hne2, Nat.sub_self, true_or, ↓reduceIte, sub_zero,
          show j + 1 - 1 = j by omega, (ha.2.1 j hj).1, mul_one]
    | succ k hk ih =>
      intro j hj
      have h1 := hrule k j hk (by omega) hj
      have h2 := hrule (k + 1) j (by omega) hi2 hj
      have hih_j1 := ih (by omega) (j + 1) (by omega)
      have hpos : 0 < ae k (j + 1) := by
        simp only [ae, show ¬(k = 0 ∨ k = m + 1) by omega, ↓reduceIte]
        exact ha.1 k (j + 1) hk (by omega) (by omega)
      have hidx : j + 1 + k - 1 = j + (k + 1) - 1 := by omega
      rw [hidx] at hih_j1
      rw [show k + 1 - 1 = k by omega] at h2 ⊢
      have hmul : ae k (j + 1) *
          (ae (k + 2) j - a 2 (j + (k + 1) - 1) * ae (k + 1) j + ae k j) = 0 := by
        linear_combination -h2 + h1 + hih_j1 * ae (k + 1) j
      have hzero : ae (k + 2) j - a 2 (j + (k + 1) - 1) * ae (k + 1) j + ae k j = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)
      linarith
  let v : ℕ → ℤ × ℤ := fun k => (vecSeq (a 2) k).1
  have hv_adj : ∀ k, det2 (v k) (v (k + 1)) = 1 := fun k => vecSeq_adj (a 2) k
  have hv_step : ∀ k, v (k + 2) = a 2 (k + 1) • v (k + 1) - v k := fun k => rfl
  have hv_ae : ∀ u i, i ≤ m + 1 → det2 (v u) (v (u + i)) = ae i (u + 1) := by
    intro u i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases i with _ | _ | i
      · simp [ae, det2_self]
      · have hne1 : ¬(1 = 0 ∨ 1 = m + 1) := by omega
        have h1 : ae 1 (u + 1) = 1 := by
          simp only [ae, hne1, ↓reduceIte]; exact (ha.2.1 (u + 1) (by omega)).1
        rw [h1]; exact hv_adj u
      · rw [show u + (i + 2) = (u + i) + 2 by omega, hv_step (u + i)]
        have h1 := ih (i + 1) (by omega) (by omega)
        have h2 := ih i (by omega) (by omega)
        have hdet : det2 (v u) (a 2 (u + i + 1) • v (u + i + 1) - v (u + i)) =
            a 2 (u + i + 1) * det2 (v u) (v (u + i + 1)) - det2 (v u) (v (u + i)) := by
          simp [det2]; ring
        rw [hdet, show u + i + 1 = u + (i + 1) by omega, h1, h2]
        have hr := hrec (i + 1) (by omega) (by omega) (u + 1) (by omega)
        simpa [show u + 1 + (i + 1) - 1 = u + (i + 1) by omega] using hr.symm
  refine ⟨v, hv_adj, ?_, ?_⟩
  · intro k
    have hb := det2_basis (v k) (v (k + 1)) (v (k + (m + 1))) (hv_adj k)
    have h0 : det2 (v k) (v (k + (m + 1))) = 0 := by
      rw [hv_ae k (m + 1) le_rfl]; simp [ae]
    have h1 : det2 (v (k + (m + 1))) (v (k + 1)) = -1 := by
      rw [det2_swap, show k + (m + 1) = (k + 1) + m by omega, hv_ae (k + 1) m (by omega)]
      have hnem : ¬(m = 0 ∨ m = m + 1) := by omega
      have h1 : ae m (k + 2) = 1 := by
        simp only [ae, hnem, ↓reduceIte]; exact (ha.2.1 (k + 2) (by omega)).2
      rw [h1]
    rw [h0, h1] at hb; simpa using hb
  · intro u i hi1 hi2
    rw [hv_ae u i (by omega)]
    simp [ae, show ¬(i = 0 ∨ i = m + 1) by omega]

private lemma exists_insertEar {t : ℕ} (T : Tri t) (r : ℕ) (hr : r ≤ t) :
    ∃ T' : Tri (t + 1), ∀ u ≤ t + 2,
      T'.coord u =
        if u ≤ r then T.coord u
        else if u = r + 1 then T.coord r + T.coord (r + 1)
        else T.coord (u - 1) := by
  induction T generalizing r with
  | edge =>
    have : r = 0 := by omega
    subst this
    refine ⟨node edge edge, ?_⟩
    intro u hu
    rcases u with _ | _ | _ | _ <;> first | decide | omega
  | @node k1 k2 L R ihL ihR =>
    by_cases hle : r ≤ k1
    · obtain ⟨L', hL'⟩ := ihL r hle
      refine ⟨(show k1 + 1 + k2 + 1 = k1 + k2 + 1 + 1 by omega) ▸ node L' R, ?_⟩
      intro u hu
      rw [coord_cast]
      by_cases huL : u ≤ k1 + 2
      · rw [coord_node_left L' R huL, hL' u huL]
        split_ifs with h1 h2
        · rw [coord_node_left L R (by omega)]
        · subst h2; rw [coord_node_left L R (by omega), coord_node_left L R (by omega)]
          ext <;> simp <;> ring
        · rw [coord_node_left L R (by omega)]
      · rw [coord_node_right L' R (by omega), if_neg (by omega), if_neg (by omega),
            coord_node_right L R (by omega)]
        have : u - (k1 + 2) = u - 1 - (k1 + 1) := by omega
        rw [show k1 + 1 + 1 = k1 + 2 by omega] at *; rw [this]
    · obtain ⟨R', hR'⟩ := ihR (r - (k1 + 1)) (by omega)
      have hcast : k1 + (k2 + 1) + 1 = k1 + k2 + 1 + 1 := by omega
      refine ⟨hcast ▸ node L R', ?_⟩
      intro u hu
      have hc : (hcast ▸ node L R').coord u = (node L R').coord u := coord_cast hcast (node L R') u
      rw [hc]
      by_cases huL : u ≤ k1 + 1
      · rw [coord_node_left L R' huL, if_pos (by omega), coord_node_left L R huL]
      · rw [coord_node_right L R' (by omega), hR' (u - (k1 + 1)) (by omega)]
        by_cases h1 : u ≤ r
        · rw [if_pos (by omega), if_pos h1, coord_node_right L R (by omega)]
        · by_cases h2 : u = r + 1
          · subst h2
            rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos rfl,
                coord_node_right L R (by omega), coord_node_right L R (by omega)]
            rw [show r + 1 - (k1 + 1) = r - (k1 + 1) + 1 by omega]
            ext <;> simp <;> ring
          · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2,
                coord_node_right L R (by omega)]
            rw [show u - (k1 + 1) - 1 = u - 1 - (k1 + 1) by omega]

private lemma det2_antiperiod_red {n : ℕ} (hn : 0 < n) {v : ℕ → ℤ × ℤ}
    (hanti : ∀ k, v (k + n) = -v k) (x y : ℕ) :
    det2 (v x) (v y) =
      (if Even (x / n + y / n) then 1 else -1) * det2 (v (x % n)) (v (y % n)) := by
  have hpow : ∀ w, v w = (if Even (w / n) then (1 : ℤ) else -1) • v (w % n) := by
    intro w
    set r := w % n; set k := w / n
    have hw : w = r + k * n := by have h := Nat.div_add_mod w n; dsimp only [r, k]; linarith
    rw [hw]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r + (k + 1) * n = (r + k * n) + n by ring, hanti, ih]
      by_cases he : Even k
      · have he' : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
        simp [he, he']
      · have he' : Even (k + 1) := by rwa [Nat.even_add_one]
        simp [he, he']
  conv_lhs => rw [hpow x, hpow y]
  by_cases hx : Even (x / n) <;> by_cases hy : Even (y / n) <;>
    simp [hx, hy, Nat.even_add, det2_smul_right, det2_neg_left, det2_neg_right]

private lemma exists_tri_of_vec {m : ℕ} (hm : 2 ≤ m) :
    ∀ (v : ℕ → ℤ × ℤ),
      (∀ k, det2 (v k) (v (k + 1)) = 1) →
      (∀ k, v (k + (m + 1)) = -v k) →
      (∀ u i, 1 ≤ i → i ≤ m → 0 < det2 (v u) (v (u + i))) →
      ∃ (T : Tri (m - 1)),
        ∀ u i, 1 ≤ i → i ≤ m →
          det2 (v u) (v (u + i)) = T.detExt u (u + i) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro v hadj hanti _
    refine ⟨node edge edge, ?_⟩
    intro u i hi1 hi2
    have h2 : ∀ k, det2 (v k) (v (k + 2)) = 1 := by
      intro k
      have h := hadj (k + 2)
      rw [show k + 2 + 1 = k + 3 by omega, hanti k, det2_neg_right, det2_swap] at h
      linarith
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl
    · simp [hadj, (node edge edge).detExt_one]
    · simp [h2, (node edge edge).detExt_m]
  | succ m hm ih =>
    intro v hadj hanti hpos
    let a : ℕ → ℕ → ℤ := fun i j => det2 (v (j - 1)) (v (j - 1 + i))
    have ha : IsPosFrieze (m + 1) a := by
      refine ⟨fun i j hi1 hi2 _ => hpos (j - 1) i hi1 hi2, fun j _ => ⟨hadj _, ?_⟩, ?_⟩
      · have h := hadj (j - 1 + (m + 1))
        rw [show j - 1 + (m + 1) + 1 = (j - 1) + (m + 2) by omega, hanti, det2_neg_right,
            det2_swap] at h
        simpa [a] using h
      · intro i j hi1 hi2 hj
        dsimp [a]
        have hj1 : j + 1 - 1 = j - 1 + 1 := by omega
        have hidx1 : j + 1 - 1 + (i - 1) = j - 1 + i := by omega
        have hidx2 : j + 1 - 1 + i = j - 1 + (i + 1) := by omega
        rw [show j = j - 1 + 1 by omega]
        rw [show j - 1 + 1 + (i - 1) = j - 1 + i by omega,
            show j - 1 + 1 + i = j - 1 + (i + 1) by omega]
        have hp := det2_plucker (v (j - 1)) (v (j - 1 + 1)) (v (j - 1 + i)) (v (j - 1 + (i + 1)))
        rw [hadj (j - 1), show j - 1 + (i + 1) = j - 1 + i + 1 by omega, hadj (j - 1 + i)] at hp
        have h1 : det2 (v (j - 1)) (v (j - 1 + i)) * det2 (v (j - 1 + 1)) (v (j - 1 + i + 1)) -
            det2 (v (j - 1)) (v (j - 1 + i + 1)) * det2 (v (j - 1 + 1)) (v (j - 1 + i)) = 1 := by
          simpa using hp
        simp only [Nat.add_sub_cancel]
        rw [show j - 1 + (i + 1) = j - 1 + i + 1 by omega]
        linarith
    obtain ⟨j0, hj0, hrow2⟩ := exists_one_row2 (by omega) ha
    set r := (j0 - 1) % (m + 2)
    have hr : r < m + 2 := Nat.mod_lt _ (by omega)
    have hshift_v : ∀ x y k,
        det2 (v (x + k * (m + 2))) (v (y + k * (m + 2))) = det2 (v x) (v y) := by
      intro x y k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [show x + (k + 1) * (m + 2) = (x + k * (m + 2)) + (m + 2) by ring,
            show y + (k + 1) * (m + 2) = (y + k * (m + 2)) + (m + 2) by ring,
            hanti, hanti, det2_neg_left, det2_neg_right, neg_neg, ihk]
    have hdet_r : det2 (v r) (v (r + 2)) = 1 := by
      have hdiv := Nat.div_add_mod (j0 - 1) (m + 2)
      set q0 := (j0 - 1) / (m + 2)
      have h1 : j0 - 1 = r + q0 * (m + 2) := by
        dsimp only [r, q0] at hdiv ⊢
        rw [Nat.mul_comm] at hdiv
        omega
      have h2 : j0 - 1 + 2 = (r + 2) + q0 * (m + 2) := by linarith
      have hr2 : det2 (v (j0 - 1)) (v (j0 - 1 + 2)) = 1 := hrow2
      conv_lhs at hr2 => rw [h2, h1]
      exact (hshift_v r (r + 2) q0).symm.trans hr2
    have hv_mid : v (r + 1) = v r + v (r + 2) := by
      have hb := det2_basis (v r) (v (r + 2)) (v (r + 1)) hdet_r
      rw [hadj (r + 1), hadj r] at hb; simpa using hb
    let φ : ℕ → ℕ :=
      if r ≤ m then fun k => k + (k + (m - r)) / (m + 1)
      else fun k => k + 1 + k / (m + 1)
    have hφ_period : ∀ k, φ (k + (m + 1)) = φ k + (m + 2) := by
      intro k
      by_cases hrm : r ≤ m
      · simp only [φ, hrm, ↓reduceIte]
        rw [show k + (m + 1) + (m - r) = (k + (m - r)) + (m + 1) by omega,
            Nat.add_div_right _ (by omega)]; omega
      · simp only [φ, hrm, ↓reduceIte]
        rw [Nat.add_div_right _ (by omega)]; omega
    let u' : ℕ → ℤ × ℤ := fun k => v (φ k)
    have hφ_step : ∀ k, φ (k + 1) = φ k + 1 ∨
        (∃ q, φ k = r + q * (m + 2) ∧ φ (k + 1) = φ k + 2) := by
      intro k
      by_cases hrm : r ≤ m
      · have hφk : φ k = k + (k + (m - r)) / (m + 1) := by simp [φ, hrm]
        have hφk1 : φ (k + 1) = (k + 1) + (k + 1 + (m - r)) / (m + 1) := by simp [φ, hrm]
        rw [hφk, hφk1]
        set x := k + (m - r)
        have hdiv : (m + 1) * (x / (m + 1)) + x % (m + 1) = x := Nat.div_add_mod x (m + 1)
        by_cases hmod : x % (m + 1) = m
        · right
          refine ⟨x / (m + 1), ?_, ?_⟩
          · have hk_eq : k = r + (x / (m + 1)) * (m + 1) := by
              have hx_eq : x = (x / (m + 1)) * (m + 1) + m := by linarith
              have hx_def : x = k + (m - r) := rfl
              omega
            have hmul : (x / (m + 1)) * (m + 2) = (x / (m + 1)) * (m + 1) + (x / (m + 1)) := by ring
            omega
          · have hq : (k + 1 + (m - r)) / (m + 1) = x / (m + 1) + 1 := by
              have hx1 : k + 1 + (m - r) = (x / (m + 1) + 1) * (m + 1) := by
                have hx_eq : x = k + (m - r) := rfl
                nlinarith
              rw [hx1, Nat.mul_div_cancel _ (by omega)]
            omega
        · left
          have hlt : x % (m + 1) < m := by have := Nat.mod_lt x (by omega : 0 < m + 1); omega
          have hq : (k + 1 + (m - r)) / (m + 1) = x / (m + 1) := by
            have hx1 : k + 1 + (m - r) = (x % (m + 1) + 1) + (x / (m + 1)) * (m + 1) := by
              have hx_eq : x = k + (m - r) := rfl
              linarith
            rw [hx1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          omega
      · have hr_eq : r = m + 1 := by omega
        have hφk : φ k = k + 1 + k / (m + 1) := by simp [φ, hrm]
        have hφk1 : φ (k + 1) = (k + 1) + 1 + (k + 1) / (m + 1) := by simp [φ, hrm]
        rw [hφk, hφk1]
        have hdiv := Nat.div_add_mod k (m + 1)
        rw [Nat.mul_comm] at hdiv
        by_cases hmod : k % (m + 1) = m
        · right
          refine ⟨k / (m + 1), ?_, ?_⟩
          · have hmul : (k / (m + 1)) * (m + 2) = (k / (m + 1)) * (m + 1) + (k / (m + 1)) := by ring
            omega
          · have hq : (k + 1) / (m + 1) = k / (m + 1) + 1 := by
              have hx1 : k + 1 = (k / (m + 1) + 1) * (m + 1) := by nlinarith
              rw [hx1, Nat.mul_div_cancel _ (by omega)]
            omega
        · left
          have hlt : k % (m + 1) < m := by have := Nat.mod_lt k (by omega : 0 < m + 1); omega
          have hq : (k + 1) / (m + 1) = k / (m + 1) := by
            have hx1 : k + 1 = (k % (m + 1) + 1) + (k / (m + 1)) * (m + 1) := by linarith
            rw [hx1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          omega
    have hu'_adj : ∀ k, det2 (u' k) (u' (k + 1)) = 1 := by
      intro k; dsimp [u']
      rcases hφ_step k with h1 | ⟨q, hφk, h2⟩
      · rw [h1]; exact hadj _
      · rw [h2, hφk]
        rw [show r + q * (m + 2) + 2 = (r + 2) + q * (m + 2) by ring, hshift_v, hdet_r]
    have hu'_anti : ∀ k, u' (k + (m + 1)) = -u' k := by
      intro k; dsimp [u']; rw [hφ_period]; exact hanti _
    have hu'_pos : ∀ u i, 1 ≤ i → i ≤ m → 0 < det2 (u' u) (u' (u + i)) := by
      intro u i hi1 hi2; dsimp [u']
      have hdiff : 1 ≤ φ (u + i) - φ u ∧ φ (u + i) - φ u ≤ m + 1 := by
        by_cases hrm : r ≤ m
        · have hφu : φ u = u + (u + (m - r)) / (m + 1) := by simp [φ, hrm]
          have hφui : φ (u + i) = (u + i) + (u + i + (m - r)) / (m + 1) := by simp [φ, hrm]
          rw [hφu, hφui]
          have hlo := Nat.div_le_div_right (show u + (m - r) ≤ u + i + (m - r) by omega) (c := m + 1)
          have hhi : (u + i + (m - r)) / (m + 1) ≤ (u + (m - r) + (m + 1)) / (m + 1) :=
            Nat.div_le_div_right (by omega)
          rw [Nat.add_div_right _ (by omega)] at hhi
          omega
        · have hφu : φ u = u + 1 + u / (m + 1) := by simp [φ, hrm]
          have hφui : φ (u + i) = (u + i) + 1 + (u + i) / (m + 1) := by simp [φ, hrm]
          rw [hφu, hφui]
          have hlo := Nat.div_le_div_right (show u ≤ u + i by omega) (c := m + 1)
          have hhi : (u + i) / (m + 1) ≤ (u + (m + 1)) / (m + 1) :=
            Nat.div_le_div_right (by omega)
          rw [Nat.add_div_right _ (by omega)] at hhi
          omega
      rw [show φ (u + i) = φ u + (φ (u + i) - φ u) by omega]
      exact hpos _ _ hdiff.1 hdiff.2
    obtain ⟨T', hT'⟩ := ih u' hu'_adj hu'_anti hu'_pos
    have hT'_all : ∀ x y, det2 (u' x) (u' y) = T'.detExt x y := by
      intro x y
      rw [det2_antiperiod_red (by omega : 0 < m + 1) hu'_anti x y]
      have hT'_anti : ∀ k, T'.coordExt (k + (m + 1)) = -T'.coordExt k := by
        intro k
        have := T'.coordExt_add_period k
        rwa [show m - 1 + 2 = m + 1 by omega] at this
      unfold Tri.detExt
      rw [det2_antiperiod_red (by omega : 0 < m + 1) hT'_anti x y]
      congr 1
      set a1 := x % (m + 1); set a2 := y % (m + 1)
      have ha1 : a1 < m + 1 := Nat.mod_lt _ (by omega)
      have ha2 : a2 < m + 1 := Nat.mod_lt _ (by omega)
      rcases lt_trichotomy a1 a2 with hlt | heq | hgt
      · have := hT' a1 (a2 - a1) (by omega) (by omega)
        rwa [show a1 + (a2 - a1) = a2 by omega] at this
      · rw [heq, det2_self, det2_self]
      · have := hT' a2 (a1 - a2) (by omega) (by omega)
        rw [show a2 + (a1 - a2) = a1 by omega] at this
        have s1 : det2 (u' a1) (u' a2) = -det2 (u' a2) (u' a1) := det2_swap _ _
        have s2 : T'.detExt a1 a2 = -T'.detExt a2 a1 := det2_swap _ _
        change det2 (u' a1) (u' a2) = T'.detExt a1 a2
        rw [s1, s2, this]
    -- `SL₂(ℤ)` basis map `Φ` sending `T'.coord w ↦ u' w` for all `w ≤ m`!
    have hdet_base : det2 (u' 0) (u' m) = 1 := by
      rw [hT'_all 0 m]
      have := T'.detExt_m 0
      simpa [show m - 1 + 1 = m by omega] using this
    let Φ : ℤ × ℤ → ℤ × ℤ := fun p => p.1 • u' 0 + p.2 • u' m
    have hΦ_det : ∀ p q, det2 (Φ p) (Φ q) = det2 p q := by
      intro p q
      dsimp [Φ, det2] at hdet_base ⊢
      linear_combination (p.1 * q.2 - p.2 * q.1) * hdet_base
    have hΦ_add : ∀ p q, Φ (p + q) = Φ p + Φ q := by
      intro p q; ext <;> simp [Φ] <;> ring
    have hΦ_coord : ∀ w ≤ m, Φ (T'.coord w) = u' w := by
      intro w hw
      have hb := det2_basis (u' 0) (u' m) (u' w) hdet_base
      have h1 : det2 (u' w) (u' m) = (T'.coord w).1 := by
        rw [hT'_all w m, T'.detExt_eq_det (by omega) (by omega)]
        unfold Tri.det
        have hlast : T'.coord m = (0, 1) := by
          have := T'.coord_last; rwa [show m - 1 + 1 = m by omega] at this
        rw [hlast]
        simp [det2]
      have h2 : det2 (u' 0) (u' w) = (T'.coord w).2 := by
        rw [hT'_all 0 w, T'.detExt_eq_det (by omega) (by omega)]
        unfold Tri.det
        rw [T'.coord_zero]
        simp [det2]
      rw [h1, h2] at hb
      exact hb.symm
    have hΦ_coordExt : ∀ w, Φ (T'.coordExt w) = u' w := by
      intro w
      set a1 := w % (m + 1); set k := w / (m + 1)
      have hw : w = a1 + k * (m + 1) := by
        have h := Nat.div_add_mod w (m + 1); dsimp only [a1, k]; linarith
      rw [hw]
      induction k with
      | zero =>
        simp only [zero_mul, add_zero]
        have hlt : a1 < m - 1 + 2 := by
          have := Nat.mod_lt w (by omega : 0 < m + 1); omega
        have hc : T'.coordExt a1 = T'.coord a1 := by
          unfold Tri.coordExt
          rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]; simp
        rw [hc]; exact hΦ_coord a1 (by omega)
      | succ k ihk =>
        have hstep1 : T'.coordExt (a1 + (k + 1) * (m + 1)) = -T'.coordExt (a1 + k * (m + 1)) := by
          have heq : a1 + (k + 1) * (m + 1) = (a1 + k * (m + 1)) + (m - 1 + 2) := by
            have : m - 1 + 2 = m + 1 := by omega
            rw [this]; ring
          rw [heq]
          exact T'.coordExt_add_period _
        have hstep2 : u' (a1 + (k + 1) * (m + 1)) = -u' (a1 + k * (m + 1)) := by
          rw [show a1 + (k + 1) * (m + 1) = (a1 + k * (m + 1)) + (m + 1) by ring]
          exact hu'_anti _
        rw [hstep1, hstep2, ← ihk]
        ext <;> simp [Φ] <;> ring
    have finish_from_coord : ∀ (T : Tri m) (Ψ : ℤ × ℤ → ℤ × ℤ),
        (∀ p q, det2 (Ψ p) (Ψ q) = det2 p q) →
        (∀ w ≤ m + 1, Ψ (T.coord w) = v w) →
        ∃ (T0 : Tri (m + 1 - 1)), ∀ u i, 1 ≤ i → i ≤ m + 1 →
          det2 (v u) (v (u + i)) = T0.detExt u (u + i) := by
      intro T Ψ hΨ_det hΨ_v
      refine ⟨T, ?_⟩
      intro u i hi1 hi2
      rw [det2_antiperiod_red (by omega : 0 < m + 2) hanti u (u + i)]
      have hT_anti : ∀ k, T.coordExt (k + (m + 2)) = -T.coordExt k := T.coordExt_add_period
      unfold Tri.detExt
      rw [det2_antiperiod_red (by omega : 0 < m + 2) hT_anti u (u + i)]
      congr 1
      have hmod1 : u % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
      have hmod2 : (u + i) % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
      have heq1 : T.coordExt (u % (m + 2)) = T.coord (u % (m + 2)) := by
        unfold Tri.coordExt
        rw [Nat.mod_eq_of_lt hmod1, Nat.div_eq_of_lt hmod1]; simp
      have heq2 : T.coordExt ((u + i) % (m + 2)) = T.coord ((u + i) % (m + 2)) := by
        unfold Tri.coordExt
        rw [Nat.mod_eq_of_lt hmod2, Nat.div_eq_of_lt hmod2]; simp
      rw [heq1, heq2]
      calc det2 (v (u % (m + 2))) (v ((u + i) % (m + 2)))
          = det2 (Ψ (T.coord (u % (m + 2)))) (Ψ (T.coord ((u + i) % (m + 2)))) := by
            rw [hΨ_v _ (by omega), hΨ_v _ (by omega)]
        _ = det2 (T.coord (u % (m + 2))) (T.coord ((u + i) % (m + 2))) := hΨ_det _ _
    by_cases hrm_lt : r < m
    · obtain ⟨T0, hT0⟩ := exists_insertEar T' r (by omega)
      have hcast : m - 1 + 1 = m := by omega
      let T : Tri m := hcast ▸ T0
      apply finish_from_coord T Φ hΦ_det
      intro w hw
      rw [coord_cast hcast, hT0 w (by omega)]
      have hrm : r ≤ m := le_of_lt hrm_lt
      have hφ_lo : ∀ x ≤ r, φ x = x := by
        intro x hx; simp [φ, hrm, Nat.div_eq_of_lt (by omega : x + (m - r) < m + 1)]
      have hφ_hi : ∀ x, r < x → x ≤ m → φ x = x + 1 := by
        intro x hx1 hx2
        have hlt : x + (m - r) - (m + 1) < m + 1 := by omega
        have hdiv : (x + (m - r)) / (m + 1) = 1 := by
          have : x + (m - r) = (x + (m - r) - (m + 1)) + (m + 1) := by omega
          rw [this, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hlt]
        simp [φ, hrm, hdiv]
      split_ifs with h1 h2
      · rw [hΦ_coord w (by omega)]; dsimp [u']; rw [hφ_lo w h1]
      · subst h2
        rw [hΦ_add, hΦ_coord r (by omega), hΦ_coord (r + 1) (by omega)]
        dsimp [u']
        rw [hφ_lo r le_rfl, hφ_hi (r + 1) (by omega) (by omega), hv_mid]
      · rw [hΦ_coord (w - 1) (by omega)]; dsimp [u']
        rw [hφ_hi (w - 1) (by omega) (by omega), show w - 1 + 1 = w by omega]
    · by_cases hrm_eq : r = m
      · -- `r = m`: deleted vertex is `m + 1`; use `node T' edge`!
        have hcast : m - 1 + 0 + 1 = m := by omega
        let T : Tri m := hcast ▸ node T' edge
        have hdet_m : det2 (v 0) (v (m + 1)) = 1 := by
          have h := hadj (m + 1)
          rw [show m + 1 + 1 = 0 + (m + 2) by omega, hanti 0, det2_neg_right, det2_swap] at h
          linarith
        let Ψ : ℤ × ℤ → ℤ × ℤ := fun p => p.1 • v 0 + p.2 • v (m + 1)
        have hΨ_det : ∀ p q, det2 (Ψ p) (Ψ q) = det2 p q := by
          intro p q
          dsimp [Ψ, det2] at hdet_m ⊢
          linear_combination (p.1 * q.2 - p.2 * q.1) * hdet_m
        have hφ_eq : ∀ k ≤ m, φ k = k := by
          intro k hk
          simp [φ, hrm_eq, Nat.div_eq_of_lt (by omega : k < m + 1)]
        have hvm_sub : v 0 + v (m + 1) = v m := by
          have h := hv_mid
          rw [hrm_eq, show m + 2 = 0 + (m + 2) by omega, hanti 0] at h
          ext <;>
            (have hx := congr_arg Prod.fst h; have hy := congr_arg Prod.snd h; simp at hx hy ⊢; omega)
        apply finish_from_coord T Ψ hΨ_det
        intro w hw
        rw [coord_cast hcast]
        by_cases hwm : w ≤ m
        · rw [coord_node_left T' edge (by omega)]
          have heq_coord := hΦ_coord w hwm
          dsimp [u', Φ] at heq_coord
          rw [hφ_eq w hwm, hφ_eq 0 (by omega), hφ_eq m le_rfl] at heq_coord
          change ((T'.coord w).1 + (T'.coord w).2) • v 0 + (T'.coord w).2 • v (m + 1) = v w
          rw [← heq_coord, ← hvm_sub]
          ext <;> simp <;> ring
        · have hw_eq : w = m + 1 := by omega
          subst hw_eq
          rw [coord_node_right T' edge (by omega)]
          have hsub : m + 1 - (m - 1 + 1) = 1 := by omega
          rw [hsub]; simp [Ψ, coord]
      · -- `r = m + 1`: deleted vertex is `0`; use `node edge T'`!
        have hr_eq : r = m + 1 := by omega
        have hcast : 0 + (m - 1) + 1 = m := by omega
        let T : Tri m := hcast ▸ node edge T'
        have hdet0 : det2 (v 0) (v (m + 1)) = 1 := by
          have h := hadj (m + 1)
          rw [show m + 1 + 1 = 0 + (m + 2) by omega, hanti 0, det2_neg_right, det2_swap] at h
          linarith
        let Ψ : ℤ × ℤ → ℤ × ℤ := fun p => p.1 • v 0 + p.2 • v (m + 1)
        have hΨ_det : ∀ p q, det2 (Ψ p) (Ψ q) = det2 p q := by
          intro p q
          dsimp [Ψ, det2] at hdet0 ⊢
          linear_combination (p.1 * q.2 - p.2 * q.1) * hdet0
        have hv1_eq : v 0 + v (m + 1) = v 1 := by
          have h := hv_mid
          rw [hr_eq, show m + 1 + 1 = 0 + (m + 2) by omega,
              show m + 1 + 2 = 1 + (m + 2) by omega, hanti 0, hanti 1] at h
          ext <;>
            (have hx := congr_arg Prod.fst h; have hy := congr_arg Prod.snd h; simp at hx hy ⊢; omega)
        have hφ_eq : ∀ k ≤ m, φ k = k + 1 := by
          intro k hk; simp [φ, show ¬(r ≤ m) by omega, Nat.div_eq_of_lt (by omega : k < m + 1)]
        apply finish_from_coord T Ψ hΨ_det
        intro w hw
        rw [coord_cast hcast]
        rcases eq_or_lt_of_le (Nat.zero_le w) with rfl | hw1
        · rw [coord_node_left edge T' (by omega)]; simp [Ψ, coord]
        · rw [coord_node_right edge T' (by omega)]
          have hsub : w - (0 + 1) = w - 1 := by omega
          rw [hsub]
          have heq_coord := hΦ_coord (w - 1) (by omega)
          dsimp [u', Φ] at heq_coord
          rw [hφ_eq (w - 1) (by omega), hφ_eq 0 (by omega), hφ_eq m le_rfl] at heq_coord
          rw [show w - 1 + 1 = w by omega] at heq_coord
          change (T'.coord (w - 1)).1 • v 0 + ((T'.coord (w - 1)).1 + (T'.coord (w - 1)).2) • v (m + 1) = v w
          rw [← heq_coord, ← hv1_eq]
          ext <;> simp <;> ring

private lemma upper_bound {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ → ℤ} (ha : IsPosFrieze m a) :
    ∃ j, 1 ≤ j ∧ ∀ i, 1 ≤ i → i ≤ m → a i j ≤ Nat.fib ((m + 1) / 2) := by
  obtain ⟨v, hadj, hanti, heq⟩ := frieze_has_vec hm ha
  have hpos : ∀ u i, 1 ≤ i → i ≤ m → 0 < det2 (v u) (v (u + i)) := fun u i h1 h2 => by
    rw [heq u i h1 h2]; exact ha.1 i (u + 1) h1 h2 (by omega)
  obtain ⟨T, hT⟩ := exists_tri_of_vec hm v hadj hanti hpos
  obtain ⟨j, hj, hsmall⟩ := T.exists_small_col (by omega)
  refine ⟨j, hj, ?_⟩
  intro i hi1 hi2
  have h1 : a i j = det2 (v (j - 1)) (v (j - 1 + i)) := by
    rw [show j = (j - 1) + 1 by omega]
    exact (heq (j - 1) i hi1 hi2).symm
  rw [h1, hT (j - 1) i hi1 hi2]
  have h2 := hsmall i hi1 (by omega)
  have hidx : (m - 1 + 2) / 2 = (m + 1) / 2 := by omega
  rw [hidx] at h2
  simpa [Tri.toFrieze] using h2

end Tri

theorem main_proof : ∀ m : ℕ, 2 ≤ m →
    IsGreatest {v : ℤ | ∃ a : ℕ → ℕ → ℤ, IsPosFrieze m a ∧ IsLeast (colMaxima m a) v}
      (Nat.fib ((m + 1) / 2) : ℤ) := by
  intro m hm
  constructor
  · -- Lower bound witness: `a = (Tri.zig (m - 1)).toFrieze`
    set T := Tri.zig (m - 1)
    let a := T.toFrieze
    have ha : IsPosFrieze m a := by
      simpa [show m - 1 + 1 = m by omega] using T.isPosFrieze_toFrieze
    have hidx : (m - 1 + 2) / 2 = (m + 1) / 2 := by omega
    have hlb : ∀ x ∈ colMaxima m a, (Nat.fib ((m + 1) / 2) : ℤ) ≤ x := by
      rintro x ⟨j, hj, _, hge⟩
      obtain ⟨i, hi1, hi2, hfi⟩ := Tri.zig_lower (by omega : 1 ≤ m - 1) j hj
      rw [hidx] at hfi
      exact le_trans hfi (hge ⟨i, hi1, by omega, rfl⟩)
    obtain ⟨j0, hj0, hsmall⟩ := T.exists_small_col (by omega)
    have hmem : (Nat.fib ((m + 1) / 2) : ℤ) ∈ colMaxima m a := by
      refine ⟨j0, hj0, ?_, ?_⟩
      · let S : Finset ℤ := (Finset.Icc 1 m).image (fun i => a i j0)
        have hne : S.Nonempty := ⟨a 1 j0, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
        have hmx_mem : S.max' hne ∈ colMaxima m a := by
          refine ⟨j0, hj0, ?_, ?_⟩
          · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
            exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, hEq.symm⟩
          · rintro y ⟨i, hi1, hi2, rfl⟩
            exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hi2⟩))
        have hge_mx : (Nat.fib ((m + 1) / 2) : ℤ) ≤ S.max' hne := hlb _ hmx_mem
        obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
        have hle_mx : S.max' hne ≤ Nat.fib ((m + 1) / 2) := by
          rw [← hEq, ← hidx]
          exact hsmall i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
        exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, by linarith⟩
      · rintro y ⟨i, hi1, hi2, rfl⟩
        rw [← hidx]
        exact hsmall i hi1 (by omega)
    exact ⟨a, ha, hmem, hlb⟩
  · -- Upper bound: every `v` in the set is `≤ Nat.fib ((m + 1) / 2)`
    rintro v ⟨a, ha, ⟨_, hv_lb⟩⟩
    obtain ⟨j, hj, hle⟩ := Tri.upper_bound hm ha
    have hmax_mem : ∃ x ∈ colMaxima m a, x ≤ Nat.fib ((m + 1) / 2) := by
      let S : Finset ℤ := (Finset.Icc 1 m).image (fun i => a i j)
      have hne : S.Nonempty := ⟨a 1 j, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
      refine ⟨S.max' hne, ⟨j, hj, ?_, ?_⟩, ?_⟩
      · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
        exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, hEq.symm⟩
      · rintro y ⟨i, hi1, hi2, rfl⟩
        exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hi2⟩))
      · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem S hne)
        rw [← hEq]
        exact hle i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    obtain ⟨x, hx_mem, hx_le⟩ := hmax_mem
    exact le_trans (hv_lb hx_mem) hx_le

end FriezeColumnMinimax

theorem OMA.solution : type_of% @OMA.S_mse2253197_frieze_column_minimax.main :=
  FriezeColumnMinimax.main_proof
