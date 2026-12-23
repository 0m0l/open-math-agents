import OMAStatements.S_mo_475052
import Mathlib.Tactic

namespace OMA.S_mo_475052.Sol

lemma abs_sub_le' (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  calc |x - y| = |x + -y| := by rw [sub_eq_add_neg]
    _ ≤ |x| + |-y| := abs_add_le _ _
    _ = |x| + |y| := by rw [abs_neg]

lemma foldl_range_succ (f : ℕ → ℝ) (n : ℕ) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range n).foldl (fun acc i => acc + f i) 0 + f n := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma foldl_range_zero_of_all (f : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, f i = 0) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero]

lemma foldl_range_congr (f₁ f₂ : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, f₁ i = f₂ i) :
    (List.range n).foldl (fun acc i => acc + f₁ i) 0 =
      (List.range n).foldl (fun acc i => acc + f₂ i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ, foldl_range_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

lemma foldl_range_mul_left (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + c * f i) 0 =
      c * (List.range n).foldl (fun acc i => acc + f i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ, foldl_range_succ, ih]
    ring

lemma foldl_range_neg (f : ℕ → ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + -(f i)) 0 =
      -((List.range n).foldl (fun acc i => acc + f i) 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ, foldl_range_succ, ih]
    ring

lemma foldl_range_split_first (f : ℕ → ℝ) (n : ℕ) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.range n).foldl (fun acc i => acc + f (i + 1)) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [foldl_range_succ, ih, foldl_range_succ]
    ring

lemma foldl_range_poly_bound (n : ℕ) (a : ℕ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 →
      |(List.range n).foldl (fun acc i => acc + a i * t ^ i) 0| ≤ M := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    rcases ih with ⟨M, _, h⟩
    refine ⟨M + |a n|, by positivity, fun t ht => ?_⟩
    rw [foldl_range_succ]
    calc
      |(List.range n).foldl (fun acc i => acc + a i * t ^ i) 0 + a n * t ^ n|
        ≤ |(List.range n).foldl (fun acc i => acc + a i * t ^ i) 0| + |a n * t ^ n| := abs_add_le _ _
      _ ≤ M + |a n| * |t| ^ n := by
          gcongr
          · exact h t ht
          · rw [abs_mul, abs_pow]
      _ ≤ M + |a n| * 1 := by
          gcongr
          exact pow_le_one₀ (abs_nonneg t) ht
      _ = M + |a n| := by ring

lemma poly1_eval_sub_const_bound (n : ℕ) (a : ℕ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 →
      |(List.range (n + 1)).foldl (fun acc i => acc + a i * t ^ i) 0 - a 0| ≤ M * |t| := by
  rcases foldl_range_poly_bound n (fun i => a (i + 1)) with ⟨M, hM, h⟩
  refine ⟨M, hM, fun t ht => ?_⟩
  rw [foldl_range_split_first, pow_zero, mul_one]
  have h1 : a 0 + (List.range n).foldl (fun acc i => acc + a (i + 1) * t ^ (i + 1)) 0 - a 0 =
      t * (List.range n).foldl (fun acc i => acc + a (i + 1) * t ^ i) 0 := by
    rw [← foldl_range_mul_left]
    have h2 : (List.range n).foldl (fun acc i => acc + a (i + 1) * t ^ (i + 1)) 0 =
        (List.range n).foldl (fun acc i => acc + t * (a (i + 1) * t ^ i)) 0 := by
      apply foldl_range_congr
      intro i _
      ring
    rw [h2]
    ring
  rw [h1, abs_mul, mul_comm |t|]
  gcongr
  exact h t ht

lemma poly1_eval_sub_linear_bound (n : ℕ) (a : ℕ → ℝ) (hn : 1 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 →
      |(List.range (n + 1)).foldl (fun acc i => acc + a i * t ^ i) 0 - (a 0 + a 1 * t)| ≤ M * t ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases foldl_range_poly_bound k (fun i => a (i + 1 + 1)) with ⟨M, hM, h⟩
  refine ⟨M, hM, fun t ht => ?_⟩
  rw [foldl_range_split_first, foldl_range_split_first]
  simp only [pow_zero, mul_one, zero_add, pow_one]
  have h1 : a 0 + (a 1 * t + (List.range k).foldl (fun acc i => acc + a (i + 1 + 1) * t ^ (i + 1 + 1)) 0) -
      (a 0 + a 1 * t) =
      t ^ 2 * (List.range k).foldl (fun acc i => acc + a (i + 1 + 1) * t ^ i) 0 := by
    rw [← foldl_range_mul_left]
    have h2 : (List.range k).foldl (fun acc i => acc + a (i + 1 + 1) * t ^ (i + 1 + 1)) 0 =
        (List.range k).foldl (fun acc i => acc + t ^ 2 * (a (i + 1 + 1) * t ^ i)) 0 := by
      apply foldl_range_congr
      intro i _
      ring
    rw [h2]
    ring
  rw [h1, abs_mul, abs_sq, mul_comm (t ^ 2)]
  gcongr
  exact h t ht

lemma eq_zero_of_abs_le_mul (A C : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → |A| ≤ C * t) : A = 0 := by
  by_contra hA
  have hApos : 0 < |A| := abs_pos.mpr hA
  let K : ℝ := max C 0 + 1
  have hKpos : 0 < K := by positivity
  have hCK : C ≤ K - 1 := by simp [K]
  have hK1 : 0 ≤ K - 1 := by simp [K]
  let t : ℝ := min 1 (|A| / (2 * K))
  have htpos : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ |A| / (2 * K) := min_le_right _ _
  have hle : |A| ≤ C * t := h t htpos ht1
  have hq : 0 < |A| / (2 * K) := by positivity
  have hlt : C * t < |A| := by
    calc
      C * t ≤ (K - 1) * t := mul_le_mul_of_nonneg_right hCK htpos.le
      _ ≤ (K - 1) * (|A| / (2 * K)) := mul_le_mul_of_nonneg_left ht2 hK1
      _ < K * (|A| / (2 * K)) := mul_lt_mul_of_pos_right (by linarith) hq
      _ = |A| / 2 := by field_simp
      _ < |A| := by linarith
  linarith

lemma poly2Eval_x_zero (d : ℕ) (c : ℕ → ℕ → ℝ) (x : ℝ) :
    poly2Eval d c x 0 = (List.range (d + 1)).foldl (fun acc i => acc + c i 0 * x ^ i) 0 := by
  unfold poly2Eval
  apply foldl_range_congr
  intro i _
  rw [foldl_range_split_first]
  have hz : (List.range d).foldl (fun acc' j => acc' + c i (j + 1) * x ^ i * (0 : ℝ) ^ (j + 1)) 0 = 0 := by
    apply foldl_range_zero_of_all
    intro j _
    simp
  rw [hz]
  simp

lemma poly2Eval_zero_y (d : ℕ) (c : ℕ → ℕ → ℝ) (y : ℝ) :
    poly2Eval d c 0 y = (List.range (d + 1)).foldl (fun acc j => acc + c 0 j * y ^ j) 0 := by
  unfold poly2Eval
  rw [foldl_range_split_first]
  have hz : (List.range d).foldl
      (fun acc i => acc + (List.range (d + 1)).foldl (fun acc' j => acc' + c (i + 1) j * (0 : ℝ) ^ (i + 1) * y ^ j) 0) 0 = 0 := by
    apply foldl_range_zero_of_all
    intro i _
    apply foldl_range_zero_of_all
    intro j _
    simp
  rw [hz, add_zero]
  apply foldl_range_congr
  intro j _
  simp

lemma poly2Eval_zero_zero (d : ℕ) (c : ℕ → ℕ → ℝ) :
    poly2Eval d c 0 0 = c 0 0 := by
  rw [poly2Eval_x_zero, foldl_range_split_first]
  have hz : (List.range d).foldl (fun acc i => acc + c (i + 1) 0 * (0 : ℝ) ^ (i + 1)) 0 = 0 := by
    apply foldl_range_zero_of_all
    intro i _
    simp
  rw [hz]
  simp

lemma poly2Eval_derivX_zero (d : ℕ) (c : ℕ → ℕ → ℝ) (hd : 1 ≤ d) :
    poly2Eval d (poly2DerivX d c) 0 0 = c 1 0 := by
  rw [poly2Eval_zero_zero]
  have hd0 : 0 < d := hd
  simp [poly2DerivX, hd0]

lemma poly2Eval_derivY_zero (d : ℕ) (c : ℕ → ℕ → ℝ) (hd : 1 ≤ d) :
    poly2Eval d (poly2DerivY d c) 0 0 = c 0 1 := by
  rw [poly2Eval_zero_zero]
  have hd0 : 0 < d := hd
  simp [poly2DerivY, hd0]

lemma isPolyConjugate_pos_deg {d : ℕ} {cF cG : ℕ → ℕ → ℝ} {V W : ℝ × ℝ → ℝ × ℝ}
    (h : isPolyConjugate d cF cG V W) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hdet := h.1 0 0
  simp [poly2Eval_zero_zero, poly2DerivX, poly2DerivY] at hdet

lemma lin_coeff_eq {d : ℕ} (hd : 1 ≤ d) (px py f g : ℕ → ℝ)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (α β u1 u2 : ℝ)
    (heq : ∀ t : ℝ,
      (List.range (d + 1)).foldl (fun acc i => acc + px i * t ^ i) 0 * (α * t) +
        (List.range (d + 1)).foldl (fun acc i => acc + py i * t ^ i) 0 * (β * t) =
      u1 * (List.range (d + 1)).foldl (fun acc i => acc + f i * t ^ i) 0 +
        u2 * (List.range (d + 1)).foldl (fun acc i => acc + g i * t ^ i) 0) :
    px 0 * α + py 0 * β = u1 * f 1 + u2 * g 1 := by
  rcases poly1_eval_sub_const_bound d px with ⟨M1, _, hpx⟩
  rcases poly1_eval_sub_const_bound d py with ⟨M2, _, hpy⟩
  rcases poly1_eval_sub_linear_bound d f hd with ⟨M3, _, hf⟩
  rcases poly1_eval_sub_linear_bound d g hd with ⟨M4, _, hg⟩
  have hdiff : (px 0 * α + py 0 * β) - (u1 * f 1 + u2 * g 1) = 0 := by
    apply eq_zero_of_abs_le_mul _ (M1 * |α| + M2 * |β| + |u1| * M3 + |u2| * M4)
    intro t ht0 ht1
    have htabs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    let Px := (List.range (d + 1)).foldl (fun acc i => acc + px i * t ^ i) 0
    let Py := (List.range (d + 1)).foldl (fun acc i => acc + py i * t ^ i) 0
    let Ft := (List.range (d + 1)).foldl (fun acc i => acc + f i * t ^ i) 0
    let Gt := (List.range (d + 1)).foldl (fun acc i => acc + g i * t ^ i) 0
    have hmul : t * ((px 0 * α + py 0 * β) - (u1 * f 1 + u2 * g 1)) =
        (u1 * (Ft - (f 0 + f 1 * t)) + u2 * (Gt - (g 0 + g 1 * t))) -
          ((Px - px 0) * (α * t) + (Py - py 0) * (β * t)) := by
      have h0 := heq t
      dsimp only [Px, Py, Ft, Gt] at *
      rw [hf0, hg0]
      linarith
    have hbound : |t * ((px 0 * α + py 0 * β) - (u1 * f 1 + u2 * g 1))| ≤
        (M1 * |α| + M2 * |β| + |u1| * M3 + |u2| * M4) * t ^ 2 := by
      rw [hmul]
      calc
        |(u1 * (Ft - (f 0 + f 1 * t)) + u2 * (Gt - (g 0 + g 1 * t))) -
            ((Px - px 0) * (α * t) + (Py - py 0) * (β * t))|
          ≤ |u1 * (Ft - (f 0 + f 1 * t))| + |u2 * (Gt - (g 0 + g 1 * t))| +
              (|(Px - px 0) * (α * t)| + |(Py - py 0) * (β * t)|) := by
            calc _ ≤ |u1 * (Ft - (f 0 + f 1 * t)) + u2 * (Gt - (g 0 + g 1 * t))| +
                  |(Px - px 0) * (α * t) + (Py - py 0) * (β * t)| := abs_sub_le' _ _
              _ ≤ _ := add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ |u1| * (M3 * t ^ 2) + |u2| * (M4 * t ^ 2) +
              (M1 * |t| * (|α| * |t|) + M2 * |t| * (|β| * |t|)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
            gcongr
            · exact hf t htabs
            · exact hg t htabs
            · exact hpx t htabs
            · exact hpy t htabs
        _ = (M1 * |α| + M2 * |β| + |u1| * M3 + |u2| * M4) * t ^ 2 := by
            rw [abs_of_pos ht0]
            ring
    rw [abs_mul, abs_of_pos ht0] at hbound
    nlinarith
  linarith

lemma part2_invariants (d : ℕ) (cF cG : ℕ → ℕ → ℝ)
    (v11 v12 v21 v22 w11 w12 w21 w22 : ℝ)
    (hconj : isPolyConjugate d cF cG (linVF v11 v12 v21 v22) (linVF w11 w12 w21 w22))
    (hF0 : poly2Eval d cF 0 0 = 0) (hG0 : poly2Eval d cG 0 0 = 0) :
    v11 + v22 = w11 + w22 ∧ v11 * v22 - v12 * v21 = w11 * w22 - w12 * w21 := by
  have hd : 1 ≤ d := isPolyConjugate_pos_deg hconj
  have hd0 : 0 < d := hd
  rw [poly2Eval_zero_zero] at hF0 hG0
  let a := cF 1 0
  let b := cF 0 1
  let c := cG 1 0
  let e := cG 0 1
  have hdet : a * e - b * c ≠ 0 := by
    have h0 := hconj.1 0 0
    rwa [poly2Eval_derivX_zero d cF hd, poly2Eval_derivY_zero d cG hd,
      poly2Eval_derivY_zero d cF hd, poly2Eval_derivX_zero d cG hd] at h0
  have h11 : a * v11 + b * v21 = w11 * a + w12 * c := by
    have h := lin_coeff_eq hd (fun i => poly2DerivX d cF i 0) (fun i => poly2DerivY d cF i 0)
      (fun i => cF i 0) (fun i => cG i 0) hF0 hG0 v11 v21 w11 w12 ?_
    · simpa [poly2DerivX, poly2DerivY, hd0, a, b, c] using h
    · intro t
      have ht := (hconj.2 t 0).1
      simpa [linVF, poly2Eval_x_zero] using ht
  have h21 : c * v11 + e * v21 = w21 * a + w22 * c := by
    have h := lin_coeff_eq hd (fun i => poly2DerivX d cG i 0) (fun i => poly2DerivY d cG i 0)
      (fun i => cF i 0) (fun i => cG i 0) hF0 hG0 v11 v21 w21 w22 ?_
    · simpa [poly2DerivX, poly2DerivY, hd0, a, c, e] using h
    · intro t
      have ht := (hconj.2 t 0).2
      simpa [linVF, poly2Eval_x_zero] using ht
  have h12 : a * v12 + b * v22 = w11 * b + w12 * e := by
    have h := lin_coeff_eq hd (fun j => poly2DerivX d cF 0 j) (fun j => poly2DerivY d cF 0 j)
      (fun j => cF 0 j) (fun j => cG 0 j) hF0 hG0 v12 v22 w11 w12 ?_
    · simpa [poly2DerivX, poly2DerivY, hd0, a, b, e] using h
    · intro t
      have ht := (hconj.2 0 t).1
      simpa [linVF, poly2Eval_zero_y] using ht
  have h22 : c * v12 + e * v22 = w21 * b + w22 * e := by
    have h := lin_coeff_eq hd (fun j => poly2DerivX d cG 0 j) (fun j => poly2DerivY d cG 0 j)
      (fun j => cF 0 j) (fun j => cG 0 j) hF0 hG0 v12 v22 w21 w22 ?_
    · simpa [poly2DerivX, poly2DerivY, hd0, b, c, e] using h
    · intro t
      have ht := (hconj.2 0 t).2
      simpa [linVF, poly2Eval_zero_y] using ht
  refine ⟨?_, ?_⟩
  · have htr : (a * e - b * c) * (v11 + v22) = (a * e - b * c) * (w11 + w22) := by
      calc
        (a * e - b * c) * (v11 + v22)
          = e * (a * v11 + b * v21) - c * (a * v12 + b * v22) -
              b * (c * v11 + e * v21) + a * (c * v12 + e * v22) := by ring
        _ = e * (w11 * a + w12 * c) - c * (w11 * b + w12 * e) -
              b * (w21 * a + w22 * c) + a * (w21 * b + w22 * e) := by rw [h11, h12, h21, h22]
        _ = (a * e - b * c) * (w11 + w22) := by ring
    exact mul_left_cancel₀ hdet htr
  · have hdt : (a * e - b * c) * (v11 * v22 - v12 * v21) =
        (a * e - b * c) * (w11 * w22 - w12 * w21) := by
      calc
        (a * e - b * c) * (v11 * v22 - v12 * v21)
          = (a * v11 + b * v21) * (c * v12 + e * v22) -
              (a * v12 + b * v22) * (c * v11 + e * v21) := by ring
        _ = (w11 * a + w12 * c) * (w21 * b + w22 * e) -
              (w11 * b + w12 * e) * (w21 * a + w22 * c) := by rw [h11, h22, h12, h21]
        _ = (a * e - b * c) * (w11 * w22 - w12 * w21) := by ring
    exact mul_left_cancel₀ hdet hdt

lemma part4_ham (d : ℕ) (hd : 1 ≤ d) :
    (∀ x y : ℝ,
      ((2 * d : ℕ) * x ^ (2 * d - 1)) * (hamVF d (x, y)).1 +
        ((2 * d : ℕ) * y ^ (2 * d - 1)) * (hamVF d (x, y)).2 = 0) ∧
    (∀ x y : ℝ, x ^ (2 * d) ≤ hamPoly d (x, y) ∧ y ^ (2 * d) ≤ hamPoly d (x, y)) ∧
    (∀ x y : ℝ, hamVF d (x, y) = (0, 0) ↔ x = 0 ∧ y = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [hamVF]
    ring
  · intro x y
    have hx : 0 ≤ x ^ (2 * d) := by
      rw [pow_mul]
      positivity
    have hy : 0 ≤ y ^ (2 * d) := by
      rw [pow_mul]
      positivity
    simp only [hamPoly]
    exact ⟨le_add_of_nonneg_right hy, le_add_of_nonneg_left hx⟩
  · intro x y
    have h2d : ((2 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : 2 * d - 1 ≠ 0 := by omega
    simp only [hamVF, Prod.mk.injEq, neg_eq_zero, mul_eq_zero, pow_eq_zero_iff hexp,
      h2d, false_or]
    tauto

lemma ham_derivY_zero_at_origin {d₁ d₂ D : ℕ} (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ < d₂) (hD : 1 ≤ D)
    (cK cH : ℕ → ℕ → ℝ) (hH0 : cH 0 0 = 0) (s : ℝ) (hs : |s| = 1)
    (heq : ∀ t : ℝ,
      poly2Eval D (poly2DerivY D cK) t 0 * (-((2 * d₁ : ℕ) * t ^ (2 * d₁ - 1))) =
        s * ((2 * d₂ : ℕ) * (poly2Eval D cH t 0) ^ (2 * d₂ - 1))) :
    cK 0 1 = 0 := by
  rw [← poly2Eval_derivY_zero D cK hD]
  rcases poly1_eval_sub_const_bound D (fun i => poly2DerivY D cK i 0) with ⟨M₁, _, hK⟩
  rcases poly1_eval_sub_const_bound D (fun i => cH i 0) with ⟨M₂, _, hH⟩
  have h2d₁ : (0 : ℝ) < (2 * d₁ : ℕ) := by
    have : 0 < 2 * d₁ := by omega
    exact_mod_cast this
  have h2d₂ : (0 : ℝ) < (2 * d₂ : ℕ) := by
    have : 0 < 2 * d₂ := by omega
    exact_mod_cast this
  have hmul_zero : poly2Eval D (poly2DerivY D cK) 0 0 * (2 * d₁ : ℕ) = 0 := by
    apply eq_zero_of_abs_le_mul _ (M₁ * (2 * d₁ : ℕ) + (2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1))
    intro t ht0 ht1
    have htabs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    have hKt : |poly2Eval D (poly2DerivY D cK) t 0 - poly2Eval D (poly2DerivY D cK) 0 0| ≤ M₁ * t := by
      rw [poly2Eval_x_zero, poly2Eval_zero_zero]
      simpa [abs_of_pos ht0] using hK t htabs
    have hHt : |poly2Eval D cH t 0| ≤ M₂ * t := by
      have h := hH t htabs
      rw [← poly2Eval_x_zero, hH0, sub_zero, abs_of_pos ht0] at h
      exact h
    have heqt := heq t
    have hpow_le : |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ) * t ^ (2 * d₁ - 1) ≤
        ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t ^ (2 * d₂ - 1) := by
      have habs : |poly2Eval D (poly2DerivY D cK) t 0 * (-((2 * d₁ : ℕ) * t ^ (2 * d₁ - 1)))| =
          |s * ((2 * d₂ : ℕ) * (poly2Eval D cH t 0) ^ (2 * d₂ - 1))| := congrArg abs heqt
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos h2d₁, abs_pow, abs_of_pos ht0] at habs
      rw [abs_mul, hs, one_mul, abs_mul, abs_of_pos h2d₂, abs_pow] at habs
      calc
        |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ) * t ^ (2 * d₁ - 1)
          = |poly2Eval D (poly2DerivY D cK) t 0| * ((2 * d₁ : ℕ) * t ^ (2 * d₁ - 1)) := by ring
        _ = (2 * d₂ : ℕ) * |poly2Eval D cH t 0| ^ (2 * d₂ - 1) := habs
        _ ≤ (2 * d₂ : ℕ) * (M₂ * t) ^ (2 * d₂ - 1) := by gcongr
        _ = ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t ^ (2 * d₂ - 1) := by
            rw [mul_pow]; ring
    have htexp : t ^ (2 * d₂ - 1) = t ^ (2 * d₂ - 2 * d₁) * t ^ (2 * d₁ - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hdiff_ge : 1 ≤ 2 * d₂ - 2 * d₁ := by omega
    have htp : 0 < t ^ (2 * d₁ - 1) := pow_pos ht0 _
    have ht_pow_le : t ^ (2 * d₂ - 2 * d₁) ≤ t := by
      calc
        t ^ (2 * d₂ - 2 * d₁) ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 hdiff_ge
        _ = t := pow_one t
    have hK_div : |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ) ≤
        ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t := by
      have hdiv : |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ) * t ^ (2 * d₁ - 1) ≤
          (((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t ^ (2 * d₂ - 2 * d₁)) * t ^ (2 * d₁ - 1) := by
        rw [htexp] at hpow_le
        linarith
      have hdiv' : |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ) ≤
          ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t ^ (2 * d₂ - 2 * d₁) :=
        le_of_mul_le_mul_right hdiv htp
      calc
        |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ)
          ≤ ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t ^ (2 * d₂ - 2 * d₁) := hdiv'
        _ ≤ ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t := by gcongr
    have htri : |poly2Eval D (poly2DerivY D cK) 0 0| ≤
        |poly2Eval D (poly2DerivY D cK) t 0 - poly2Eval D (poly2DerivY D cK) 0 0| +
          |poly2Eval D (poly2DerivY D cK) t 0| := by
      calc
        |poly2Eval D (poly2DerivY D cK) 0 0|
          = |-(poly2Eval D (poly2DerivY D cK) t 0 - poly2Eval D (poly2DerivY D cK) 0 0) +
              poly2Eval D (poly2DerivY D cK) t 0| := by ring_nf
        _ ≤ |-(poly2Eval D (poly2DerivY D cK) t 0 - poly2Eval D (poly2DerivY D cK) 0 0)| +
              |poly2Eval D (poly2DerivY D cK) t 0| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    rw [abs_mul, abs_of_pos h2d₁]
    calc
      |poly2Eval D (poly2DerivY D cK) 0 0| * (2 * d₁ : ℕ)
        ≤ (M₁ * t + |poly2Eval D (poly2DerivY D cK) t 0|) * (2 * d₁ : ℕ) := by
          gcongr
          linarith
      _ = M₁ * (2 * d₁ : ℕ) * t + |poly2Eval D (poly2DerivY D cK) t 0| * (2 * d₁ : ℕ) := by ring
      _ ≤ M₁ * (2 * d₁ : ℕ) * t + ((2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t := by gcongr
      _ = (M₁ * (2 * d₁ : ℕ) + (2 * d₂ : ℕ) * M₂ ^ (2 * d₂ - 1)) * t := by ring
  exact (mul_eq_zero.mp hmul_zero).resolve_right h2d₁.ne'

end OMA.S_mo_475052.Sol

theorem OMA.solution : type_of% @OMA.S_mo_475052.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a b c d p ha hb
      refine ⟨?_, ?_, mul_ne_zero ha hb⟩
      · intro z
        ext <;> simp <;> field_simp <;> ring
      · intro w
        ext <;> simp <;> field_simp <;> ring
    · intro a b c d e f hΔ
      refine ⟨?_, ?_⟩
      · intro z
        refine Prod.ext ?_ ?_
        · show (d * ((a * z.1 + b * z.2 + e) - e) - b * ((c * z.1 + d * z.2 + f) - f)) /
              (a * d - b * c) = z.1
          rw [div_eq_iff hΔ]; ring
        · show (-c * ((a * z.1 + b * z.2 + e) - e) + a * ((c * z.1 + d * z.2 + f) - f)) /
              (a * d - b * c) = z.2
          rw [div_eq_iff hΔ]; ring
      · intro w
        refine Prod.ext ?_ ?_
        · show a * ((d * (w.1 - e) - b * (w.2 - f)) / (a * d - b * c)) +
              b * ((-c * (w.1 - e) + a * (w.2 - f)) / (a * d - b * c)) + e = w.1
          have key : a * (d * (w.1 - e) - b * (w.2 - f)) + b * (-c * (w.1 - e) + a * (w.2 - f)) =
              (w.1 - e) * (a * d - b * c) := by ring
          calc _ = (a * (d * (w.1 - e) - b * (w.2 - f)) + b * (-c * (w.1 - e) + a * (w.2 - f))) /
                (a * d - b * c) + e := by ring
            _ = w.1 := by rw [key, mul_div_assoc, div_self hΔ, mul_one]; ring
        · show c * ((d * (w.1 - e) - b * (w.2 - f)) / (a * d - b * c)) +
              d * ((-c * (w.1 - e) + a * (w.2 - f)) / (a * d - b * c)) + f = w.2
          have key : c * (d * (w.1 - e) - b * (w.2 - f)) + d * (-c * (w.1 - e) + a * (w.2 - f)) =
              (w.2 - f) * (a * d - b * c) := by ring
          calc _ = (c * (d * (w.1 - e) - b * (w.2 - f)) + d * (-c * (w.1 - e) + a * (w.2 - f))) /
                (a * d - b * c) + f := by ring
            _ = w.2 := by rw [key, mul_div_assoc, div_self hΔ, mul_one]; ring
    · intro d q y
      have hderiv : OMA.S_mo_475052.poly1Eval d
          (OMA.S_mo_475052.poly1Deriv (fun i => -(OMA.S_mo_475052.poly1Antideriv q i))) y =
          -(OMA.S_mo_475052.poly1Eval d q y) := by
        unfold OMA.S_mo_475052.poly1Eval
        rw [← OMA.S_mo_475052.Sol.foldl_range_neg]
        apply OMA.S_mo_475052.Sol.foldl_range_congr
        intro i _
        have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
        show ((i + 1 : ℕ) : ℝ) * (-(OMA.S_mo_475052.poly1Antideriv q (i + 1))) * y ^ i =
          -(q i * y ^ i)
        have hA : OMA.S_mo_475052.poly1Antideriv q (i + 1) = q i / ((i + 1 : ℕ) : ℝ) := by
          simp only [OMA.S_mo_475052.poly1Antideriv, Nat.add_one_ne_zero, if_false,
            Nat.add_sub_cancel]
        have hc : ((i + 1 : ℕ) : ℝ) * (q i / ((i + 1 : ℕ) : ℝ)) = q i := by
          field_simp
        rw [hA, mul_neg, hc]
        ring
      show 1 * OMA.S_mo_475052.poly1Eval d q y + OMA.S_mo_475052.poly1Eval d
          (OMA.S_mo_475052.poly1Deriv (fun i => -(OMA.S_mo_475052.poly1Antideriv q i))) y = 0
      rw [hderiv]
      ring
  · exact OMA.S_mo_475052.Sol.part2_invariants
  · refine ⟨?_, ?_, ?_⟩
    · intro x y
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · intro d cF cG hconj
      have h0 := hconj.2 0 0
      simp [OMA.S_mo_475052.linVF] at h0
      have hinv := OMA.S_mo_475052.Sol.part2_invariants d cF cG 0 (-1) 1 0 1 0 0 (-1)
        hconj h0.1.symm h0.2
      norm_num at hinv
    · intro lam mu hlam hmu hne d cF cG hconj
      have h0 := hconj.2 0 0
      simp [OMA.S_mo_475052.linVF, hmu.ne'] at h0
      have hinv := OMA.S_mo_475052.Sol.part2_invariants d cF cG 0 (-lam) lam 0 0 (-mu) mu 0
        hconj h0.2 h0.1
      have hsq : lam ^ 2 = mu ^ 2 := by linarith [hinv.2]
      have heq : lam = mu := by nlinarith
      exact hne heq
  · exact OMA.S_mo_475052.Sol.part4_ham
  · intro d₁ d₂ hd₁ hd₁₂ D cF cG hconj
    have hD : 1 ≤ D := OMA.S_mo_475052.Sol.isPolyConjugate_pos_deg hconj
    have hd₂ : 1 ≤ d₂ := by omega
    have h0 := hconj.2 0 0
    have hexp1 : 2 * d₁ - 1 ≠ 0 := by omega
    have hexp2 : 2 * d₂ - 1 ≠ 0 := by omega
    have h2d2 : ((2 * d₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [OMA.S_mo_475052.hamVF, zero_pow hexp1, mul_zero, neg_zero] at h0
    have hG : OMA.S_mo_475052.poly2Eval D cG 0 0 = 0 := by
      have h := h0.1
      rw [add_zero, eq_comm, mul_eq_zero] at h
      exact (pow_eq_zero_iff hexp2).mp (h.resolve_left h2d2)
    have hF : OMA.S_mo_475052.poly2Eval D cF 0 0 = 0 := by
      have h := h0.2
      rw [add_zero, eq_comm, neg_eq_zero, mul_eq_zero] at h
      exact (pow_eq_zero_iff hexp2).mp (h.resolve_left h2d2)
    rw [OMA.S_mo_475052.Sol.poly2Eval_zero_zero] at hF hG
    have hFy0 : cF 0 1 = 0 := by
      apply OMA.S_mo_475052.Sol.ham_derivY_zero_at_origin hd₁ hd₁₂ hD cF cG hG 1 (by simp)
      intro t
      have ht := (hconj.2 t 0).1
      simpa [OMA.S_mo_475052.hamVF, hexp1] using ht
    have hGy0 : cG 0 1 = 0 := by
      apply OMA.S_mo_475052.Sol.ham_derivY_zero_at_origin hd₁ hd₁₂ hD cG cF hF (-1) (by simp)
      intro t
      have ht := (hconj.2 t 0).2
      simpa [OMA.S_mo_475052.hamVF, hexp1] using ht
    have hdet := hconj.1 0 0
    rw [OMA.S_mo_475052.Sol.poly2Eval_derivY_zero D cF hD,
      OMA.S_mo_475052.Sol.poly2Eval_derivY_zero D cG hD, hFy0, hGy0] at hdet
    simp at hdet
