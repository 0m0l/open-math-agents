import OMAStatements.S_mo_437839

/-
Crux: For every continuous F : I × S³ → S³, where S³ is the unit
sphere in ℂ × ℂ, it is impossible that both of the following hold
for every p : S³:
  F (0, p) = joinSquare p
  F (1, p) = doubleThree p
The map joinSquare squares both angular coordinates and preserves
their radii. In suspension coordinates doubleThree runs through the
sphere once on the first half and once more after applying the
antipodal map. Their degrees are four and two, respectively.
This is the degree computation behind the Hopf-class obstruction in
https://mathoverflow.net/questions/437839#comment-1128919
-/

open OMA.S_mo_437839 CategoryTheory AlgebraicTopology Simplicial
open scoped unitInterval

noncomputable section

namespace Cubical

private def d {A : Type*} [AddCommGroup A] (v : A) (f : A → ℝ) (p : A) : ℝ :=
  f (p + v) - f p

private abbrev V := Fin 4 → ℝ

private theorem vec0 (a b c e : ℝ) : ![a,b,c,e] (0 : Fin 4) = a := rfl
private theorem vec1 (a b c e : ℝ) : ![a,b,c,e] (1 : Fin 4) = b := rfl
private theorem vec2 (a b c e : ℝ) : ![a,b,c,e] (2 : Fin 4) = c := rfl
private theorem vec3 (a b c e : ℝ) : ![a,b,c,e] (3 : Fin 4) = e := rfl

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private def S (p q r s : V) : ℝ :=
  p 0 * (q 1 - p 1) * (r 2 - q 2) * (s 3 - r 3)

private def T (p q r s t : V) : ℝ :=
  (q 0 - p 0) * (r 1 - q 1) * (s 2 - r 2) * (t 3 - s 3)

private def sBoundary (p q r s t : V) : ℝ :=
  S q r s t - S p r s t + S p q s t - S p q r t + S p q r s

private theorem sBoundary_eq (p q r s t : V) :
    sBoundary p q r s t = T p q r s t := by
  unfold sBoundary S T
  ring

private def C {A : Type*} [AddCommGroup A] (f : A → V) (a b c p : A) : ℝ :=
  S (f p) (f (p+a)) (f (p+a+b)) (f (p+a+b+c)) -
  S (f p) (f (p+a)) (f (p+a+c)) (f (p+a+c+b)) -
  S (f p) (f (p+b)) (f (p+b+a)) (f (p+b+a+c)) +
  S (f p) (f (p+b)) (f (p+b+c)) (f (p+b+c+a)) +
  S (f p) (f (p+c)) (f (p+c+a)) (f (p+c+a+b)) -
  S (f p) (f (p+c)) (f (p+c+b)) (f (p+c+b+a))

private def D {A : Type*} [AddCommGroup A] (f : A → V) (a b c e p : A) : ℝ :=
  d a (C f b c e) p - d b (C f a c e) p + d c (C f a b e) p - d e (C f a b c) p

-- The alternating boundary of D vanishes by cancellation of the second differences.
private theorem D_closed {A : Type*} [AddCommGroup A] (f : A → V) (a b c e t p : A) :
    d a (D f b c e t) p - d b (D f a c e t) p + d c (D f a b e t) p -
      d e (D f a b c t) p + d t (D f a b c e) p = 0 := by
  simp only [D, d, add_assoc (G := A), add_comm (G := A), add_left_comm (G := A)]
  abel

-- The signed sum over the staircase triangulation of one four-dimensional cell.
private def pathSum {A : Type*} [AddCommGroup A]
    (φ : V → V → V → V → V → ℝ) (f : A → V) (a b c e p : A) : ℝ :=
  φ (f p) (f (p+a)) (f (p+a+b)) (f (p+a+b+c)) (f (p+a+b+c+e))
  - φ (f p) (f (p+a)) (f (p+a+b)) (f (p+a+b+e)) (f (p+a+b+e+c))
  - φ (f p) (f (p+a)) (f (p+a+c)) (f (p+a+c+b)) (f (p+a+c+b+e))
  + φ (f p) (f (p+a)) (f (p+a+c)) (f (p+a+c+e)) (f (p+a+c+e+b))
  + φ (f p) (f (p+a)) (f (p+a+e)) (f (p+a+e+b)) (f (p+a+e+b+c))
  - φ (f p) (f (p+a)) (f (p+a+e)) (f (p+a+e+c)) (f (p+a+e+c+b))
  - φ (f p) (f (p+b)) (f (p+b+a)) (f (p+b+a+c)) (f (p+b+a+c+e))
  + φ (f p) (f (p+b)) (f (p+b+a)) (f (p+b+a+e)) (f (p+b+a+e+c))
  + φ (f p) (f (p+b)) (f (p+b+c)) (f (p+b+c+a)) (f (p+b+c+a+e))
  - φ (f p) (f (p+b)) (f (p+b+c)) (f (p+b+c+e)) (f (p+b+c+e+a))
  - φ (f p) (f (p+b)) (f (p+b+e)) (f (p+b+e+a)) (f (p+b+e+a+c))
  + φ (f p) (f (p+b)) (f (p+b+e)) (f (p+b+e+c)) (f (p+b+e+c+a))
  + φ (f p) (f (p+c)) (f (p+c+a)) (f (p+c+a+b)) (f (p+c+a+b+e))
  - φ (f p) (f (p+c)) (f (p+c+a)) (f (p+c+a+e)) (f (p+c+a+e+b))
  - φ (f p) (f (p+c)) (f (p+c+b)) (f (p+c+b+a)) (f (p+c+b+a+e))
  + φ (f p) (f (p+c)) (f (p+c+b)) (f (p+c+b+e)) (f (p+c+b+e+a))
  + φ (f p) (f (p+c)) (f (p+c+e)) (f (p+c+e+a)) (f (p+c+e+a+b))
  - φ (f p) (f (p+c)) (f (p+c+e)) (f (p+c+e+b)) (f (p+c+e+b+a))
  - φ (f p) (f (p+e)) (f (p+e+a)) (f (p+e+a+b)) (f (p+e+a+b+c))
  + φ (f p) (f (p+e)) (f (p+e+a)) (f (p+e+a+c)) (f (p+e+a+c+b))
  + φ (f p) (f (p+e)) (f (p+e+b)) (f (p+e+b+a)) (f (p+e+b+a+c))
  - φ (f p) (f (p+e)) (f (p+e+b)) (f (p+e+b+c)) (f (p+e+b+c+a))
  - φ (f p) (f (p+e)) (f (p+e+c)) (f (p+e+c+a)) (f (p+e+c+a+b))
  + φ (f p) (f (p+e)) (f (p+e+c)) (f (p+e+c+b)) (f (p+e+c+b+a))

set_option maxHeartbeats 2500000 in
private theorem D_pathSum {A : Type*} [AddCommGroup A] (f : A → V) (a b c e p : A) :
    D f a b c e p = pathSum T f a b c e p := by
  have h : D f a b c e p = pathSum sBoundary f a b c e p := by
    simp only [D, d, C, pathSum, sBoundary, add_assoc (G := A), add_comm (G := A), add_left_comm (G := A)]
    abel
  simpa only [pathSum, sBoundary_eq] using h

set_option maxHeartbeats 1500000 in
private theorem D_zero {A : Type*} [AddCommGroup A] (f : A → V) (a b c e p : A)
    (i : Fin 4) (r : ℝ)
    (h : ∀ s t u v : Bool, f (p + (if s then a else 0) + (if t then b else 0) +
      (if u then c else 0) + (if v then e else 0)) i = r) :
    D f a b c e p = 0 := by
  have h0 := h false false false false
  have h1 := h false false false true
  have h2 := h false false true false
  have h3 := h false false true true
  have h4 := h false true false false
  have h5 := h false true false true
  have h6 := h false true true false
  have h7 := h false true true true
  have h8 := h true false false false
  have h9 := h true false false true
  have h10 := h true false true false
  have h11 := h true false true true
  have h12 := h true true false false
  have h13 := h true true false true
  have h14 := h true true true false
  have h15 := h true true true true
  simp only [Bool.false_eq_true, ↓reduceIte, if_true, add_zero,
    add_assoc (G := A), add_comm (G := A), add_left_comm (G := A)] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [D_pathSum]
  unfold pathSum T
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [add_assoc (G := A), add_comm (G := A), add_left_comm (G := A), h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero, zero_sub, neg_zero]

set_option maxHeartbeats 1500000 in
private theorem D_separable {A : Type*} [AddCommGroup A] (f : A → V) (a b c e p : A)
    (lo hi : V)
    (h : ∀ s t u v : Bool, f (p + (if s then a else 0) + (if t then b else 0) +
      (if u then c else 0) + (if v then e else 0)) =
      ![if s then hi 0 else lo 0, if t then hi 1 else lo 1,
        if u then hi 2 else lo 2, if v then hi 3 else lo 3]) :
    D f a b c e p = (hi 0 - lo 0) * (hi 1 - lo 1) * (hi 2 - lo 2) * (hi 3 - lo 3) := by
  have h0 := h false false false false
  have h1 := h false false false true
  have h2 := h false false true false
  have h3 := h false false true true
  have h4 := h false true false false
  have h5 := h false true false true
  have h6 := h false true true false
  have h7 := h false true true true
  have h8 := h true false false false
  have h9 := h true false false true
  have h10 := h true false true false
  have h11 := h true false true true
  have h12 := h true true false false
  have h13 := h true true false true
  have h14 := h true true true false
  have h15 := h true true true true
  simp only [Bool.false_eq_true, ↓reduceIte, if_true, add_zero,
    add_assoc (G := A), add_comm (G := A), add_left_comm (G := A)] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [D_pathSum]
  unfold pathSum T
  simp only [add_assoc (G := A), add_comm (G := A), add_left_comm (G := A), h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero, zero_sub, neg_zero,
    vec0, vec1, vec2, vec3]

private def W {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) (g : A → ℝ) (p : A) : ℝ :=
  ∑ k ∈ Finset.range n, g (p + k • a)

private theorem W_sub {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) (f g : A → ℝ) :
    W n a (f - g) = W n a f - W n a g := by
  funext p
  simp only [W, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem W_add {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) (f g : A → ℝ) :
    W n a (f + g) = W n a f + W n a g := by
  funext p
  exact Finset.sum_add_distrib

private theorem W_zero {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) :
    W n a 0 = 0 := by
  funext p
  simp [W]

private theorem W_comm_d {A : Type*} [AddCommGroup A] (n : ℕ) (a b : A) (f : A → ℝ) :
    W n a (d b f) = d b (W n a f) := by
  funext p
  simp only [W, d, Finset.sum_sub_distrib, add_assoc (G := A), add_comm (G := A), add_left_comm (G := A)]

private theorem W_d {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) (f : A → ℝ) :
    W n a (d a f) = d (n • a) f := by
  funext p
  unfold W d
  simpa only [succ_nsmul, add_assoc, zero_nsmul, add_zero] using
    (Finset.sum_range_sub (fun k => f (p + k • a)) n)

private def grid4 {A : Type*} [AddCommGroup A] (n : ℕ) (a b c e : A) (g : A → ℝ) : A → ℝ :=
  W n a (W n b (W n c (W n e g)))

private theorem grid4_congr {A : Type*} [AddCommGroup A]
    (n : ℕ) (a b c e p : A) (f g : A → ℝ)
    (h : ∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
      f (p + i • a + j • b + k • c + l • e) = g (p + i • a + j • b + k • c + l • e)) :
    grid4 n a b c e f p = grid4 n a b c e g p := by
  unfold grid4 W
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  exact h i j k l (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)

private theorem flux_eq {A : Type*} [AddCommGroup A] (n : ℕ)
    (f : A → V) (t a b c e p : A)
    (ha : d (n • a) (grid4 n t b c e (D f t b c e)) p = 0)
    (hb : d (n • b) (grid4 n t a c e (D f t a c e)) p = 0)
    (hc : d (n • c) (grid4 n t a b e (D f t a b e)) p = 0)
    (he : d (n • e) (grid4 n t a b c (D f t a b c)) p = 0) :
    d (n • t) (grid4 n a b c e (D f a b c e)) p = 0 := by
  have hh := congrArg (fun g : A → ℝ => W n t (grid4 n a b c e g) p)
    (show (d t (D f a b c e) - d a (D f t b c e) + d b (D f t a c e) -
      d c (D f t a b e) + d e (D f t a b c)) = 0 from funext (D_closed f t a b c e))
  dsimp only [grid4] at hh ha hb hc he ⊢
  simp only [W_add, W_sub, W_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hh
  have ht' : W n t (W n a (W n b (W n c (W n e (d t (D f a b c e)))))) =
      d (n • t) (W n a (W n b (W n c (W n e (D f a b c e))))) := by
    rw [W_comm_d n e t, W_comm_d n c t, W_comm_d n b t, W_comm_d n a t, W_d]
  have ha' : W n t (W n a (W n b (W n c (W n e (d a (D f t b c e)))))) =
      d (n • a) (W n t (W n b (W n c (W n e (D f t b c e))))) := by
    rw [W_comm_d n e a, W_comm_d n c a, W_comm_d n b a, W_d, W_comm_d]
  have hb' : W n t (W n a (W n b (W n c (W n e (d b (D f t a c e)))))) =
      d (n • b) (W n t (W n a (W n c (W n e (D f t a c e))))) := by
    rw [W_comm_d n e b, W_comm_d n c b, W_d, W_comm_d, W_comm_d]
  have hc' : W n t (W n a (W n b (W n c (W n e (d c (D f t a b e)))))) =
      d (n • c) (W n t (W n a (W n b (W n e (D f t a b e))))) := by
    rw [W_comm_d n e c, W_d, W_comm_d, W_comm_d, W_comm_d]
  have he' : W n t (W n a (W n b (W n c (W n e (d e (D f t a b c)))))) =
      d (n • e) (W n t (W n a (W n b (W n c (D f t a b c))))) := by
    rw [W_d, W_comm_d, W_comm_d, W_comm_d, W_comm_d]
  simpa only [ht', ha', hb', hc', he', ha, hb, hc, he, sub_zero, add_zero] using hh

open scoped unitInterval

private abbrev X := Fin 5 → ℝ
abbrev Cube := Metric.sphere (0 : V) 1

private def clip (x : ℝ) : ℝ := max (-1) (min 1 (2*x))

private theorem clip_pos {x : ℝ} (h : 1/2 ≤ x) : clip x = 1 := by
  unfold clip
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem clip_neg {x : ℝ} (h : x ≤ -(1/2)) : clip x = -1 := by
  unfold clip
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem clip_odd (x : ℝ) : clip (-x) = -clip x := by
  rcases le_or_gt x (-(1/2)) with h | h
  · rw [clip_neg h, clip_pos (by linarith)]
    norm_num
  rcases le_or_gt (1/2) x with h' | h'
  · rw [clip_pos h', clip_neg (by linarith)]
  · unfold clip
    rw [min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private theorem clip_mem (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem cube_bound (x : Cube) (i : Fin 4) : |x.val i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x.val i).trans_eq (mem_sphere_zero_iff_norm.mp x.prop)

private theorem cube_has_side (x : Cube) : ∃ i, |x.val i| = 1 := by
  by_contra! h
  have hl : ‖x.val‖ < 1 := (pi_norm_lt_iff (by norm_num)).2 fun i =>
    lt_of_le_of_ne (cube_bound x i) (by simpa only [Real.norm_eq_abs] using h i)
  exact hl.ne (mem_sphere_zero_iff_norm.mp x.prop)

private def ax (j : Fin 5) : X := Pi.single j 1

private def space (n : ℝ) (x : X) : V := fun i => 2 * x i.succ / n - 1

private def inBox (n : ℝ) (x : X) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ n

private theorem space_mem {n : ℝ} (hn : 0 < n) {x : X}
    (hx : inBox n x) {j : Fin 4} (hj : x j.succ = 0 ∨ x j.succ = n) :
    space n x ∈ Metric.sphere (0 : V) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h₁ : 0 ≤ 2 * x i.succ / n := div_nonneg (mul_nonneg (by norm_num) (hx _).1) hn.le
    have h₂ : 2 * x i.succ / n ≤ 2 :=
      (div_le_iff₀ hn).2 (mul_le_mul_of_nonneg_left (hx _).2 (by norm_num))
    unfold space
    constructor <;> linarith
  · have h := norm_le_pi_norm (space n x) j
    rcases hj with h0 | h0 <;> norm_num [space, h0, hn.ne', Real.norm_eq_abs] at h <;> exact h

private def boundaryPoint {n : ℝ} (hn : 0 < n) {x : X} (hx : inBox n x)
    {j : Fin 4} (hj : x j.succ = 0 ∨ x j.succ = n) : I × Cube :=
  (⟨x 0 / n, div_nonneg (hx _).1 hn.le, (div_le_one hn).2 (hx _).2⟩, ⟨_, space_mem hn hx hj⟩)

private theorem boundaryPoint_dist {n : ℝ} (hn : 0 < n) {x y : X}
    (hx : inBox n x) (hy : inBox n y) {j : Fin 4}
    (hjx : x j.succ = 0 ∨ x j.succ = n) (hjy : y j.succ = 0 ∨ y j.succ = n)
    (h : ∀ i, |x i - y i| ≤ 1) :
    dist (boundaryPoint hn hx hjx) (boundaryPoint hn hy hjy) ≤ 2/n := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · change dist (x 0 / n) (y 0 / n) ≤ _
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right ((h _).trans (by norm_num)) hn.le
  · change dist (space n x) (space n y) ≤ _
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change ‖2 * x i.succ / n - 1 - (2 * y i.succ / n - 1)‖ ≤ _
    rw [show 2 * x i.succ / n - 1 - (2 * y i.succ / n - 1) =
      2 * (x i.succ - y i.succ) / n by ring, Real.norm_eq_abs, abs_div,
      abs_of_pos hn, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_right _ hn.le
    linarith [h i.succ]

private def sample (n : ℝ) (H : C(I × Cube, Cube)) (F G : V → V) (x : X) : V := by
  classical
  exact clip ∘ if x 0 = 0 then F (space n x) else if x 0 = n then G (space n x)
    else if h : 0 < n ∧ inBox n x ∧ space n x ∈ Metric.sphere (0 : V) 1 then
      (H (⟨x 0 / n, div_nonneg (h.2.1 _).1 h.1.le, (div_le_one h.1).2 (h.2.1 _).2⟩,
        ⟨_, h.2.2⟩)).val
    else 0

private theorem sample_side {n : ℝ} {H : C(I × Cube, Cube)} {F G : V → V}
    (hF : ∀ x : Cube, (H (0,x)).val = F x.val)
    (hG : ∀ x : Cube, (H (1,x)).val = G x.val)
    (hn : 0 < n) {x : X} (hx : inBox n x)
    {j : Fin 4} (hj : x j.succ = 0 ∨ x j.succ = n) :
    sample n H F G x = clip ∘ (H (boundaryPoint hn hx hj)).val := by
  unfold sample
  split_ifs with h0 h1 h
  · have ht : (boundaryPoint hn hx hj).1 = 0 := Subtype.ext (by
        change x 0 / n = 0
        simp [h0])
    rw [show boundaryPoint hn hx hj = (0, (boundaryPoint hn hx hj).2) from Prod.ext ht rfl, hF]
    rfl
  · have ht : (boundaryPoint hn hx hj).1 = 1 := Subtype.ext (by
        change x 0 / n = 1
        simp [h1, hn.ne'])
    rw [show boundaryPoint hn hx hj = (1, (boundaryPoint hn hx hj).2) from Prod.ext ht rfl, hG]
    rfl
  · rfl
  · exact False.elim (h ⟨hn, hx, space_mem hn hx hj⟩)

private theorem sample_zero {n : ℝ} {H : C(I × Cube, Cube)} {F G : V → V}
    {x : X} (h : x 0 = 0) : sample n H F G x = clip ∘ F (space n x) := by
  simp [sample, h]

private theorem sample_last {n : ℝ} {H : C(I × Cube, Cube)} {F G : V → V}
    (hn : 0 < n) {x : X} (h : x 0 = n) :
    sample n H F G x = clip ∘ G (space n x) := by
  simp [sample, h, hn.ne']

private def node (j : Fin 5) (k a b c e : ℕ) : X :=
  k • ax j + a • ax (j.succAbove 0) + b • ax (j.succAbove 1) +
    c • ax (j.succAbove 2) + e • ax (j.succAbove 3)

private theorem node_here (j : Fin 5) (k a b c e : ℕ) :
    node j k a b c e j = k := by
  simp [node, ax, Pi.single_apply, Fin.succAbove_ne]

private theorem node_there (j : Fin 5) (k a b c e : ℕ) (i : Fin 4) :
    node j k a b c e (j.succAbove i) = ![(a : ℝ), b, c, e] i := by
  have he (l : Fin 4) : (j.succAbove l = j.succAbove i) ↔ l = i :=
    Fin.succAbove_right_inj
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [node, ax, Pi.single_apply, Fin.succAbove_ne, he]

private theorem node_bounds {N k a b c e : ℕ} (j : Fin 5)
    (hk : k ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (he : e ≤ N) :
    inBox N (node j k a b c e) := by
  intro i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i,rfl⟩
  · rw [node_here]
    exact ⟨by positivity, by exact_mod_cast hk⟩
  · rw [node_there]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp only [vec0, vec1, vec2, vec3] <;>
      exact ⟨by positivity, by assumption_mod_cast⟩

private theorem node_corner (j : Fin 5) (k a b c e : ℕ) (s t u v : Bool) :
    node j k a b c e + (if s then ax (j.succAbove 0) else 0) +
      (if t then ax (j.succAbove 1) else 0) + (if u then ax (j.succAbove 2) else 0) +
      (if v then ax (j.succAbove 3) else 0) =
    node j k (a+s.toNat) (b+t.toNat) (c+u.toNat) (e+v.toNat) := by
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp only [node, Bool.false_eq_true, ↓reduceIte, if_true, add_zero,
      Bool.toNat_false, Bool.toNat_true, add_nsmul, one_nsmul,
      add_assoc, add_comm, add_left_comm]

private theorem bit_le (s : Bool) : s.toNat ≤ 1 := by cases s <;> decide

private theorem node_dist (j : Fin 5) (k a b c e : ℕ) (s t u v : Bool) :
    ∀ i, |node j k (a+s.toNat) (b+t.toNat) (c+u.toNat) (e+v.toNat) i -
      node j k a b c e i| ≤ 1 := by
  intro i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i,rfl⟩
  · simp [node_here]
  ·
    simp only [node_there, Nat.cast_add]
    have hbit (z : Bool) : |(z.toNat : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast bit_le z
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simpa only [vec0, vec1, vec2, vec3, add_sub_cancel_left] using hbit _

-- Uniform continuity makes one clipped output coordinate constant on each side cell.
private theorem side_grid_zero {N : ℕ} {H : C(I × Cube, Cube)} {F G : V → V}
    (hF : ∀ x : Cube, (H (0,x)).val = F x.val)
    (hG : ∀ x : Cube, (H (1,x)).val = G x.val)
    (hN : 0 < (N : ℝ)) {δ : ℝ} (hsmall : 2/(N : ℝ) < δ)
    (hu : ∀ {x y : I × Cube}, dist x y < δ → dist (H x) (H y) < 1/2)
    (j : Fin 4) (k : ℕ) (hk : k = 0 ∨ k = N) :
    let a := ax (j.succ.succAbove 0)
    let b := ax (j.succ.succAbove 1)
    let c := ax (j.succ.succAbove 2)
    let e := ax (j.succ.succAbove 3)
    grid4 N a b c e (D (sample N H F G) a b c e) (k • ax j.succ) = 0 := by
  dsimp only
  have hzero : grid4 N (ax (j.succ.succAbove 0)) (ax (j.succ.succAbove 1))
      (ax (j.succ.succAbove 2)) (ax (j.succ.succAbove 3)) 0 (k • ax j.succ) = 0 := by
    simp [grid4, W_zero]
  rw [← hzero]
  apply grid4_congr
  intro a b c e ha hb hc he
  change D (sample N H F G) (ax (j.succ.succAbove 0)) (ax (j.succ.succAbove 1))
    (ax (j.succ.succAbove 2)) (ax (j.succ.succAbove 3)) (node j.succ k a b c e) = 0
  have hk' : k ≤ N := hk.elim (fun h => h ▸ Nat.zero_le _) (fun h => h.le)
  have side (a b c e : ℕ) : node j.succ k a b c e j.succ = 0 ∨
      node j.succ k a b c e j.succ = (N : ℝ) := by
    rw [node_here]
    exact hk.imp (fun h => by simp [h]) (fun h => by simp [h])
  let P := boundaryPoint hN (node_bounds j.succ hk' ha.le hb.le hc.le he.le) (side a b c e)
  obtain ⟨i, hi⟩ := cube_has_side (H P)
  apply D_zero _ _ _ _ _ _ i ((H P).val i)
  intro s t u v
  rw [node_corner]
  have ha' : a + s.toNat ≤ N := by have := bit_le s; omega
  have hb' : b + t.toNat ≤ N := by have := bit_le t; omega
  have hc' : c + u.toNat ≤ N := by have := bit_le u; omega
  have he' : e + v.toNat ≤ N := by have := bit_le v; omega
  let Q := boundaryPoint hN (node_bounds j.succ hk' ha' hb' hc' he')
    (side (a+s.toNat) (b+t.toNat) (c+u.toNat) (e+v.toNat))
  rw [sample_side hF hG hN (node_bounds j.succ hk' ha' hb' hc' he')
    (side (a+s.toNat) (b+t.toNat) (c+u.toNat) (e+v.toNat))]
  change clip ((H Q).val i) = (H P).val i
  have hd : dist Q P ≤ 2/(N : ℝ) :=
    boundaryPoint_dist hN _ _ _ _ (node_dist j.succ k a b c e s t u v)
  have hr := hu (hd.trans_lt hsmall)
  have hh := (norm_le_pi_norm ((H Q).val - (H P).val) i).trans_lt hr
  change ‖(H Q).val i - (H P).val i‖ < 1/2 at hh
  rw [Real.norm_eq_abs, abs_lt] at hh
  rcases eq_or_eq_neg_of_abs_eq hi with h | h
  · rw [h]
    exact clip_pos (by linarith [hh.1])
  · rw [h]
    exact clip_neg (by linarith [hh.2])

private def tent (x : ℝ) : ℝ := max (-1) (4 * |x| - 3)

private theorem tent_low {x : ℝ} (h : |x| ≤ 1/2) : tent x = -1 := by
  exact max_eq_left (by linarith)

private theorem tent_top {x : ℝ} (h : |x| = 1) : tent x = 1 := by
  unfold tent
  rw [h]
  norm_num

private theorem tent_range {x : ℝ} (h : |x| ≤ 1) : |tent x| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩

private def joinModel (x : V) : V :=
  ![tent (x 0), clip (x 0) * x 1, tent (x 2), clip (x 2) * x 3]

private def doubleModel (x : V) : V :=
  ![tent (x 0), clip (x 0) * x 1, clip (x 0) * x 2, clip (x 0) * x 3]

private def q (N k : ℝ) : ℝ := 2 * k / N - 1

private def inc (N : ℝ) (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  g (q N (k+1)) - g (q N k)

private def pivot (x : ℝ) : ℝ := clip x * (1 + clip (tent x))

private theorem q_monotone {N : ℝ} (hN : 0 ≤ N) : Monotone (q N) := by
  intro x y h
  exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hN) _

-- A grid with 4*m subdivisions has vertices at both breakpoints of the tent.
private theorem grid_branch (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (∀ s : Bool, tent (q ((4*m : ℕ) : ℝ) ((k+s.toNat : ℕ) : ℝ)) = -1) ∨
    ∃ signA : ℝ, (signA = 1 ∨ signA = -1) ∧
      ∀ s : Bool, clip (q ((4*m : ℕ) : ℝ) ((k+s.toNat : ℕ) : ℝ)) = signA := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hmono := q_monotone (N := ((4*m : ℕ) : ℝ)) (by positivity)
  have hlow : q ((4*m : ℕ) : ℝ) m = -(1/2) := by
    unfold q
    push_cast
    field_simp
    <;> ring
  have hhigh : q ((4*m : ℕ) : ℝ) ((3*m : ℕ) : ℝ) = 1/2 := by
    unfold q
    push_cast
    field_simp
    <;> ring
  by_cases h₀ : k < m
  · refine .inr ⟨-1, Or.inr rfl, fun s => clip_neg ?_⟩
    rw [← hlow]
    apply hmono
    exact_mod_cast (show k+s.toNat ≤ m by have := bit_le s; omega)
  by_cases h₁ : k < 3*m
  · refine .inl fun s => tent_low (abs_le.mpr ⟨?_, ?_⟩)
    · rw [← hlow]
      apply hmono
      exact_mod_cast (show m ≤ k+s.toNat by omega)
    · rw [← hhigh]
      apply hmono
      exact_mod_cast (show k+s.toNat ≤ 3*m by have := bit_le s; omega)
  · refine .inr ⟨1, Or.inl rfl, fun s => clip_pos ?_⟩
    rw [← hhigh]
    apply hmono
    exact_mod_cast (show 3*m ≤ k+s.toNat by omega)

private theorem inc_pivot_flat (N : ℝ) (k : ℕ)
    (h : ∀ s : Bool, tent (q N ((k+s.toNat : ℕ) : ℝ)) = -1) :
    inc N pivot k = 0 := by
  have h0 : tent (q N k) = -1 := by simpa using h false
  have h1 : tent (q N ((k : ℝ)+1)) = -1 := by simpa using h true
  simp [inc, pivot, h0, h1, clip_neg (show (-1:ℝ) ≤ -(1/2) by norm_num)]

private theorem inc_pivot_nonflat (N : ℝ) (k : ℕ) (signA : ℝ)
    (h : ∀ s : Bool, clip (q N ((k+s.toNat : ℕ) : ℝ)) = signA) :
    inc N pivot k = signA * inc N (clip ∘ tent) k := by
  have h0 : clip (q N k) = signA := by simpa using h false
  have h1 : clip (q N ((k : ℝ)+1)) = signA := by simpa using h true
  simp only [inc, pivot, h0, h1, Function.comp_apply]
  ring

private theorem clip_signed (signA x : ℝ) (h : signA = 1 ∨ signA = -1) :
    clip (signA*x) = signA * clip x := by
  rcases h with rfl | rfl <;> simp [clip_odd]

private theorem spatial_step (i : Fin 4) : (0 : Fin 5).succAbove i = i.succ := by
  fin_cases i <;> decide

private theorem space_node (N : ℝ) (k a b c e : ℕ) :
    space N (node 0 k a b c e) = ![q N a, q N b, q N c, q N e] := by
  funext i
  simp only [space, ← spatial_step i, node_there, q]
  fin_cases i <;> rfl

private def face (N : ℕ) (f : X → V) (k : ℕ) : ℝ :=
  grid4 N (ax 1) (ax 2) (ax 3) (ax 4)
    (D f (ax 1) (ax 2) (ax 3) (ax 4)) (k • ax 0)

private theorem face_congr (N k : ℕ) (f g : X → V)
    (h : ∀ x : X, x 0 = (k : ℝ) → f x = g x) : face N f k = face N g k := by
  unfold face
  apply grid4_congr
  intro a b c e _ _ _ _
  change D f (ax 1) (ax 2) (ax 3) (ax 4) (node 0 k a b c e) =
    D g (ax 1) (ax 2) (ax 3) (ax 4) (node 0 k a b c e)
  rw [D_pathSum, D_pathSum]
  have hx := node_here 0 k a b c e
  unfold pathSum
  simp (disch := simpa [ax, Pi.single_apply, hx]) only [h]

private theorem face_homotopy (H : C(I × Cube, Cube)) (F G : V → V)
    (hF : ∀ x : Cube, (H (0,x)).val = F x.val)
    (hG : ∀ x : Cube, (H (1,x)).val = G x.val) :
    ∃ m : ℕ, 0 < m ∧
      face (4*m) (fun x => clip ∘ F (space (4*m : ℕ) x)) 0 =
      face (4*m) (fun x => clip ∘ G (space (4*m : ℕ) x)) (4*m) := by
  have hU := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨δ, hδ, hu⟩ := (Metric.uniformContinuous_iff.mp hU) (1/2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (2/δ)
  have hm' : (0:ℝ) < m := (by positivity : (0:ℝ) < 2/δ).trans hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  let N := 4*m
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hs : 2/(N:ℝ) < δ := by
    have ht := (div_lt_iff₀ hδ).mp hm
    apply (div_lt_iff₀ hN).mpr
    push_cast [N]
    nlinarith
  let f := sample N H F G
  have side (j : Fin 4) : d (N • ax j.succ)
      (grid4 N (ax (j.succ.succAbove 0)) (ax (j.succ.succAbove 1))
        (ax (j.succ.succAbove 2)) (ax (j.succ.succAbove 3))
        (D f (ax (j.succ.succAbove 0)) (ax (j.succ.succAbove 1))
          (ax (j.succ.succAbove 2)) (ax (j.succ.succAbove 3)))) 0 = 0 := by
    have h₀ := side_grid_zero hF hG hN hs (fun h => hu h) j 0 (Or.inl rfl)
    have h₁ := side_grid_zero hF hG hN hs (fun h => hu h) j N (Or.inr rfl)
    dsimp only at h₀ h₁
    simp only [zero_nsmul] at h₀
    simp only [d, zero_add, f, h₀, h₁, sub_self]
  have h := flux_eq N f (ax 0) (ax 1) (ax 2) (ax 3) (ax 4) 0
    (side 0) (side 1) (side 2) (side 3)
  have h' : face N f N = face N f 0 := by
    simpa only [face, d, zero_add, zero_nsmul, sub_eq_zero] using h
  exact ⟨m, hm₀, (face_congr N 0 f _ (fun x hx => sample_zero (by simpa using hx))).symm.trans
    (h'.symm.trans (face_congr N N f _ (fun x hx => sample_last hN hx)))⟩

private theorem inc_sum (N : ℕ) (hN : 0 < N) (g : ℝ → ℝ) :
    (∑ k ∈ Finset.range N, inc N g k) = g 1 - g (-1) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simpa only [inc, Nat.cast_add, Nat.cast_one, Nat.cast_zero, q, mul_zero, zero_div,
    zero_sub, mul_div_cancel_right₀ _ hN', show (2:ℝ)-1=1 by norm_num] using
    (Finset.sum_range_sub (fun k => g (q (N:ℝ) k)) N)

private theorem grid_product (N k : ℕ) (hN : 0 < N) (u v w z : ℝ → ℝ) :
    grid4 N (ax 1) (ax 2) (ax 3) (ax 4)
      (fun x => inc N u (x 1) * inc N v (x 2) * inc N w (x 3) * inc N z (x 4))
      (k • ax 0) = (u 1 - u (-1)) * (v 1 - v (-1)) * (w 1 - w (-1)) * (z 1 - z (-1)) := by
  rw [← inc_sum N hN u, ← inc_sum N hN v, ← inc_sum N hN w, ← inc_sum N hN z]
  have h :
      grid4 N (ax 1) (ax 2) (ax 3) (ax 4)
        (fun x => inc N u (x 1) * inc N v (x 2) * inc N w (x 3) * inc N z (x 4))
        (k • ax 0) =
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
          ∑ e ∈ Finset.range N, inc N u a * inc N v b * inc N w c * inc N z e := by
    unfold grid4 W
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e _
    change inc N u (node 0 k a b c e 1) * inc N v (node 0 k a b c e 2) *
      inc N w (node 0 k a b c e 3) * inc N z (node 0 k a b c e 4) = _
    simp only [show (1 : Fin 5) = (0 : Fin 5).succAbove 0 from rfl,
      show (2 : Fin 5) = (0 : Fin 5).succAbove 1 from rfl,
      show (3 : Fin 5) = (0 : Fin 5).succAbove 2 from rfl,
      show (4 : Fin 5) = (0 : Fin 5).succAbove 3 from rfl, node_there, vec0, vec1, vec2, vec3]
  rw [h]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem clip_one : clip 1 = 1 := clip_pos (by norm_num)
private theorem clip_neg_one : clip (-1) = -1 := clip_neg (by norm_num)

private theorem clip_model_join_corner (N : ℝ) (k a b c e : ℕ) (s t u v : Bool) :
    (clip ∘ joinModel (space N
      (node 0 k (a+s.toNat) (b+t.toNat) (c+u.toNat) (e+v.toNat)))) =
    ![clip (tent (q N (a+s.toNat : ℕ))),
      clip (clip (q N (a+s.toNat : ℕ)) * q N (b+t.toNat : ℕ)),
      clip (tent (q N (c+u.toNat : ℕ))),
      clip (clip (q N (c+u.toNat : ℕ)) * q N (e+v.toNat : ℕ))] := by
  rw [space_node]
  funext i
  fin_cases i <;> rfl

private theorem clip_model_double_corner (N : ℝ) (k a b c e : ℕ) (s t u v : Bool) :
    (clip ∘ doubleModel (space N
      (node 0 k (a+s.toNat) (b+t.toNat) (c+u.toNat) (e+v.toNat)))) =
    ![clip (tent (q N (a+s.toNat : ℕ))),
      clip (clip (q N (a+s.toNat : ℕ)) * q N (b+t.toNat : ℕ)),
      clip (clip (q N (a+s.toNat : ℕ)) * q N (c+u.toNat : ℕ)),
      clip (clip (q N (a+s.toNat : ℕ)) * q N (e+v.toNat : ℕ))] := by
  rw [space_node]
  funext i
  fin_cases i <;> rfl

private theorem double_cell (m k a b c e : ℕ) (hm : 0 < m) :
    let N : ℝ := ((4*m : ℕ) : ℝ)
    D (fun x => clip ∘ doubleModel (space N x))
      (ax 1) (ax 2) (ax 3) (ax 4) (node 0 k a b c e) =
      inc N pivot a * inc N clip b * inc N clip c * inc N clip e := by
  dsimp only
  let N : ℝ := ((4*m : ℕ) : ℝ)
  change D (fun x => clip ∘ doubleModel (space N x)) _ _ _ _ _ = _
  rcases grid_branch m hm a with h | ⟨signA, hsignA, h⟩
  · rw [inc_pivot_flat N a h, zero_mul, zero_mul, zero_mul]
    apply D_zero _ _ _ _ _ _ 0 (-1)
    intro s t u v
    change (clip ∘ doubleModel (space N (node 0 k a b c e +
      (if s then ax ((0 : Fin 5).succAbove 0) else 0) +
      (if t then ax ((0 : Fin 5).succAbove 1) else 0) +
      (if u then ax ((0 : Fin 5).succAbove 2) else 0) +
      (if v then ax ((0 : Fin 5).succAbove 3) else 0)))) 0 = _
    rw [node_corner, clip_model_double_corner]
    rw [vec0, h s, clip_neg_one]
  · let value (a b c e : ℝ) : V :=
      ![clip (tent (q N a)), signA * clip (q N b), signA * clip (q N c), signA * clip (q N e)]
    have hh := D_separable (fun x => clip ∘ doubleModel (space N x)) (ax 1) (ax 2)
      (ax 3) (ax 4) (node 0 k a b c e) (value a b c e)
      (value (a+1) (b+1) (c+1) (e+1)) (by
        intro s t u v
        rw [show ax (1 : Fin 5) = ax ((0 : Fin 5).succAbove 0) from rfl,
          show ax (2 : Fin 5) = ax ((0 : Fin 5).succAbove 1) from rfl,
          show ax (3 : Fin 5) = ax ((0 : Fin 5).succAbove 2) from rfl,
          show ax (4 : Fin 5) = ax ((0 : Fin 5).succAbove 3) from rfl,
          node_corner, clip_model_double_corner]
        rw [h s]
        simp only [clip_signed signA _ hsignA]
        funext i
        fin_cases i
        · cases s <;> simp [value]
        · cases t <;> simp [value]
        · cases u <;> simp [value]
        · cases v <;> simp [value])
    rw [hh, inc_pivot_nonflat N a signA h]
    rcases hsignA with hsignA | hsignA <;> simp only [inc, value, hsignA, Function.comp_apply, vec0, vec1, vec2, vec3] <;> ring

private theorem join_cell (m k a b c e : ℕ) (hm : 0 < m) :
    let N : ℝ := ((4*m : ℕ) : ℝ)
    D (fun x => clip ∘ joinModel (space N x))
      (ax 1) (ax 2) (ax 3) (ax 4) (node 0 k a b c e) =
      inc N pivot a * inc N clip b * inc N pivot c * inc N clip e := by
  dsimp only
  let N : ℝ := ((4*m : ℕ) : ℝ)
  change D (fun x => clip ∘ joinModel (space N x)) _ _ _ _ _ = _
  rcases grid_branch m hm a with h | ⟨signA, hsignA, h⟩
  · rw [inc_pivot_flat N a h, zero_mul, zero_mul, zero_mul]
    apply D_zero _ _ _ _ _ _ 0 (-1)
    intro s t u v
    rw [show ax (1 : Fin 5) = ax ((0 : Fin 5).succAbove 0) from rfl,
      show ax (2 : Fin 5) = ax ((0 : Fin 5).succAbove 1) from rfl,
      show ax (3 : Fin 5) = ax ((0 : Fin 5).succAbove 2) from rfl,
      show ax (4 : Fin 5) = ax ((0 : Fin 5).succAbove 3) from rfl,
      node_corner, clip_model_join_corner]
    rw [vec0, h s, clip_neg_one]
  rcases grid_branch m hm c with h' | ⟨signC, hsignC, h'⟩
  · rw [inc_pivot_flat N c h', mul_zero, zero_mul]
    apply D_zero _ _ _ _ _ _ 2 (-1)
    intro s t u v
    rw [show ax (1 : Fin 5) = ax ((0 : Fin 5).succAbove 0) from rfl,
      show ax (2 : Fin 5) = ax ((0 : Fin 5).succAbove 1) from rfl,
      show ax (3 : Fin 5) = ax ((0 : Fin 5).succAbove 2) from rfl,
      show ax (4 : Fin 5) = ax ((0 : Fin 5).succAbove 3) from rfl,
      node_corner, clip_model_join_corner]
    rw [vec2, h' u, clip_neg_one]
  · let value (a b c e : ℝ) : V :=
      ![clip (tent (q N a)), signA * clip (q N b), clip (tent (q N c)), signC * clip (q N e)]
    have hh := D_separable (fun x => clip ∘ joinModel (space N x)) (ax 1) (ax 2)
      (ax 3) (ax 4) (node 0 k a b c e) (value a b c e)
      (value (a+1) (b+1) (c+1) (e+1)) (by
        intro s t u v
        rw [show ax (1 : Fin 5) = ax ((0 : Fin 5).succAbove 0) from rfl,
          show ax (2 : Fin 5) = ax ((0 : Fin 5).succAbove 1) from rfl,
          show ax (3 : Fin 5) = ax ((0 : Fin 5).succAbove 2) from rfl,
          show ax (4 : Fin 5) = ax ((0 : Fin 5).succAbove 3) from rfl,
          node_corner, clip_model_join_corner]
        rw [h s, h' u]
        simp only [clip_signed signA _ hsignA, clip_signed signC _ hsignC]
        funext i
        fin_cases i
        · cases s <;> simp [value]
        · cases t <;> simp [value]
        · cases u <;> simp [value]
        · cases v <;> simp [value])
    rw [hh, inc_pivot_nonflat N a signA h, inc_pivot_nonflat N c signC h']
    simp only [inc, value, Function.comp_apply, vec0, vec1, vec2, vec3]
    ring

private theorem pivot_one : pivot 1 = 2 := by
  norm_num [pivot, tent_top (show |(1:ℝ)|=1 by norm_num), clip_one]

private theorem pivot_neg_one : pivot (-1) = -2 := by
  norm_num [pivot, tent_top (show |(-1:ℝ)|=1 by norm_num), clip_neg_one, clip_one]

private theorem face_double (m k : ℕ) (hm : 0 < m) :
    face (4*m) (fun x => clip ∘ doubleModel (space (4*m : ℕ) x)) k = 32 := by
  unfold face
  rw [← show grid4 (4*m) (ax 1) (ax 2) (ax 3) (ax 4)
      (fun x => inc (4*m : ℕ) pivot (x 1) * inc (4*m : ℕ) clip (x 2) *
        inc (4*m : ℕ) clip (x 3) * inc (4*m : ℕ) clip (x 4)) (k • ax 0) = 32 by
    rw [grid_product _ _ (by positivity)]
    norm_num [pivot_one, pivot_neg_one, clip_one, clip_neg_one]]
  apply grid4_congr
  intro a b c e _ _ _ _
  change D _ (ax 1) (ax 2) (ax 3) (ax 4) (node 0 k a b c e) = inc (4*m : ℕ) pivot (node 0 k a b c e 1) *
    inc (4*m : ℕ) clip (node 0 k a b c e 2) * inc (4*m : ℕ) clip (node 0 k a b c e 3) *
    inc (4*m : ℕ) clip (node 0 k a b c e 4)
  simpa only [show (1 : Fin 5) = (0 : Fin 5).succAbove 0 from rfl,
    show (2 : Fin 5) = (0 : Fin 5).succAbove 1 from rfl,
    show (3 : Fin 5) = (0 : Fin 5).succAbove 2 from rfl,
    show (4 : Fin 5) = (0 : Fin 5).succAbove 3 from rfl, node_there,
    vec0, vec1, vec2, vec3]
    using double_cell m k a b c e hm

private theorem face_join (m k : ℕ) (hm : 0 < m) :
    face (4*m) (fun x => clip ∘ joinModel (space (4*m : ℕ) x)) k = 64 := by
  unfold face
  rw [← show grid4 (4*m) (ax 1) (ax 2) (ax 3) (ax 4)
      (fun x => inc (4*m : ℕ) pivot (x 1) * inc (4*m : ℕ) clip (x 2) *
        inc (4*m : ℕ) pivot (x 3) * inc (4*m : ℕ) clip (x 4)) (k • ax 0) = 64 by
    rw [grid_product _ _ (by positivity)]
    norm_num [pivot_one, pivot_neg_one, clip_one, clip_neg_one]]
  apply grid4_congr
  intro a b c e _ _ _ _
  change D _ (ax 1) (ax 2) (ax 3) (ax 4) (node 0 k a b c e) = inc (4*m : ℕ) pivot (node 0 k a b c e 1) *
    inc (4*m : ℕ) clip (node 0 k a b c e 2) * inc (4*m : ℕ) pivot (node 0 k a b c e 3) *
    inc (4*m : ℕ) clip (node 0 k a b c e 4)
  simpa only [show (1 : Fin 5) = (0 : Fin 5).succAbove 0 from rfl,
    show (2 : Fin 5) = (0 : Fin 5).succAbove 1 from rfl,
    show (3 : Fin 5) = (0 : Fin 5).succAbove 2 from rfl,
    show (4 : Fin 5) = (0 : Fin 5).succAbove 3 from rfl, node_there,
    vec0, vec1, vec2, vec3]
    using join_cell m k a b c e hm

private theorem obstruction (H : C(I × Cube, Cube))
    (hF : ∀ x : Cube, (H (0,x)).val = joinModel x.val)
    (hG : ∀ x : Cube, (H (1,x)).val = doubleModel x.val) : False := by
  obtain ⟨m, hm, h⟩ := face_homotopy H joinModel doubleModel hF hG
  rw [face_join m 0 hm, face_double m (4*m) hm] at h
  norm_num at h

end Cubical

namespace Degree

private def cm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

private def circleEquiv : Sphere 1 ≃ₜ Circle := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hm : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Metric.sphere 0 1 ↔
      e x ∈ Metric.sphere 0 1 := fun x => by simp [mem_sphere_zero_iff_norm, e.norm_map]
  exact e.toHomeomorph.subtype hm

private theorem circleEquiv_base : circleEquiv (sphereBasepoint 1) = 1 := by
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr.symm (EuclideanSpace.single 0 1) = 1
  simp

private def squareMap : C(Circle, Circle) := ⟨fun x => x * x, continuous_id.mul continuous_id⟩

private def sphereSquare : C(Sphere 1, Sphere 1) :=
  (cm circleEquiv.symm).comp (squareMap.comp (cm circleEquiv))

private theorem sphereSquare_base : sphereSquare (sphereBasepoint 1) = sphereBasepoint 1 := by
  apply circleEquiv.injective
  change circleEquiv (circleEquiv.symm (circleEquiv (sphereBasepoint 1) *
    circleEquiv (sphereBasepoint 1))) = circleEquiv (sphereBasepoint 1)
  simp [circleEquiv_base]

private abbrev R := ModuleCat.of ℤ ℤ
private abbrev SS (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
private abbrev Ch (X : Type) [TopologicalSpace X] := (SS X).chainComplex R
private abbrev Sim (X : Type) [TopologicalSpace X] (n : ℕ) := (SS X) _⦋n⦌

private def simplex {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), X)) : Sim X n :=
  ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌)).symm f

private def edge {X : Type} [TopologicalSpace X] (f : C(I, X)) : Sim X 1 :=
  simplex (f.comp (cm stdSimplexHomeomorphUnitInterval))

private def vertex {X : Type} [TopologicalSpace X] (x : X) : Sim X 0 :=
  simplex (ContinuousMap.const _ x)

private theorem simplex_injective {X : Type} [TopologicalSpace X] {n : ℕ}
    {f g : C(stdSimplex ℝ (Fin (n + 1)), X)} (h : simplex f = simplex g) : f = g :=
  ((TopCat.of X).toSSetObjEquiv (.op ⦋n⦌)).symm.injective h

private theorem edge_surjective {X : Type} [TopologicalSpace X] :
    Function.Surjective (edge (X := X)) := by
  intro s
  obtain ⟨f, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (.op ⦋1⦌)).symm.surjective s
  refine ⟨f.comp (cm stdSimplexHomeomorphUnitInterval.symm), ?_⟩
  apply congrArg (simplex (n := 1))
  ext t
  exact congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_apply t)

private theorem simplex_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (f : C(X, Y)) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (.op ⦋n⦌) (simplex s) =
      simplex (f.comp s) := rfl

private def face {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

private theorem face_simplex {X : Type} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (s : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    (SS X).δ i (simplex s) = simplex (s.comp (face i)) := rfl

private theorem face_apply {n : ℕ} (i j : Fin (n + 2))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    (face i t).1 j = ∑ k : Fin (n + 1), if i.succAbove k = j then t.1 k else 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

private theorem edge_face_zero {X : Type} [TopologicalSpace X] (f : C(I, X)) :
    (SS X).δ (0 : Fin 2) (edge f) = vertex (f 1) := by
  rw [edge, face_simplex, vertex]
  apply congrArg (simplex (n := 0))
  ext t
  change f _ = f _
  apply congrArg f
  apply Subtype.ext
  change (face (0 : Fin 2) t).1 1 = 1
  rw [face_apply, Fin.sum_univ_one]
  have ht := t.2.2
  rw [Fin.sum_univ_one] at ht
  simpa using ht

private theorem edge_face_one {X : Type} [TopologicalSpace X] (f : C(I, X)) :
    (SS X).δ (1 : Fin 2) (edge f) = vertex (f 0) := by
  rw [edge, face_simplex, vertex]
  apply congrArg (simplex (n := 0))
  ext t
  change f _ = f _
  apply congrArg f
  apply Subtype.ext
  change (face (1 : Fin 2) t).1 1 = 0
  rw [face_apply, Fin.sum_univ_one]
  simp


private def unitOfCoord {n : ℕ} (i : Fin n) (t : stdSimplex ℝ (Fin n)) : I :=
  ⟨t.1 i, t.2.1 i, by
    rw [← t.2.2]
    exact Finset.single_le_sum (fun j _ => t.2.1 j) (Finset.mem_univ i)⟩

private theorem continuous_unitOfCoord {n : ℕ} (i : Fin n) :
    Continuous (unitOfCoord i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

private def triangleParams (upper : Bool) (t : stdSimplex ℝ (Fin 3)) : I × I :=
  let p := (unitInterval.symm (unitOfCoord 0 t), unitOfCoord 2 t)
  if upper then p.swap else p

private theorem continuous_triangleParams (upper : Bool) : Continuous (triangleParams upper) := by
  have h := (unitInterval.continuous_symm.comp (continuous_unitOfCoord (0 : Fin 3))).prodMk
    (continuous_unitOfCoord (2 : Fin 3))
  cases upper
  · exact h
  · exact continuous_swap.comp h

private def sideParams (upper : Bool) (i : Fin 3) (t : I) : I × I :=
  let p := ![(1, t), (t, t), (t, 0)] i
  if upper then p.swap else p

private theorem continuous_sideParams (upper : Bool) (i : Fin 3) :
    Continuous (sideParams upper i) := by
  have h : Continuous (sideParams false i) := by
    fin_cases i <;> first
      | exact continuous_const.prodMk continuous_id
      | exact continuous_id.prodMk continuous_id
      | exact continuous_id.prodMk continuous_const
  cases upper
  · exact h
  · exact continuous_swap.comp h

private theorem triangleParams_face (upper : Bool) (i : Fin 3)
    (t : stdSimplex ℝ (Fin 2)) :
    triangleParams upper (face i t) = sideParams upper i (stdSimplexHomeomorphUnitInterval t) := by
  have ht := t.2.2
  rw [Fin.sum_univ_two] at ht
  have hl : triangleParams false (face i t) =
      sideParams false i (stdSimplexHomeomorphUnitInterval t) := by
    fin_cases i <;> apply Prod.ext <;> apply Subtype.ext <;>
      change (_ : ℝ) = (_ : ℝ) <;>
      simp [triangleParams, sideParams, unitOfCoord, unitInterval.symm, face_apply,
        Fin.sum_univ_two, Fin.succAbove, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]
    all_goals try linarith
  cases upper
  · exact hl
  · exact congrArg Prod.swap hl

private def edgeClass {X : Type} [TopologicalSpace X] (f : C(I, X)) :
    R ⟶ (Ch X).opcycles 1 :=
  (SS X).ιChainComplex (edge f) ≫ (Ch X).pOpcycles 1

private theorem side_boundary {X : Type} [TopologicalSpace X] (F : C(I × I, X)) (up : Bool) :
    let b := fun i => edgeClass (F.comp ⟨sideParams up i, continuous_sideParams up i⟩)
    b 0 + b 2 = b 1 := by
  let cs : C(stdSimplex ℝ (Fin 3), X) :=
    F.comp ⟨triangleParams up, continuous_triangleParams up⟩
  have hf (i : Fin 3) : (SS X).δ i (simplex cs) =
      edge (F.comp ⟨sideParams up i, continuous_sideParams up i⟩) := by
    rw [face_simplex, edge]
    apply congrArg (simplex (n := 1))
    ext t
    exact congrArg F (triangleParams_face up i t)
  have h := (SS X).ιChainComplex_d_assoc R (simplex cs) ((Ch X).pOpcycles 1)
  rw [HomologicalComplex.d_pOpcycles, Limits.comp_zero] at h
  rw [Preadditive.sum_comp, Fin.sum_univ_three] at h
  simp only [Preadditive.zsmul_comp, hf] at h
  norm_num at h
  dsimp only
  linear_combination (norm := { simp only [edgeClass]; abel }) -h

private def multPaths (a b : C(I, Circle)) : C(I, Circle) := ⟨fun t => a t * b t,
  a.continuous.mul b.continuous⟩

private def kp (x : Circle) : C(I, Circle) := ContinuousMap.const _ x

private theorem multPaths_comm (a b : C(I, Circle)) : multPaths a b = multPaths b a := by
  ext t
  exact mul_comm _ _

private theorem multPaths_one (a : C(I, Circle)) : multPaths a (kp 1) = a := by
  ext t
  exact mul_one _

private theorem path_square (a b : C(I, Circle)) :
    edgeClass (multPaths a (kp (b 0))) + edgeClass (multPaths (kp (a 1)) b) =
      edgeClass (multPaths a b) ∧
    edgeClass (multPaths a (kp (b 1))) + edgeClass (multPaths (kp (a 0)) b) =
      edgeClass (multPaths a b) := by
  let F : C(I × I, Circle) := ⟨fun p => a p.1 * b p.2,
    (a.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd)⟩
  constructor
  · rw [add_comm]
    exact side_boundary F false
  · exact side_boundary F true

private def connector (x : Circle) : C(I, Circle) := (Circle.path 1 x).toContinuousMap

private theorem connector_source (x : Circle) : connector x 0 = 1 :=
  (Circle.path 1 x).source

private theorem connector_target (x : Circle) : connector x 1 = x :=
  (Circle.path 1 x).target

private def correction (x : Circle) : R ⟶ (Ch Circle).opcycles 1 :=
  edgeClass (multPaths (connector x) (kp x)) - edgeClass (connector x)

private theorem edge_square (a : C(I, Circle)) :
    edgeClass (multPaths a a) - 2 • edgeClass a =
      correction (a 1) - correction (a 0) := by
  let x := a 0
  let y := a 1
  have h₁ := (path_square a a).1
  have h₂ := (path_square a (connector x)).1.trans (path_square a (connector x)).2.symm
  have h₃ := (path_square (connector y) a).1.trans (path_square (connector y) a).2.symm
  have h₄ := (path_square (connector y) (connector x)).1.trans
    (path_square (connector y) (connector x)).2.symm
  simp only [connector_source, connector_target, multPaths_one,
    multPaths_comm (kp (1 : Circle)), multPaths_one] at h₂ h₃ h₄
  rw [multPaths_comm (kp y) (connector x), multPaths_comm (kp x) (connector x)] at h₂
  rw [multPaths_comm (kp y) (connector x)] at h₄
  dsimp only [correction]
  rw [← h₁]
  change _ - _ = edgeClass (multPaths (connector y) (kp y)) - edgeClass (connector y) -
    (edgeClass (multPaths (connector x) (kp x)) - edgeClass (connector x))
  linear_combination (norm := abel) -h₂ + h₃ + h₄


private def correctionHom : (Ch Circle).X 0 ⟶ (Ch Circle).opcycles 1 :=
  Limits.Sigma.desc fun s : Sim Circle 0 =>
    correction (((TopCat.of Circle).toSSetObjEquiv (.op ⦋0⦌) s) (stdSimplex.vertex 0))

private theorem vertex_correction (x : Circle) :
    (SS Circle).ιChainComplex (vertex x) ≫ correctionHom = correction x := by
  let f : (s : Sim Circle 0) → R ⟶ (Ch Circle).opcycles 1 := fun s =>
    correction (((TopCat.of Circle).toSSetObjEquiv (.op ⦋0⦌) s) (stdSimplex.vertex 0))
  have h := Limits.Sigma.ι_desc (f := fun _ : Sim Circle 0 => R) f (vertex x)
  calc
    _ = f (vertex x) := h
    _ = _ := by simp [f, vertex, simplex]

private abbrev mapCh {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Ch X ⟶ Ch Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) R

private theorem square_chain :
    (mapCh squareMap).f 1 ≫ (Ch Circle).pOpcycles 1 - (2 : ℤ) • (Ch Circle).pOpcycles 1 =
      (Ch Circle).d 1 0 ≫ correctionHom := by
  apply SSet.chainComplex_hom_ext (X := SS Circle) (R := R)
  intro s
  obtain ⟨a, rfl⟩ := edge_surjective s
  rw [Preadditive.comp_sub, Preadditive.comp_zsmul,
    SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_d_assoc]
  have hstep : (TopCat.toSSet.map (TopCat.ofHom squareMap)).app (.op ⦋1⦌) (edge a) =
      edge (multPaths a a) := rfl
  rw [hstep, Fin.sum_univ_two, Preadditive.add_comp]
  simp only [Preadditive.zsmul_comp, edge_face_zero, edge_face_one, vertex_correction]
  norm_num
  simpa only [edgeClass, two_zsmul, two_nsmul, sub_eq_add_neg, add_comm] using edge_square a

private abbrev H1 := (singularHomologyFunctor (ModuleCat ℤ) 1).obj R

private theorem square_homology : H1.map (TopCat.ofHom squareMap) =
    (2 : ℤ) • 𝟙 (H1.obj (TopCat.of Circle)) := by
  open HomologicalComplex in
  change homologyMap (mapCh squareMap) 1 = (2 : ℤ) • 𝟙 ((Ch Circle).homology 1)
  rw [← cancel_mono ((Ch Circle).homologyι 1), ← cancel_epi ((Ch Circle).homologyπ 1)]
  rw [homologyπ_naturality_assoc, homology_π_ι, cyclesMap_i_assoc,
    Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, homology_π_ι]
  have h := congrArg (fun f => (Ch Circle).iCycles 1 ≫ f) square_chain
  simp only [Preadditive.comp_sub, Category.assoc, Preadditive.comp_zsmul,
    iCycles_d_assoc, Limits.zero_comp] at h
  exact sub_eq_zero.mp h

private theorem sphereSquare_degree : HasDegree sphereSquare 2 := by
  have hid : TopCat.ofHom (cm circleEquiv) ≫ TopCat.ofHom (cm circleEquiv.symm) =
      𝟙 (TopCat.of (Sphere 1)) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact circleEquiv.symm_apply_apply x
  have hmap : H1.map (TopCat.ofHom sphereSquare) =
      (2 : ℤ) • 𝟙 (H1.obj (TopCat.of (Sphere 1))) := by
    change H1.map (TopCat.ofHom (cm circleEquiv) ≫ TopCat.ofHom squareMap ≫
      TopCat.ofHom (cm circleEquiv.symm)) = _
    rw [Functor.map_comp, Functor.map_comp, square_homology, Preadditive.zsmul_comp,
      Category.id_comp, Preadditive.comp_zsmul, ← Functor.map_comp, hid]
    exact congrArg ((2 : ℤ) • ·) (H1.map_id _)
  intro z _
  change (H1.map (TopCat.ofHom sphereSquare)).hom z = (2 : ℤ) • z
  rw [hmap]
  rfl

end Degree

namespace Hopf

abbrev S2 := Metric.sphere (0 : WithLp 2 (ℝ × ℂ)) 1
abbrev S3 := Metric.sphere (0 : WithLp 2 (ℂ × ℂ)) 1

private def spherePair {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    Metric.sphere (0 : WithLp 2 (A × B)) 1 :=
  ⟨WithLp.toLp 2 (a, b), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      WithLp.prod_norm_sq_eq_of_L2]
    simpa using h⟩

private theorem spherePair_fst {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : (spherePair a b h).val.fst = a := rfl

private theorem spherePair_snd {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : (spherePair a b h).val.snd = b := rfl

private theorem sphere_sq {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : Metric.sphere (0 : WithLp 2 (A × B)) 1) :
    ‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.mp p.2, one_pow]

private theorem continuous_spherePair {A B X : Type}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [TopologicalSpace X]
    {f : X → A} {g : X → B} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, ‖f x‖ ^ 2 + ‖g x‖ ^ 2 = 1) :
    Continuous (fun x => spherePair (f x) (g x) (h x)) :=
  ((WithLp.prod_continuous_toLp 2 A B).comp (hf.prodMk hg)).subtype_mk _

private def angularSquare (z : ℂ) : ℂ := z ^ 2 / (‖z‖ : ℂ)

private theorem angularSquare_norm (z : ℂ) : ‖angularSquare z‖ = ‖z‖ := by
  rw [angularSquare, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), pow_two]
  by_cases hz : z = 0
  · simp [hz]
  · exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hz)

private theorem angularSquare_continuous : Continuous angularSquare := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro w hw
    simpa only [angularSquare, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div,
      dist_zero_right, show ‖w ^ 2 / (‖w‖ : ℂ)‖ = ‖w‖ from angularSquare_norm w] using hw
  · exact (continuousAt_id.pow 2).div (Complex.continuous_ofReal.continuousAt.comp
      continuous_norm.continuousAt) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private theorem angularSquare_mul (z w : ℂ) :
    angularSquare (z * w) = angularSquare z * angularSquare w := by
  simp only [angularSquare, mul_pow, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

private theorem angularSquare_conj (z : ℂ) :
    angularSquare (star z) = star (angularSquare z) := by
  simp [angularSquare, map_div₀, map_pow]

private theorem angularSquare_real {x : ℝ} (h : 0 ≤ x) :
    angularSquare (x : ℂ) = (x : ℂ) := by
  rw [angularSquare, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  by_cases hx : x = 0
  · simp [hx]
  · simp [pow_two, Complex.ofReal_ne_zero.mpr hx]

def sphereTwoSquare : C(S2, S2) := by
  have h (p : S2) : ‖p.val.fst‖ ^ 2 + ‖angularSquare p.val.snd‖ ^ 2 = 1 := by
    rw [angularSquare_norm]
    exact sphere_sq p
  exact ⟨fun p => spherePair p.val.fst (angularSquare p.val.snd) (h p),
    continuous_spherePair (WithLp.continuous_fst 2 ℝ ℂ |>.comp continuous_subtype_val)
      (angularSquare_continuous.comp ((WithLp.continuous_snd 2 ℝ ℂ).comp continuous_subtype_val)) h⟩

def joinSquare : C(S3, S3) := by
  have h (p : S3) : ‖angularSquare p.val.fst‖ ^ 2 + ‖angularSquare p.val.snd‖ ^ 2 = 1 := by
    simp only [angularSquare_norm]
    exact sphere_sq p
  exact ⟨fun p => spherePair (angularSquare p.val.fst) (angularSquare p.val.snd) (h p),
    continuous_spherePair
      (angularSquare_continuous.comp ((WithLp.continuous_fst 2 ℂ ℂ).comp continuous_subtype_val))
      (angularSquare_continuous.comp ((WithLp.continuous_snd 2 ℂ ℂ).comp continuous_subtype_val)) h⟩

private theorem hopf_norm (p : S3) :
    ‖‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2‖ ^ 2 +
      ‖2 * (p.val.fst * star p.val.snd)‖ ^ 2 = 1 := by
  have h := sphere_sq p
  simp only [Real.norm_eq_abs, sq_abs, norm_mul, norm_star, Complex.norm_ofNat]
  linear_combination h * (‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 + 1)

def hopfMap : C(S3, S2) := by
  have h₁ := (WithLp.continuous_fst 2 ℂ ℂ).comp
    (continuous_subtype_val : Continuous (Subtype.val : S3 → _))
  have h₂ := (WithLp.continuous_snd 2 ℂ ℂ).comp
    (continuous_subtype_val : Continuous (Subtype.val : S3 → _))
  exact ⟨fun p => spherePair _ _ (hopf_norm p), continuous_spherePair
    ((h₁.norm.pow 2).sub (h₂.norm.pow 2))
    (continuous_const.mul (h₁.mul (continuous_star.comp h₂))) hopf_norm⟩

theorem hopfMap_joinSquare :
    hopfMap.comp joinSquare = sphereTwoSquare.comp hopfMap := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ‖angularSquare p.val.fst‖ ^ 2 - ‖angularSquare p.val.snd‖ ^ 2 =
      ‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2
    simp only [angularSquare_norm]
  · change 2 * (angularSquare p.val.fst * star (angularSquare p.val.snd)) =
      angularSquare (2 * (p.val.fst * star p.val.snd))
    rw [angularSquare_mul, angularSquare_mul, angularSquare_conj,
      show angularSquare (2 : ℂ) = (2 : ℂ) from angularSquare_real (by norm_num : (0 : ℝ) ≤ 2)]


abbrev UnitSphere (E : Type) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private def height (t : I) : ℝ := 1 - 2 * t.val
private def radius (t : I) : ℝ := Real.sqrt (1 - height t ^ 2)

private theorem height_bounds (t : I) : -1 ≤ height t ∧ height t ≤ 1 := by
  have := t.2.1
  have := t.2.2
  unfold height
  constructor <;> linarith

private theorem height_injective : Function.Injective height := by
  intro t u h
  apply Subtype.ext
  change 1 - 2 * t.val = 1 - 2 * u.val at h
  linarith

private theorem radius_sq (t : I) : radius t ^ 2 = 1 - height t ^ 2 := by
  obtain ⟨hl, hu⟩ := height_bounds t
  exact Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + height t by linarith)])

private theorem radius_nonneg (t : I) : 0 ≤ radius t := Real.sqrt_nonneg _

private theorem continuous_height : Continuous height :=
  continuous_const.sub (continuous_const.mul continuous_subtype_val)

private theorem continuous_radius : Continuous radius :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_height.pow 2))

private theorem latitude_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : UnitSphere E × I) : ‖height p.2‖ ^ 2 + ‖radius p.2 • p.1.val‖ ^ 2 = 1 := by
  rw [Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg _),
    mem_sphere_zero_iff_norm.mp p.1.2, mul_one, radius_sq]
  ring

def latitude {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(UnitSphere E × I, UnitSphere (WithLp 2 (ℝ × E))) :=
  ⟨fun p => spherePair _ _ (latitude_norm p), continuous_spherePair
    (continuous_height.comp continuous_snd)
    ((continuous_radius.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)) latitude_norm⟩

private theorem latitude_fst {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : UnitSphere E × I) : (latitude p).val.fst = height p.2 := rfl

private theorem latitude_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : UnitSphere E × I) : (latitude p).val.snd = radius p.2 • p.1.val := rfl

private theorem latitude_bounds {E : Type} [NormedAddCommGroup E]
    (p : UnitSphere (WithLp 2 (ℝ × E))) : -1 ≤ p.val.fst ∧ p.val.fst ≤ 1 := by
  have hp := sphere_sq p
  simp only [Real.norm_eq_abs, sq_abs] at hp
  constructor <;> by_contra! hbad <;> nlinarith [sq_nonneg ‖p.val.snd‖]

private theorem latitude_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (base : UnitSphere E) : Function.Surjective (latitude (E := E)) := by
  intro p
  obtain ⟨hl, hu⟩ := latitude_bounds p
  let t : I := ⟨(1 - p.val.fst) / 2, by constructor <;> linarith⟩
  have ht : height t = p.val.fst := by simp [height, t]; ring
  have hr : radius t = ‖p.val.snd‖ := by
    apply (sq_eq_sq₀ (radius_nonneg t) (norm_nonneg _)).1
    have hp := sphere_sq p
    rw [Real.norm_eq_abs, sq_abs] at hp
    rw [radius_sq, ht]
    linarith
  by_cases hn : ‖p.val.snd‖ = 0
  · refine ⟨(base, t), Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ht ?_))⟩
    change radius t • base.val = p.val.snd
    rw [hr, hn, zero_smul, norm_eq_zero.mp hn]
  · let q : UnitSphere E := ⟨(‖p.val.snd‖)⁻¹ • p.val.snd, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg p.val.snd), inv_mul_cancel₀ hn]⟩
    refine ⟨(q, t), Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ht ?_))⟩
    change radius t • ((‖p.val.snd‖)⁻¹ • p.val.snd) = p.val.snd
    rw [hr, smul_smul, mul_inv_cancel₀ hn, one_smul]

private theorem radius_eq_zero (t : I) : radius t = 0 ↔ t = 0 ∨ t = 1 := by
  have h := radius_sq t
  constructor
  · intro hz
    rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
    have h' : height t ^ 2 = 1 := by linarith
    have hh : height t = 1 ∨ height t = -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      simpa using h'
    rcases hh with hh | hh
    · exact Or.inl (height_injective (hh.trans (by norm_num [height])))
    · exact Or.inr (height_injective (hh.trans (by norm_num [height])))
  · rintro (rfl | rfl) <;> norm_num [radius, height]

private theorem latitude_factors {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : UnitSphere E × I} (h : latitude p = latitude q) :
    p = q ∨ (p.2 = 0 ∨ p.2 = 1) ∧ (q.2 = 0 ∨ q.2 = 1) := by
  have ht : p.2 = q.2 := height_injective (congrArg (fun s => s.val.fst) h)
  by_cases hn : radius p.2 = 0
  · exact Or.inr ⟨(radius_eq_zero _).1 hn, ht ▸ (radius_eq_zero _).1 hn⟩
  · left
    apply Prod.ext _ ht
    apply Subtype.ext
    have hh := congrArg (fun s => s.val.snd) h
    change radius p.2 • p.1.val = radius q.2 • q.1.val at hh
    rw [← ht] at hh
    exact (smul_right_inj hn).1 hh

private theorem latitude_square (p : Circle × I) :
    latitude (p.1 * p.1, p.2) = sphereTwoSquare (latitude p) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  change radius p.2 • ((p.1 : ℂ) * (p.1 : ℂ)) =
      angularSquare (radius p.2 • (p.1 : ℂ))
  rw [Complex.real_smul, Complex.real_smul, angularSquare_mul, angularSquare_real (radius_nonneg _)]
  simp [angularSquare, Circle.norm_coe, pow_two]

private abbrev Reduced := Suspension (sphereBasepoint 1)
private abbrev reducedPoint := suspensionBasepoint (sphereBasepoint 1)

private def reducedQuotient : C(Sphere 1 × I, Reduced) :=
  ⟨Quotient.mk _, continuous_quot_mk⟩

private def toOriginal (p : Circle × I) : Sphere 1 × I :=
  (Degree.circleEquiv.symm p.1, p.2)

private theorem continuous_toOriginal : Continuous toOriginal :=
  (Degree.circleEquiv.symm.continuous.comp continuous_fst).prodMk continuous_snd

private def reducedFromCylinder : C(Circle × I, Reduced) :=
  reducedQuotient.comp ⟨toOriginal, continuous_toOriginal⟩

private theorem reducedFromCylinder_endpoint (x : Circle) (t : I)
    (ht : t = 0 ∨ t = 1) : reducedFromCylinder (x, t) = reducedPoint := by
  apply Quotient.sound
  exact Or.inr ⟨Or.inr ht, Or.inl rfl⟩

private theorem latitude_isQuotientMap : Topology.IsQuotientMap (latitude (E := ℂ)) :=
  .of_surjective_continuous (latitude_surjective (1 : Circle)) latitude.continuous

private theorem reducedFromCylinder_factors :
    Function.FactorsThrough reducedFromCylinder (latitude (E := ℂ)) := by
  intro p q hpq
  rcases latitude_factors hpq with rfl | ⟨hp, hq⟩
  · rfl
  · exact (reducedFromCylinder_endpoint p.1 p.2 hp).trans
      (reducedFromCylinder_endpoint q.1 q.2 hq).symm

def collapse : C(S2, Reduced) :=
  latitude_isQuotientMap.lift reducedFromCylinder reducedFromCylinder_factors

private theorem collapse_latitude (p : Circle × I) :
    collapse (latitude p) = reducedFromCylinder p :=
  DFunLike.congr_fun (latitude_isQuotientMap.lift_comp reducedFromCylinder
    reducedFromCylinder_factors) p

private theorem reducedFromCylinder_square (p : Circle × I) :
    reducedFromCylinder (p.1 * p.1, p.2) =
      suspensionMap Degree.sphereSquare Degree.sphereSquare_base (reducedFromCylinder p) := by
  change Quotient.mk _ (Degree.circleEquiv.symm (p.1 * p.1), p.2) =
    Quotient.mk _ (Degree.sphereSquare (Degree.circleEquiv.symm p.1), p.2)
  simp [Degree.sphereSquare, Degree.squareMap, Degree.cm]

theorem collapse_squares :
    collapse.comp sphereTwoSquare =
      (suspensionMap Degree.sphereSquare Degree.sphereSquare_base).comp collapse := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨p, rfl⟩ := latitude_surjective (1 : Circle) p
  change Circle × I at p
  change collapse (sphereTwoSquare (latitude p)) =
    suspensionMap Degree.sphereSquare Degree.sphereSquare_base (collapse (latitude p))
  exact (congrArg collapse (latitude_square p).symm).trans
    ((collapse_latitude (p.1 * p.1, p.2)).trans
      ((reducedFromCylinder_square p).trans
        (congrArg (suspensionMap Degree.sphereSquare Degree.sphereSquare_base)
          (collapse_latitude p).symm)))

private def cut (p : S2) : ℝ := min p.val.snd.re 0
private def capHeight (p : S2) : ℝ := -2 * cut p * p.val.fst
private def capComplex (p : S2) : ℂ := ⟨1 - 2 * cut p ^ 2, -2 * cut p * p.val.snd.im⟩

private theorem cap_mem (p : S2) : ‖capHeight p‖ ^ 2 + ‖capComplex p‖ ^ 2 = 1 := by
  have hp := sphere_sq p
  rw [Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply] at hp
  rw [Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  change (-2 * cut p * p.val.fst) ^ 2 +
    ((1 - 2 * cut p ^ 2) * (1 - 2 * cut p ^ 2) +
    (-2 * cut p * p.val.snd.im) * (-2 * cut p * p.val.snd.im)) = 1
  unfold cut
  rcases le_total p.val.snd.re 0 with h | h
  · rw [min_eq_left h]
    linear_combination 4 * p.val.snd.re ^ 2 * hp
  · rw [min_eq_right h]
    ring

private def cap : C(S2, S2) := by
  have h₁ := (WithLp.continuous_fst 2 ℝ ℂ).comp
    (continuous_subtype_val : Continuous (Subtype.val : S2 → _))
  have h₂ := (WithLp.continuous_snd 2 ℝ ℂ).comp
    (continuous_subtype_val : Continuous (Subtype.val : S2 → _))
  have hcut : Continuous cut := (Complex.continuous_re.comp h₂).min continuous_const
  have hh : Continuous capHeight := (continuous_const.mul hcut).mul h₁
  have hc : Continuous capComplex := by
    have hre : Continuous (fun p => 1 - 2 * cut p ^ 2) :=
      continuous_const.sub (continuous_const.mul (hcut.pow 2))
    have him : Continuous (fun p => -2 * cut p * p.val.snd.im) :=
      (continuous_const.mul hcut).mul (Complex.continuous_im.comp h₂)
    convert (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp [capComplex, Function.comp_def, pow_two, Complex.mul_re, Complex.mul_im]
  exact ⟨fun p => spherePair _ _ (cap_mem p), continuous_spherePair hh hc cap_mem⟩

private def capCenter : S2 := spherePair (0 : ℝ) (1 : ℂ) (by simp)

private theorem cap_eq_center (p : S2) (hp : 0 ≤ p.val.snd.re) : cap p = capCenter := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change capHeight p = 0
    simp [capHeight, cut, min_eq_right hp]
  · change capComplex p = 1
    apply Complex.ext <;> simp [capComplex, cut, min_eq_right hp]

private theorem cap_not_antipodal (p : S2) : (cap p).val ≠ -p.val := by
  intro h
  have h₁ := congrArg WithLp.fst h
  have h₂ := congrArg (fun v => (WithLp.snd v).re) h
  have h₃ := congrArg (fun v => (WithLp.snd v).im) h
  change -2 * cut p * p.val.fst = -p.val.fst at h₁
  change 1 - 2 * cut p ^ 2 = -p.val.snd.re at h₂
  change -2 * cut p * p.val.snd.im = -p.val.snd.im at h₃
  have hb : cut p ≤ 0 := min_le_right _ _
  have hm : -2 * cut p + 1 ≠ 0 := by linarith
  have hf : p.val.fst = 0 := (mul_eq_zero.mp (show (-2 * cut p + 1) * p.val.fst = 0 by
    linarith)).resolve_left hm
  have hi : p.val.snd.im = 0 := (mul_eq_zero.mp (show (-2 * cut p + 1) * p.val.snd.im = 0 by
    linarith)).resolve_left hm
  have hp := sphere_sq p
  rw [hf, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
    Complex.sq_norm, Complex.normSq_apply, hi] at hp
  rcases le_total 0 p.val.snd.re with hj | hj
  · rw [cut, min_eq_right hj] at h₂
    linarith
  · rw [cut, min_eq_left hj] at h₂
    nlinarith

private def fromOriginal (p : Sphere 1 × I) : Circle × I :=
  (Degree.circleEquiv p.1, p.2)

private def capFromCylinder : C(Sphere 1 × I, S2) :=
  cap.comp (latitude.comp ⟨fromOriginal,
    (Degree.circleEquiv.continuous.comp continuous_fst).prodMk continuous_snd⟩)

private theorem capFromCylinder_eq_center (p : Sphere 1 × I)
    (hp : inCollapsedSubset (sphereBasepoint 1) p) : capFromCylinder p = capCenter := by
  apply cap_eq_center
  change 0 ≤ (radius p.2 • (Degree.circleEquiv p.1 : ℂ)).re
  rw [Complex.real_smul, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases hp with h | h
  · rw [h, Degree.circleEquiv_base]
    simpa using radius_nonneg p.2
  · rw [(radius_eq_zero _).2 h, zero_mul]

private def recover : C(Reduced, S2) := by
  have hr : ∀ a b, (suspensionSetoid (sphereBasepoint 1)).r a b →
      capFromCylinder a = capFromCylinder b := by
    rintro a b (rfl | ⟨ha, hb⟩)
    · rfl
    · exact (capFromCylinder_eq_center a ha).trans (capFromCylinder_eq_center b hb).symm
  exact ⟨Quot.lift capFromCylinder hr, continuous_quot_lift hr capFromCylinder.continuous⟩

private theorem recover_collapse : recover.comp collapse = cap := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨q, rfl⟩ := latitude_surjective (1 : Circle) p
  change Circle × I at q
  change recover (collapse (latitude q)) = cap (latitude q)
  rw [collapse_latitude]
  change cap (latitude (Degree.circleEquiv (Degree.circleEquiv.symm q.1), q.2)) =
    cap (latitude q)
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem interpolate_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : v ≠ -u) (t : I) :
    (1 - (t : ℝ)) • u + (t : ℝ) • v ≠ 0 := by
  intro h
  have ht := t.2
  have he : (t : ℝ) • v = -((1 - (t : ℝ)) • u) := eq_neg_of_add_eq_zero_right h
  have he' := congrArg norm he
  rw [norm_neg, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at he'
  rw [← he', ← smul_neg] at he
  exact hn ((smul_right_inj (show (t : ℝ) ≠ 0 by linarith)).1 he)

private def capInterpolant (q : I × S2) : WithLp 2 (ℝ × ℂ) :=
  (1 - (q.1 : ℝ)) • q.2.val + (q.1 : ℝ) • (cap q.2).val

private theorem capInterpolant_ne_zero (q : I × S2) : capInterpolant q ≠ 0 :=
  interpolate_ne_zero (mem_sphere_zero_iff_norm.mp q.2.prop)
    (mem_sphere_zero_iff_norm.mp (cap q.2).prop) (cap_not_antipodal q.2) q.1

private def capHomotopy : (ContinuousMap.id S2).Homotopy cap where
  toFun q := ⟨‖capInterpolant q‖⁻¹ • capInterpolant q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (capInterpolant_ne_zero q))]⟩
  continuous_toFun := by
    have hc : Continuous capInterpolant := by
      unfold capInterpolant
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (cap.continuous.comp continuous_snd)))
    exact (((continuous_norm.comp hc).inv₀
      (fun q => norm_ne_zero_iff.mpr (capInterpolant_ne_zero q))).smul hc).subtype_mk _
  map_zero_left p := by
    apply Subtype.ext
    simp [capInterpolant, mem_sphere_zero_iff_norm.mp p.prop]
  map_one_left p := by
    apply Subtype.ext
    simp [capInterpolant, mem_sphere_zero_iff_norm.mp (cap p).prop]

private abbrev W := WithLp 2 (ℝ × ℂ)
private abbrev W3 := UnitSphere (WithLp 2 (ℝ × W))

private theorem regroup_norm (p : W3) :
    ‖Complex.mk p.val.fst p.val.snd.fst‖ ^ 2 + ‖p.val.snd.snd‖ ^ 2 = 1 := by
  have hp := sphere_sq p
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at hp
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

private def regroup : C(W3, S3) := by
  have ha := (WithLp.continuous_fst 2 ℝ W).comp
    (continuous_subtype_val : Continuous (Subtype.val : W3 → _))
  have hb := (WithLp.continuous_snd 2 ℝ W).comp
    (continuous_subtype_val : Continuous (Subtype.val : W3 → _))
  have hc := (WithLp.continuous_fst 2 ℝ ℂ).comp hb
  have hd := (WithLp.continuous_snd 2 ℝ ℂ).comp hb
  have he : Continuous (fun p : W3 => Complex.mk p.val.fst p.val.snd.fst) := by
    convert (Complex.continuous_ofReal.comp ha).add
      ((Complex.continuous_ofReal.comp hc).mul (continuous_const (y := Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp [Function.comp_def]
  exact ⟨fun p => spherePair _ _ (regroup_norm p), continuous_spherePair he hd regroup_norm⟩

private theorem regroup_injective : Function.Injective regroup := by
  intro p q h
  have ha := congrArg (fun s => s.val.fst.re) h
  have hb := congrArg (fun s => s.val.fst.im) h
  have hc := congrArg (fun s => s.val.snd) h
  exact Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext ha (WithLp.ofLp_injective 2 (Prod.ext hb hc))))

private theorem regroup_surjective : Function.Surjective regroup := by
  intro p
  have hp := sphere_sq p
  rw [Complex.sq_norm, Complex.normSq_apply] at hp
  have hc :
      ‖p.val.fst.re‖ ^ 2 + ‖WithLp.toLp 2 (p.val.fst.im, p.val.snd)‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    simpa [pow_two, add_assoc] using hp
  refine ⟨spherePair _ _ hc, ?_⟩
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Complex.ext <;> rfl
  · rfl

private def latitudeThree : C(S2 × I, S3) := regroup.comp latitude

private theorem latitudeThree_surjective : Function.Surjective latitudeThree :=
  regroup_surjective.comp (latitude_surjective capCenter)

private theorem latitudeThree_quotient : Topology.IsQuotientMap latitudeThree :=
  .of_surjective_continuous latitudeThree_surjective latitudeThree.continuous

private theorem latitudeThree_factors {p q : S2 × I} (h : latitudeThree p = latitudeThree q) :
    p = q ∨ (p.2 = 0 ∨ p.2 = 1) ∧ (q.2 = 0 ∨ q.2 = 1) :=
  latitude_factors (regroup_injective h)

private def plusPole : S3 := spherePair (1 : ℂ) (0 : ℂ) (by simp)
private def minusPole : S3 := spherePair (-1 : ℂ) (0 : ℂ) (by simp)
private def north : S2 := spherePair (1 : ℝ) (0 : ℂ) (by simp)

private theorem latitudeThree_zero (p : S2) : latitudeThree (p, 0) = plusPole := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Complex.ext <;>
      norm_num [latitudeThree, regroup, latitude, spherePair_fst, spherePair_snd,
        plusPole, minusPole, height, radius]
  · norm_num [latitudeThree, regroup, latitude, spherePair_fst, spherePair_snd,
        plusPole, minusPole, height, radius]

private theorem latitudeThree_one (p : S2) : latitudeThree (p, 1) = minusPole := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Complex.ext <;>
      norm_num [latitudeThree, regroup, latitude, spherePair_fst, spherePair_snd,
        plusPole, minusPole, height, radius]
  · norm_num [latitudeThree, regroup, latitude, spherePair_fst, spherePair_snd,
        plusPole, minusPole, height, radius]

private theorem hopf_plusPole : hopfMap plusPole = north := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [hopfMap, plusPole, north, spherePair_fst, spherePair_snd]) (by simp [hopfMap, plusPole, north, spherePair_fst, spherePair_snd])

private theorem hopf_minusPole : hopfMap minusPole = north := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [hopfMap, minusPole, north, spherePair_fst, spherePair_snd]) (by simp [hopfMap, minusPole, north, spherePair_fst, spherePair_snd])

private theorem collapse_north : collapse north = reducedPoint := by
  have h : latitude ((1 : Circle), (0 : I)) = north := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by norm_num [latitude, north, height, spherePair_fst])
      (by simp [latitude, north, radius, height, spherePair_snd])
  exact ((congrArg collapse h).symm.trans
    (collapse_latitude ((1 : Circle), (0 : I)))).trans
    (reducedFromCylinder_endpoint _ _ (Or.inl rfl))

private def negateThree : C(S3, S3) :=
  ⟨fun p => ⟨-p.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg, mem_sphere_zero_iff_norm.mp p.prop])⟩,
    continuous_subtype_val.neg.subtype_mk _⟩

private theorem negate_minusPole : negateThree minusPole = plusPole := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [minusPole, plusPole, negateThree, spherePair_fst, spherePair_snd])
    (by simp [minusPole, plusPole, negateThree, spherePair_fst, spherePair_snd])

private theorem negate_plusPole : negateThree plusPole = minusPole := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [minusPole, plusPole, negateThree, spherePair_fst, spherePair_snd])
    (by simp [minusPole, plusPole, negateThree, spherePair_fst, spherePair_snd])

private theorem hopf_negate (p : S3) : hopfMap (negateThree p) = hopfMap p := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp [hopfMap, negateThree, spherePair_fst, spherePair_snd])
    (by simp [hopfMap, negateThree, spherePair_fst, spherePair_snd])

private def polePath (p : S2) : Path plusPole minusPole where
  toFun t := latitudeThree (p, t)
  continuous_toFun := latitudeThree.continuous.comp (continuous_const.prodMk continuous_id)
  source' := latitudeThree_zero p
  target' := latitudeThree_one p

private def antipodalPath (p : S2) : Path minusPole plusPole :=
  ((polePath p).map negateThree.continuous).cast negate_plusPole.symm negate_minusPole.symm

private theorem polePath_continuous : Continuous polePath := by
  apply (Path.continuous_uncurry_iff (g := polePath)).mp
  change Continuous (fun p : S2 × I => latitudeThree p)
  exact latitudeThree.continuous

private theorem antipodalPath_continuous : Continuous antipodalPath := by
  apply (Path.continuous_uncurry_iff (g := antipodalPath)).mp
  change Continuous (fun p : S2 × I => negateThree (latitudeThree p))
  exact negateThree.continuous.comp latitudeThree.continuous

private def doubledPolePath (p : S2) : Path plusPole plusPole :=
  (polePath p).trans (antipodalPath p)

private def doubleCylinder : C(S2 × I, S3) :=
  ⟨fun p => doubledPolePath p.1 p.2, by
    apply (Path.continuous_uncurry_iff (g := doubledPolePath)).mpr
    exact polePath_continuous.path_trans antipodalPath_continuous⟩

private theorem doubleCylinder_endpoint (p : S2 × I) (h : p.2 = 0 ∨ p.2 = 1) :
    doubleCylinder p = plusPole := by
  rcases h with h | h
  · exact (congrArg (doubledPolePath p.1) h).trans (doubledPolePath p.1).source
  · exact (congrArg (doubledPolePath p.1) h).trans (doubledPolePath p.1).target

private theorem doubleCylinder_factors : Function.FactorsThrough doubleCylinder latitudeThree := by
  intro p q hpq
  rcases latitudeThree_factors hpq with rfl | ⟨hp, hq⟩
  · rfl
  · exact (doubleCylinder_endpoint p hp).trans (doubleCylinder_endpoint q hq).symm

def doubleThree : C(S3, S3) :=
  latitudeThree_quotient.lift doubleCylinder doubleCylinder_factors

private theorem doubleThree_latitude (p : S2 × I) : doubleThree (latitudeThree p) = doubleCylinder p :=
  DFunLike.congr_fun (latitudeThree_quotient.lift_comp doubleCylinder doubleCylinder_factors) p

private abbrev Loops := Path reducedPoint reducedPoint

private def hopfLoop (p : S2) : Loops :=
  (((polePath p).map hopfMap.continuous).map collapse.continuous).cast
    ((congrArg collapse hopf_plusPole).trans collapse_north).symm
    ((congrArg collapse hopf_minusPole).trans collapse_north).symm

private def adjoint : C(S2, Loops) :=
  ⟨hopfLoop, by
    apply (Path.continuous_uncurry_iff (g := hopfLoop)).mp
    change Continuous (fun p : S2 × I => collapse (hopfMap (latitudeThree p)))
    exact collapse.continuous.comp (hopfMap.continuous.comp latitudeThree.continuous)⟩

private theorem adjoint_apply (p : S2) (t : I) :
    adjoint p t = collapse (hopfMap (latitudeThree (p, t))) := rfl

private theorem loop_square_apply (p : S2 × I) :
    (loopedSuspension Degree.sphereSquare Degree.sphereSquare_base (adjoint p.1)) p.2 =
      collapse (hopfMap (joinSquare (latitudeThree p))) := by
  change suspensionMap Degree.sphereSquare Degree.sphereSquare_base
    (collapse (hopfMap (latitudeThree p))) = _
  have h₁ := DFunLike.congr_fun collapse_squares (hopfMap (latitudeThree p))
  have h₂ := DFunLike.congr_fun hopfMap_joinSquare (latitudeThree p)
  change collapse (sphereTwoSquare (hopfMap (latitudeThree p))) = _ at h₁
  change hopfMap (joinSquare (latitudeThree p)) = _ at h₂
  rw [h₂]
  exact h₁.symm

private theorem loop_power_apply (p : S2 × I) :
    (loopPowerMap reducedPoint 2 (adjoint p.1)) p.2 =
      collapse (hopfMap (doubleThree (latitudeThree p))) := by
  rw [doubleThree_latitude]
  change ((adjoint p.1).trans (adjoint p.1)) p.2 =
    collapse (hopfMap (((polePath p.1).trans (antipodalPath p.1)) p.2))
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · exact congrArg collapse (hopf_negate _).symm

private theorem descend_loop_homotopy {f g : C(S2, Loops)} {F G : C(S3, Reduced)}
    (hf : ∀ p : S2 × I, f p.1 p.2 = F (latitudeThree p))
    (hg : ∀ p : S2 × I, g p.1 p.2 = G (latitudeThree p))
    (h : f.Homotopic g) : F.Homotopic G := by
  obtain ⟨h⟩ := h
  let project : C(I × (S2 × I), I × S3) := (ContinuousMap.id I).prodMap latitudeThree
  have hsurj : Function.Surjective project := by
    rintro ⟨t, p⟩
    obtain ⟨q, rfl⟩ := latitudeThree_surjective p
    exact ⟨(t, q), rfl⟩
  have hquot : Topology.IsQuotientMap project :=
    .of_surjective_continuous hsurj project.continuous
  let cylinder : C(I × (S2 × I), Reduced) :=
    ⟨fun p => h (p.1, p.2.1) p.2.2,
      continuous_eval.comp ((h.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))⟩
  have hEnd (p : I × (S2 × I)) (hp : p.2.2 = 0 ∨ p.2.2 = 1) :
      cylinder p = reducedPoint := by
    change h (p.1, p.2.1) p.2.2 = _
    rcases hp with hp | hp
    · rw [hp, Path.source]
    · rw [hp, Path.target]
  have hfac : Function.FactorsThrough cylinder project := by
    intro p q hpq
    have hs : p.1 = q.1 := congrArg (Prod.fst : I × S3 → I) hpq
    have ht : latitudeThree p.2 = latitudeThree q.2 := congrArg (Prod.snd : I × S3 → S3) hpq
    rcases latitudeThree_factors ht with hp | ⟨hp, hq⟩
    · rw [Prod.ext hs hp]
    · exact (hEnd p hp).trans (hEnd q hq).symm
  let lift := hquot.lift cylinder hfac
  have hlift (p : I × (S2 × I)) : lift (project p) = cylinder p :=
    DFunLike.congr_fun (hquot.lift_comp cylinder hfac) p
  refine ⟨{ toContinuousMap := lift, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro p
    obtain ⟨q, rfl⟩ := latitudeThree_surjective p
    change lift (project (0, q)) = _
    rw [hlift]
    change h (0, q.1) q.2 = _
    rw [h.apply_zero]
    exact hf q
  · intro p
    obtain ⟨q, rfl⟩ := latitudeThree_surjective p
    change lift (project (1, q)) = _
    rw [hlift]
    change h (1, q.1) q.2 = _
    rw [h.apply_one]
    exact hg q

theorem concrete_homotopy
    (h : (loopedSuspension Degree.sphereSquare Degree.sphereSquare_base).Homotopic
      (loopPowerMap reducedPoint 2)) :
    (hopfMap.comp joinSquare).Homotopic (hopfMap.comp doubleThree) := by
  let F := hopfMap.comp joinSquare
  let G := hopfMap.comp doubleThree
  have h₀ : (collapse.comp F).Homotopic (collapse.comp G) :=
    descend_loop_homotopy loop_square_apply loop_power_apply
      (h.comp (ContinuousMap.Homotopic.refl adjoint))
  have h₁ := (ContinuousMap.Homotopic.refl recover).comp h₀
  change (recover.comp (collapse.comp F)).Homotopic (recover.comp (collapse.comp G)) at h₁
  rw [← ContinuousMap.comp_assoc recover collapse F,
    ← ContinuousMap.comp_assoc recover collapse G, recover_collapse] at h₁
  have ha := (show (ContinuousMap.id S2).Homotopic cap from ⟨capHomotopy⟩)
  have h₂ := ha.comp (ContinuousMap.Homotopic.refl F)
  have h₃ := ha.comp (ContinuousMap.Homotopic.refl G)
  simpa only [ContinuousMap.id_comp] using h₂.trans (h₁.trans h₃.symm)

private theorem latitudeThree_same_time {p q : S2 × I}
    (h : latitudeThree p = latitudeThree q) : p.2 = q.2 :=
  height_injective (congrArg (fun s : W3 => s.val.fst) (regroup_injective h))

private theorem S2_rank : 1 < Module.rank ℝ W := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).rank_eq, rank_prod',
    Module.rank_self, Complex.rank_real_complex]
  norm_num

private theorem circle_phase_lifts (f : C(S3, Circle)) :
    ∃ g : C(S3, ℝ), ∀ p, Circle.exp (g p) = f p := by
  let cov := Circle.isCoveringMap_exp
  let F : C(I × S2, Circle) := f.comp (latitudeThree.comp
    ⟨Prod.swap, continuous_swap⟩)
  let start : C(S2, ℝ) := ContinuousMap.const _ (Complex.arg (f plusPole : ℂ))
  have hstart (p : S2) : F (0, p) = Circle.exp (start p) := by
    change f (latitudeThree (p, 0)) = Circle.exp (Complex.arg (f plusPole : ℂ))
    rw [latitudeThree_zero, Circle.exp_arg]
  let L := cov.liftHomotopy F start hstart
  have hL (t : I) (p : S2) : Circle.exp (L (t, p)) = f (latitudeThree (p, t)) :=
    congrFun (cov.liftHomotopy_lifts F start hstart) (t, p)
  have hL0 (p : S2) : L (0, p) = Complex.arg (f plusPole : ℂ) :=
    cov.liftHomotopy_zero F start hstart p
  letI : PreconnectedSpace S2 := isPreconnected_iff_preconnectedSpace.mp
    (isConnected_sphere S2_rank (0 : W) (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected
  have hL1 (p q : S2) : L (1, p) = L (1, q) :=
    cov.const_of_comp (L.continuous.comp (continuous_const.prodMk continuous_id))
      (by
        intro u v
        change Circle.exp (L (1, u)) = Circle.exp (L (1, v))
        rw [hL, hL, latitudeThree_one, latitudeThree_one]) p q
  let L' : C(S2 × I, ℝ) := L.comp ⟨Prod.swap, continuous_swap⟩
  have hfac : Function.FactorsThrough L' latitudeThree := by
    intro p q h
    have ht := latitudeThree_same_time h
    rcases latitudeThree_factors h with rfl | ⟨hp, _⟩
    · rfl
    change L (p.2, p.1) = L (q.2, q.1)
    rcases hp with h0 | h1
    · rw [← ht, h0, hL0, hL0]
    · rw [← ht, h1, hL1 p.1 q.1]
  let lift := latitudeThree_quotient.lift L' hfac
  refine ⟨lift, ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := latitudeThree_surjective p
  have he : lift (latitudeThree q) = L' q :=
    DFunLike.congr_fun (latitudeThree_quotient.lift_comp L' hfac) q
  rw [he]
  exact hL q.2 q.1

private abbrev V := WithLp 2 (ℂ × ℂ)

private def phaseDot (p q : V) : ℂ :=
  star p.fst * q.fst + star p.snd * q.snd

private def scalePair (c : ℂ) (v : V) : V :=
  WithLp.toLp 2 (c * v.fst, c * v.snd)

private def projectToFiber (q : S2) (v : V) : V :=
  WithLp.toLp 2
    (((1 + q.val.fst : ℝ) : ℂ) / 2 * v.fst + q.val.snd / 2 * v.snd,
      star q.val.snd / 2 * v.fst + ((1 - q.val.fst : ℝ) : ℂ) / 2 * v.snd)

private theorem project_hopf (p : S3) (v : V) :
    projectToFiber (hopfMap p) v = scalePair (phaseDot p.val v) p.val := by
  have hp := sphere_sq p
  have h₁ : (1 + (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2)) / 2 = ‖p.val.fst‖ ^ 2 := by linarith
  have h₂ : (1 - (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2)) / 2 = ‖p.val.snd‖ ^ 2 := by linarith
  have h₁' : ((1 + (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2) : ℝ) : ℂ) / 2 =
      ((‖p.val.fst‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast h₁
  have h₂' : ((1 - (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2) : ℝ) : ℂ) / 2 =
      ((‖p.val.snd‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast h₂
  simp only [projectToFiber, hopfMap, ContinuousMap.coe_mk, spherePair_fst, spherePair_snd,
    h₁', h₂', scalePair, phaseDot]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ((‖p.val.fst‖ ^ 2 : ℝ) : ℂ) * v.fst +
      2 * (p.val.fst * star p.val.snd) / 2 * v.snd =
      (star p.val.fst * v.fst + star p.val.snd * v.snd) * p.val.fst
    rw [Complex.star_def, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  · change star (2 * (p.val.fst * star p.val.snd)) / 2 * v.fst +
      ((‖p.val.snd‖ ^ 2 : ℝ) : ℂ) * v.snd =
      (star p.val.fst * v.fst + star p.val.snd * v.snd) * p.val.snd
    rw [star_mul, star_mul, star_star, star_ofNat, Complex.star_def, Complex.ofReal_pow, ← Complex.mul_conj']
    ring

private theorem project_self (p : S3) :
    projectToFiber (hopfMap p) p.val = p.val := by
  rw [project_hopf]
  have hp : phaseDot p.val p.val = 1 := by
    rw [phaseDot, Complex.star_def, Complex.conj_mul', Complex.conj_mul']
    exact_mod_cast sphere_sq p
  rw [hp]
  exact WithLp.ofLp_injective 2 (Prod.ext (one_mul _) (one_mul _))

private theorem project_continuous : Continuous (fun a : S2 × V => projectToFiber a.1 a.2) := by
  have h₁ := (WithLp.continuous_fst 2 ℝ ℂ).comp
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : S2 × V → S2)))
  have h₂ := (WithLp.continuous_snd 2 ℝ ℂ).comp
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : S2 × V → S2)))
  have h₃ := (WithLp.continuous_fst 2 ℂ ℂ).comp
    (continuous_snd : Continuous (Prod.snd : S2 × V → V))
  have h₄ := (WithLp.continuous_snd 2 ℂ ℂ).comp
    (continuous_snd : Continuous (Prod.snd : S2 × V → V))
  unfold projectToFiber
  exact (WithLp.prod_continuous_toLp 2 ℂ ℂ).comp
    ((((Complex.continuous_ofReal.comp (continuous_const.add h₁)).div_const 2).mul h₃).add
      ((h₂.div_const 2).mul h₄) |>.prodMk
    ((((continuous_star.comp h₂).div_const 2).mul h₃).add
      (((Complex.continuous_ofReal.comp (continuous_const.sub h₁)).div_const 2).mul h₄)))

private theorem scalePair_norm (c : ℂ) (v : V) : ‖scalePair c v‖ = ‖c‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [WithLp.prod_norm_sq_eq_of_L2, scalePair, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  change ‖c * v.fst‖ ^ 2 + ‖c * v.snd‖ ^ 2 = _
  simp only [norm_mul, mul_pow]
  ring

private def rotate (c : Circle) (p : S3) : S3 :=
  ⟨scalePair c p.val, mem_sphere_zero_iff_norm.mpr (by
    rw [scalePair_norm, Circle.norm_coe, mem_sphere_zero_iff_norm.mp p.prop, one_mul])⟩

private theorem rotate_continuous : Continuous (fun p : Circle × S3 => rotate p.1 p.2) := by
  have hc := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : Circle × S3 → Circle))
  have hp := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : Circle × S3 → S3))
  have h₁ := (WithLp.continuous_fst 2 ℂ ℂ).comp hp
  have h₂ := (WithLp.continuous_snd 2 ℂ ℂ).comp hp
  exact ((WithLp.prod_continuous_toLp 2 ℂ ℂ).comp ((hc.mul h₁).prodMk (hc.mul h₂))).subtype_mk _

private theorem rotate_hopf (c : Circle) (p : S3) : hopfMap (rotate c p) = hopfMap p := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ‖(c : ℂ) * p.val.fst‖ ^ 2 - ‖(c : ℂ) * p.val.snd‖ ^ 2 = _
    simp only [norm_mul, Circle.norm_coe, one_mul]
    rfl
  · change 2 * (((c : ℂ) * p.val.fst) * star ((c : ℂ) * p.val.snd)) =
      2 * (p.val.fst * star p.val.snd)
    rw [star_mul]
    calc
      _ = ((c : ℂ) * star (c : ℂ)) * (2 * (p.val.fst * star p.val.snd)) := by ring
      _ = _ := by
        have hc : (c : ℂ) * star (c : ℂ) = 1 := by
          exact (Complex.mul_conj' (c : ℂ)).trans (by simp [Circle.norm_coe])
        rw [hc, one_mul]

private theorem phase_of_fiber {p q : S3} (h : hopfMap p = hopfMap q) :
    scalePair (phaseDot p.val q.val) p.val = q.val := by
  rw [← project_hopf, h, project_self]

private theorem phase_mem {p q : S3} (h : hopfMap p = hopfMap q) :
    ‖phaseDot p.val q.val‖ = 1 := by
  have he := congrArg norm (phase_of_fiber h)
  rw [scalePair_norm, mem_sphere_zero_iff_norm.mp p.prop,
    mem_sphere_zero_iff_norm.mp q.prop, mul_one] at he
  exact he

private theorem phaseDot_continuous : Continuous (fun p : V × V => phaseDot p.1 p.2) := by
  have h₁ := WithLp.continuous_fst 2 ℂ ℂ
  have h₂ := WithLp.continuous_snd 2 ℂ ℂ
  exact ((continuous_star.comp (h₁.comp continuous_fst)).mul (h₁.comp continuous_snd)).add
    ((continuous_star.comp (h₂.comp continuous_fst)).mul (h₂.comp continuous_snd))

private theorem lifts_homotopic_of_same_projection {f g : C(S3, S3)}
    (h : hopfMap.comp f = hopfMap.comp g) : f.Homotopic g := by
  have hfib (x : S3) : hopfMap (f x) = hopfMap (g x) := DFunLike.congr_fun h x
  let c : C(S3, Circle) := ⟨fun x => ⟨phaseDot (f x).val (g x).val,
    mem_sphere_zero_iff_norm.mpr (phase_mem (hfib x))⟩,
    (phaseDot_continuous.comp ((continuous_subtype_val.comp f.continuous).prodMk
      (continuous_subtype_val.comp g.continuous))).subtype_mk _⟩
  obtain ⟨a, ha⟩ := circle_phase_lifts c
  refine ⟨{ toFun := fun p => rotate (Circle.exp (p.1.val * a p.2)) (f p.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact rotate_continuous.comp ((Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (a.continuous.comp continuous_snd))).prodMk
      (f.continuous.comp continuous_snd))
  · intro x
    change rotate (Circle.exp (0 * a x)) (f x) = f x
    rw [zero_mul, Circle.exp_zero]
    apply Subtype.ext
    exact WithLp.ofLp_injective 2 (Prod.ext (one_mul _) (one_mul _))
  · intro x
    change rotate (Circle.exp (1 * a x)) (f x) = g x
    rw [one_mul, ha]
    exact Subtype.ext (phase_of_fiber (hfib x))

private theorem hopf_surjective : Function.Surjective hopfMap := by
  intro q
  have hq := sphere_sq q
  rw [Real.norm_eq_abs, sq_abs] at hq
  have hh := latitude_bounds q
  by_cases hn : q.val.fst = -1
  · have hz : q.val.snd = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q.val.snd‖])
    refine ⟨spherePair (0 : ℂ) (1 : ℂ) (by simp), ?_⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simpa [hopfMap, spherePair_fst, spherePair_snd] using hn.symm)
      (by simpa [hopfMap, spherePair_fst, spherePair_snd] using hz.symm)
  · let a := Real.sqrt ((1 + q.val.fst) / 2)
    have haP : 0 < a := Real.sqrt_pos.2 (by
      have := lt_of_le_of_ne hh.1 (Ne.symm hn)
      linarith)
    have ha : a ^ 2 = (1 + q.val.fst) / 2 :=
      Real.sq_sqrt (by linarith [hh.1])
    let b : ℂ := star q.val.snd / (2 * (a : ℂ))
    have hb : ‖b‖ ^ 2 = (1 - q.val.fst) / 2 := by
      rw [show ‖b‖ = ‖q.val.snd‖ / (2 * a) by
        simp [b, norm_mul, Real.norm_eq_abs, abs_of_pos haP]]
      rw [div_pow, div_eq_iff (pow_ne_zero _ (by positivity)), mul_pow, ha]
      nlinarith
    have hab : ‖(a : ℂ)‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos haP, ha, hb]
      ring
    refine ⟨spherePair (a : ℂ) b hab, ?_⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ‖(a : ℂ)‖ ^ 2 - ‖b‖ ^ 2 = q.val.fst
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos haP, ha, hb]
      ring
    · change 2 * ((a : ℂ) * star b) = q.val.snd
      rw [show star b = q.val.snd / (2 * (a : ℂ)) by
        simp [b, star_div₀, star_mul, Complex.star_def, mul_comm]]
      have haz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haP.ne'
      field_simp

private def normalizePair (v : V) (hv : v ≠ 0) : S3 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

private theorem normalizePair_project (q : S2) (p : S3)
    (h : projectToFiber q p.val ≠ 0) :
    hopfMap (normalizePair (projectToFiber q p.val) h) = q := by
  obtain ⟨r, rfl⟩ := hopf_surjective q
  let c := phaseDot r.val p.val
  have hp := project_hopf r p.val
  have h' : scalePair c r.val ≠ 0 := hp ▸ h
  have hc : c ≠ 0 := by
    intro hc
    apply h'
    change scalePair c r.val = 0
    rw [hc]
    exact WithLp.ofLp_injective 2 (Prod.ext (zero_mul _) (zero_mul _))
  have hnorm : ‖scalePair c r.val‖ = ‖c‖ := by
    rw [scalePair_norm, mem_sphere_zero_iff_norm.mp r.prop, mul_one]
  let b : Circle := ⟨(‖c‖⁻¹ : ℝ) * c, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)])⟩
  have hr : normalizePair (scalePair c r.val) h' = rotate b r := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ‖scalePair c r.val‖⁻¹ • (c * r.val.fst) = ((‖c‖⁻¹ : ℝ) * c) * r.val.fst
      rw [hnorm, Complex.real_smul, mul_assoc]
    · change ‖scalePair c r.val‖⁻¹ • (c * r.val.snd) = ((‖c‖⁻¹ : ℝ) * c) * r.val.snd
      rw [hnorm, Complex.real_smul, mul_assoc]
  have he : normalizePair (projectToFiber (hopfMap r) p.val) h =
      normalizePair (scalePair c r.val) h' := Subtype.ext (congrArg (fun v : V => ‖v‖⁻¹ • v) hp)
  exact (congrArg hopfMap (he.trans hr)).trans (rotate_hopf b r)

private theorem normalizePair_continuous {X : Type} [TopologicalSpace X]
    {f : X → V} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => normalizePair (f x) (hn x)) :=
  (((continuous_norm.comp hf).inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hf).subtype_mk _

private theorem hopf_nearby_lift {r : C(S3, S3)} (q : C(S3, S2))
    (hq : ∀ x, ‖projectToFiber (q x) (r x).val - (r x).val‖ < 1) :
    ∃ r' : C(S3, S3), r.Homotopic r' ∧ hopfMap.comp r' = q := by
  let P : S3 → V := fun x => projectToFiber (q x) (r x).val
  have hr : Continuous (fun x : S3 => (r x).val) :=
    continuous_subtype_val.comp r.continuous
  have hcP : Continuous P := by
    change Continuous ((fun a : S2 × V => projectToFiber a.1 a.2) ∘
      (fun x : S3 => (q x, (r x).val)))
    exact project_continuous.comp (q.continuous.prodMk hr)
  let F : I × S3 → V := fun p => (r p.2).val + p.1.val • (P p.2 - (r p.2).val)
  have hcF : Continuous F := by
    have hcR : Continuous (fun p : I × S3 => (r p.2).val) := hr.comp continuous_snd
    exact hcR.add ((continuous_subtype_val.comp continuous_fst).smul
      ((hcP.comp continuous_snd).sub hcR))
  have hn (p : I × S3) : F p ≠ 0 := by
    intro h
    have he : p.1.val • (P p.2 - (r p.2).val) = -(r p.2).val := eq_neg_of_add_eq_zero_right h
    have hs := congrArg norm he
    rw [norm_smul, norm_neg, mem_sphere_zero_iff_norm.mp (r p.2).prop, Real.norm_eq_abs,
      abs_of_nonneg p.1.prop.1] at hs
    have hle := mul_le_mul_of_nonneg_right p.1.prop.2 (norm_nonneg (P p.2 - (r p.2).val))
    have hh := hq p.2
    change ‖P p.2 - (r p.2).val‖ < 1 at hh
    linarith
  have hP (x : S3) : P x ≠ 0 := by
    have h := hn (1, x)
    change (r x).val + (1 : ℝ) • (P x - (r x).val) ≠ 0 at h
    simpa only [one_smul, add_sub_cancel] using h
  let F' : C(I × S3, S3) := ⟨fun p => normalizePair (F p) (hn p),
    normalizePair_continuous hcF hn⟩
  let r' : C(S3, S3) := ⟨fun x => normalizePair (P x) (hP x),
    normalizePair_continuous hcP hP⟩
  refine ⟨r', ⟨{ toContinuousMap := F'
                 map_zero_left := ?_
                 map_one_left := ?_ }⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change ‖(r x).val + (0 : ℝ) • (P x - (r x).val)‖⁻¹ •
      ((r x).val + (0 : ℝ) • (P x - (r x).val)) = (r x).val
    simp [mem_sphere_zero_iff_norm.mp (r x).prop]
  · intro x
    apply Subtype.ext
    change ‖(r x).val + (1 : ℝ) • (P x - (r x).val)‖⁻¹ •
      ((r x).val + (1 : ℝ) • (P x - (r x).val)) = ‖P x‖⁻¹ • P x
    simp only [one_smul, add_sub_cancel]
  · exact ContinuousMap.ext fun x => normalizePair_project (q x) (r x) (hP x)

set_option maxHeartbeats 800000 in
private theorem hopf_homotopy_lifts {f g : C(S3, S3)}
    (h : (hopfMap.comp f).Homotopy (hopfMap.comp g)) : f.Homotopic g := by
  let Q : I → C(S3, S2) := fun t => h.toContinuousMap.comp
    ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _))
  let F : I × (S3 × S3) → V :=
    fun p => projectToFiber (h (p.1, p.2.1)) p.2.2.val
  have ha : Continuous (fun p : I × (S3 × S3) => h (p.1, p.2.1)) :=
    h.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hb : Continuous (fun p : I × (S3 × S3) => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous F := by
    change Continuous ((fun a : S2 × V => projectToFiber a.1 a.2) ∘
      (fun p : I × (S3 × S3) => (h (p.1, p.2.1), p.2.2.val)))
    exact project_continuous.comp (ha.prodMk hb)
  have huc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨δ, hδ, hu⟩ := (Metric.uniformContinuous_iff.mp huc) 1 zero_lt_one
  have hstep {s t : I} (hst : dist s t < δ) {r : C(S3, S3)} (hr : hopfMap.comp r = Q s) :
      ∃ r' : C(S3, S3), r.Homotopic r' ∧ hopfMap.comp r' = Q t := by
    apply hopf_nearby_lift
    intro x
    have hd : dist (t, x, r x) (s, x, r x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      simpa only [dist_comm t s] using hst
    have he := @hu (t, x, r x) (s, x, r x) hd
    change dist (projectToFiber (Q t x) (r x).val) (projectToFiber (Q s x) (r x).val) < 1 at he
    have hp : hopfMap (r x) = Q s x := DFunLike.congr_fun hr x
    rw [← hp, project_self, dist_eq_norm] at he
    exact he
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have Npos : 0 < (N : ℝ) := (inv_pos.mpr hδ).trans hN
  have hsmall : 1 / (N : ℝ) < δ := by
    rw [one_div, inv_lt_comm₀ Npos hδ]
    exact hN
  let t (k : ℕ) (hk : k ≤ N) : I :=
    ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg _) Npos.le,
      (div_le_one Npos).mpr (by exact_mod_cast hk)⟩
  have ht0 : t 0 (Nat.zero_le _) = 0 := Subtype.ext (by simp [t])
  have ht1 : t N (le_refl _) = 1 := Subtype.ext (by simp [t, Npos.ne'])
  have ht (k : ℕ) (hk : k + 1 ≤ N) : dist (t k (Nat.le_of_succ_le hk)) (t (k + 1) hk) < δ := by
    change dist ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) < δ
    rw [Real.dist_eq, ← sub_div, Nat.cast_add, Nat.cast_one,
      show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring,
      neg_div, abs_neg, abs_of_nonneg (by positivity)]
    exact hsmall
  have lift_at (k : ℕ) (hk : k ≤ N) :
      ∃ r : C(S3, S3), f.Homotopic r ∧ hopfMap.comp r = Q (t k hk) := by
    induction k with
    | zero =>
      refine ⟨f, .refl f, ?_⟩
      rw [ht0]
      exact ContinuousMap.ext fun x => (h.apply_zero x).symm
    | succ k ih =>
      obtain ⟨r, hfr, hr⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨r', hrr', hr'⟩ := hstep (ht k hk) hr
      exact ⟨r', hfr.trans hrr', hr'⟩
  obtain ⟨r, hfr, hr⟩ := lift_at N (le_refl _)
  rw [ht1] at hr
  have he : Q 1 = hopfMap.comp g := ContinuousMap.ext fun x => h.apply_one x
  exact hfr.trans (lifts_homotopic_of_same_projection (hr.trans he))


private theorem homotopic_of_not_antipodal {X : Type} [TopologicalSpace X]
    {f g : C(X, S3)} (h : ∀ x, (g x).val ≠ -(f x).val) : f.Homotopic g := by
  let F : I × X → V := fun p => (1 - p.1.val) • (f p.2).val + p.1.val • (g p.2).val
  have hc : Continuous F :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
  have hn (p : I × X) : F p ≠ 0 :=
    interpolate_ne_zero (mem_sphere_zero_iff_norm.mp (f p.2).prop)
      (mem_sphere_zero_iff_norm.mp (g p.2).prop) (h p.2) p.1
  refine ⟨{ toFun := fun p => normalizePair (F p) (hn p)
            continuous_toFun := normalizePair_continuous hc hn
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change ‖(1 - (0 : ℝ)) • (f x).val + (0 : ℝ) • (g x).val‖⁻¹ • _ = (f x).val
    simp [F, mem_sphere_zero_iff_norm.mp (f x).prop]
  · intro x
    apply Subtype.ext
    change ‖(1 - (1 : ℝ)) • (f x).val + (1 : ℝ) • (g x).val‖⁻¹ • _ = (g x).val
    simp [F, mem_sphere_zero_iff_norm.mp (g x).prop]

private def polynomialSquare (p : V) : V := WithLp.toLp 2 (p.fst ^ 2, p.snd ^ 2)

private theorem polynomialSquare_ne_zero (p : S3) : polynomialSquare p.val ≠ 0 := by
  intro h
  have h₁ : p.val.fst ^ 2 = 0 := congrArg (WithLp.fst : V → ℂ) h
  have h₂ : p.val.snd ^ 2 = 0 := congrArg (WithLp.snd : V → ℂ) h
  have hp := sphere_sq p
  have hz₁ : p.val.fst = 0 := by
    by_contra hn
    exact pow_ne_zero 2 hn h₁
  have hz₂ : p.val.snd = 0 := by
    by_contra hn
    exact pow_ne_zero 2 hn h₂
  simp [hz₁, hz₂] at hp

private def normalizedSquare : C(S3, S3) := by
  have hp := (continuous_subtype_val : Continuous (Subtype.val : S3 → V))
  have h₁ := (WithLp.continuous_fst 2 ℂ ℂ).comp hp
  have h₂ := (WithLp.continuous_snd 2 ℂ ℂ).comp hp
  exact ⟨fun p => normalizePair (polynomialSquare p.val) (polynomialSquare_ne_zero p),
    normalizePair_continuous ((WithLp.prod_continuous_toLp 2 ℂ ℂ).comp
      ((h₁.pow 2).prodMk (h₂.pow 2))) polynomialSquare_ne_zero⟩

private theorem normalizedSquare_not_antipodal (p : S3) :
    (normalizedSquare p).val ≠ -(joinSquare p).val := by
  intro h
  have he (z : ℂ) (hz : z ≠ 0) :
      (↑‖polynomialSquare p.val‖⁻¹ : ℂ) * z ^ 2 ≠ -(z ^ 2 / (‖z‖ : ℂ)) := by
    intro hc
    have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [← neg_div, eq_div_iff hz'] at hc
    have hm : (↑(‖polynomialSquare p.val‖⁻¹ * ‖z‖) : ℂ) * z ^ 2 = (-1) * z ^ 2 := by
      rw [Complex.ofReal_mul, neg_one_mul]
      linear_combination hc
    have hh := mul_right_cancel₀ (pow_ne_zero 2 hz) hm
    have hh' : ‖polynomialSquare p.val‖⁻¹ * ‖z‖ = -1 := by exact_mod_cast hh
    linarith [show 0 ≤ ‖polynomialSquare p.val‖⁻¹ * ‖z‖ by positivity]
  by_cases h₁ : p.val.fst = 0
  · have h₂ : p.val.snd ≠ 0 := by
      intro h₂
      have hp := sphere_sq p
      simp [h₁, h₂] at hp
    apply he _ h₂
    exact congrArg (WithLp.snd : V → ℂ) h
  · apply he _ h₁
    exact congrArg (WithLp.fst : V → ℂ) h

private theorem joinSquare_homotopic_normalizedSquare : joinSquare.Homotopic normalizedSquare :=
  homotopic_of_not_antipodal normalizedSquare_not_antipodal

private theorem suspensionSquare_norm (p : W3) :
    ‖2 * p.val.fst ^ 2 - 1‖ ^ 2 + ‖(2 * p.val.fst) • p.val.snd‖ ^ 2 = 1 := by
  have hp := sphere_sq p
  simp only [Real.norm_eq_abs, sq_abs] at hp
  rw [Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination 4 * p.val.fst ^ 2 * hp

private def suspensionSquare : C(W3, W3) := by
  have h₁ := (WithLp.continuous_fst 2 ℝ W).comp
    (continuous_subtype_val : Continuous (Subtype.val : W3 → _))
  have h₂ := (WithLp.continuous_snd 2 ℝ W).comp
    (continuous_subtype_val : Continuous (Subtype.val : W3 → _))
  exact ⟨fun p => spherePair _ _ (suspensionSquare_norm p),
    continuous_spherePair ((continuous_const.mul (h₁.pow 2)).sub continuous_const)
      ((continuous_const.mul h₁).smul h₂) suspensionSquare_norm⟩

private theorem quaternionSquare_factors :
    Function.FactorsThrough (regroup.comp suspensionSquare) regroup :=
  fun p q h => congrArg (regroup.comp suspensionSquare) (regroup_injective h)

private def quaternionSquare : C(S3, S3) := by
  have hq : Topology.IsQuotientMap regroup :=
    .of_surjective_continuous regroup_surjective regroup.continuous
  exact hq.lift (regroup.comp suspensionSquare) quaternionSquare_factors

private theorem quaternionSquare_regroup (p : W3) :
    quaternionSquare (regroup p) = regroup (suspensionSquare p) := by
  unfold quaternionSquare
  exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
    (.of_surjective_continuous regroup_surjective regroup.continuous)
    (regroup.comp suspensionSquare) quaternionSquare_factors) p

private def imaginaryPart (p : V) : W := WithLp.toLp 2 (p.fst.im, p.snd)

private theorem imaginaryPart_neg (p : V) : imaginaryPart (-p) = -imaginaryPart p := rfl

private theorem imaginaryPart_regroup (p : W3) :
    imaginaryPart (regroup p).val = p.val.snd := rfl

private theorem quaternionSquare_not_antipodal (p : S3) :
    (quaternionSquare p).val ≠ -(doubleThree p).val := by
  obtain ⟨⟨x, t⟩, rfl⟩ := latitudeThree_surjective p
  rw [doubleThree_latitude]
  change (quaternionSquare (regroup (latitude (x, t)))).val ≠ -(doubledPolePath x t).val
  rw [quaternionSquare_regroup]
  intro h
  have hx : x.val ≠ 0 := by
    intro hz
    have hh := mem_sphere_zero_iff_norm.mp x.prop
    rw [hz, norm_zero] at hh
    norm_num at hh
  have hi := congrArg imaginaryPart h
  rw [imaginaryPart_neg, imaginaryPart_regroup] at hi
  change (2 * height t) • (radius t • x.val) = -imaginaryPart (doubledPolePath x t).val at hi
  unfold doubledPolePath at h hi
  rw [Path.trans_apply] at h hi
  split_ifs at h hi with ht
  · let u : I := ⟨2 * t.val, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.prop.1, ht⟩⟩
    have hu : imaginaryPart (polePath x u).val = radius u • x.val := rfl
    change (2 * height t) • (radius t • x.val) = -imaginaryPart (polePath x u).val at hi
    rw [hu, smul_smul, ← neg_smul] at hi
    have he := (smul_left_inj hx).1 hi
    have hh : 0 ≤ height t := by unfold height; linarith
    have hz : radius u = 0 := by nlinarith [radius_nonneg t, radius_nonneg u, mul_nonneg hh (radius_nonneg t)]
    have hreal := congrArg (fun p : V => p.fst.re) h
    change 2 * height t ^ 2 - 1 = -height u at hreal
    rcases (radius_eq_zero u).1 hz with h0 | h1
    · have ht0 : t = 0 := Subtype.ext (by
        have he' : 2 * t.val = 0 := congrArg Subtype.val h0
        change t.val = 0
        linarith only [he'])
      rw [ht0, h0] at hreal
      norm_num [height] at hreal
    · have htM : t.val = 1 / 2 := by
        have he' : 2 * t.val = 1 := congrArg Subtype.val h1
        linarith
      rw [h1] at hreal
      norm_num [height, htM] at hreal
  · let u : I := ⟨2 * t.val - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 ht).le, t.prop.2⟩⟩
    have hu : imaginaryPart (antipodalPath x u).val = -(radius u • x.val) := rfl
    change (2 * height t) • (radius t • x.val) = -imaginaryPart (antipodalPath x u).val at hi
    rw [hu, neg_neg, smul_smul] at hi
    have he := (smul_left_inj hx).1 hi
    have hh : height t ≤ 0 := by unfold height; linarith [not_le.1 ht]
    have hz : radius u = 0 := by nlinarith [radius_nonneg t, radius_nonneg u,
      mul_nonpos_of_nonpos_of_nonneg hh (radius_nonneg t)]
    have hreal := congrArg (fun p : V => p.fst.re) h
    change 2 * height t ^ 2 - 1 = -(-height u) at hreal
    rcases (radius_eq_zero u).1 hz with h0 | h1
    · have he' : 2 * t.val - 1 = 0 := congrArg Subtype.val h0
      linarith [not_le.1 ht]
    · have ht1 : t = 1 := Subtype.ext (by
        have he' : 2 * t.val - 1 = 1 := congrArg Subtype.val h1
        change t.val = 1
        linarith only [he'])
      rw [ht1, h1] at hreal
      norm_num [height] at hreal

private theorem doubleThree_homotopic_quaternionSquare : doubleThree.Homotopic quaternionSquare :=
  homotopic_of_not_antipodal quaternionSquare_not_antipodal


private def coords (p : V) : Cubical.V :=
  ![p.fst.re, p.fst.im, p.snd.re, p.snd.im]

private def pack (x : Cubical.V) : V :=
  WithLp.toLp 2 (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)

private theorem coords_pack (x : Cubical.V) : coords (pack x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem pack_coords (p : V) : pack (coords p) = p := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> apply Complex.ext <;> rfl

private theorem coords_smul (r : ℝ) (p : V) : coords (r • p) = r • coords p := by
  funext i
  rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
  · change (r • p.fst).re = r • p.fst.re
    exact Complex.smul_re _ _
  · change (r • p.fst).im = r • p.fst.im
    exact Complex.smul_im _ _
  · change (r • p.snd).re = r • p.snd.re
    exact Complex.smul_re _ _
  · change (r • p.snd).im = r • p.snd.im
    exact Complex.smul_im _ _

private theorem coords_neg (p : V) : coords (-p) = -coords p := by
  funext i
  fin_cases i <;> rfl

private theorem continuous_coords : Continuous coords := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp (WithLp.continuous_fst 2 ℂ ℂ)
  · exact Complex.continuous_im.comp (WithLp.continuous_fst 2 ℂ ℂ)
  · exact Complex.continuous_re.comp (WithLp.continuous_snd 2 ℂ ℂ)
  · exact Complex.continuous_im.comp (WithLp.continuous_snd 2 ℂ ℂ)

private theorem continuous_pack : Continuous pack := by
  have h (i j : Fin 4) : Continuous (fun x : Cubical.V => Complex.mk (x i) (x j)) := by
    have hi : Continuous (fun x : Cubical.V => x i) := continuous_apply i
    have hj : Continuous (fun x : Cubical.V => x j) := continuous_apply j
    convert (Complex.continuous_ofReal.comp hi).add
      ((Complex.continuous_ofReal.comp hj).mul (continuous_const (y := Complex.I))) using 1
    funext x
    apply Complex.ext <;> simp
  exact (WithLp.prod_continuous_toLp 2 ℂ ℂ).comp ((h 0 1).prodMk (h 2 3))

private theorem pack_ne_zero (x : Cubical.Cube) : pack x.val ≠ 0 := by
  intro h
  have h' := congrArg coords h
  rw [coords_pack] at h'
  have hx := mem_sphere_zero_iff_norm.mp x.prop
  have hz : coords 0 = 0 := by
    funext i
    rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
    · exact Complex.zero_re
    · exact Complex.zero_im
    · exact Complex.zero_re
    · exact Complex.zero_im
  rw [h', hz, norm_zero] at hx
  norm_num at hx

private def fromCube : C(Cubical.Cube, S3) :=
  ⟨fun x => normalizePair (pack x.val) (pack_ne_zero x),
    normalizePair_continuous (continuous_pack.comp continuous_subtype_val) pack_ne_zero⟩

private theorem coords_ne_zero (x : S3) : coords x.val ≠ 0 := by
  intro h
  have h' := congrArg pack h
  rw [pack_coords] at h'
  have hx := mem_sphere_zero_iff_norm.mp x.prop
  rw [h', show pack 0 = 0 from rfl, norm_zero] at hx
  norm_num at hx

private def toCube : C(S3, Cubical.Cube) := by
  have hc : Continuous (fun x : S3 => coords x.val) :=
    continuous_coords.comp continuous_subtype_val
  exact ⟨fun x => ⟨‖coords x.val‖⁻¹ • coords x.val,
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (coords_ne_zero x)))⟩,
    ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (coords_ne_zero x))).smul hc).subtype_mk _⟩

private theorem toCube_fromCube (x : Cubical.Cube) : toCube (fromCube x) = x := by
  apply Subtype.ext
  change ‖coords (‖pack x.val‖⁻¹ • pack x.val)‖⁻¹ •
    coords (‖pack x.val‖⁻¹ • pack x.val) = x.val
  rw [coords_smul, coords_pack, norm_smul, mem_sphere_zero_iff_norm.mp x.prop,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_smul,
    inv_mul_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (pack_ne_zero x))), one_smul]

private theorem coords_normalizedSquare (x : S3) :
    coords (normalizedSquare x).val =
      ‖polynomialSquare x.val‖⁻¹ • ![(coords x.val 0)^2 - (coords x.val 1)^2,
        2 * coords x.val 0 * coords x.val 1, (coords x.val 2)^2 - (coords x.val 3)^2,
        2 * coords x.val 2 * coords x.val 3] := by
  change coords (‖polynomialSquare x.val‖⁻¹ • polynomialSquare x.val) = _
  rw [coords_smul]
  congr 1
  funext i
  fin_cases i <;> simp [coords, polynomialSquare, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem coords_quaternionSquare (x : S3) :
    coords (quaternionSquare x).val =
      ![2 * (coords x.val 0)^2 - 1, 2 * coords x.val 0 * coords x.val 1,
        2 * coords x.val 0 * coords x.val 2, 2 * coords x.val 0 * coords x.val 3] := by
  obtain ⟨y,rfl⟩ := regroup_surjective x
  rw [quaternionSquare_regroup]
  funext i
  rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change ((2 * y.val.fst) • y.val.snd.snd).re = (2 * y.val.fst) * y.val.snd.snd.re
    exact Complex.smul_re _ _
  · change ((2 * y.val.fst) • y.val.snd.snd).im = (2 * y.val.fst) * y.val.snd.snd.im
    exact Complex.smul_im _ _

private theorem coords_fromCube (x : Cubical.Cube) :
    coords (fromCube x).val = ‖pack x.val‖⁻¹ • x.val := by
  change coords (‖pack x.val‖⁻¹ • pack x.val) = _
  rw [coords_smul, coords_pack]

private theorem clip_mul_pos {a : ℝ} (ha : a ≠ 0) : 0 < Cubical.clip a * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [← neg_mul_neg]
    exact mul_pos (neg_pos.mpr (max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))))
      (neg_pos.mpr h)
  · exact mul_pos ((lt_min (by norm_num) (by linarith)).trans_le (le_max_right _ _)) h

private theorem imag_sign {a b s r t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) :
    s * (Cubical.clip a * b) ≠ -(t * (2 * (r*a) * (r*b))) := by
  intro he
  have h : s * (Cubical.clip a * a) * b^2 = -(2*t*r^2*a^2*b^2) := by
    linear_combination (a*b) * he
  have hl : 0 < s * (Cubical.clip a * a) * b^2 :=
    mul_pos (mul_pos hs (clip_mul_pos ha)) (sq_pos_of_ne_zero hb)
  have hg : 0 < 2*t*r^2*a^2*b^2 := by positivity
  linarith

private theorem pair_sign {a b s r t : ℝ} (h : |a| = 1 ∨ |b| = 1)
    (hs : 0 < s) (hr : 0 < r) (ht : 0 < t)
    (hre : s * Cubical.tent a = -(t * ((r*a)^2 - (r*b)^2)))
    (him : s * (Cubical.clip a * b) = -(t * (2 * (r*a) * (r*b)))) : False := by
  by_cases ha : a = 0
  · subst a
    have hT : Cubical.tent 0 = -1 := Cubical.tent_low (by norm_num)
    rw [hT, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hre
    nlinarith only [hre, hs, mul_nonneg ht.le (sq_nonneg (r*b))]
  by_cases hb : b = 0
  · subst b
    have hT : Cubical.tent a = 1 := Cubical.tent_top (h.resolve_right (by norm_num))
    rw [hT, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hre
    nlinarith only [hre, hs, mul_nonneg ht.le (sq_nonneg (r*a))]
  exact imag_sign ha hb hs hr ht him


private theorem abs_clip_eq_one {x : ℝ} (h : 1/2 ≤ |x|) : |Cubical.clip x| = 1 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h
    rw [Cubical.clip_pos h, abs_one]
  · rw [abs_of_neg (lt_of_not_ge hx)] at h
    rw [Cubical.clip_neg (by linarith), abs_neg, abs_one]

private theorem cube_mem_of (x : Cubical.V) (h : ∀ i, |x i| ≤ 1)
    (hi : ∃ i, |x i| = 1) : x ∈ Metric.sphere (0 : Cubical.V) 1 := by
  obtain ⟨i, hi⟩ := hi
  apply mem_sphere_zero_iff_norm.mpr
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_) ?_
  · simpa only [Real.norm_eq_abs] using h
  · simpa only [Real.norm_eq_abs, hi] using norm_le_pi_norm x i

private theorem clip_mul_bound (a : ℝ) {b : ℝ} (hb : |b| ≤ 1) :
    |Cubical.clip a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (Cubical.clip_mem a) (abs_nonneg b) hb

private theorem side_pair {a b : ℝ} (h : |a| = 1 ∨ |b| = 1) :
    |Cubical.tent a| = 1 ∨ |Cubical.clip a * b| = 1 := by
  rcases h with h | h
  · left
    rw [Cubical.tent_top h, abs_one]
  · rcases le_or_gt |a| (1/2) with h' | h'
    · left
      rw [Cubical.tent_low h', abs_neg, abs_one]
    · right
      rw [abs_mul, abs_clip_eq_one h'.le, h, one_mul]

private theorem cube_join_mem (x : Cubical.Cube) :
    Cubical.joinModel x.val ∈ Metric.sphere (0 : Cubical.V) 1 := by
  apply cube_mem_of
  · intro i
    rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
    · exact Cubical.tent_range (Cubical.cube_bound x 0)
    · exact clip_mul_bound _ (Cubical.cube_bound x 1)
    · exact Cubical.tent_range (Cubical.cube_bound x 2)
    · exact clip_mul_bound _ (Cubical.cube_bound x 3)
  · obtain ⟨i, hi⟩ := Cubical.cube_has_side x
    have pair₁ (h : |x.val 0| = 1 ∨ |x.val 1| = 1) :
        ∃ i, |Cubical.joinModel x.val i| = 1 :=
      (side_pair h).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    have pair₂ (h : |x.val 2| = 1 ∨ |x.val 3| = 1) :
        ∃ i, |Cubical.joinModel x.val i| = 1 :=
      (side_pair h).elim (fun h => ⟨2,h⟩) (fun h => ⟨3,h⟩)
    rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
    · exact pair₁ (Or.inl hi)
    · exact pair₁ (Or.inr hi)
    · exact pair₂ (Or.inl hi)
    · exact pair₂ (Or.inr hi)

private theorem cube_double_mem (x : Cubical.Cube) :
    Cubical.doubleModel x.val ∈ Metric.sphere (0 : Cubical.V) 1 := by
  apply cube_mem_of
  · intro i
    rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
    · exact Cubical.tent_range (Cubical.cube_bound x 0)
    · exact clip_mul_bound _ (Cubical.cube_bound x 1)
    · exact clip_mul_bound _ (Cubical.cube_bound x 2)
    · exact clip_mul_bound _ (Cubical.cube_bound x 3)
  · obtain ⟨i, hi⟩ := Cubical.cube_has_side x
    rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨0, (side_pair (b := x.val 1) (Or.inl hi)).elim id (fun _ => by
        change |Cubical.tent (x.val 0)| = 1
        rw [Cubical.tent_top hi, abs_one])⟩
    · exact (side_pair (a := x.val 0) (Or.inr hi)).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    · exact (side_pair (a := x.val 0) (Or.inr hi)).elim (fun h => ⟨0,h⟩) (fun h => ⟨2,h⟩)
    · exact (side_pair (a := x.val 0) (Or.inr hi)).elim (fun h => ⟨0,h⟩) (fun h => ⟨3,h⟩)

private theorem continuous_tent : Continuous Cubical.tent := by
  unfold Cubical.tent
  fun_prop

private theorem continuous_clip : Continuous Cubical.clip := by
  unfold Cubical.clip
  fun_prop

private def cubeJoin : C(Cubical.Cube, Cubical.Cube) := by
  have hx (i : Fin 4) : Continuous (fun x : Cubical.Cube => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  refine ⟨fun x => ⟨Cubical.joinModel x.val, cube_join_mem x⟩, Continuous.subtype_mk ?_ _⟩
  apply continuous_pi
  intro i
  rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
  · exact continuous_tent.comp (hx 0)
  · exact (continuous_clip.comp (hx 0)).mul (hx 1)
  · exact continuous_tent.comp (hx 2)
  · exact (continuous_clip.comp (hx 2)).mul (hx 3)

private def cubeDouble : C(Cubical.Cube, Cubical.Cube) := by
  have hx (i : Fin 4) : Continuous (fun x : Cubical.Cube => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  refine ⟨fun x => ⟨Cubical.doubleModel x.val, cube_double_mem x⟩, Continuous.subtype_mk ?_ _⟩
  apply continuous_pi
  intro i
  rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
  · exact continuous_tent.comp (hx 0)
  · exact (continuous_clip.comp (hx 0)).mul (hx 1)
  · exact (continuous_clip.comp (hx 0)).mul (hx 2)
  · exact (continuous_clip.comp (hx 0)).mul (hx 3)

private theorem norm_square_compare :
    (normalizedSquare.comp fromCube).Homotopic (fromCube.comp cubeJoin) := by
  apply homotopic_of_not_antipodal
  intro x h
  change (fromCube (cubeJoin x)).val = -(normalizedSquare (fromCube x)).val at h
  let r := ‖pack x.val‖⁻¹
  let s := ‖pack (cubeJoin x).val‖⁻¹
  let t := ‖polynomialSquare (fromCube x).val‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (pack_ne_zero x))
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr (pack_ne_zero (cubeJoin x)))
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr (polynomialSquare_ne_zero (fromCube x)))
  have hh := congrArg coords h
  rw [coords_neg, coords_fromCube, coords_normalizedSquare, coords_fromCube] at hh
  have left (h : |x.val 0| = 1 ∨ |x.val 1| = 1) : False :=
    pair_sign h hs hr ht (congrFun hh 0) (congrFun hh 1)
  have right (h : |x.val 2| = 1 ∨ |x.val 3| = 1) : False :=
    pair_sign h hs hr ht (congrFun hh 2) (congrFun hh 3)
  obtain ⟨i, hi⟩ := Cubical.cube_has_side x
  rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
  · exact left (Or.inl hi)
  · exact left (Or.inr hi)
  · exact right (Or.inl hi)
  · exact right (Or.inr hi)

private theorem coords_sq_sum (x : S3) :
    (coords x.val 0)^2 + (coords x.val 1)^2 +
      (coords x.val 2)^2 + (coords x.val 3)^2 = 1 := by
  have h := sphere_sq x
  rw [Complex.sq_norm, Complex.sq_norm] at h
  simp only [Complex.normSq_apply] at h
  change x.val.fst.re^2 + x.val.fst.im^2 + x.val.snd.re^2 + x.val.snd.im^2 = 1
  linear_combination h

set_option maxHeartbeats 500000 in
private theorem quat_square_compare :
    (quaternionSquare.comp fromCube).Homotopic (fromCube.comp cubeDouble) := by
  apply homotopic_of_not_antipodal
  intro x h
  change (fromCube (cubeDouble x)).val = -(quaternionSquare (fromCube x)).val at h
  let r := ‖pack x.val‖⁻¹
  let s := ‖pack (cubeDouble x).val‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (pack_ne_zero x))
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr (pack_ne_zero (cubeDouble x)))
  have hh := congrArg coords h
  rw [coords_neg, coords_fromCube, coords_quaternionSquare, coords_fromCube] at hh
  have hre : s * Cubical.tent (x.val 0) = -(2 * (r*x.val 0)^2 - 1) := congrFun hh 0
  by_cases ha : x.val 0 = 0
  · rw [ha, Cubical.tent_low (by norm_num : |(0:ℝ)| ≤ 1/2), mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at hre
    linarith
  have halt {b : ℝ} (he : s * (Cubical.clip (x.val 0) * b) =
      -(2 * (r*x.val 0) * (r*b))) : b = 0 := by
    by_contra hb
    exact imag_sign ha hb hs hr zero_lt_one (by simpa only [one_mul] using he)
  have h1 : x.val 1 = 0 := halt (congrFun hh 1)
  have h2 : x.val 2 = 0 := halt (congrFun hh 2)
  have h3 : x.val 3 = 0 := halt (congrFun hh 3)
  have hsq := coords_sq_sum (fromCube x)
  rw [coords_fromCube] at hsq
  change (r*x.val 0)^2 + (r*x.val 1)^2 + (r*x.val 2)^2 + (r*x.val 3)^2 = 1 at hsq
  simp only [h1, h2, h3, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hsq
  obtain ⟨i, hi⟩ := Cubical.cube_has_side x
  have ht : |x.val 0| = 1 := by
    rcases Cubical.fin4_cases i with rfl | rfl | rfl | rfl
    · exact hi
    · simp [h1] at hi
    · simp [h2] at hi
    · simp [h3] at hi
  rw [Cubical.tent_top ht, hsq, mul_one] at hre
  linarith


-- Transfer both endpoint maps to the cube boundary and compare the grid sums.
private theorem sphere_degree_obstruction :
    ¬ joinSquare.Homotopic doubleThree := by
  intro h
  have hsq : normalizedSquare.Homotopic quaternionSquare :=
    joinSquare_homotopic_normalizedSquare.symm.trans
      (h.trans doubleThree_homotopic_quaternionSquare)
  have h' : (fromCube.comp cubeJoin).Homotopic (fromCube.comp cubeDouble) :=
    norm_square_compare.symm.trans
      ((hsq.comp (.refl fromCube)).trans quat_square_compare)
  have hl (f : C(Cubical.Cube, Cubical.Cube)) : toCube.comp (fromCube.comp f) = f :=
    ContinuousMap.ext fun x => toCube_fromCube (f x)
  have h'' := (ContinuousMap.Homotopic.refl toCube).comp h'
  rw [hl cubeJoin, hl cubeDouble] at h''
  obtain ⟨H⟩ := h''
  exact Cubical.obstruction H.toContinuousMap
    (fun x => congrArg Subtype.val (H.apply_zero x))
    (fun x => congrArg Subtype.val (H.apply_one x))

private theorem hopf_obstruction :
    ¬ (hopfMap.comp joinSquare).Homotopic (hopfMap.comp doubleThree) :=
  fun ⟨h⟩ => sphere_degree_obstruction (hopf_homotopy_lifts h)

end Hopf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437839.main) := by
  intro h
  exact Hopf.hopf_obstruction (Hopf.concrete_homotopy
    (h 1 2 (by decide) Degree.sphereSquare Degree.sphereSquare_base
      Degree.sphereSquare_degree))
