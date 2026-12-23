import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

/-!
# The four-terminal Steiner ratio

Known theorem of H. O. Pollak, Some remarks on the Steiner problem (1978),
https://doi.org/10.1016/0097-3165(78)90058-4. See also Du, Yao and Hwang,
A short proof of a result of Pollak on Steiner minimal trees (1982),
https://doi.org/10.1016/0097-3165(82)90056-5.

The graph argument is at the end. First we prove the metric inequality for
two junctions X,Y. Minimizing their cost either collapses a branch or forces
unit directions meeting at 120 degrees. In the latter case we use the frame
u,v with A = X - a u, B = X - b v, Y = X + t(u+v), C = Y + c v, D = Y + d u.
The five nonnegative lengths are independent variables.
-/
namespace Pollak
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def N (u v : E) (x y : ℝ) := Real.sqrt 3 * ‖x • u + y • v‖

variable {u v : E}

lemma Nadd (u v : E) (x y z w : ℝ) :
    N u v (x + z) (y + w) ≤ N u v x y + N u v z w := by
  unfold N
  rw [add_smul, add_smul, add_add_add_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

def Frame (u v : E) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = -1/2

lemma ray (h : Frame u v) (p q k : ℝ) (hk : 0 ≤ k)
    (hs : 3 * (p^2 - p*q + q^2) ≤ k^2) :
    N u v p q ≤ k := by
  rcases h with ⟨hu,hv,h⟩
  unfold N
  apply le_of_sq_le_sq _ hk
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,hu,hv,h]
  simp only [mul_one, Real.norm_eq_abs, sq_abs]
  linarith

/-- Bounds on √3 times the six distances in order AB, CD, AC, BD, AD, BC.
They add by the triangle inequality and scale by nonnegative scalars. -/
def Cap (u v : E) (a b c d t i j k l m n : ℝ) : Prop :=
  N u v a (-b) ≤ i ∧ N u v d (-c) ≤ j ∧ N u v (a+t) (c+t) ≤ k ∧
  N u v (d+t) (b+t) ≤ l ∧ N u v (a+d+t) t ≤ m ∧ N u v t (b+c+t) ≤ n

variable {a b c d t i j k l m n a' b' c' d' t' i' j' k' l' m' n' : ℝ}

lemma Cap.add (h : Cap u v a b c d t i j k l m n)
    (h' : Cap u v a' b' c' d' t' i' j' k' l' m' n') :
    Cap u v (a+a') (b+b') (c+c') (d+d') (t+t')
      (i+i') (j+j') (k+k') (l+l') (m+m') (n+n') := by
  obtain ⟨hi,hj,hk,hl,hm,hn⟩ := h
  obtain ⟨hi',hj',hk',hl',hm',hn'⟩ := h'
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [neg_add]
    exact (Nadd u v _ _ _ _).trans (add_le_add hi hi')
  · rw [neg_add]
    exact (Nadd u v _ _ _ _).trans (add_le_add hj hj')
  · rw [add_add_add_comm a a' t t', add_add_add_comm c c' t t']
    exact (Nadd u v _ _ _ _).trans (add_le_add hk hk')
  · rw [add_add_add_comm d d' t t', add_add_add_comm b b' t t']
    exact (Nadd u v _ _ _ _).trans (add_le_add hl hl')
  · rw [add_add_add_comm a a' d d', add_add_add_comm (a+d) (a'+d') t t']
    exact (Nadd u v _ _ _ _).trans (add_le_add hm hm')
  · rw [add_add_add_comm b b' c c', add_add_add_comm (b+c) (b'+c') t t']
    exact (Nadd u v _ _ _ _).trans (add_le_add hn hn')

lemma Nscale (u v : E) (x y s : ℝ) (hs : 0 ≤ s) :
    N u v (s*x) (s*y) = s * N u v x y := by
  unfold N
  rw [mul_smul,mul_smul,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  ring

lemma Cap.scale (h : Cap u v a b c d t i j k l m n) {s : ℝ} (hs : 0 ≤ s) :
    Cap u v (s*a) (s*b) (s*c) (s*d) (s*t) (s*i) (s*j) (s*k) (s*l) (s*m) (s*n) := by
  obtain ⟨hi,hj,hk,hl,hm,hn⟩ := h
  unfold Cap
  simp only [← mul_neg, ← mul_add, Nscale _ _ _ _ _ hs]
  exact ⟨mul_le_mul_of_nonneg_left hi hs, mul_le_mul_of_nonneg_left hj hs,
    mul_le_mul_of_nonneg_left hk hs, mul_le_mul_of_nonneg_left hl hs,
    mul_le_mul_of_nonneg_left hm hs, mul_le_mul_of_nonneg_left hn hs⟩

/-- All sixteen labelled trees exceed the proposed bound. -/
def Bad (u v : E) (a b c d t : ℝ) : Prop :=
  2*(a+b+c+d+t) < N u v a (-b) + N u v d (-c) + N u v (a+t) (c+t) ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v d (-c) + N u v (d+t) (b+t) ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v d (-c) + N u v (a+d+t) t ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v d (-c) + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v (a+t) (c+t) + N u v (d+t) (b+t) ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v (a+t) (c+t) + N u v (a+d+t) t ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v (d+t) (b+t) + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v a (-b) + N u v (a+d+t) t + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v d (-c) + N u v (a+t) (c+t) + N u v (d+t) (b+t) ∧
  2*(a+b+c+d+t) < N u v d (-c) + N u v (a+t) (c+t) + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v d (-c) + N u v (d+t) (b+t) + N u v (a+d+t) t ∧
  2*(a+b+c+d+t) < N u v d (-c) + N u v (a+d+t) t + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v (a+t) (c+t) + N u v (d+t) (b+t) + N u v (a+d+t) t ∧
  2*(a+b+c+d+t) < N u v (a+t) (c+t) + N u v (d+t) (b+t) + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v (a+t) (c+t) + N u v (a+d+t) t + N u v t (b+c+t) ∧
  2*(a+b+c+d+t) < N u v (d+t) (b+t) + N u v (a+d+t) t + N u v t (b+c+t)

lemma Cap.transfer (h : Cap u v a b c d t i j k l m n)
    (hb : Bad u v a' b' c' d' t') (ha : a = a') (hb' : b = b')
    (hc : c = c') (hd : d = d') (ht : t = t') :
    2*(a+b+c+d+t) < i + j + k ∧
    2*(a+b+c+d+t) < i + j + l ∧
    2*(a+b+c+d+t) < i + j + m ∧
    2*(a+b+c+d+t) < i + j + n ∧
    2*(a+b+c+d+t) < i + k + l ∧
    2*(a+b+c+d+t) < i + k + m ∧
    2*(a+b+c+d+t) < i + l + n ∧
    2*(a+b+c+d+t) < i + m + n ∧
    2*(a+b+c+d+t) < j + k + l ∧
    2*(a+b+c+d+t) < j + k + n ∧
    2*(a+b+c+d+t) < j + l + m ∧
    2*(a+b+c+d+t) < j + m + n ∧
    2*(a+b+c+d+t) < k + l + m ∧
    2*(a+b+c+d+t) < k + l + n ∧
    2*(a+b+c+d+t) < k + m + n ∧
    2*(a+b+c+d+t) < l + m + n := by
  subst_vars
  obtain ⟨hi,hj,hk,hl,hm,hn⟩ := h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15⟩ := hb
  exact ⟨e0.trans_le (add_le_add (add_le_add hi hj) hk),
    e1.trans_le (add_le_add (add_le_add hi hj) hl),
    e2.trans_le (add_le_add (add_le_add hi hj) hm),
    e3.trans_le (add_le_add (add_le_add hi hj) hn),
    e4.trans_le (add_le_add (add_le_add hi hk) hl),
    e5.trans_le (add_le_add (add_le_add hi hk) hm),
    e6.trans_le (add_le_add (add_le_add hi hl) hn),
    e7.trans_le (add_le_add (add_le_add hi hm) hn),
    e8.trans_le (add_le_add (add_le_add hj hk) hl),
    e9.trans_le (add_le_add (add_le_add hj hk) hn),
    e10.trans_le (add_le_add (add_le_add hj hl) hm),
    e11.trans_le (add_le_add (add_le_add hj hm) hn),
    e12.trans_le (add_le_add (add_le_add hk hl) hm),
    e13.trans_le (add_le_add (add_le_add hk hl) hn),
    e14.trans_le (add_le_add (add_le_add hk hm) hn),
    e15.trans_le (add_le_add (add_le_add hl hm) hn)⟩

/- The five digits name a ray (a,b,c,d,t). Each constant is checked by
squaring. Search suggested these rational bounds and the case divisions.
In each order lemma, start with successive differences of the sorted
outer lengths and t. Comparing two coefficients splits a cone by adding
their rays. Each leaf expresses the input as a nonnegative combination of
five rays. A few of the sixteen strict inequalities then contradict their
upper bounds by linear arithmetic. -/
lemma cap10000 (h : Frame u v) : Cap u v 1 0 0 0 0 (1733/1000) 0 (1733/1000) 0 (1733/1000) 0 := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11001 (h : Frame u v) : Cap u v 1 1 0 0 1 3 0 3 3 3 3 := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11101 (h : Frame u v) : Cap u v 1 1 1 0 1 3 (1733/1000) (3465/1000) 3 3 (4583/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11110 (h : Frame u v) : Cap u v 1 1 1 1 0 3 3 (1733/1000) (1733/1000) (3465/1000) (3465/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap00001 (h : Frame u v) : Cap u v 0 0 0 0 1 0 0 (1733/1000) (1733/1000) (1733/1000) (1733/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11100 (h : Frame u v) : Cap u v 1 1 1 0 0 3 (1733/1000) (1733/1000) (1733/1000) (1733/1000) (3465/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11000 (h : Frame u v) : Cap u v 1 1 0 0 0 3 0 (1733/1000) (1733/1000) (1733/1000) (1733/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

set_option maxHeartbeats 2000000 in
lemma order_bcd (h : Frame u v) (ha : 0 ≤ d) (h1 : d ≤ c)
    (h2 : c ≤ b) (h3 : b ≤ a) (ht : 0 ≤ t) (bad : Bad u v a b c d t) : False := by
  rcases le_total (b-c) t with p0 | p0
  · rcases le_total (c-d) (t - (b-c)) with p1 | p1
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11001 h).scale (show 0 ≤ (b-c) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11101 h).scale (show 0 ≤ (c-d) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ d by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap00001 h).scale (show 0 ≤ ((t - (b-c)) - (c-d)) by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨e0,e1,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e0,e1]
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11001 h).scale (show 0 ≤ (b-c) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11100 h).scale (show 0 ≤ ((c-d) - (t - (b-c))) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ d by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11101 h).scale (show 0 ≤ (t - (b-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨_,_,e2,_,_,_,_,_,e8,_,e10,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e2,e8,e10]
  · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11000 h).scale (show 0 ≤ ((b-c) - t) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11100 h).scale (show 0 ≤ (c-d) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11110 h).scale (show 0 ≤ d by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11001 h).scale (show 0 ≤ t by linarith only [ha,h1,h2,h3,ht,p0])))
    obtain ⟨_,_,e2,_,_,_,_,_,e8,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
    linarith only [ha,h1,h2,h3,ht,p0,e2,e8]

lemma cap22121 (h : Frame u v) : Cap u v 2 2 1 2 1 6 (4583/1000) (4583/1000) (5197/1000) (7938/1000) (6245/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11011 (h : Frame u v) : Cap u v 1 1 0 1 1 3 (1733/1000) 3 (3465/1000) (4583/1000) 3 := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11010 (h : Frame u v) : Cap u v 1 1 0 1 0 3 (1733/1000) (1733/1000) (1733/1000) (3465/1000) (1733/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

set_option maxHeartbeats 2000000 in
lemma order_bdc (h : Frame u v) (ha : 0 ≤ c) (h1 : c ≤ d)
    (h2 : d ≤ b) (h3 : b ≤ a) (ht : 0 ≤ t) (bad : Bad u v a b c d t) : False := by
  rcases le_total (b-d) t with p0 | p0
  · rcases le_total (d-c) (t - (b-d)) with p1 | p1
    · rcases le_total (d-c) c with p2 | p2
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11001 h).scale (show 0 ≤ (b-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap22121 h).scale (show 0 ≤ (d-c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11110 h).scale (show 0 ≤ (c - (d-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap00001 h).scale (show 0 ≤ ((t - (b-d)) - (d-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1]
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11001 h).scale (show 0 ≤ (b-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11011 h).scale (show 0 ≤ ((d-c) - c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap22121 h).scale (show 0 ≤ c by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap00001 h).scale (show 0 ≤ ((t - (b-d)) - (d-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,e3,_,_,_,_,_,e9,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1,e3,e9]
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11001 h).scale (show 0 ≤ (b-d) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11010 h).scale (show 0 ≤ ((d-c) - (t - (b-d))) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ c by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11011 h).scale (show 0 ≤ (t - (b-d)) by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨e0,_,_,e3,_,_,_,_,e8,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e0,e3,e8]
  · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-b) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11000 h).scale (show 0 ≤ ((b-d) - t) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11010 h).scale (show 0 ≤ (d-c) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11110 h).scale (show 0 ≤ c by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11001 h).scale (show 0 ≤ t by linarith only [ha,h1,h2,h3,ht,p0])))
    obtain ⟨_,_,e2,_,_,_,_,_,e8,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
    linarith only [ha,h1,h2,h3,ht,p0,e2,e8]

lemma cap10100 (h : Frame u v) : Cap u v 1 0 1 0 0 (1733/1000) (1733/1000) (1733/1000) 0 (1733/1000) (1733/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

set_option maxHeartbeats 2000000 in
lemma order_cbd (h : Frame u v) (ha : 0 ≤ d) (h1 : d ≤ b)
    (h2 : b ≤ c) (h3 : c ≤ a) (ht : 0 ≤ t) (bad : Bad u v a b c d t) : False := by
  rcases le_total (b-d) t with p0 | p0
  · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-c) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10100 h).scale (show 0 ≤ (c-b) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11101 h).scale (show 0 ≤ (b-d) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11110 h).scale (show 0 ≤ d by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap00001 h).scale (show 0 ≤ (t - (b-d)) by linarith only [ha,h1,h2,h3,ht,p0])))
    obtain ⟨_,e1,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
    linarith only [ha,h1,h2,h3,ht,p0,e1]
  · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-c) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10100 h).scale (show 0 ≤ (c-b) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11100 h).scale (show 0 ≤ ((b-d) - t) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11110 h).scale (show 0 ≤ d by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11101 h).scale (show 0 ≤ t by linarith only [ha,h1,h2,h3,ht,p0])))
    obtain ⟨_,e1,_,_,_,_,_,_,e8,_,e10,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
    linarith only [ha,h1,h2,h3,ht,p0,e1,e8,e10]

lemma cap10111 (h : Frame u v) : Cap u v 1 0 1 1 1 (1733/1000) 3 (3465/1000) 3 (4583/1000) 3 := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap10110 (h : Frame u v) : Cap u v 1 0 1 1 0 (1733/1000) 3 (1733/1000) (1733/1000) (3465/1000) (1733/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

set_option maxHeartbeats 2000000 in
lemma order_cdb (h : Frame u v) (ha : 0 ≤ b) (h1 : b ≤ d)
    (h2 : d ≤ c) (h3 : c ≤ a) (ht : 0 ≤ t) (bad : Bad u v a b c d t) : False := by
  rcases le_total (d-b) t with p0 | p0
  · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-c) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10100 h).scale (show 0 ≤ (c-d) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10111 h).scale (show 0 ≤ (d-b) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11110 h).scale (show 0 ≤ b by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap00001 h).scale (show 0 ≤ (t - (d-b)) by linarith only [ha,h1,h2,h3,ht,p0])))
    obtain ⟨_,e1,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
    linarith only [ha,h1,h2,h3,ht,p0,e1]
  · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-c) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10100 h).scale (show 0 ≤ (c-d) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10110 h).scale (show 0 ≤ ((d-b) - t) by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap11110 h).scale (show 0 ≤ b by linarith only [ha,h1,h2,h3,ht,p0]))).add
        ((cap10111 h).scale (show 0 ≤ t by linarith only [ha,h1,h2,h3,ht,p0])))
    obtain ⟨_,e1,_,_,e4,_,e6,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
    linarith only [ha,h1,h2,h3,ht,p0,e1,e4,e6]

lemma cap21121 (h : Frame u v) : Cap u v 2 1 1 2 1 (4583/1000) (4583/1000) (4583/1000) (4583/1000) (7938/1000) (4583/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap11111 (h : Frame u v) : Cap u v 1 1 1 1 1 3 3 (3465/1000) (3465/1000) (4583/1000) (4583/1000) := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

lemma cap10010 (h : Frame u v) : Cap u v 1 0 0 1 0 (1733/1000) (1733/1000) (1733/1000) (1733/1000) (3465/1000) 0 := by
  unfold Cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ray h <;> norm_num

set_option maxHeartbeats 2000000 in
lemma order_dbc (h : Frame u v) (ha : 0 ≤ c) (h1 : c ≤ b)
    (h2 : b ≤ d) (h3 : d ≤ a) (ht : 0 ≤ t) (bad : Bad u v a b c d t) : False := by
  rcases le_total c t with p0 | p0
  · rcases le_total (b-c) (t - c) with p1 | p1
    · rcases le_total (d-b) c with p2 | p2
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ (d-b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11011 h).scale (show 0 ≤ (b-c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11111 h).scale (show 0 ≤ (c - (d-b)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap00001 h).scale (show 0 ≤ ((t - c) - (b-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,e3,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1,e3]
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10010 h).scale (show 0 ≤ ((d-b) - c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11011 h).scale (show 0 ≤ (b-c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ c by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap00001 h).scale (show 0 ≤ ((t - c) - (b-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,e3,e4,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1,e3,e4]
    · rcases le_total (d-b) c with p2 | p2
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ (d-b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11010 h).scale (show 0 ≤ ((b-c) - (t - c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11111 h).scale (show 0 ≤ (c - (d-b)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11011 h).scale (show 0 ≤ (t - c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,e3,_,_,_,_,e8,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1,e3,e8]
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10010 h).scale (show 0 ≤ ((d-b) - c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11010 h).scale (show 0 ≤ ((b-c) - (t - c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ c by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11011 h).scale (show 0 ≤ (t - c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,_,_,e3,_,_,_,_,_,e9,_,_,_,e13,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e3,e9,e13]
  · rcases le_total (d-b) t with p1 | p1
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap21121 h).scale (show 0 ≤ (d-b) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11010 h).scale (show 0 ≤ (b-c) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ (c - t) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11111 h).scale (show 0 ≤ (t - (d-b)) by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨e0,e1,_,_,_,_,_,_,e8,_,_,_,_,e13,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e0,e1,e8,e13]
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap10010 h).scale (show 0 ≤ ((d-b) - t) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11010 h).scale (show 0 ≤ (b-c) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ (c - t) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap21121 h).scale (show 0 ≤ t by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨e0,_,_,_,_,_,_,_,_,_,_,_,_,e13,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e0,e13]

set_option maxHeartbeats 2000000 in
lemma order_dcb (h : Frame u v) (ha : 0 ≤ b) (h1 : b ≤ c)
    (h2 : c ≤ d) (h3 : d ≤ a) (ht : 0 ≤ t) (bad : Bad u v a b c d t) : False := by
  rcases le_total b t with p0 | p0
  · rcases le_total (c-b) (t - b) with p1 | p1
    · rcases le_total (d-c) b with p2 | p2
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ (d-c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10111 h).scale (show 0 ≤ (c-b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11111 h).scale (show 0 ≤ (b - (d-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap00001 h).scale (show 0 ≤ ((t - b) - (c-b)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1]
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10010 h).scale (show 0 ≤ ((d-c) - b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10111 h).scale (show 0 ≤ (c-b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ b by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap00001 h).scale (show 0 ≤ ((t - b) - (c-b)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,e1,_,e3,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e1,e3]
    · rcases le_total (d-c) b with p2 | p2
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ (d-c) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10110 h).scale (show 0 ≤ ((c-b) - (t - b)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap11111 h).scale (show 0 ≤ (b - (d-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10111 h).scale (show 0 ≤ (t - b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨_,e1,_,_,e4,_,e6,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e1,e4,e6]
      · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10010 h).scale (show 0 ≤ ((d-c) - b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10110 h).scale (show 0 ≤ ((c-b) - (t - b)) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap21121 h).scale (show 0 ≤ b by linarith only [ha,h1,h2,h3,ht,p0,p1,p2]))).add
            ((cap10111 h).scale (show 0 ≤ (t - b) by linarith only [ha,h1,h2,h3,ht,p0,p1,p2])))
        obtain ⟨e0,_,_,e3,_,_,e6,_,_,_,_,_,_,e13,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
        linarith only [ha,h1,h2,h3,ht,p0,p1,p2,e0,e3,e6,e13]
  · rcases le_total (d-c) t with p1 | p1
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap21121 h).scale (show 0 ≤ (d-c) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap10110 h).scale (show 0 ≤ (c-b) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ (b - t) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11111 h).scale (show 0 ≤ (t - (d-c)) by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨_,e1,_,_,e4,_,e6,_,_,_,_,_,_,_,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e1,e4,e6]
    · have hh := (((((((cap10000 h).scale (show 0 ≤ (a-d) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap10010 h).scale (show 0 ≤ ((d-c) - t) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap10110 h).scale (show 0 ≤ (c-b) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap11110 h).scale (show 0 ≤ (b - t) by linarith only [ha,h1,h2,h3,ht,p0,p1]))).add
          ((cap21121 h).scale (show 0 ≤ t by linarith only [ha,h1,h2,h3,ht,p0,p1])))
      obtain ⟨e0,_,_,_,_,_,_,_,_,_,_,_,_,e13,_,_⟩ := hh.transfer bad (by ring) (by ring) (by ring) (by ring) (by ring)
      linarith only [ha,h1,h2,h3,ht,p0,p1,e0,e13]

def Fails (P : Finset E) (L : ℝ) : Prop :=
  ∀ A B C D : E, ({A,B,C,D} : Finset E) = P →
    2*L < Real.sqrt 3 * (dist A B + dist A C + dist A D) ∧
    2*L < Real.sqrt 3 * (dist A B + dist B C + dist C D)

variable {P : Finset E} {L : ℝ} {A B C D X Y : E}

lemma reorder {a b c d : E} (h : ({a,b,c,d} : Finset E) = P)
    (w x y z : E) (he : ∀ e, e = w ∨ e = x ∨ e = y ∨ e = z ↔
      e = a ∨ e = b ∨ e = c ∨ e = d) : ({w,x,y,z} : Finset E) = P := by
  rw [← h]
  ext e
  simpa only [Finset.mem_insert,Finset.mem_singleton] using he e

lemma makeBad (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : a+b+c+d+t ≤ L)
    (ha : A = X - a • u) (hb : B = X - b • v)
    (hc : C = X + t • (u+v) + c • v) (hd : D = X + t • (u+v) + d • u) :
    Bad u v a b c d t := by
  have hAB : N u v a (-b) = Real.sqrt 3 * dist A B := by
    rw [N, dist_comm, dist_eq_norm, ha, hb]
    congr 2
    module
  have hCD : N u v d (-c) = Real.sqrt 3 * dist C D := by
    rw [N, dist_comm, dist_eq_norm, hc, hd]
    congr 2
    module
  have hAC : N u v (a+t) (c+t) = Real.sqrt 3 * dist A C := by
    rw [N, dist_comm, dist_eq_norm, ha, hc]
    congr 2
    module
  have hBD : N u v (d+t) (b+t) = Real.sqrt 3 * dist B D := by
    rw [N, dist_comm, dist_eq_norm, hb, hd]
    congr 2
    module
  have hAD : N u v (a+d+t) t = Real.sqrt 3 * dist A D := by
    rw [N, dist_comm, dist_eq_norm, ha, hd]
    congr 2
    module
  have hBC : N u v t (b+c+t) = Real.sqrt 3 * dist B C := by
    rw [N, dist_comm, dist_eq_norm, hb, hc]
    congr 2
    module
  unfold Bad
  rw [hAB, hCD, hAC, hBD, hAD, hBC]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have e := (hf B A C D (reorder hp B A C D (by intro e; tauto))).2
    rw [dist_comm B A] at e
    linarith only [e,hl]
  · have e := (hf A B D C (reorder hp A B D C (by intro e; tauto))).2
    rw [dist_comm D C] at e
    linarith only [e,hl]
  · have e := (hf B A D C (reorder hp B A D C (by intro e; tauto))).2
    rw [dist_comm B A, dist_comm D C] at e
    linarith only [e,hl]
  · have e := (hf A B C D (reorder hp A B C D (by intro e; tauto))).2
    linarith only [e,hl]
  · have e := (hf C A B D (reorder hp C A B D (by intro e; tauto))).2
    rw [dist_comm C A] at e
    linarith only [e,hl]
  · have e := (hf A B C D (reorder hp A B C D (by intro e; tauto))).1
    linarith only [e,hl]
  · have e := (hf B A C D (reorder hp B A C D (by intro e; tauto))).1
    rw [dist_comm B A] at e
    linarith only [e,hl]
  · have e := (hf C B A D (reorder hp C B A D (by intro e; tauto))).2
    rw [dist_comm C B, dist_comm B A] at e
    linarith only [e,hl]
  · have e := (hf A C D B (reorder hp A C D B (by intro e; tauto))).2
    rw [dist_comm D B] at e
    linarith only [e,hl]
  · have e := (hf C A B D (reorder hp C A B D (by intro e; tauto))).1
    rw [dist_comm C A, dist_comm C B] at e
    linarith only [e,hl]
  · have e := (hf D A B C (reorder hp D A B C (by intro e; tauto))).1
    rw [dist_comm D A, dist_comm D B, dist_comm D C] at e
    linarith only [e,hl]
  · have e := (hf A D C B (reorder hp A D C B (by intro e; tauto))).2
    rw [dist_comm D C, dist_comm C B] at e
    linarith only [e,hl]
  · have e := (hf B D A C (reorder hp B D A C (by intro e; tauto))).2
    rw [dist_comm D A] at e
    linarith only [e,hl]
  · have e := (hf A C B D (reorder hp A C B D (by intro e; tauto))).2
    rw [dist_comm C B] at e
    linarith only [e,hl]
  · have e := (hf B C A D (reorder hp B C A D (by intro e; tauto))).2
    rw [dist_comm C A] at e
    linarith only [e,hl]
  · have e := (hf A D B C (reorder hp A D B C (by intro e; tauto))).2
    rw [dist_comm D B] at e
    linarith only [e,hl]

lemma ordered (h : Frame u v) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ab : b ≤ a) (ac : c ≤ a) (ad : d ≤ a)
    (bad : Bad u v a b c d t) : False := by
  rcases le_total b c with bc | bc
  · rcases le_total c d with cd | cd
    · exact order_dcb h hb bc cd ad ht bad
    rcases le_total b d with bd | bd
    · exact order_cdb h hb bd cd ac ht bad
    exact order_cbd h hd bd bc ac ht bad
  rcases le_total b d with bd | bd
  · exact order_dbc h hc bc bd ad ht bad
  rcases le_total c d with cd | cd
  · exact order_bdc h hc cd bd ab ht bad
  exact order_bcd h hd cd bc ab ht bad

lemma Frame.swap (h : Frame u v) : Frame v u :=
  ⟨h.2.1,h.1,by rw [real_inner_comm]; exact h.2.2⟩

lemma Frame.neg (h : Frame u v) : Frame (-u) (-v) := by
  simpa [Frame] using h

lemma full (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (h : Frame u v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hl : a+b+c+d+t ≤ L)
    (ea : A = X - a • u) (eb : B = X - b • v)
    (ec : C = X + t • (u+v) + c • v) (ed : D = X + t • (u+v) + d • u) :
    False := by
  have hm : (b ≤ a ∧ c ≤ a ∧ d ≤ a) ∨ (a ≤ b ∧ d ≤ b ∧ c ≤ b) ∨
      (d ≤ c ∧ a ≤ c ∧ b ≤ c) ∨ (c ≤ d ∧ b ≤ d ∧ a ≤ d) := by
    grind
  rcases hm with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact ordered h hb hc hd ht h1 h2 h3 (makeBad hf hp hl ea eb ec ed)
  · apply ordered h.swap ha hd hc ht h1 h2 h3
    apply makeBad (X := X) hf (reorder hp B A D C (by intro z; tauto)) (by linarith only [hl])
    · rw [eb]
    · rw [ea]
    · rw [ed]; module
    · rw [ec]; module
  · apply ordered h.swap.neg hd ha hb ht h1 h2 h3
    apply makeBad (X := (X + t • (u+v))) hf (reorder hp C D A B (by intro z; tauto)) (by linarith only [hl])
    · rw [ec]; module
    · rw [ed]; module
    · rw [ea]; module
    · rw [eb]; module
  · apply ordered h.neg hc hb ha ht h1 h2 h3
    apply makeBad (X := (X + t • (u+v))) hf (reorder hp D C B A (by intro z; tauto)) (by linarith only [hl])
    · rw [ed]; module
    · rw [ec]; module
    · rw [eb]; module
    · rw [ea]; module

open NormedSpace Filter Topology

def dir (X A : E) := normalize (X-A)

lemma unit (ha : X ≠ A) : ‖dir X A‖ = 1 :=
  norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr ha)

lemma dir_eq (X A : E) : A = X - dist X A • dir X A := by
  rw [dir,dist_eq_norm,norm_smul_normalize, sub_sub_cancel]

lemma derivDist (ha : X ≠ A) (w : E) :
    HasDerivAt (fun r : ℝ => dist (X + r • w) A) (inner ℝ (dir X A) w) 0 := by
  have hd : HasDerivAt (fun r : ℝ => X + r • w - A) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add X).sub_const A
  have hh := hd.norm_sq.sqrt (by simp [sub_ne_zero.mpr ha])
  simp only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _)] at hh
  simp only [dist_eq_norm,dir,NormedSpace.normalize,real_inner_smul_left]
  convert hh using 1
  ring

def Junction (X A B C : E) : Prop :=
  ∀ Z, dist X A + dist X B + dist X C ≤ dist Z A + dist Z B + dist Z C

lemma balance (h : Junction X A B C) (ha : X ≠ A) (hb : X ≠ B) (hc : X ≠ C) :
    dir X A + dir X B + dir X C = 0 := by
  let w := dir X A + dir X B + dir X C
  have hm : IsLocalMin (fun r : ℝ =>
      dist (X+r • w) A + dist (X+r • w) B + dist (X+r • w) C) 0 := by
    exact Eventually.of_forall (fun r => by simpa using h (X+r • w))
  have e := hm.hasDerivAt_eq_zero (((derivDist ha w).add (derivDist hb w)).add (derivDist hc w))
  rw [← inner_add_left,← inner_add_left] at e
  exact inner_self_eq_zero.mp e

lemma pair_angle (h : Junction X A B X) (ha : X ≠ A) (hb : X ≠ B) :
    inner ℝ (dir X A) (dir X B) ≤ -1/2 := by
  let w := -(dir X A + dir X B)
  have hd := ((derivDist ha w).add (derivDist hb w)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const ‖w‖)
  have he : 0 ≤ inner ℝ (dir X A) w + inner ℝ (dir X B) w + 1 * ‖w‖ := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have ee := h (X + r • w)
    rw [dist_self,add_zero,dist_eq_norm (X+r • w) X,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr] at ee
    simp only [Pi.add_apply, zero_add, zero_smul, add_zero, zero_mul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr ee)
  rw [← inner_add_left] at he
  simp only [w,inner_neg_right,real_inner_self_eq_norm_sq,norm_neg] at he
  have hn : ‖dir X A + dir X B‖ ≤ 1 := by nlinarith
  have hh := norm_add_sq_real (dir X A) (dir X B)
  rw [unit ha,unit hb] at hh
  nlinarith [norm_nonneg (dir X A + dir X B)]

lemma no_four (u v w z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (e1 : inner ℝ u v ≤ -1/2) (e2 : inner ℝ u w ≤ -1/2) (e3 : inner ℝ u z ≤ -1/2)
    (e4 : inner ℝ v w ≤ -1/2) (e5 : inner ℝ v z ≤ -1/2) (e6 : inner ℝ w z ≤ -1/2) :
    False := by
  have e := sq_nonneg ‖u+v+w+z‖
  simp only [norm_add_sq_real,inner_add_left,hu,hv,hw,hz] at e
  linarith

def cost (A B C D X Y : E) :=
  dist X A + dist X B + dist Y C + dist Y D + dist X Y

lemma min_helper {α : Type} [TopologicalSpace α] (f : α → ℝ) (hf : Continuous f)
    (x : α) (S : Set α) (hs : IsCompact S) (sub : ∀ y, f y ≤ f x → y ∈ S) :
    ∃ z, ∀ y, f z ≤ f y := by
  obtain ⟨z,_,hm⟩ := hs.exists_isMinOn ⟨x,sub x le_rfl⟩ hf.continuousOn
  refine ⟨z,fun y => ?_⟩
  rcases le_total (f y) (f x) with h | h
  · exact hm (sub y h)
  exact (hm (sub x le_rfl)).trans h

lemma minimum (A B C D X Y : E) :
    ∃ U V, cost A B C D U V ≤ cost A B C D X Y ∧
      ∀ W Z, cost A B C D U V ≤ cost A B C D W Z := by
  let R := cost A B C D X Y
  let S := Metric.closedBall A R ×ˢ Metric.closedBall C R
  have sub : ∀ W Z, cost A B C D W Z ≤ R → (W,Z) ∈ S := by
    intro W Z h
    unfold cost at h
    have h1 : 0 ≤ dist W A := dist_nonneg
    have h2 : 0 ≤ dist W B := dist_nonneg
    have h3 : 0 ≤ dist Z C := dist_nonneg
    have h4 : 0 ≤ dist Z D := dist_nonneg
    have h5 : 0 ≤ dist W Z := dist_nonneg
    exact ⟨Metric.mem_closedBall.mpr (by dsimp; linarith),
      Metric.mem_closedBall.mpr (by dsimp; linarith)⟩
  have hs : IsCompact S := (isCompact_closedBall A R).prod (isCompact_closedBall C R)
  have hf : Continuous (fun p : E × E => cost A B C D p.1 p.2) := by
    unfold cost
    fun_prop
  obtain ⟨⟨U,V⟩,hm⟩ := min_helper _ hf (X,Y) S hs (fun p => sub p.1 p.2)
  exact ⟨U,V,hm (X,Y),fun W Z => hm (W,Z)⟩

/-- The Gram determinant vanishes in dimension two. This forces the directions
at the second junction once the first pair and the joining edge are fixed. -/
lemma planar (u v w : E) :
    inner ℝ u u * inner ℝ v v * inner ℝ w w +
    2 * inner ℝ u v * inner ℝ u w * inner ℝ v w -
    inner ℝ u u * (inner ℝ v w)^2 - inner ℝ v v * (inner ℝ u w)^2 -
    inner ℝ w w * (inner ℝ u v)^2 = 0 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  ring

lemma pairing (u v w z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (h : u + v = -(w+z)) (hs : ‖u+v‖ = 1) :
    (w = -u ∧ z = -v) ∨ (w = -v ∧ z = -u) := by
  have e : inner ℝ u v = -1/2 := by
    have hh := norm_add_sq_real u v
    rw [hu,hv,hs] at hh
    linarith
  have e' : inner ℝ w z = -1/2 := by
    rw [h,norm_neg] at hs
    have hh := norm_add_sq_real w z
    rw [hw,hz,hs] at hh
    linarith
  have hr : inner ℝ v w = -1/2 - inner ℝ u w := by
    have hh := congrArg (fun x => inner ℝ x w) h
    simp only [inner_add_left,inner_neg_left,real_inner_self_eq_norm_sq,hw] at hh
    rw [real_inner_comm w z,e'] at hh
    linarith
  have hp := planar u v w
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      hu,hv,hw,e,hr] at hp
  have he : (inner ℝ u w + 1) * (inner ℝ v w + 1) = 0 := by
    rw [hr]
    linarith
  rcases mul_eq_zero.mp he with hh | hh
  · have heq : u+w = 0 := by
      have hq := norm_add_sq_real u w
      rw [hu,hw] at hq
      exact norm_eq_zero.mp (by nlinarith)
    have h1 : w = -u := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact heq
    exact Or.inl ⟨h1,by rw [h1,neg_add,neg_neg] at h; exact neg_eq_iff_eq_neg.mp (add_left_cancel h).symm⟩
  · have heq : v+w = 0 := by
      have hq := norm_add_sq_real v w
      rw [hv,hw] at hq
      exact norm_eq_zero.mp (by nlinarith)
    have h1 : w = -v := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact heq
    exact Or.inr ⟨h1,by rw [add_comm u v,h1,neg_add,neg_neg] at h; exact neg_eq_iff_eq_neg.mp (add_left_cancel h).symm⟩

lemma smallEdge (h : Junction X A B C) (ha : X ≠ A) (hb : X ≠ B) (hc : X ≠ C)
    (hab : dist X A ≤ dist X B) :
    Real.sqrt 3 * dist A B ≤ dist X A + 2 * dist X B := by
  have e := balance h ha hb hc
  have hs : ‖dir X A + dir X B‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_left e,norm_neg,unit hc]
  have hf : Frame (dir X A) (dir X B) := by
    have hh := norm_add_sq_real (dir X A) (dir X B)
    rw [unit ha,unit hb,hs] at hh
    exact ⟨unit ha,unit hb,by linarith⟩
  have he : B - A = dist X A • dir X A + (-dist X B) • dir X B := by
    rw [neg_smul,dir,dir,dist_eq_norm X A,dist_eq_norm X B,
      norm_smul_normalize,norm_smul_normalize]
    abel
  rw [dist_comm A B,dist_eq_norm B A,he]
  apply ray hf
  · positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ dist X B + 2 * dist X A by positivity)]

lemma cheapEdge (A B : E) : Real.sqrt 3 * dist A B ≤ 2 * dist A B :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) dist_nonneg

lemma three (h : Junction X A B C) :
    Real.sqrt 3 * (dist A B + dist A C) ≤ 2*(dist X A + dist X B + dist X C) ∨
    Real.sqrt 3 * (dist A B + dist B C) ≤ 2*(dist X A + dist X B + dist X C) ∨
    Real.sqrt 3 * (dist A C + dist B C) ≤ 2*(dist X A + dist X B + dist X C) := by
  by_cases ha : X = A
  · subst X
    left
    rw [dist_self]
    linarith [cheapEdge A B,cheapEdge A C]
  by_cases hb : X = B
  · subst X
    right; left
    rw [dist_self,dist_comm B A]
    linarith [cheapEdge A B,cheapEdge B C]
  by_cases hc : X = C
  · subst X
    right; right
    rw [dist_self,dist_comm C A,dist_comm C B]
    linarith [cheapEdge A C,cheapEdge B C]
  have hm : (dist X A ≤ dist X B ∧ dist X A ≤ dist X C) ∨
      (dist X B ≤ dist X A ∧ dist X B ≤ dist X C) ∨
      (dist X C ≤ dist X A ∧ dist X C ≤ dist X B) := by grind
  rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left
    linarith [smallEdge h ha hb hc h1,
      smallEdge (by intro Z; linarith [h Z]) ha hc hb h2]
  · right; left
    rw [dist_comm A B]
    linarith [smallEdge (by intro Z; linarith [h Z]) hb ha hc h1,
      smallEdge (by intro Z; linarith [h Z]) hb hc ha h2]
  right; right
  rw [dist_comm A C,dist_comm B C]
  linarith [smallEdge (by intro Z; linarith [h Z]) hc ha hb h1,
    smallEdge (by intro Z; linarith [h Z]) hc hb ha h2]

lemma collapsed (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : cost A B C D A Y ≤ L) (h : Junction Y C D A) : False := by
  unfold cost at hl
  rw [dist_self,dist_comm A Y] at hl
  have e := cheapEdge A B
  have e1 := (hf B A C D (reorder hp B A C D (by intro z; tauto))).2
  have e2 := (hf B A D C (reorder hp B A D C (by intro z; tauto))).2
  have e3 := (hf A B C D hp).1
  rw [dist_comm B A,dist_comm A C] at e1
  rw [dist_comm B A,dist_comm A D,dist_comm D C] at e2
  rw [dist_comm A C,dist_comm A D] at e3
  rcases three h with h1 | h1 | h1 <;> linarith

lemma outward (X Y : E) : dir Y X = -dir X Y := by
  simp only [dir,← neg_sub X Y,NormedSpace.normalize,norm_neg,smul_neg]

lemma aligned (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : cost A B C D X Y ≤ L) (ha : X ≠ A) (hb : X ≠ B)
    (hxy : X ≠ Y) (hs : dir X A + dir X B = -dir X Y)
    (hc : dir Y C = -dir X B) (hd : dir Y D = -dir X A) : False := by
  have h : Frame (dir X A) (dir X B) := by
    have he := norm_add_sq_real (dir X A) (dir X B)
    rw [hs,norm_neg,unit hxy,unit ha,unit hb] at he
    exact ⟨unit ha,unit hb,by linarith⟩
  have ey : X + dist X Y • (dir X A + dir X B) = Y := by
    rw [hs,smul_neg,← sub_eq_add_neg]
    exact (dir_eq X Y).symm
  apply full (a := dist X A) (b := dist X B) (c := dist Y C) (d := dist Y D)
    (t := dist X Y) (X := X) hf hp h dist_nonneg dist_nonneg dist_nonneg
    dist_nonneg dist_nonneg hl (dir_eq X A) (dir_eq X B)
  · have he := dir_eq Y C
    rw [hc,smul_neg,sub_neg_eq_add] at he
    rwa [ey]
  · have he := dir_eq Y D
    rw [hd,smul_neg,sub_neg_eq_add] at he
    rwa [ey]

lemma mustStar (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : cost A B C D X Y ≤ L) (hx : Junction X A B Y) (hy : Junction Y C D X) :
    X = Y ∧ X ≠ A ∧ X ≠ B ∧ Y ≠ C ∧ Y ≠ D := by
  have ha : X ≠ A := by
    intro e; subst X
    exact collapsed hf hp hl hy
  have hb : X ≠ B := by
    intro e; subst X
    exact collapsed hf (reorder hp B A C D (by intro z; tauto))
      (by unfold cost at *; linarith) hy
  have hc : Y ≠ C := by
    intro e; subst Y
    exact collapsed hf (reorder hp C D A B (by intro z; tauto))
      (by unfold cost at hl ⊢; rw [dist_comm C X]; linarith) hx
  have hd : Y ≠ D := by
    intro e; subst Y
    exact collapsed hf (reorder hp D C A B (by intro z; tauto))
      (by unfold cost at hl ⊢; rw [dist_comm D X]; linarith) hx
  refine ⟨?_,ha,hb,hc,hd⟩
  by_contra hxy
  have e := eq_neg_of_add_eq_zero_left (balance hx ha hb hxy)
  have e' := eq_neg_of_add_eq_zero_left (balance hy hc hd (Ne.symm hxy))
  rw [outward X Y,neg_neg] at e'
  rcases pairing _ _ _ _ (unit ha) (unit hb) (unit hc) (unit hd)
    (by rw [e,e']) (by rw [e,norm_neg,unit hxy]) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact aligned hf (reorder hp A B D C (by intro z; tauto))
      (by unfold cost at hl ⊢; linarith only [hl]) ha hb hxy e h2 h1
  exact aligned hf hp hl ha hb hxy e h1 h2

lemma star_min (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : cost A B C D X Y ≤ L) :
    ∃ U, U ≠ A ∧ U ≠ B ∧ U ≠ C ∧ U ≠ D ∧
      cost A B C D U U ≤ L ∧ ∀ W Z, cost A B C D U U ≤ cost A B C D W Z := by
  obtain ⟨U,V,he,hm⟩ := minimum A B C D X Y
  have hx : Junction U A B V := by
    intro Z
    have eq := hm Z V
    unfold cost at eq
    linarith only [eq]
  have hy : Junction V C D U := by
    intro Z
    have eq := hm U Z
    unfold cost at eq
    rw [dist_comm V U,dist_comm Z U]
    linarith only [eq]
  obtain ⟨rfl,ha,hb,hc,hd⟩ := mustStar hf hp (he.trans hl) hx hy
  exact ⟨_,ha,hb,hc,hd,he.trans hl,hm⟩

lemma pair_min (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : cost A B C D X X ≤ L)
    (hm : ∀ W, cost A B C D X X ≤ cost A B C D W W) :
    Junction X A B X := by
  obtain ⟨U,_,_,_,_,_,he⟩ := star_min hf hp hl
  intro Z
  have h := (hm U).trans (he Z X)
  unfold cost at h
  linarith only [h]

/-- Any counterexample minimizes to a star. Re-pairing its arms cannot
improve the cost, since an improvement would minimize to a cheaper star.
The one-sided first variations then force six impossible angle bounds. -/
theorem geometry (hf : Fails P L) (hp : ({A,B,C,D} : Finset E) = P)
    (hl : cost A B C D X Y ≤ L) : False := by
  obtain ⟨U,ha,hb,hc,hd,hu,hm⟩ := star_min hf hp hl
  apply no_four _ _ _ _ (unit ha) (unit hb) (unit hc) (unit hd)
  · apply pair_angle _ ha hb
    apply pair_min hf (reorder hp A B C D (by intro z; tauto))
    · unfold cost at hu ⊢; linarith only [hu]
    · intro W
      have he := hm W W
      unfold cost at he ⊢
      linarith only [he]
  · apply pair_angle _ ha hc
    apply pair_min hf (reorder hp A C B D (by intro z; tauto))
    · unfold cost at hu ⊢; linarith only [hu]
    · intro W
      have he := hm W W
      unfold cost at he ⊢
      linarith only [he]
  · apply pair_angle _ ha hd
    apply pair_min hf (reorder hp A D B C (by intro z; tauto))
    · unfold cost at hu ⊢; linarith only [hu]
    · intro W
      have he := hm W W
      unfold cost at he ⊢
      linarith only [he]
  · apply pair_angle _ hb hc
    apply pair_min hf (reorder hp B C A D (by intro z; tauto))
    · unfold cost at hu ⊢; linarith only [hu]
    · intro W
      have he := hm W W
      unfold cost at he ⊢
      linarith only [he]
  · apply pair_angle _ hb hd
    apply pair_min hf (reorder hp B D A C (by intro z; tauto))
    · unfold cost at hu ⊢; linarith only [hu]
    · intro W
      have he := hm W W
      unfold cost at he ⊢
      linarith only [he]
  · apply pair_angle _ hc hd
    apply pair_min hf (reorder hp C D A B (by intro z; tauto))
    · unfold cost at hu ⊢; linarith only [hu]
    · intro W
      have he := hm W W
      unfold cost at he ⊢
      linarith only [he]

open SimpleGraph hiding dist dist_comm
open OMA.S_wp_gilbert_pollak_conjecture
open OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1

lemma hit {V : Type} {G : SimpleGraph V} {x y : V}
    (S : V → Prop) (hy : S y) (p : G.Walk x y) (hp : p.edges.Nodup) :
    ∃ z, S z ∧ ∃ q : G.Walk x z, q.edges.Nodup ∧ q.edges ⊆ p.edges ∧
      ∀ a b, s(a,b) ∈ q.edges → ¬ S a ∨ ¬ S b := by
  classical
  induction p with
  | nil => exact ⟨_,hy,.nil,by simp,by simp,by simp⟩
  | @cons u v w e p ih =>
    by_cases hu : S u
    · exact ⟨u,hu,.nil,by simp,by simp,by simp⟩
    rw [Walk.edges_cons,List.nodup_cons] at hp
    obtain ⟨z,hz,q,hq,hs,he⟩ := ih hy hp.2
    refine ⟨z,hz,.cons e q,?_,?_,?_⟩
    · rw [Walk.edges_cons,List.nodup_cons]
      exact ⟨fun h => hp.1 (hs h),hq⟩
    · rw [Walk.edges_cons,Walk.edges_cons]
      exact List.cons_subset_cons _ hs
    intro a b hab
    rw [Walk.edges_cons,List.mem_cons,Sym2.eq_iff] at hab
    rcases hab with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | h
    · exact Or.inl hu
    · exact Or.inr hu
    exact he _ _ h

variable {Q : Finset E} {T : SimpleGraph Q} {a₀ b₀ c₀ d₀ x y : Q}

def len (p : T.Walk x y) := (p.darts.map fun e : T.Dart => dist e.fst.1 e.snd.1).sum

lemma cutLen (p : T.Walk x y) (h : a₀ ∈ p.support) :
    dist x.1 a₀.1 + dist a₀.1 y.1 ≤ len p := by
  obtain ⟨q,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp h
  rw [len,Walk.darts_append,List.map_append,List.sum_append]
  exact add_le_add (walk_dist_le_sum_darts Q T q) (walk_dist_le_sum_darts Q T r)

/-- Join C to the A–B path at its first contact X, then D to that union at Y.
The edges are disjoint. Split the arm containing Y and apply the metric bound. -/
lemma extract (hf : Fails P (treeLength Q T)) (ht : T.IsTree)
    (hp : ({a₀.1,b₀.1,c₀.1,d₀.1} : Finset E) = P) : False := by
  obtain ⟨p,hp',_⟩ := ht.existsUnique_path a₀ b₀
  obtain ⟨r,hr,_⟩ := ht.existsUnique_path c₀ a₀
  obtain ⟨X,hX,q,hq,_,hdis⟩ := hit (fun z => z ∈ p.support)
    p.start_mem_support r hr.edges_nodup
  have hqp : (q.edges ++ p.edges).Nodup := by
    refine List.nodup_append'.mpr ⟨hq,hp'.edges_nodup,?_⟩
    rintro e he he'
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact (hdis a b he).elim (fun h => h (p.fst_mem_support_of_mem_edges he'))
        (fun h => h (p.snd_mem_support_of_mem_edges he'))
  obtain ⟨s,hs,_⟩ := ht.existsUnique_path d₀ a₀
  obtain ⟨Y,hY,w,hw,_,hd⟩ := hit (fun z => z ∈ q.support ∨ z ∈ p.support)
    (Or.inr p.start_mem_support) s hs.edges_nodup
  have hnd : (w.edges ++ (q.edges ++ p.edges)).Nodup := by
    refine List.nodup_append'.mpr ⟨hw,hqp,?_⟩
    rintro e he he'
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases List.mem_append.mp he' with he' | he'
      · exact (hd a b he).elim (fun h => h (.inl (q.fst_mem_support_of_mem_edges he')))
          (fun h => h (.inl (q.snd_mem_support_of_mem_edges he')))
      exact (hd a b he).elim (fun h => h (.inr (p.fst_mem_support_of_mem_edges he')))
        (fun h => h (.inr (p.snd_mem_support_of_mem_edges he')))
  have hlen : len w + (len q + len p) ≤ treeLength Q T := by
    have h := sum_darts_le_treeLength Q T (w.darts ++ (q.darts ++ p.darts))
      (by simp only [List.map_append]; exact hnd)
    simpa only [len,List.map_append,List.sum_append] using h
  have dw : dist Y.1 d₀.1 ≤ len w := by
    rw [dist_comm]; exact walk_dist_le_sum_darts Q T w
  rcases hY with hy | hy
  · apply geometry (X := X.1) (Y := Y.1) hf hp
    unfold cost
    have e := cutLen p hX
    have f := cutLen q hy
    rw [dist_comm a₀.1 X.1] at e
    rw [dist_comm c₀.1 Y.1,dist_comm Y.1 X.1] at f
    linarith only [e,f,dw,hlen]
  have dq : dist X.1 c₀.1 ≤ len q := by
    rw [dist_comm]; exact walk_dist_le_sum_darts Q T q
  obtain ⟨p₁,p₂,rfl⟩ := Walk.mem_support_iff_exists_append.mp hX
  rw [Walk.mem_support_append_iff] at hy
  have lp : len (p₁.append p₂) = len p₁ + len p₂ := by
    rw [len,Walk.darts_append,List.map_append,List.sum_append]; rfl
  rw [lp] at hlen
  rcases hy with hy | hy
  · apply geometry (X := X.1) (Y := Y.1) hf
      (reorder hp b₀.1 c₀.1 a₀.1 d₀.1 (by intro z; tauto))
    unfold cost
    have e := cutLen p₁ hy
    rw [dist_comm a₀.1 Y.1,dist_comm Y.1 X.1] at e
    have f : dist X.1 b₀.1 ≤ len p₂ := walk_dist_le_sum_darts Q T p₂
    linarith only [e,f,dw,dq,hlen]
  apply geometry (X := X.1) (Y := Y.1) hf
    (reorder hp a₀.1 c₀.1 b₀.1 d₀.1 (by intro z; tauto))
  unfold cost
  have e := cutLen p₂ hy
  have f : dist X.1 a₀.1 ≤ len p₁ := by
    rw [dist_comm]; exact walk_dist_le_sum_darts Q T p₁
  linarith only [e,f,dw,dq,hlen]

def mass (a b x y : P) : ℝ :=
  if x = a then (if y = b then dist a.1 b.1 else 0) else 0

lemma mass_nonneg (a b x y : P) : 0 ≤ mass a b x y := by
  unfold mass
  split_ifs <;> positivity

lemma sum_mass (a b : P) : ∑ x : P, ∑ y : P, mass a b x y = dist a.1 b.1 := by
  classical
  unfold mass
  simp

lemma span (hP : P.card = 4) (a b c d e f : P)
    (hs : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d)
    (he : e = a ∨ e = b) (hf : f = a ∨ f = c) :
    ∃ M : SimpleGraph P, M.IsTree ∧
      treeLength P M ≤ dist a.1 b.1 + dist e.1 c.1 + dist f.1 d.1 := by
  classical
  let S : Finset (Sym2 P) := {s(a,b),s(e,c),s(f,d)}
  let M := fromEdgeSet (↑S : Set (Sym2 P))
  have hr : ∀ x y : P, s(x,y) ∈ S → M.Reachable x y := by
    intro x y h
    by_cases hxy : x = y
    · subst y; exact .refl _
    exact (show M.Adj x y from (fromEdgeSet_adj _).mpr ⟨h,hxy⟩).reachable
  have hb := hr a b (by simp [S])
  have hc : M.Reachable a c := by
    apply Reachable.trans _ (hr e c (by simp [S]))
    rcases he with rfl | rfl
    · exact .refl _
    exact hb
  have hd : M.Reachable a d := by
    apply Reachable.trans _ (hr f d (by simp [S]))
    rcases hf with rfl | rfl
    · exact .refl _
    exact hc
  have hconn : M.Connected := by
    have hh : ∀ x : P, M.Reachable a x := by
      intro x
      rcases hs x with rfl | rfl | rfl | rfl
      · exact .refl _
      · exact hb
      · exact hc
      exact hd
    let _ : Nonempty P := ⟨a⟩
    exact Connected.mk (fun x y => (hh x).symm.trans (hh y))
  refine ⟨M,isTree_iff_connected_and_card.mpr ⟨hconn,?_⟩,?_⟩
  · apply le_antisymm _ hconn.card_vert_le_card_edgeSet_add_one
    have hsub : M.edgeSet ⊆ (↑S : Set (Sym2 P)) := by
      rw [show M = fromEdgeSet (↑S : Set (Sym2 P)) by rfl,edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have hcard := Nat.card_mono S.finite_toSet hsub
    rw [Nat.card_coe_set_eq (↑S : Set (Sym2 P)),Set.ncard_coe_finset] at hcard
    have hs3 : S.card ≤ 3 := by
      have h1 := Finset.card_insert_le s(a,b) ({s(e,c),s(f,d)} : Finset (Sym2 P))
      have h2 := Finset.card_insert_le s(e,c) ({s(f,d)} : Finset (Sym2 P))
      rw [Finset.card_singleton] at h2
      unfold S
      omega
    rw [Nat.card_eq_fintype_card (α := P),Fintype.card_coe,hP]
    omega
  have bound : ∀ x y : P,
      @ite ℝ (M.Adj x y) (Classical.propDecidable _) (dist x.1 y.1) 0 ≤
      mass a b x y + mass b a x y + mass e c x y +
      mass c e x y + mass f d x y + mass d f x y := by
    intro x y
    have h1 := mass_nonneg a b x y
    have h2 := mass_nonneg b a x y
    have h3 := mass_nonneg e c x y
    have h4 := mass_nonneg c e x y
    have h5 := mass_nonneg f d x y
    have h6 := mass_nonneg d f x y
    split_ifs with h
    · have hx := ((fromEdgeSet_adj _).mp h).1
      simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at hx
      rcases hx with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
        simp only [mass,if_true] at * <;> linarith
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => Finset.sum_le_sum (s := Finset.univ) (fun y _ => bound x y))
  simp only [Finset.sum_add_distrib,sum_mass,dist_comm b.1 a.1,dist_comm c.1 e.1,
    dist_comm d.1 f.1] at hsum
  unfold treeLength
  linarith only [hsum]

lemma solve (hP : P.card = 4) (hPQ : P ⊆ Q) (ht : T.IsTree) :
    ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  classical
  by_contra h
  have hf : Fails P (treeLength Q T) := by
    intro A B C D hp
    have hA : A ∈ P := by rw [← hp]; simp
    have hB : B ∈ P := by rw [← hp]; simp
    have hC : C ∈ P := by rw [← hp]; simp
    have hD : D ∈ P := by rw [← hp]; simp
    let a : P := ⟨A,hA⟩
    let b : P := ⟨B,hB⟩
    let c : P := ⟨C,hC⟩
    let d : P := ⟨D,hD⟩
    have hs : ∀ x : P, x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      have he := (congrArg (fun s : Finset E => x.val ∈ s) hp).mpr x.property
      simpa only [a,b,c,d,Subtype.ext_iff,Finset.mem_insert,Finset.mem_singleton] using he
    have hn : ∀ z : ℝ, (∃ M : SimpleGraph P, M.IsTree ∧ treeLength P M ≤ z) →
        2 * treeLength Q T < Real.sqrt 3 * z := by
      rintro z ⟨M,hM,hm⟩
      by_contra! hh
      apply h
      exact ⟨M,hM,by linarith only [hh,mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg 3)]⟩
    exact ⟨hn _ (span hP a b c d a a hs (.inl rfl) (.inl rfl)),
      hn _ (span hP a b c d b c hs (.inr rfl) (.inr rfl))⟩
  obtain ⟨A,B,C,D,_,_,_,_,_,_,hp⟩ := Finset.card_eq_four.mp hP
  exact extract (a₀ := ⟨A,hPQ (by rw [hp]; simp)⟩) (b₀ := ⟨B,hPQ (by rw [hp]; simp)⟩)
    (c₀ := ⟨C,hPQ (by rw [hp]; simp)⟩) (d₀ := ⟨D,hPQ (by rw [hp]; simp)⟩)
    hf ht hp.symm

end
end Pollak

theorem OMA.solution : OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H2 := by
  intro P hP Q hPQ T ht
  exact Pollak.solve hP hPQ ht
