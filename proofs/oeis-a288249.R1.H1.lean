import OMAReductions.R_oeis_a288249_R1

-- Credit: @longvvy

open Finset OMA.S_oeis_a288249

/-!
We use signed vertical crossings on the integer grid. Their sum is the
shoelace sum. The nonintersection condition gives a discrete turning
identity at vertices and bounds the absolute crossing count elsewhere.
After removing the square perimeter, only a constant deficit remains.

If the deficit is too small, the first two rows and columns at each
side force four long edges. A corner incident to a link from this frame
to the interior uses up the entire available deficit. The other three
corners must then be shared, which is incompatible with the two coordinate
permutations.
-/

namespace LatinPolygon

abbrev Pt := ℤ × ℤ

def det (a b c : Pt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def s (x : ℤ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0

-- The half-open convention counts the right endpoint of a projected edge.
def jump (a b p : Pt) : ℤ :=
  (if a.1 < p.1 then 1 else 0) - (if b.1 < p.1 then 1 else 0)

def ray (a b p : Pt) : ℤ := s (det a b p) * |jump a b p|

lemma rot (a b c : Pt) : det a b c = det b c a := by unfold det; ring
lemma flip (a b c : Pt) : det b a c = -det a b c := by unfold det; ring

lemma sneg (x : ℤ) : s (-x) = -s x := by unfold s; split_ifs <;> omega

lemma ray_rev (a b p : Pt) : ray b a p = -ray a b p := by
  simp only [ray, flip a b, sneg, jump, abs_sub_comm (if b.1 < p.1 then (1 : ℤ) else 0)]
  ring

lemma ray_self (a b : Pt) : ray a b a = 0 ∧ ray a b b = 0 := by
  simp [ray, det, s, mul_comm]

lemma inner_sign {a b c d : Pt} {t : ℤ}
    (hc : 0 < t * det a b c) (hd : 0 < t * det a b d)
    (hl : c.1 < a.1) (hr : a.1 < d.1) :
    0 < -(t * (b.1 - a.1)) * det c d a := by
  have e : -(t * (b.1 - a.1)) * det c d a =
      (d.1 - a.1) * (t * det a b c) + (a.1 - c.1) * (t * det a b d) := by
    unfold det
    ring
  rw [e]
  exact add_pos (mul_pos (by omega) hc) (mul_pos (by omega) hd)

lemma pos_s {x : ℤ} (h : 0 < x) : s x = 1 := by unfold s; split_ifs <;> omega
lemma neg_s {x : ℤ} (h : x < 0) : s x = -1 := by simp [s, h]

lemma side_ray {a b c d : Pt} {t : ℤ}
    (hc : 0 < t * det a b c) (hd : 0 < t * det a b d)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) :
    ray c d a = s (-(t * (b.1 - a.1))) * jump c d a := by
  have aux : ∀ u v : Pt, 0 < t * det a b u → 0 < t * det a b v →
      u.1 < a.1 → a.1 < v.1 → ray u v a = s (-(t * (b.1 - a.1))) := by
    intro u v hu hv hlu hrv
    have h := inner_sign hu hv hlu hrv
    simp only [ray, jump, if_pos hlu, if_neg (not_lt.mpr hrv.le), sub_zero, abs_one, mul_one]
    rcases mul_pos_iff.mp h with h | h
    · rw [pos_s h.1, pos_s h.2]
    · rw [neg_s h.1, neg_s h.2]
  rcases lt_or_gt_of_ne hac with h | h <;> rcases lt_or_gt_of_ne had with k | k
  · simp [ray, jump, h.not_gt, k.not_gt]
  · rw [ray_rev, aux d c hd hc k h]
    simp [jump, h.not_gt, k]
  · rw [aux c d hc hd h k]
    simp [jump, h, k.not_gt]
  · simp [ray, jump, h, k]

lemma jump_eq (a b p : Pt) (h : a.1 < b.1) :
    |jump a b p| = jump a b p := by
  apply abs_of_nonneg
  unfold jump
  split_ifs <;> omega

lemma square_pos {a b c d : Pt} (hab : a.1 < b.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : 0 < det a b c * det a b d) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  have j : jump c d b - jump c d a = jump a b c - jump a b d := by
    unfold jump
    split_ifs <;> omega
  have aux : ∀ t : ℤ, 0 < t * det a b c → 0 < t * det a b d →
      ray c d b - ray c d a = s (-(t * (b.1 - a.1))) * (jump a b c - jump a b d) := by
    intro t hc hd
    have h₁ : 0 < -t * det b a c := by rw [flip a b, neg_mul_neg]; exact hc
    have h₂ : 0 < -t * det b a d := by rw [flip a b, neg_mul_neg]; exact hd
    rw [side_ray h₁ h₂ hbc hbd, side_ray hc hd hac had,
      show -t * (a.1 - b.1) = t * (b.1 - a.1) by ring, ← mul_sub, j]
  rcases mul_pos_iff.mp h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [aux 1 (by simpa using hc) (by simpa using hd), neg_s (by omega : -(1 * (b.1 - a.1)) < 0)]
    simp [ray, pos_s hc, pos_s hd, jump_eq a b _ hab]
  · rw [aux (-1) (by simpa using hc) (by simpa using hd), pos_s (by omega : 0 < -(-1 * (b.1 - a.1)))]
    simp [ray, neg_s hc, neg_s hd, jump_eq a b _ hab]
    ring

lemma square_side {a b c d : Pt} (hab : a.1 ≠ b.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : 0 < det a b c * det a b d) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact square_pos h' hac had hbc hbd h
  · have e := square_pos h' hbc hbd hac had (by simpa only [flip a b, neg_mul_neg] using h)
    rw [ray_rev a b, ray_rev a b] at e
    omega

-- Moving one endpoint of the ray across a disjoint segment gives the
-- same signed change when the roles of the two segments are exchanged.
lemma square {a b c d : Pt} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : ¬ (det a b c * det a b d ≤ 0 ∧ det c d a * det c d b ≤ 0)) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  by_cases hc : 0 < det a b c * det a b d
  · exact square_side hab hac had hbc hbd hc
  · exact (square_side hcd hac.symm hbc.symm had.symm hbd.symm
      (by exact lt_of_not_ge fun e => h ⟨le_of_not_gt hc,e⟩)).symm

variable {n : ℕ} [NeZero n]

/-- Signed vertical crossings. The two incident edges contribute zero. -/
def count (F : ZMod n → ZMod n → ℤ) (j : ZMod n) : ℤ := ∑ i, F i j

def turn (F : ZMod n → ZMod n → ℤ) (i : ZMod n) : ℤ :=
  F (i-1) (i+1) + F i (i-1)

structure Crossings (F : ZMod n → ZMod n → ℤ) : Prop where
  size : 22 < n
  start : ∀ i, F i i = 0
  stop : ∀ i, F i (i + 1) = 0
  disjoint : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i →
    F j (i+1) - F j i = F i (j+1) - F i j

omit [NeZero n] in
lemma next_ne (hn : 22 < n) (i : ZMod n) : i + 1 ≠ i := by
  have h : (1 : ZMod n) ≠ 0 := by
    intro he
    have e := congrArg ZMod.val he
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n), ZMod.val_zero] at e
    omega
  exact fun he => h (add_left_cancel (he.trans (add_zero i).symm))


omit [NeZero n] in
lemma next_two (hn : 22 < n) (i : ZMod n) : i+1 ≠ i-1 := by
  intro he
  have h : (2 : ZMod n) = 0 := by
    apply add_left_cancel (a := i)
    rw [← one_add_one_eq_two, ← add_assoc, he, sub_add_cancel, add_zero]
  have e := congrArg ZMod.val (show ((2 : ℕ) : ZMod n) = 0 by simpa using h)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < n), ZMod.val_zero] at e
  omega

lemma shift (f : ZMod n → ℤ) (k : ZMod n) : ∑ i, f (i+k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

variable {F : ZMod n → ZMod n → ℤ}

lemma constant_step (h : Crossings F) (i : ZMod n) :
    count F (i+1) + turn F (i+1) = count F i + turn F i := by
  have eq : ∀ j : ZMod n, F j (i+1) - F j i - (F i (j+1) - F i j) =
      (if j = i-1 then turn F i else 0) - (if j = i+1 then turn F (i+1) else 0) := by
    intro j
    by_cases hp : j = i-1
    · subst j
      have e := h.stop (i-1)
      rw [sub_add_cancel] at e
      simp [turn, (next_two h.size i).symm, h.start, e]
    by_cases hq : j = i+1
    · subst j
      rw [if_neg hp]
      simp [turn, h.start, h.stop, add_comm]
      ring
    rw [if_neg hp, if_neg hq]
    by_cases hij : i = j
    · subst j; ring
    rw [h.disjoint i j hij (Ne.symm hq) (fun e => hp (eq_sub_iff_add_eq.mpr e))]
    ring
  have z := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, shift (F i), sum_ite_eq', mem_univ, if_true] at z
  unfold count
  omega

-- Group ordered edge-vertex pairs by their cyclic distance. The square
-- identity makes the sum independent of distance away from the two ends.
def diagonal (F : ZMod n → ZMod n → ℤ) (k : ZMod n) : ℤ :=
  ∑ i, (F (i+k) i + F i (i+k+1))

lemma diagonal_one (F : ZMod n → ZMod n → ℤ) :
    diagonal F 1 = ∑ i, turn F i := by
  rw [← shift (turn F) 1]
  simp [diagonal, turn, add_comm]

lemma diagonal_step (h : Crossings F) (k : ZMod n)
    (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₂ : k+1 ≠ 0) :
    diagonal F k = diagonal F (k-1) := by
  unfold diagonal
  rw [← shift (fun i => F (i+(k-1)) i + F i (i+(k-1)+1)) 1]
  simp only [show ∀ i : ZMod n, i+1+(k-1) = i+k by intro i; abel, sum_add_distrib]
  rw [show ∑ i, F (i+1) (i+k+1) = ∑ i, F i (i+k) by
    rw [← shift (fun i => F i (i+k)) 1]
    simp only [add_right_comm _ k (1 : ZMod n)]]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e := h.disjoint i (i+k)
    (fun e => h₀ (add_left_cancel (e.symm.trans (add_zero i).symm)))
    (fun e => h₁ (add_left_cancel e.symm))
    (fun e => h₂ (add_left_cancel ((add_assoc i k 1).symm.trans (e.trans (add_zero i).symm))))
  omega

lemma diagonal_val (h : Crossings F) (k : ZMod n) :
    diagonal F k = diagonal F 1 - (if k = 0 then diagonal F 1 else 0) -
      (if k = -1 then diagonal F 1 else 0) := by
  have hn := h.size
  have h1 := next_ne hn 0
  simp only [zero_add] at h1
  by_cases hz : k = 0
  · subst k
    simp [diagonal, h.start, h.stop, h1]
  by_cases hm : k = -1
  · subst k
    have e : ∀ i : ZMod n, F (i + -1) i = 0 := by
      intro i
      simpa using h.stop (i + -1)
    simp [diagonal, h.start, hz, e]
  rw [if_neg hz, if_neg hm, sub_zero, sub_zero]
  have aux : ∀ m : ℕ, m < n → (m : ZMod n) ≠ 0 → (m : ZMod n) ≠ -1 →
      diagonal F m = diagonal F 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hmn h₀ h₂
      by_cases h₁ : ((m+1 : ℕ) : ZMod n) = 1
      · rw [h₁]
      rw [diagonal_step h _ h₀ h₁ (fun e => h₂ (eq_neg_iff_add_eq_zero.mpr e)),
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      apply ih (by omega)
      · intro e
        simp [e] at h₁
      · intro e
        simp [e] at h₀
  simpa using aux k.val (ZMod.val_lt k) (by simpa using hz) (by simpa using hm)

lemma sum_diagonal (F : ZMod n → ZMod n → ℤ) :
    ∑ k, diagonal F k = 2 * ∑ i, count F i := by
  unfold diagonal
  rw [sum_comm]
  simp only [sum_add_distrib, count]
  have a (i : ZMod n) : ∑ k, F (i+k) i = ∑ k, F k i :=
    Equiv.sum_comp (Equiv.addLeft i) (fun k => F k i)
  have b (i : ZMod n) : ∑ k, F i (i+k+1) = ∑ k, F i k := by
    rw [← shift (F i) 1]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => F i (k+1))
  simp_rw [a, b]
  rw [sum_comm (f := fun i k => F i k), two_mul]

lemma total_turn (h : Crossings F) :
    2 * ∑ i, count F i = ((n : ℤ)-2) * ∑ i, turn F i := by
  rw [← sum_diagonal]
  rw [sum_congr rfl (fun k _ => diagonal_val h k)]
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, diagonal_one]
  ring

lemma count_sum (h : Crossings F) (j : ZMod n) :
    ∑ i, count F i = ((n : ℤ)-2) * (count F j + turn F j) := by
  have hconst (k : ℕ) : count F (j+k) + turn F (j+k) = count F j + turn F j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, constant_step h, ih]
  have eq (i : ZMod n) : count F i + turn F i = count F j + turn F j := by
    simpa only [ZMod.natCast_zmod_val, show j+(i-j) = i by abel] using hconst (i-j).val
  have r := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at r
  have hn := h.size
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
  linear_combination total_turn h + ((n : ℤ)-2) * r

def hits (v : ZMod n → Pt) (i j : ZMod n) : ℤ := ray (v i) (v (i+1)) (v j)

structure Simple (v : ZMod n → Pt) : Prop where
  size : 22 < n
  unique : Function.Injective (fun i => (v i).1)
  separated : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i →
    ¬ (det (v i) (v (i+1)) (v j) * det (v i) (v (i+1)) (v (j+1)) ≤ 0 ∧
       det (v j) (v (j+1)) (v i) * det (v j) (v (j+1)) (v (i+1)) ≤ 0)

variable {v : ZMod n → Pt}

omit [NeZero n] in
lemma Simple.cross (h : Simple v) : Crossings (hits v) where
  size := h.size
  start i := (ray_self _ _).1
  stop i := (ray_self _ _).2
  disjoint i j hij hp hq := by
    have inj : ∀ {i j}, i ≠ j → (v i).1 ≠ (v j).1 := fun e x => e (h.unique x)
    exact square (inj (next_ne h.size i).symm) (inj (next_ne h.size j).symm)
      (inj hij) (inj hq.symm) (inj hp) (inj (fun e => hij (add_right_cancel e)))
      (h.separated i j hij hp hq)

lemma left_turn {a b c : Pt} (ha : b.1 < a.1) (hc : b.1 < c.1) (hn : a.1 ≠ c.1) :
    ray a b c + ray b c a = s (det a b c) := by
  unfold ray jump
  rw [← rot a b c, if_pos ha, if_pos hc]
  rcases lt_or_gt_of_ne hn with e | e <;> simp [e, e.not_gt]

lemma vertex_bound (h : Simple v) : |∑ i, count (hits v) i| ≤ (n : ℤ) - 2 := by
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (ZMod n)) (fun i => (v i).1)
    univ_nonempty
  have least (i) : (v j).1 ≤ (v i).1 := hj i (mem_univ i)
  have strict (i) (e : i ≠ j) : (v j).1 < (v i).1 :=
    lt_of_le_of_ne (least i) fun f => e (h.unique f.symm)
  have hz : count (hits v) j = 0 := by
    apply sum_eq_zero
    intro i _
    simp [hits, ray, jump, not_lt.mpr (least i), not_lt.mpr (least (i+1))]
  have hprev : j-1 ≠ j := by
    intro e
    exact next_ne h.size j ((congrArg (· + 1) e.symm).trans (sub_add_cancel _ _))
  have ht : turn (hits v) j = s (det (v (j-1)) (v j) (v (j+1))) := by
    unfold turn hits
    rw [sub_add_cancel]
    exact left_turn (strict _ hprev) (strict _ (next_ne h.size j))
      (fun e => next_two h.size j (h.unique e.symm))
  rw [count_sum h.cross j, hz, zero_add, ht, abs_mul]
  have hn := h.size
  have hs (x : ℤ) : |s x| ≤ 1 := by unfold s; split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)).trans
    (by rw [mul_one, abs_of_nonneg (by omega : (0:ℤ) ≤ n-2)])

noncomputable section

def grid (N : ℤ) := Icc (1 : ℤ) N

def col (N : ℤ) (a b : Pt) (x : ℤ) : ℤ :=
  ∑ y ∈ grid N, s (det a b (x,y))

lemma sum_level {N u : ℤ} (hu : u ∈ grid N) :
    ∑ y ∈ grid N, s (y-u) = N+1-2*u := by
  have hu' := mem_Icc.mp hu
  have f : ∀ y : ℤ, s (y-u) = (if u < y then (1 : ℤ) else 0) -
      (if y < u then 1 else 0) := by
    intro y
    unfold s
    split_ifs <;> omega
  simp_rw [f]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  have h₁ : {y ∈ grid N | u < y} = Ioc u N := by
    ext; simp [grid]; omega
  have h₂ : {y ∈ grid N | y < u} = Ico 1 u := by
    ext; simp [grid]; omega
  rw [h₁,h₂]
  simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc, Int.card_Ico]
  omega

lemma s_scale {d : ℤ} (hd : 0 < d) (z : ℤ) : s (d*z) = s z := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [neg_s h, neg_s (mul_neg_of_pos_of_neg hd h)]
  · simp [h]
  · rw [pos_s h, pos_s (mul_pos hd h)]

lemma col_end {N : ℤ} {a b : Pt} (hab : a.1 < b.1) (hb : b.2 ∈ grid N) :
    col N a b b.1 = N+1-2*b.2 := by
  unfold col
  rw [← sum_level hb]
  refine sum_congr rfl fun y _ => ?_
  rw [show det a b (b.1,y) = (b.1-a.1)*(y-b.2) by unfold det; ring,
    s_scale (by omega)]

-- Reflect the intermediate columns in the midpoint of an edge. The
-- rounding errors in the two integer height sums cancel exactly.
lemma col_pair {N x : ℤ} {a b : Pt} (ha : a.2 ∈ grid N) (hb : b.2 ∈ grid N)
    (hx : x ∈ Ioo a.1 b.1) :
    col N a b x + col N a b (a.1+b.1-x) = 2*(N+1-a.2-b.2) := by
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
  let r (u y : ℤ) := s (det a b (u,y)) - s (y-a.2)
  let t (u y : ℤ) := s (det a b (u,y)) - s (y-b.2)
  let I := Icc (min a.2 b.2) (max a.2 b.2)
  have sub : I ⊆ grid N := by
    intro y hy
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    rw [mem_Icc] at hy
    apply mem_Icc.mpr
    omega
  have out (u y : ℤ) (h₁ : a.1 < u) (h₂ : u < b.1) (hy : y ∉ I) :
      r u y = 0 ∧ t u y = 0 := by
    have e : det a b (u,y) = (b.1-u)*(y-a.2)+(u-a.1)*(y-b.2) := by unfold det; ring
    rw [mem_Icc] at hy
    unfold r t
    rw [e]
    by_cases h : y < a.2
    · have p : y-a.2 < 0 := by omega
      have q : y-b.2 < 0 := by omega
      rw [neg_s p, neg_s q, neg_s (add_neg (mul_neg_of_pos_of_neg (by omega) p)
        (mul_neg_of_pos_of_neg (by omega) q))]
      simp
    · have p : 0 < y-a.2 := by omega
      have q : 0 < y-b.2 := by omega
      rw [pos_s p, pos_s q, pos_s (add_pos (mul_pos (by omega) p) (mul_pos (by omega) q))]
      simp
  let w := a.1+b.1-x
  have h₁ : ∑ y ∈ I, r x y = ∑ y ∈ grid N, r x y :=
    sum_subset sub fun y _ hy => (out x y hl hr hy).1
  have h₂ : ∑ y ∈ I, t w y = ∑ y ∈ grid N, t w y :=
    sum_subset sub fun y _ hy => (out w y (by unfold w; omega) (by unfold w; omega) hy).2
  have eq : ∑ y ∈ I, r x y = ∑ y ∈ I, -t w y := by
    refine sum_nbij' (fun y => a.2+b.2-y) (fun y => a.2+b.2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy; simp only [I, mem_Icc] at hy ⊢; omega
    · intro y hy; simp only [I, mem_Icc] at hy ⊢; omega
    · intro y _; omega
    · intro y _; omega
    · intro y _
      unfold r t
      rw [show det a b (w,a.2+b.2-y) = -det a b (x,y) by unfold det w; ring,
        show a.2+b.2-y-b.2 = -(y-a.2) by ring, sneg, sneg]
      ring
  rw [sum_neg_distrib, h₁, h₂] at eq
  unfold r t at eq
  rw [sum_sub_distrib, sum_sub_distrib, sum_level ha, sum_level hb] at eq
  unfold col
  unfold w at eq
  omega

def ink (N : ℤ) (a b : Pt) := ∑ x ∈ grid N, ∑ y ∈ grid N, ray a b (x,y)

-- This endpoint correction telescopes around the polygon.
def potential (N : ℤ) (a : Pt) := (N+1)*a.1 - a.1*a.2 - a.2

def wedge (a b : Pt) := a.1*b.2 - b.1*a.2

lemma ink_pos {N : ℤ} {a b : Pt} (h : a.1 < b.1)
    (ha : a.1 ∈ grid N ∧ a.2 ∈ grid N) (hb : b.1 ∈ grid N ∧ b.2 ∈ grid N) :
    ink N a b = wedge a b + potential N b - potential N a := by
  let I := Ioo a.1 b.1
  have e : ∑ x ∈ I, col N a b x = ∑ x ∈ I, col N a b (a.1+b.1-x) := by
    refine sum_nbij' (fun x => a.1+b.1-x) (fun x => a.1+b.1-x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [I, mem_Ioo] at hx ⊢; omega
    · intro x hx; simp only [I, mem_Ioo] at hx ⊢; omega
    · intro x _; omega
    · intro x _; omega
    · intro x _
      rw [show a.1+b.1-(a.1+b.1-x) = x by ring]
  have v : ∑ x ∈ I, (col N a b x + col N a b (a.1+b.1-x)) =
      ∑ _x ∈ I, 2*(N+1-a.2-b.2) :=
    sum_congr rfl fun _ hx => col_pair ha.2 hb.2 hx
  rw [sum_add_distrib, ← e, sum_const, nsmul_eq_mul] at v
  have cardI : (I.card : ℤ) = b.1-a.1-1 := by
    rw [Int.card_Ioo]
    omega
  rw [cardI] at v
  have t : Ioc a.1 b.1 = insert b.1 I := by
    ext x
    simp only [I, mem_insert, mem_Ioc, mem_Ioo]
    omega
  have sub : Ioc a.1 b.1 ⊆ grid N := by
    have hx := mem_Icc.mp ha.1
    have hy := mem_Icc.mp hb.1
    intro x hx'
    rw [mem_Ioc] at hx'
    apply mem_Icc.mpr
    omega
  have he : ink N a b = ∑ x ∈ Ioc a.1 b.1, col N a b x := by
    unfold ink
    rw [← sum_subset sub (f := fun x => ∑ y ∈ grid N, ray a b (x,y)) (by
      intro x _ hx
      rw [mem_Ioc] at hx
      apply sum_eq_zero
      intro y _
      have z : jump a b (x,y) = 0 := by
        simp only [jump]; split_ifs <;> omega
      simp [ray,z])]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    obtain ⟨l,r⟩ := mem_Ioc.mp hx
    simp [ray, jump, l, r.not_gt]
  rw [he, t, sum_insert (by simp [I]), col_end h hb.2]
  unfold wedge potential
  linarith only [v]

lemma edge_ink {N : ℤ} {a b : Pt} (h : a.1 ≠ b.1)
    (ha : a.1 ∈ grid N ∧ a.2 ∈ grid N) (hb : b.1 ∈ grid N ∧ b.2 ∈ grid N) :
    ink N a b = wedge a b + potential N b - potential N a := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ink_pos h ha hb
  · have r : ink N a b = -ink N b a := by
      simp only [ink, ray_rev b a, sum_neg_distrib]
    rw [r, ink_pos h hb ha]
    unfold wedge
    ring

def winding (v : ZMod n → Pt) (p : Pt) := ∑ i, ray (v i) (v (i+1)) p

lemma grid_sum {N : ℤ} (h : Simple v)
    (hv : ∀ i, (v i).1 ∈ grid N ∧ (v i).2 ∈ grid N) :
    ∑ p ∈ grid N ×ˢ grid N, winding v p = ∑ i, wedge (v i) (v (i+1)) := by
  unfold winding
  rw [sum_comm]
  have e (i : ZMod n) : ∑ p ∈ grid N ×ˢ grid N, ray (v i) (v (i+1)) p =
      wedge (v i) (v (i+1)) + potential N (v (i+1)) - potential N (v i) := by
    rw [sum_product]
    exact edge_ink (fun he => next_ne h.size i (h.unique he.symm)) (hv i) (hv _)
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, shift (fun i => potential N (v i)) 1]
  ring

def polygon (n : ℕ) (x y : ℕ → ℕ) (i : ZMod n) : Pt := (x i.val, y i.val)

lemma succ_val (i : ZMod n) : (i+1).val = (i.val+1)%n := by
  conv => lhs; arg 1; lhs; rw [← ZMod.natCast_zmod_val i]
  rw [← Nat.cast_succ, ZMod.val_natCast]

lemma index_ne {i j : ZMod n} (h : i ≠ j) : i.val ≠ j.val := by
  intro e
  apply h
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, e]

variable {x y : ℕ → ℕ}

lemma polygon_simple (hn : 22 < n) (h : Valid n x y) : Simple (polygon n x y) where
  size := hn
  unique := by
    intro i j hij
    have e : x i.val = x j.val := Nat.cast_injective (R := ℤ) hij
    exact of_not_not fun ne => index_ne ne (h.1.injOn (ZMod.val_lt i) (ZMod.val_lt j) e)
  separated i j hij hp hq := by
    have r := h.2.2.2 i.val (ZMod.val_lt i) j.val (ZMod.val_lt j) (index_ne hij)
      (by rw [← succ_val]; exact index_ne hp) (by rw [← succ_val]; exact index_ne hq)
    simpa only [polygon, det, succ_val, cr] using r

lemma polygon_mem (h : Valid n x y) (i : ZMod n) :
    (polygon n x y i).1 ∈ grid n ∧ (polygon n x y i).2 ∈ grid n := by
  have hx : 1 ≤ x i.val ∧ x i.val ≤ n := h.1.mapsTo (ZMod.val_lt i)
  have hy : 1 ≤ y i.val ∧ y i.val ≤ n := h.2.1.mapsTo (ZMod.val_lt i)
  simp only [polygon, grid, mem_Icc]
  omega

lemma polygon_area (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) = |∑ p ∈ grid n ×ˢ grid n, winding (polygon n x y) p| := by
  rw [grid_sum (polygon_simple hn h) (polygon_mem h)]
  unfold area2
  rw [Int.natCast_natAbs]
  congr 1
  refine sum_nbij' (fun i => (i : ZMod n)) ZMod.val ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro i _; exact mem_range.mpr (ZMod.val_lt i)
  · intro i hi; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i _; exact ZMod.natCast_zmod_val i
  · intro i hi
    simp only [wedge, polygon, succ_val, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]

lemma side_sum_zero (v : ZMod n → Pt) (p : Pt) :
    ∑ i, jump (v i) (v (i+1)) p = 0 := by
  unfold jump
  rw [sum_sub_distrib, shift (fun i => if (v i).1 < p.1 then (1 : ℤ) else 0) 1, sub_self]

lemma extreme_y_aux {a b p : Pt} (h : a.1 < p.1) (k : p.1 ≤ b.1)
    (hbp : b ≠ p) {t : ℤ} (ha : 0 ≤ t * (p.2-a.2)) (hb : 0 ≤ t * (p.2-b.2))
    (ht : t ≠ 0) (hne : a.2 ≠ b.2) : s (det a b p) = s t := by
  have r : t * det a b p = (b.1-p.1)*(t*(p.2-a.2)) + (p.1-a.1)*(t*(p.2-b.2)) := by
    unfold det; ring
  have hh : 0 < t * det a b p := by
    rw [r]
    by_cases e : p.2 = b.2
    · have hg : p.1 ≠ b.1 := fun ex => hbp (Prod.ext ex.symm e.symm)
      have hp := mul_ne_zero ht (show p.2-a.2 ≠ 0 by omega)
      exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (mul_nonneg (by omega) hb)
    · have hp := mul_ne_zero ht (show p.2-b.2 ≠ 0 by omega)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) ha) (mul_pos (by omega) (by omega))
  rcases mul_pos_iff.mp hh with h'|h'
  · rw [pos_s h'.1, pos_s h'.2]
  · rw [neg_s h'.1, neg_s h'.2]

lemma extreme_y (v : ZMod n → Pt) (p : Pt) (t : ℤ) (ht : t ≠ 0)
    (hp : ∀ i, v i ≠ p) (h : ∀ i, 0 ≤ t * (p.2-(v i).2))
    (hy : ∀ i, (v i).2 ≠ (v (i+1)).2) : winding v p = 0 := by
  rw [← mul_zero (s t), ← side_sum_zero v p, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · have e := extreme_y_aux l (le_of_not_gt r) (hp _) (h _) (h _) ht (hy i)
    simp [ray,jump,l,r,e]
  · have e := extreme_y_aux r (le_of_not_gt l) (hp _) (h _) (h _) ht (hy i).symm
    rw [ray_rev]
    simp [ray,jump,l,r,e]
  · simp [ray,jump,l,r]

lemma extreme_x (v : ZMod n → Pt) (p : Pt) (j : ZMod n)
    (h : ∀ i, (v i).1 ≤ p.1) (hj : (v j).1 = p.1)
    (hu : Function.Injective (fun i => (v i).1)) : winding v p = 0 := by
  have e (a b : Pt) (ha : a.1 < p.1) (hb : b.1 = p.1) (hy : b.2 = (v j).2) :
      ray a b p = s (p.2 - (v j).2) := by
    have eq : det a b p = (p.1-a.1)*(p.2-(v j).2) := by unfold det; rw [hb,hy]; ring
    simp [ray, eq, s_scale (show 0 < p.1-a.1 by omega), jump, ha, hb]
  rw [← mul_zero (s (p.2-(v j).2)), ← side_sum_zero v p, mul_sum]
  apply sum_congr rfl
  intro i _
  have hi (k : ZMod n) (he : ¬(v k).1 < p.1) : v k = v j :=
    congrArg v (hu ((le_antisymm (h k) (le_of_not_gt he)).trans hj.symm))
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · rw [hi _ r, e _ _ l hj rfl]
    simp [jump,l,hj]
  · rw [hi _ l, ray_rev, e _ _ r hj rfl]
    simp [jump,r,hj]
  · simp [ray,jump,l,r]

def inside (N : ℤ) := Ioo (1 : ℤ) N ×ˢ Ioo (1 : ℤ) N

def vertices (v : ZMod n → Pt) := univ.image v

lemma perimeter (hn : 22 < n) (h : Valid n x y) {p : Pt}
    (hp : p ∈ grid n ×ˢ grid n) (hi : p ∉ inside n)
    (hv : p ∉ vertices (polygon n x y)) :
    winding (polygon n x y) p = 0 := by
  let v := polygon n x y
  have mem (i) : 1 ≤ (v i).1 ∧ (v i).1 ≤ n ∧ 1 ≤ (v i).2 ∧ (v i).2 ≤ n := by
    simpa only [v, grid, mem_Icc, and_assoc] using polygon_mem h i
  have ne (i) : v i ≠ p := fun e => hv (mem_image.mpr ⟨i,mem_univ _,e⟩)
  have hy (i) : (v i).2 ≠ (v (i+1)).2 := by
    intro he
    have he' : y i.val = y (i+1).val := Nat.cast_injective (R := ℤ) he
    exact index_ne (next_ne hn i).symm
      (h.2.1.injOn (ZMod.val_lt i) (ZMod.val_lt _) he')
  simp only [grid, inside, mem_product, mem_Icc, mem_Ioo] at hp hi
  change winding v p = 0
  by_cases l : p.1 = 1
  · apply sum_eq_zero
    intro i _
    simp [ray,jump,l,not_lt.mpr (mem i).1,not_lt.mpr (mem (i+1)).1]
  by_cases r : p.1 = n
  · obtain ⟨j,hj,he⟩ := h.1.surjOn (show n ∈ Set.Icc 1 n from ⟨by omega,le_rfl⟩)
    apply extreme_x v p (j : ZMod n) (fun i => by have := mem i; omega) _ (polygon_simple hn h).unique
    change j < n at hj
    simp [v,polygon,ZMod.val_natCast,Nat.mod_eq_of_lt hj,he,r]
  by_cases b : p.2 = 1
  · exact extreme_y v p (-1) (by decide) ne (fun i => by have := mem i; omega) hy
  · exact extreme_y v p 1 (by decide) ne (fun i => by have := mem i; omega) hy

def free (v : ZMod n → Pt) := inside n \ vertices v

def loss (v : ZMod n → Pt) := ∑ p ∈ free v, (2 - |winding v p|)

def outer (v : ZMod n → Pt) := vertices v \ inside n

lemma area_le (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) ≤ (n : ℤ)-2 + ∑ p ∈ free (polygon n x y), |winding (polygon n x y) p| := by
  let v := polygon n x y
  have inj : Function.Injective v := fun _ _ e => (polygon_simple hn h).unique (congrArg Prod.fst e)
  have sub : vertices v ⊆ grid n ×ˢ grid n := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (polygon_mem h i)
  have small : free v ⊆ grid n ×ˢ grid n \ vertices v := by
    intro p hp
    simp only [free, inside, grid, mem_sdiff, mem_product, mem_Ioo, mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1.le,hp.1.1.2.le⟩,⟨hp.1.2.1.le,hp.1.2.2.le⟩⟩, hp.2⟩
  have r : ∑ p ∈ free v, winding v p = ∑ p ∈ grid n ×ˢ grid n \ vertices v, winding v p := by
    apply sum_subset small
    intro p hp he
    obtain ⟨hg,hv⟩ := mem_sdiff.mp hp
    exact perimeter hn h hg (fun hi => he (mem_sdiff.mpr ⟨hi,hv⟩)) hv
  have z : |∑ p ∈ vertices v, winding v p| ≤ (n : ℤ)-2 := by
    unfold vertices
    rw [sum_image inj.injOn]
    exact vertex_bound (polygon_simple hn h)
  rw [polygon_area hn h, ← sum_sdiff sub, ← r, add_comm]
  exact (abs_add_le _ _).trans (add_le_add z (abs_sum_le_sum_abs _ _))

lemma area_loss (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) + loss (polygon n x y) ≤
      2*(n:ℤ)^2 - 9*((n:ℤ)-1) + 2*((outer (polygon n x y)).card:ℤ) - 3 := by
  let v := polygon n x y
  have inj : Function.Injective v := fun _ _ e => (polygon_simple hn h).unique (congrArg Prod.fst e)
  have sz : (vertices v).card = n := by
    rw [vertices, card_image_of_injective _ inj, card_univ, ZMod.card]
  have si : ((inside n).card : ℤ) = ((n : ℤ)-2)^2 := by
    unfold inside
    rw [card_product, Int.card_Ioo, Nat.cast_mul, pow_two]
    congr 1 <;> omega
  have sf : ((free v).card : ℤ) + n = ((outer v).card : ℤ) + (inside n).card := by
    have a := card_sdiff_add_card_inter (inside n) (vertices v)
    have b := card_sdiff_add_card_inter (vertices v) (inside n)
    rw [inter_comm] at b
    unfold free outer
    omega
  have e := area_le hn h
  unfold loss
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change ((free v).card : ℤ) + n = _ at sf
  dsimp [v] at sf
  linarith only [e,si,sf]

/-- A point strictly between the endpoints, with integer homogeneous weights. -/
structure Cut (a b q : Pt) : Prop where
  weights : ∃ u w : ℤ, 0 < u ∧ 0 < w ∧
    (u+w)*q.1 = u*a.1 + w*b.1 ∧ (u+w)*q.2 = u*a.2 + w*b.2

lemma Cut.sign {a b q : Pt} (e : Cut a b q) (c : Pt) :
    s (det a q c) = s (det a b c) := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det a q c = w * det a b c := by
    unfold det
    linear_combination (c.2-a.2) * hx - (c.1-a.1) * hy
  rw [← s_scale (add_pos hu hw), z, s_scale hw]

lemma Cut.between {a b q : Pt} (e : Cut a b q) (hab : a.1 ≠ b.1) :
    (a.1 < q.1 ∧ q.1 < b.1) ∨ (b.1 < q.1 ∧ q.1 < a.1) := by
  obtain ⟨u,w,hu,hw,hx,_⟩ := e.weights
  rcases lt_or_gt_of_ne hab with h|h
  · left
    constructor <;> apply lt_of_mul_lt_mul_left _ (add_pos hu hw).le
    · nlinarith [mul_pos hw (sub_pos.mpr h)]
    · nlinarith [mul_pos hu (sub_pos.mpr h)]
  · right
    constructor <;> apply lt_of_mul_lt_mul_left _ (add_pos hu hw).le
    · nlinarith [mul_pos hu (sub_pos.mpr h)]
    · nlinarith [mul_pos hw (sub_pos.mpr h)]

lemma Cut.keep {a b q c d : Pt} (e : Cut a b q)
    (h : 0 < det c d a * det c d b) : 0 < det c d a * det c d q := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det c d q = u * det c d a + w * det c d b := by
    unfold det
    linear_combination (d.1-c.1) * hy - (d.2-c.2) * hx
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact mul_pos ha (pos_of_mul_pos_right (z.symm ▸
      add_pos (mul_pos hu ha) (mul_pos hw hb)) (add_pos hu hw).le)
  · apply mul_pos_of_neg_of_neg ha
    apply neg_of_mul_neg_right _ (add_pos hu hw).le
    rw [z]
    exact add_neg (mul_neg_of_pos_of_neg hu ha) (mul_neg_of_pos_of_neg hw hb)

lemma Cut.prev {a b q c : Pt} (e : Cut a b q)
    (hab : a.1 ≠ b.1) (_hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) (hqc : q.1 ≠ c.1) :
    ray c a q + ray a q c = ray c a b + ray a b c := by
  have eq : s (det c a q) = s (det c a b) := by rw [rot c a q, rot c a b, e.sign]
  unfold ray
  rw [eq, e.sign, rot c a b, ← mul_add, ← mul_add]
  congr 1
  have := e.between hab
  unfold jump
  split_ifs <;> norm_num <;> omega

lemma Cut.disjoint {a b q c d : Pt} (e : Cut a b q)
    (h : ¬ (det a b c * det a b d ≤ 0 ∧ det c d a * det c d b ≤ 0)) :
    ¬ (det a q c * det a q d ≤ 0 ∧ det c d a * det c d q ≤ 0) := by
  intro ⟨h₁,h₂⟩
  apply h
  refine ⟨?_, le_of_not_gt fun f => (e.keep f).not_ge h₂⟩
  have hc := e.sign c
  have hd := e.sign d
  by_contra! z
  have hs (x y : ℤ) (he : s x = s y) : (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
    unfold s at he
    split_ifs at he <;> omega
  apply (not_lt_of_ge h₁)
  rw [mul_pos_iff, (hs _ _ hc).1,(hs _ _ hd).1,(hs _ _ hc).2,(hs _ _ hd).2]
  exact mul_pos_iff.mp z

lemma Cut.follow {a b q d : Pt} (e : Cut a b q) (h : det b d a ≠ 0) :
    0 < det b d a * det b d q := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det b d q = u * det b d a := by
    unfold det
    linear_combination (d.1-b.1) * hy - (d.2-b.2) * hx
  apply pos_of_mul_pos_right _ (add_pos hu hw).le
  rw [mul_left_comm, z, mul_left_comm]
  exact mul_pos hu (mul_self_pos.mpr h)

def Turns (v : ZMod n → Pt) : Prop :=
  ∀ i, det (v (i+1)) (v (i+1+1)) (v i) ≠ 0

-- Subdividing an edge at a point in a fresh column preserves the
-- corrected crossing count. Here we telescope just the changed terms.
lemma on_edge (h : Simple v) (ht : Turns v) (i : ZMod n) (q : Pt)
    (hq : ∀ j, q.1 ≠ (v j).1) (e : Cut (v i) (v (i+1)) q) :
    winding v q = count (hits v) i + turn (hits v) i := by
  have inj : ∀ {i j}, i ≠ j → (v i).1 ≠ (v j).1 := fun f g => f (h.unique g)
  let R (j : ZMod n) := ray (v i) q (v j)
  have eq (j : ZMod n) :
      ray (v j) (v (j+1)) q - hits v j i - (R (j+1) - R j) =
        if j = i-1 then turn (hits v) i else 0 := by
    by_cases hj : j = i-1
    · rw [if_pos hj]
      subst j
      have ne : i ≠ i-1 := fun f => next_ne h.size i
        ((congrArg (· + 1) f).trans (sub_add_cancel _ _))
      have hs := e.prev (inj (next_ne h.size i).symm) (inj ne) (inj (next_two h.size i)) (hq _)
      unfold turn hits R
      rw [sub_add_cancel, (ray_self _ _).2, (ray_self _ _).1]
      omega
    rw [if_neg hj]
    by_cases hij : i = j
    · subst j
      have z : s (det (v i) q (v (i+1))) = 0 := by rw [e.sign]; simp [det, mul_comm,s]
      have r : s (det (v i) (v (i+1)) q) = 0 := by
        rw [rot, flip q (v (i+1)), sneg, ← rot (v i) q (v (i+1)), z, neg_zero]
      unfold R hits
      rw [(ray_self _ _).1, (ray_self _ _).1]
      simp [ray,z,r]
    have hs : ¬ (det (v i) q (v j) * det (v i) q (v (j+1)) ≤ 0 ∧
        det (v j) (v (j+1)) (v i) * det (v j) (v (j+1)) q ≤ 0) := by
      by_cases he : i+1 = j
      · subst j
        exact fun w => (e.follow (ht i)).not_ge w.2
      exact e.disjoint (h.separated i j hij he fun f => hj (eq_sub_iff_add_eq.mpr f))
    have g := square (hq i).symm (inj (next_ne h.size j).symm) (inj hij)
      (inj (fun f => hj (eq_sub_iff_add_eq.mpr f.symm))) (hq _) (hq _) hs
    exact sub_eq_zero.mpr g
  have a := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, shift R, sum_ite_eq', mem_univ, if_true] at a
  unfold winding count
  omega

lemma on_edge_bound (h : Simple v) (ht : Turns v) (i : ZMod n) (q : Pt)
    (hq : ∀ j, q.1 ≠ (v j).1) (e : Cut (v i) (v (i+1)) q) : |winding v q| ≤ 1 := by
  have a := vertex_bound h
  rw [count_sum h.cross i, abs_mul, abs_of_pos (by have := h.size; omega : 0 < (n:ℤ)-2)] at a
  rw [on_edge h ht i q hq e]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ)-2 by have := h.size; omega)
  rwa [mul_one]

lemma Cut.zero {a b q : Pt} (e : Cut a b q) : det a b q = 0 := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  apply mul_left_cancel₀ (add_pos hu hw).ne'
  unfold det
  linear_combination (b.1-a.1) * hy - (b.2-a.2) * hx

lemma Cut.straddle {a b q c d : Pt} (e : Cut a b q) (g : Cut c d q) :
    det c d a * det c d b ≤ 0 := by
  by_contra! f
  have he := e.keep f
  rw [g.zero, mul_zero] at he
  exact lt_irrefl _ he

lemma Cut.no_next {a b q d : Pt} (e : Cut a b q) (f : Cut b d q) (h : det b d a ≠ 0) :
    False := by
  have he := e.follow h
  rw [f.zero, mul_zero] at he
  exact lt_irrefl _ he

omit [NeZero n] in
lemma cut_unique (h : Simple v) (ht : Turns v) {i j : ZMod n} {q : Pt}
    (e : Cut (v i) (v (i+1)) q) (f : Cut (v j) (v (j+1)) q) : i = j := by
  by_contra hij
  by_cases hp : i+1 = j
  · subst j; exact e.no_next f (ht i)
  by_cases hq : j+1 = i
  · subst i; exact f.no_next e (ht j)
  exact h.separated i j hij hp hq ⟨f.straddle e, e.straddle f⟩

lemma ray_at_height {a b : Pt} {X Y : ℤ} (e : Cut a b (X,Y)) (hab : a.1 ≠ b.1)
    (y : ℤ) : ray a b (X,y) = s (y-Y) * jump a b (X,y) := by
  have z : det a b (X,y) = (b.1-a.1)*(y-Y) := by
    have g := e.zero
    unfold det at *
    linear_combination g
  unfold ray
  rw [z]
  rcases e.between hab with ⟨l,r⟩ | ⟨l,r⟩
  · change a.1 < X at l
    change X < b.1 at r
    simp [s_scale (show 0 < b.1-a.1 by omega), jump,l,r.not_gt]
  · change b.1 < X at l
    change X < a.1 at r
    rw [show (b.1-a.1)*(y-Y) = -((a.1-b.1)*(y-Y)) by ring,
      sneg,s_scale (by omega)]
    simp [jump,l,r.not_gt]

def Active (v : ZMod n → Pt) (X : ℤ) (i : ZMod n) :=
  jump (v i) (v (i+1)) (X,0) ≠ 0

-- Compare the query to the highest crossing at or below it. Only
-- that one edge can change its contribution.
lemma fresh_bound (h : Simple v) (ht : Turns v) (X y : ℤ)
    (fresh : ∀ i, X ≠ (v i).1) (Y : ZMod n → ℤ)
    (cross : ∀ i, Active v X i → Cut (v i) (v (i+1)) (X,Y i)) :
    |winding v (X,y)| ≤ 2 := by
  classical
  let J (i : ZMod n) := jump (v i) (v (i+1)) (X,0)
  have f (i : ZMod n) (z : ℤ) : ray (v i) (v (i+1)) (X,z) = s (z-Y i) * J i := by
    by_cases hi : Active v X i
    · exact ray_at_height (cross i hi) (fun g => next_ne h.size i (h.unique g.symm)) _
    · have he : J i = 0 := not_ne_iff.mp hi
      rw [he,mul_zero]
      change s _ * |J i| = 0
      simp [he]
  let B := univ.filter (fun i => Active v X i ∧ Y i ≤ y)
  by_cases hb : B.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image B Y hb
    obtain ⟨hai,hyi⟩ := (mem_filter.mp hi).2
    have w := on_edge_bound h ht i _ fresh (cross i hai)
    have diff (j : ZMod n) :
        ray (v j) (v (j+1)) (X,y) - ray (v j) (v (j+1)) (X,Y i) =
        if j = i then s (y-Y i) * J i else 0 := by
      rw [f, f]
      by_cases hj : j = i
      · subst j; simp [s]
      rw [if_neg hj]
      by_cases ha : Active v X j
      · have he : Y j ≠ Y i := by
          intro g
          have t := cross j ha
          rw [g] at t
          exact hj (cut_unique h ht t (cross i hai))
        by_cases hy : Y j ≤ y
        · have := hm j (mem_filter.mpr ⟨mem_univ _,ha,hy⟩)
          rw [pos_s (by omega : 0 < y-Y j),pos_s (by omega : 0 < Y i-Y j),sub_self]
        · rw [neg_s (by omega : y-Y j < 0),neg_s (by omega : Y i-Y j < 0),sub_self]
      · have he : J j = 0 := not_ne_iff.mp ha
        simp [he]
    have g := sum_congr (s₁ := univ) rfl (fun j _ => diff j)
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at g
    have le : |s (y-Y i) * J i| ≤ 1 := by
      unfold s J jump
      split_ifs <;> norm_num
    unfold winding at *
    rw [abs_le] at w le ⊢
    omega
  · have he (i : ZMod n) : ray (v i) (v (i+1)) (X,y) = -J i := by
      rw [f]
      by_cases ha : Active v X i
      · have hy : ¬ Y i ≤ y := fun e => hb ⟨i,mem_filter.mpr ⟨mem_univ _,ha,e⟩⟩
        rw [neg_s (by omega : y-Y i < 0),neg_one_mul]
      · have hj : J i = 0 := not_ne_iff.mp ha
        simp [hj]
    unfold winding
    simp_rw [he]
    rw [sum_neg_distrib, show ∑ i, J i = 0 from side_sum_zero v (X,0)]
    norm_num

def dil (k : ℤ) (p : Pt) : Pt := (k*p.1,k*p.2)

lemma dil_det (a b c : Pt) (k : ℤ) :
    det (dil k a) (dil k b) (dil k c) = (k*k) * det a b c := by
  unfold det dil
  ring

omit [NeZero n] in
lemma dil_simple (h : Simple v) {k : ℤ} (hk : 0 < k) : Simple (dil k ∘ v) where
  size := h.size
  unique _ _ e := h.unique (mul_left_cancel₀ hk.ne' e)
  separated i j he hp hq := by
    have hv := h.separated i j he hp hq
    have eq (u w : ℤ) : (k*k*u) * (k*k*w) ≤ 0 ↔ u*w ≤ 0 := by
      rw [show k*k*u*(k*k*w) = (k*k*(k*k))*(u*w) by ring]
      have hp : 0 < k*k*(k*k) := by positivity
      exact ⟨fun g => le_of_not_gt (fun f => (mul_pos hp f).not_ge g),
        mul_nonpos_of_nonneg_of_nonpos hp.le⟩
    simpa only [Function.comp_apply, dil_det, eq] using hv

omit [NeZero n] in
lemma dil_turn (h : Turns v) {k : ℤ} (hk : 0 < k) : Turns (dil k ∘ v) := by
  intro i
  simp only [Function.comp_apply, dil_det]
  exact mul_ne_zero (by positivity) (h i)

lemma dil_jump (a b p : Pt) {k : ℤ} (hk : 0 < k) :
    jump (dil k a) (dil k b) (dil k p) = jump a b p := by
  simp only [jump,dil,mul_lt_mul_iff_right₀ hk]

lemma dil_wind (v : ZMod n → Pt) (p : Pt) {k : ℤ} (hk : 0 < k) :
    winding (dil k ∘ v) (dil k p) = winding v p := by
  simp only [winding,Function.comp_apply,ray,dil_det,dil_jump _ _ _ hk,s_scale (mul_pos hk hk)]

lemma cut_scaled {a b : Pt} {k X : ℤ} (l : a.1 < X) (r : X < b.1)
    (hd : b.1 - a.1 ∣ k) : ∃ Y, Cut (dil k a) (dil k b) (k*X,Y) := by
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d*((b.1-X)*a.2+(X-a.1)*b.2),⟨b.1-X,X-a.1,by omega,by omega,?_,?_⟩⟩ <;>
    unfold dil <;> ring

lemma wind_fresh (h : Simple v) (ht : Turns v) (p : Pt) (hp : ∀ i, p.1 ≠ (v i).1) :
    |winding v p| ≤ 2 := by
  let dx (i : ZMod n) := (v (i+1)).1 - (v i).1
  let k := ∏ i, |dx i|
  have hk : 0 < k := by
    apply prod_pos
    intro i _
    exact abs_pos.mpr (sub_ne_zero.mpr (fun e => next_ne h.size i (h.unique e)))
  have hd (i) : dx i ∣ k := by
    have f : |dx i| ∣ k := dvd_prod_of_mem (fun i => |dx i|) (mem_univ i)
    simpa using f
  have a (i) : ∃ Y, Active (dil k ∘ v) (k*p.1) i →
      Cut (dil k (v i)) (dil k (v (i+1))) (k*p.1,Y) := by
    by_cases he : Active (dil k ∘ v) (k*p.1) i
    · have g : jump (v i) (v (i+1)) p ≠ 0 := by rw [← dil_jump _ _ _ hk]; exact he
      have f := hp i
      have f' := hp (i+1)
      by_cases l : (v i).1 < p.1
      · have r : p.1 < (v (i+1)).1 := by unfold jump at g; split_ifs at g <;> omega
        obtain ⟨Y,hY⟩ := cut_scaled l r (hd i)
        exact ⟨Y,fun _ => hY⟩
      · have r : (v (i+1)).1 < p.1 := by unfold jump at g; split_ifs at g <;> omega
        obtain ⟨Y,⟨u,w,hu,hw,hx,hy⟩⟩ := cut_scaled r (by exact lt_of_le_of_ne (le_of_not_gt l) f)
          (show (v i).1 - (v (i+1)).1 ∣ k by rw [← neg_sub,neg_dvd]; exact hd i)
        exact ⟨Y, fun _ => ⟨w,u,hw,hu,by rw [add_comm w, hx, add_comm],by rw [add_comm w,hy,add_comm]⟩⟩
    · exact ⟨0,fun ha => (he ha).elim⟩
  choose Y hY using a
  rw [← dil_wind v p hk]
  exact fresh_bound (dil_simple h hk) (dil_turn ht hk) _ _
    (fun i e => hp i (mul_left_cancel₀ hk.ne' e)) Y hY

-- Scale the grid and move slightly to the left, preserving the half-open
-- convention. Average an upward and a downward perturbation to handle ties.
def probe (k t : ℤ) (p : Pt) : Pt := (k*p.1-1,k*p.2+t)

lemma probe_lt {k : ℤ} (hk : 1 < k) (x y : ℤ) : k*x < k*y-1 ↔ x < y := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by omega : k*x < k*y) (by omega)
  · intro h
    have u := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (show 0 ≤ k by omega)
    rw [mul_add,mul_one] at u
    omega

lemma probe_fresh {k : ℤ} (hk : 1 < k) (x y : ℤ) : k*y-1 ≠ k*x := by
  by_cases h : x < y
  · have := (probe_lt hk x y).mpr h
    omega
  · have := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ k by omega)
    omega

lemma probe_ray {k : ℤ} (hk : 1 < k) (a b p : Pt) (t : ℤ) :
    ray (dil k a) (dil k b) (probe k t p) =
      s (k * det a b p + ((b.1-a.1)*t + (b.2-a.2))) * |jump a b p| := by
  have he : det (dil k a) (dil k b) (probe k t p) =
      k*(k * det a b p + ((b.1-a.1)*t + (b.2-a.2))) := by unfold det dil probe; ring
  unfold ray
  rw [he, s_scale (by omega)]
  simp only [jump, dil, probe, probe_lt hk]

lemma pair_sign {k u w z : ℤ} (hu : |u| < k) (hw : |w| < k) (h : s u = -s w) :
    s (k*z+u) + s (k*z+w) = 2*s z := by
  rw [abs_lt] at hu hw
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh : k*z ≤ k*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_neg_one] at hh
    rw [neg_s hz, neg_s (by omega : k*z+u < 0),neg_s (by omega : k*z+w < 0)]
    norm_num
  · rw [hz,mul_zero,zero_add,zero_add,h]
    simp [s]
  · have hh : k*1 ≤ k*z := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_one] at hh
    rw [pos_s hz, pos_s (by omega : 0 < k*z+u),pos_s (by omega : 0 < k*z+w)]
    norm_num

lemma offset {N a b : ℤ} (ha : |a| < N) (hb : |b| < N) (hne : a ≠ 0) :
    |a*N+b| < N*N+N ∧ |a*(-N)+b| < N*N+N ∧ s (a*N+b) = -s (a*(-N)+b) := by
  have hn : 0 < N := lt_of_le_of_lt (abs_nonneg _) ha
  have hm : |a*N| < N*N := by simpa only [abs_mul,abs_of_pos hn] using
    (show |a| * N < N*N from mul_lt_mul_of_pos_right ha hn)
  rw [abs_lt] at hm hb
  rw [mul_neg]
  refine ⟨abs_lt.mpr (by omega),abs_lt.mpr (by omega),?_⟩
  rcases lt_or_gt_of_ne hne with e|e
  · have hg := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hn.le
    rw [neg_one_mul] at hg
    rw [neg_s (by omega : a*N+b < 0),pos_s (by omega : 0 < -(a*N)+b)]
  · have hg := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hn.le
    rw [one_mul] at hg
    rw [pos_s (by omega : 0 < a*N+b),neg_s (by omega : -(a*N)+b < 0)]
    norm_num

lemma winding_bound (h : Simple v) (ht : Turns v)
    (hv : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n) (p : Pt) :
    |winding v p| ≤ 2 := by
  let N : ℤ := n
  let k := N*N+N
  have hn := h.size
  have hk : 1 < k := by unfold k N; nlinarith
  have b (t : ℤ) : |winding (dil k ∘ v) (probe k t p)| ≤ 2 :=
    wind_fresh (dil_simple h (by omega)) (dil_turn ht (by omega)) _ (fun _ => probe_fresh hk _ _)
  have eq : winding (dil k ∘ v) (probe k N p) + winding (dil k ∘ v) (probe k (-N) p) =
      2 * winding v p := by
    unfold winding
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have a := hv i
    have c := hv (i+1)
    simp only [grid,mem_Icc] at a c
    obtain ⟨l,r,e⟩ := offset (N:=N) (a := (v (i+1)).1-(v i).1) (b := (v (i+1)).2-(v i).2)
      (by rw [abs_lt]; unfold N; omega) (by rw [abs_lt]; unfold N; omega)
      (sub_ne_zero.mpr fun g => next_ne h.size i (h.unique g))
    simp only [Function.comp_apply,probe_ray hk]
    rw [← add_mul, pair_sign l r e, mul_assoc]
    rfl
  have b₁ := b N
  have b₂ := b (-N)
  rw [abs_le] at b₁ b₂ ⊢
  omega

lemma polygon_turns (hn : 22 < n) (h : Valid n x y) : Turns (polygon n x y) := by
  intro i
  have g := h.2.2.1 i.val (ZMod.val_lt i) (i+1).val (ZMod.val_lt _)
    (index_ne (next_ne hn i).symm)
  rw [← rot]
  simp only [det,polygon,succ_val]
  simp only [cr,succ_val] at g
  intro e
  apply g
  linear_combination e

def quad (a p : Pt) : ℤ :=
  |(if a.1 < p.1 then (1:ℤ) else 0) - (if a.2 < p.2 then 1 else 0)|

lemma across {a b p : Pt} (ha : a.1 < p.1) (hb : p.1 ≤ b.1)
    (hy : p.2 ≤ a.2) (hz : p.2 ≤ b.2) (hne : b ≠ p) (hh : a.2 ≠ b.2) :
    s (det a b p) = -1 := by
  have t := extreme_y_aux ha hb hne (t:=-1) (by omega) (by omega) (by decide) hh
  exact t.trans (by decide)

lemma across' {a b p : Pt} (ha : a.1 < p.1) (hb : p.1 ≤ b.1)
    (hy : a.2 < p.2) (hz : b.2 < p.2) (hne : b ≠ p) (hh : a.2 ≠ b.2) :
    s (det a b p) = 1 := by
  have t := extreme_y_aux ha hb hne (t:=1) (by omega) (by omega) (by decide) hh
  exact t.trans (by decide)

lemma swap_det (a b p : Pt) : det a.swap b.swap p.swap = -det a b p := by
  unfold det
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

lemma swap_base {a b p : Pt} (hy : a.2 ≠ b.2) (ha : a ≠ p) (hb : b ≠ p)
    (g : a.2 < p.2 ↔ b.2 < p.2) : ray a b p = quad b p - quad a p := by
  have e (c d : Pt) (hn : d ≠ p) (hne : c.2 ≠ d.2)
      (l : c.1 < p.1) (r : ¬ d.1 < p.1)
      (k : c.2 < p.2 ↔ d.2 < p.2) :
      ray c d p = quad d p - quad c p := by
    by_cases g : d.2 < p.2
    · have z := across' l (le_of_not_gt r) (k.mpr g) g hn hne
      norm_num [ray,jump,quad,l,r,g,k.mpr g,z]
    · have f : ¬ c.2 < p.2 := mt k.mp g
      have z := across l (le_of_not_gt r) (le_of_not_gt f) (le_of_not_gt g) hn hne
      norm_num [ray,jump,quad,l,r,g,f,z]
  by_cases l : a.1 < p.1 <;> by_cases r : b.1 < p.1
  · simp [ray,jump,quad,g,l,r]
  · exact e a b hb hy l r g
  · rw [ray_rev, e b a ha hy.symm r l g.symm]; ring
  · simp [ray,jump,quad,g,l,r]

lemma swap_ray {a b p : Pt} (hx : a.1 ≠ b.1) (hy : a.2 ≠ b.2)
    (ha : a ≠ p) (hb : b ≠ p) :
    ray a b p + ray a.swap b.swap p.swap = quad b p - quad a p := by
  by_cases g : a.2 < p.2 ↔ b.2 < p.2
  · rw [swap_base hy ha hb g]
    simp [ray,jump,g]
  by_cases j : a.1 < p.1 ↔ b.1 < p.1
  · have sa : a.swap ≠ p.swap := fun h => ha (Prod.swap_injective h)
    have sb : b.swap ≠ p.swap := fun h => hb (Prod.swap_injective h)
    have q (c : Pt) : quad c.swap p.swap = quad c p := by
      simp only [quad,Prod.fst_swap,Prod.snd_swap]; rw [abs_sub_comm]
    rw [swap_base (a:=a.swap) (b:=b.swap) hx sa sb j,q,q]
    simp [ray,jump,j]
  simp only [ray,jump,quad,swap_det,sneg,Prod.fst_swap]
  split_ifs <;> norm_num <;> tauto

def Separate (v : ZMod n → Pt) := ∀ i, (v i).1 ≠ (v (i+1)).1 ∧ (v i).2 ≠ (v (i+1)).2

lemma swap_wind (p : Pt) (h : Separate v) (hp : ∀ i, v i ≠ p) :
    winding (Prod.swap ∘ v) p.swap = -winding v p := by
  have e (i : ZMod n) := swap_ray (h i).1 (h i).2 (hp i) (hp (i+1))
  have g := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_sub_distrib,shift (fun i => quad (v i) p) 1] at g
  simp only [winding,Function.comp_apply]
  omega

def reflect (n : ℕ) (a : ℤ) := (n:ℤ)+1-a
def up (n : ℕ) (a : Pt) : Pt := (a.1,reflect n a.2)
def mirrorPt (n : ℕ) (a : Pt) : Pt := (reflect n a.1,a.2)
def rev (v : ZMod n → Pt) := up n ∘ v
def tr (v : ZMod n → Pt) := Prod.swap ∘ v
def mir (v : ZMod n → Pt) := mirrorPt n ∘ v

lemma rev_wind (v : ZMod n → Pt) (p : Pt) :
    winding (rev v) (up n p) = -winding v p := by
  have e (a b : Pt) : det (up n a) (up n b) (up n p) = -det a b p := by
    unfold det up reflect
    ring
  simp only [winding,rev,Function.comp_apply,ray,e,sneg,jump,neg_mul,sum_neg_distrib]
  rfl

-- Vertices have already been counted. Each other interior grid point
-- contributes the difference between two and its absolute crossing count.
def fee (v : ZMod n → Pt) (p : Pt) :=
  if p ∈ vertices v then (0:ℤ) else 2-|winding v p|

def bot (v : ZMod n → Pt) :=
  if (1,1) ∈ vertices v then (2:ℤ) else 0

def bill (v : ZMod n → Pt) := bot v + fee v (2,2) + fee v (2,3) + fee v (3,2) + fee v (3,3)

lemma tr_mem (p : Pt) : p.swap ∈ vertices (tr v) ↔ p ∈ vertices v := by
  simp [vertices,tr]

lemma rev_mem (p : Pt) : up n p ∈ vertices (rev v) ↔ p ∈ vertices v := by
  have he : Function.Injective (up n) := by
    intro a b h
    simp only [up,reflect,Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  simp only [vertices,mem_image,rev,Function.comp_apply,he.eq_iff]

lemma rev_fee (p : Pt) : fee (rev v) (up n p) = fee v p := by
  simp only [fee,rev_mem,rev_wind,abs_neg]

lemma tr_fee (h : Separate v) (p : Pt) : fee (tr v) p.swap = fee v p := by
  unfold fee
  simp only [tr_mem]
  split
  · rfl
  next he =>
    have hp (i) : v i ≠ p := fun e => he (mem_image.mpr ⟨i,mem_univ _,e⟩)
    rw [tr,swap_wind p h hp,abs_neg]

lemma mir_fee (h : Separate v) (p : Pt) : fee (mir v) (mirrorPt n p) = fee v p := by
  have hs : Separate (rev (tr v)) := by
    intro i
    have hi := h i
    simp only [rev,tr,Function.comp_apply,up,reflect,Prod.fst_swap,Prod.snd_swap]
    exact ⟨hi.2,by omega⟩
  exact (tr_fee hs (up n p.swap)).trans ((rev_fee p.swap).trans (tr_fee h p))

lemma tr_bill (h : Separate v) : bill (tr v) = bill v := by
  have e (a b : ℤ) : fee (tr v) (a,b) = fee v (b,a) := tr_fee h (b,a)
  have f : bot (tr v) = bot v := by
    unfold bot
    simp only [show (1,1) ∈ vertices (tr v) ↔ (1,1) ∈ vertices v from tr_mem (1,1)]
  unfold bill
  rw [f,e,e,e,e]
  ring

-- Consequences of a putative counterexample in any orientation of
-- the square. The last inequality charges two for each occupied corner.
structure Board (v : ZMod n → Pt) : Prop where
  size : 22 < n
  bounds : ∀ i, 1 ≤ (v i).1 ∧ (v i).1 ≤ n ∧ 1 ≤ (v i).2 ∧ (v i).2 ≤ n
  xi : Function.Injective (fun i => (v i).1)
  yi : Function.Injective (fun i => (v i).2)
  nonneg : ∀ p, 0 ≤ fee v p
  small : ∀ S : Finset Pt, S ⊆ inside n → ∑ p ∈ S, fee v p ≤ 4
  low : bill v + bill (rev v) + bill (mir v) + bill (rev (mir v)) ≤ 4

lemma Board.sep (h : Board v) : Separate v := fun i =>
  ⟨fun e => next_ne h.size i (h.xi e.symm),fun e => next_ne h.size i (h.yi e.symm)⟩

omit [NeZero n] in
lemma rev_rev (v : ZMod n → Pt) : rev (rev v) = v := by
  funext i
  simp [rev,up,reflect]

lemma Board.flipY (h : Board v) : Board (rev v) where
  size := h.size
  bounds i := by
    have := h.bounds i
    simp only [rev,up,Function.comp_apply,reflect]; omega
  xi := h.xi
  yi := by
    intro i j he
    apply h.yi
    simp only [rev,up,Function.comp_apply,reflect] at he
    dsimp
    omega
  nonneg p := by
    have eq : up n (up n p) = p := by simp [up,reflect]
    rw [← eq,rev_fee]
    exact h.nonneg _
  small S hs := by
    have eq (p : Pt) : fee (rev v) p = fee v (up n p) := by
      rw [← rev_fee,rev_rev]
    have he : Function.Injective (up n) := by
      intro a b g
      simp only [up,reflect,Prod.mk.injEq] at g
      exact Prod.ext g.1 (by omega)
    simp_rw [eq]
    rw [← sum_image he.injOn]
    apply h.small
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have t := hs hq
    simp only [inside,mem_product,mem_Ioo,up,reflect] at t ⊢
    omega
  low := by
    change bill (rev v) + bill (rev (rev v)) + bill (rev (mir v)) + bill (rev (rev (mir v))) ≤ 4
    rw [rev_rev,rev_rev]
    linarith only [h.low]

lemma Board.transpose (h : Board v) : Board (tr v) where
  size := h.size
  bounds i := by
    have := h.bounds i
    simp only [tr,Function.comp_apply,Prod.fst_swap,Prod.snd_swap]; omega
  xi := h.yi
  yi := h.xi
  nonneg p := (h.nonneg p.swap).trans_eq (tr_fee h.sep p.swap).symm
  small S hs := by
    have eq (p : Pt) : fee (tr v) p = fee v p.swap := tr_fee h.sep p.swap
    simp_rw [eq]
    rw [← sum_image Prod.swap_injective.injOn]
    apply h.small
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have t := hs hq
    simp only [inside,mem_product,mem_Ioo,Prod.fst_swap,Prod.snd_swap] at t ⊢
    tauto
  low := by
    have sm : Separate (mir v) := by
      intro i
      have hi := h.sep i
      simp only [mir,mirrorPt,Function.comp_apply,reflect]
      exact ⟨by omega,hi.2⟩
    have sr : Separate (rev (mir v)) := by
      intro i
      have hi := h.sep i
      simp only [rev,up,mir,mirrorPt,Function.comp_apply,reflect]
      omega
    change bill (tr v) + bill (tr (mir v)) + bill (tr (rev v)) + bill (tr (rev (mir v))) ≤ 4
    rw [tr_bill h.sep,tr_bill sm,tr_bill h.flipY.sep,tr_bill sr]
    linarith only [h.low]

lemma Board.flipX (h : Board v) : Board (mir v) := h.transpose.flipY.transpose

def Adj (i j : ZMod n) := i+1 = j ∨ j+1 = i

omit [NeZero n] in
lemma Adj.sym {i j : ZMod n} (h : Adj i j) : Adj j i := h.symm

omit [NeZero n] in
lemma Adj.two {i a b c : ZMod n} (ha : Adj i a) (hb : Adj i b) (hc : Adj i c)
    (h : a ≠ b) : c = a ∨ c = b := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> grind

lemma lower (p : Pt) (h : winding v p ≠ 0) :
    ∃ i j, Adj i j ∧ (v i).1 < p.1 ∧ p.1 ≤ (v j).1 ∧ 0 ≤ det (v i) (v j) p := by
  by_contra! g
  apply h
  rw [← neg_zero,← side_sum_zero v p,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · have e := g i (i+1) (.inl rfl) l (le_of_not_gt r)
    simp [ray,jump,l,r,neg_s e]
  · have e := g (i+1) i (.inr rfl) r (le_of_not_gt l)
    rw [ray_rev]
    simp [ray,jump,l,r,neg_s e]
  · simp [ray,jump,l,r]

lemma live (p : Pt) (h : fee v p < 2) (ne : ∀ i, v i ≠ p) : winding v p ≠ 0 := by
  have g : p ∉ vertices v := by
    intro hp
    obtain ⟨i,_,hi⟩ := mem_image.mp hp
    exact ne i hi
  intro e
  simp [fee,g,e] at h

lemma Board.near (h : Board v) :
    ∃ i j, Adj i j ∧ (v i).1 = 1 ∧ 2 ≤ (v j).1 ∧
      ((v j).1-2)*((v i).2-5) + ((v j).2-5) ≤ 0 := by
  let S := ({(2,2),(2,3),(2,4),(2,5)} : Finset Pt)
  have hn := h.size
  have hs : S ⊆ inside n := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [inside,mem_product,mem_Ioo] <;> omega
  have ex : ∃ p ∈ S, winding v p ≠ 0 := by
    by_contra! g
    have u (a : ℤ) (ha : (2,a) ∈ S) :
        fee v (2,a) = 2 - (if (2,a) ∈ vertices v then 2 else 0) := by
      simp [fee,g _ ha]; split <;> norm_num
    have ub := h.small S hs
    have eq : ∑ p ∈ S, fee v p = fee v (2,2)+fee v (2,3)+fee v (2,4)+fee v (2,5) := by
      norm_num [S,add_assoc]
    rw [eq,u 2 (by simp [S]),u 3 (by simp [S]),u 4 (by simp [S]),u 5 (by simp [S])] at ub
    have uni (a b : ℤ) (ea : (2,a) ∈ vertices v) (eb : (2,b) ∈ vertices v) : a = b := by
      obtain ⟨i,_,ei⟩ := mem_image.mp ea
      obtain ⟨j,_,ej⟩ := mem_image.mp eb
      have he := h.xi (show (v i).1 = (v j).1 by rw [ei,ej])
      rw [he,ej] at ei
      exact (congrArg Prod.snd ei).symm
    split_ifs at ub <;> first | omega | grind
  obtain ⟨p,hp,hw⟩ := ex
  obtain ⟨i,j,ha,hl,hr,he⟩ := lower p hw
  have hxy : p.1 = 2 ∧ p.2 ≤ 5 := by
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have hi := h.bounds i
  have l : (v i).1 = 1 := by omega
  refine ⟨i,j,ha,l,by omega,?_⟩
  unfold det at he
  rw [l,hxy.1] at he
  nlinarith [mul_nonneg (show 0 ≤ (v j).1-1 by omega) (show 0 ≤ 5-p.2 by omega)]

-- The long edge at the left, indexed from its lower end. Reflections
-- and transposition transport this description to all four sides.
def Along (v : ZMod n → Pt) (i j : ZMod n) : Prop :=
  Adj i j ∧ (v i).1 + (v j).1 = 3 ∧ (v i).2 ≤ 9 ∧ (n:ℤ)-8 ≤ (v j).2

lemma Board.along (h : Board v) : ∃ i j, Along v i j := by
  obtain ⟨i,j,e,a,b,c⟩ := h.near
  obtain ⟨i',k,f,d,g,z⟩ := h.flipY.near
  simp only [rev,Function.comp_apply,up,reflect] at d g z
  have he := h.xi (d.trans a.symm)
  subst i'
  have hn := h.size
  have s := h.bounds j
  have t := h.bounds k
  have u := h.bounds i
  have l : (v j).1 = 2 ∧ (v j).2 ≤ 5 ∨ 3 ≤ (v j).1 ∧ (v i).2 ≤ 9 := by
    by_cases p : (v j).1 = 2
    · rw [p] at c
      left; exact ⟨p,by norm_num at c; omega⟩
    · right
      refine ⟨by omega,?_⟩
      by_contra! r
      nlinarith [mul_nonneg (show 0 ≤ (v j).1-3 by omega) (show 0 ≤ (v i).2-5 by omega)]
  have r : (v k).1 = 2 ∧ (n:ℤ)-4 ≤ (v k).2 ∨ 3 ≤ (v k).1 ∧ (n:ℤ)-8 ≤ (v i).2 := by
    by_cases p : (v k).1 = 2
    · rw [p] at z
      left; exact ⟨p,by norm_num at z; omega⟩
    · right
      refine ⟨by omega,?_⟩
      by_contra! q
      nlinarith [mul_nonneg (show 0 ≤ (v k).1-3 by omega) (show 0 ≤ (n:ℤ)-4-(v i).2 by omega)]
  rcases l with l|l <;> rcases r with r|r
  · have hj := h.xi (l.1.trans r.1.symm)
    subst k
    omega
  · exact ⟨j,i,e.sym,by omega,by omega,by omega⟩
  · exact ⟨i,k,f,by omega,by omega,by omega⟩
  · omega

lemma Board.noFar (h : Board v) {i j k : ZMod n} (e : Along v i j)
    (hj : (v j).1 = 1) (hk : (v k).1 = 3) (hl : (v k).2 ≤ 2) (a : Adj j k) : False := by
  obtain ⟨b,c,bc,bx,cx,z⟩ := h.flipY.near
  simp only [rev,Function.comp_apply,up,reflect] at bx cx z
  have hb := h.xi (bx.trans hj.symm)
  subst b
  have hn := h.size
  have bj := h.bounds j
  obtain ⟨ij,s,t,_⟩ := e
  have ne : i ≠ k := by intro g; subst k; omega
  rcases ij.sym.two a bc ne with rfl|rfl
  · rw [show (v c).1 = 2 by omega] at z
    norm_num at z
    omega
  · rw [hk] at z
    norm_num at z
    omega

variable {i j k l : ZMod n}

omit [NeZero n] in
lemma Along.back (a : Along v i j) : Along (rev v) j i := by
  obtain ⟨e,f,g,h⟩ := a
  exact ⟨e.sym,by simp [rev,up]; omega,by simp [rev,up,reflect]; omega,
    by simp [rev,up,reflect]; omega⟩

lemma Board.first (h : Board v) (a : Along v i j) {t : ZMod n} (hx : (v t).1 ≤ 2) :
    t = i ∨ t = j := by
  have m := h.bounds i
  have w := h.bounds j
  have r := h.bounds t
  have e := a.2.1
  by_cases p : (v t).1 = (v i).1
  · exact .inl (h.xi p)
  · exact .inr (h.xi (by dsimp; omega))

lemma Board.inner (h : Board v) (a : Along v i j) (b : Along (tr v) k l) (ne : i ≠ k) :
    3 ≤ (v k).1 := by
  by_contra! e
  rcases h.first a (show (v k).1 ≤ 2 by omega) with f|f
  · exact ne f.symm
  · have u := h.bounds l
    have hn := h.size
    have m := a.2.2.2
    have s : (v k).2 + (v l).2 = 3 := b.2.1
    subst k
    omega

lemma Board.bill_nn (h : Board v) : 0 ≤ bill v := by
  have e : 0 ≤ bot v := by unfold bot; split <;> omega
  unfold bill
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg e (h.nonneg _)) (h.nonneg _))
    (h.nonneg _)) (h.nonneg _)

lemma Board.row (h : Board v) (a : Along v i j) {y : ℤ} (hy : y ≤ 3)
    (big : y < (v i).2 ∨ (v i).1 = 1) (cheap : fee v (2,y) < 2) :
    (v i).1 = 1 ∧ ∃ t, Adj i t ∧ 3 ≤ (v t).1 ∧
      ((v t).1-2)*((v i).2-y) + ((v t).2-y) ≤ 0 := by
  have hn := h.size
  obtain ⟨ha,he,hlo,hhi⟩ := a
  have aa : Along v i j := ⟨ha,he,hlo,hhi⟩
  have hi := h.bounds i
  have hj := h.bounds j
  have w : winding v (2,y) ≠ 0 := by
    apply live _ cheap
    intro t ht
    have xt : (v t).1 = 2 := congrArg Prod.fst ht
    have yt : (v t).2 = y := congrArg Prod.snd ht
    rcases h.first aa (t:=t) xt.le with rfl|rfl <;> omega
  obtain ⟨u,t,e,f,g,r⟩ := lower _ w
  change (v u).1 < 2 at f
  change 2 ≤ (v t).1 at g
  have bu := h.bounds u
  have bt := h.bounds t
  have z : ((v t).1-2)*((v u).2-y) + ((v t).2-y) ≤ 0 := by
    unfold det at r
    rw [show (v u).1 = 1 by omega] at r
    dsimp at r
    linarith only [r]
  have ge : 3 ≤ (v t).1 := by
    by_contra! m
    rw [show (v t).1 = 2 by omega] at z
    norm_num at z
    rcases h.first aa (t:=t) (by omega) with rfl|rfl <;> omega
  rcases h.first aa (t:=u) (by omega) with hu|hu
  · subst u; exact ⟨by omega,t,e,ge,z⟩
  · subst u
    nlinarith [mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v j).2-y by omega)]

lemma Board.corner (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) (cheap : fee v (2,2) < 2) :
    (v i).1 = 1 ∧ (v i).2 = 3 ∧ (v k).1 = 3 ∧ (v k).2 = 1 ∧ Adj i k := by
  have z : 3 ≤ (v i).2 := h.transpose.inner b a ne.symm
  obtain ⟨hx,t,e,f,r⟩ := h.row a (by decide) (.inl (by omega)) cheap
  have bt := h.bounds t
  have hn := h.size
  have p : (v t).2 = 1 ∧ (v t).1 = 3 ∧ (v i).2 = 3 := by
    have q := mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v i).2-3 by omega)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  rcases h.transpose.first b (t:=t) (show (v t).2 ≤ 2 by omega) with he|he
  · subst t; exact ⟨hx,p.2.2,p.2.1,p.1,e⟩
  · have big : (n:ℤ)-8 ≤ (v l).1 := b.2.2.2
    subst t; omega

lemma Board.linked (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) : 1 ≤ fee v (2,2) := by
  by_contra! g
  obtain ⟨hx,hy,fx,fy,e⟩ := h.corner a b ne (by omega)
  have nv : (2,2) ∉ vertices v := by
    intro f
    obtain ⟨t,_,ht⟩ := mem_image.mp f
    have p : (v t).1 = 2 := congrArg Prod.fst ht
    have q : (v t).2 = 2 := congrArg Prod.snd ht
    have := a.2.2.2
    have hn := h.size
    rcases h.first a p.le with rfl|rfl <;> omega
  have z : ray (v i) (v k) (2,2) = 0 := by norm_num [ray,det,hx,hy,fx,fy,s]
  have rh (t : ZMod n) (p : t ≠ i) (q : t+1 ≠ i) : ray (v t) (v (t+1)) (2,2) = 0 := by
    have u (m : ZMod n) (e : m ≠ i) : ¬(v m).1 < 2 := by
      have := h.bounds m
      intro f
      exact e (h.xi (by dsimp; omega))
    simp [ray,jump,u t p,u _ q]
  have r (t : ZMod n) : |ray (v t) (v (t+1)) (2,2)| ≤ 1 := by
    unfold ray s jump
    split_ifs <;> norm_num
  have ub : |winding v (2,2)| ≤ 1 := by
    unfold winding
    rcases e with e|e
    · rw [sum_eq_single (i-1)]
      · exact r _
      · intro m _ hm
        by_cases f : m = i
        · subst m; rw [e,z]
        exact rh m f (fun d => hm (eq_sub_iff_add_eq.mpr d))
      · simp
    · rw [sum_eq_single i]
      · exact r _
      · intro m _ hm
        by_cases f : m+1 = i
        · have hm' : m = k := add_right_cancel (f.trans e.symm)
          subst m; rw [e,ray_rev,z,neg_zero]
        exact rh m hm f
      · simp
  rw [fee,if_neg nv] at g
  omega

lemma Board.zero (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (z : bill v ≤ 0) : i = k ∧ ((v i).1 = 2 ∨ (v k).2 = 2) := by
  have h₀ : 0 ≤ bot v := by unfold bot; split <;> omega
  have e : bot v + fee v (2,2) ≤ 0 := by
    unfold bill at z
    linarith only [z,h.nonneg (2,3),h.nonneg (3,2),h.nonneg (3,3)]
  have hi : i = k := by
    by_contra f
    have := h.linked a b f
    omega
  refine ⟨hi,?_⟩
  by_contra! f
  subst k
  have bi := h.bounds i
  have bj := h.bounds j
  have bl := h.bounds l
  have a' := a.2.1
  have b' : (v i).2 + (v l).2 = 3 := b.2.1
  have hv : (1,1) ∈ vertices v := mem_image.mpr ⟨i,mem_univ _,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
  rw [bot,if_pos hv] at e
  have := h.nonneg (2,2)
  omega

def Loose (v : ZMod n → Pt) (i : ZMod n) := ∃ t, Adj i t ∧
    3 ≤ (v t).1 ∧ (v t).1 ≤ (n:ℤ)-2 ∧ 3 ≤ (v t).2 ∧ (v t).2 ≤ (n:ℤ)-2

omit [NeZero n] in
lemma Loose.transpose (e : Loose v i) : Loose (tr v) i := by
  obtain ⟨t,g,a,b,c,d⟩ := e
  exact ⟨t,g,c,d,a,b⟩

omit [NeZero n] in
lemma Loose.flipX (e : Loose v i) : Loose (mir v) i := by
  obtain ⟨t,g,a,b,c,d⟩ := e
  exact ⟨t,g,by simp [mir,mirrorPt,reflect];omega,by simp [mir,mirrorPt,reflect];omega,c,d⟩

lemma Board.open_end (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (g : Loose v i) : i ≠ k ∧ ¬ Adj i k ∧ ¬ Adj i l := by
  obtain ⟨t,ht,xt,_,yt,_⟩ := g
  obtain ⟨ak,s,_,r⟩ := b
  change (v k).2 + (v l).2 = 3 at s
  change (n:ℤ)-8 ≤ (v l).1 at r
  have u := h.bounds k
  have w := h.bounds l
  have q := h.bounds i
  have hn := h.size
  obtain ⟨aj,p,z,y⟩ := a
  have jt : j ≠ t := by intro e; subst t; omega
  have jn : 1 ≤ (v j).1 := (h.bounds j).1
  have x : ¬ Adj i l := by
    intro e
    rcases aj.two ht e jt with f|f <;> subst l <;> omega
  refine ⟨fun f => x (f.symm ▸ ak),?_,x⟩
  intro e
  rcases aj.two ht e jt with f|f <;> subst k <;> omega

-- A link into the interior costs two more units beyond the loss at
-- (2,2). If (2,3) is a vertex, inspect the next column at (3,3).
lemma Board.more (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) (nk : ¬ Adj i k) (nl : ¬ Adj i l) :
    2 ≤ fee v (2,3) ∨ ((v i).1 = 2 ∧ 2 ≤ fee v (3,3)) := by
  have zi : 3 ≤ (v i).2 := h.transpose.inner b a ne.symm
  have hn := h.size
  have hi := h.bounds i
  have hj := h.bounds j
  have f := a.2.1
  have far := a.2.2.2
  have tall (t : ZMod n) (at' : Adj i t) : 3 ≤ (v t).2 := by
    by_contra! g
    rcases h.transpose.first b (t:=t) (show (v t).2 ≤ 2 by omega) with rfl|rfl
    · exact nk at'
    · exact nl at'
  by_cases p : 2 ≤ fee v (2,3)
  · exact Or.inl p
  right
  have q : ¬ (3 < (v i).2 ∨ (v i).1 = 1) := by
    intro g
    obtain ⟨hx,t,e,ht,r⟩ := h.row a (by decide) g (lt_of_not_ge p)
    have yt := tall t e
    have sn : (v i).2 ≠ (v t).2 := by
      intro eq
      have he := h.yi eq
      subst t
      omega
    have sumgt : 6 < (v i).2 + (v t).2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v i).2-3 by omega)]
  have ix : (v i).1 = 2 := by omega
  have iy : (v i).2 = 3 := by omega
  have jx : (v j).1 = 1 := by omega
  refine ⟨ix,?_⟩
  by_contra! g
  have nv (t : ZMod n) : v t ≠ (3,3) := by
    intro e
    have te := h.yi ((show (v t).2 = 3 from congrArg Prod.snd e).trans iy.symm)
    subst t
    rw [e] at ix
    norm_num at ix
  obtain ⟨u,t,e,hu,ht,r⟩ := lower _ (live _ g nv)
  change (v u).1 < 3 at hu
  change 3 ≤ (v t).1 at ht
  have bt := h.bounds t
  unfold det at r
  dsimp at r
  rcases h.first a (t:=u) (by omega) with d|d
  · subst u
    have yt := tall t e
    rw [ix,iy] at r
    have eq := h.yi (show (v t).2 = (v i).2 by omega)
    subst t
    omega
  · subst u
    rw [jx] at r
    by_cases z : (v t).1 = 3
    · have yt : (v t).2 ≤ 2 := by
        rw [z] at r
        have neq : (v t).2 ≠ 3 := by
          intro y
          have eq := h.yi (y.trans iy.symm)
          subst t
          omega
        omega
      exact h.noFar a jx z yt e
    · nlinarith [mul_nonneg (show 0 ≤ (v t).1-4 by omega) (show 0 ≤ (v j).2-3 by omega)]

-- A loose end would exhaust the budget of four. At each other corner
-- the two long edges would have to meet at a single noncorner vertex.
lemma Board.closed (h : Board v) (a : Along v i j) : ¬ Loose v i := by
  intro loose
  obtain ⟨k,l,b⟩ := h.transpose.along
  obtain ⟨m,p,c⟩ := h.flipX.along
  obtain ⟨u,t,d⟩ := h.flipY.transpose.along
  obtain ⟨ne,nk,nl⟩ := h.open_end a b loose
  have f : 2 ≤ fee v (2,2) := le_of_not_gt (fun g => nk (h.corner a b ne g).2.2.2.2)
  have g := h.more a b ne nk nl
  have e₁ := h.nonneg (2,3)
  have e₂ := h.nonneg (3,2)
  have e₃ := h.nonneg (3,3)
  have bn : 0 ≤ bot v := by unfold bot; split <;> omega
  have bl : 4 ≤ bill v := by unfold bill; omega
  have upb := h.low
  have b₁ := h.flipX.bill_nn
  have b₂ := h.flipY.bill_nn
  have b₃ := h.flipX.flipY.bill_nn
  have z₁ := h.flipY.zero a.back d (by omega)
  have z₂ := h.flipX.zero c b.back (by omega)
  have z₃ := h.flipX.flipY.zero c.back d.back (by omega)
  have nJ : ¬ Adj k j := by
    intro kj
    have jk := kj.sym
    have ji := a.1.sym
    have jt : Adj j t := z₁.1.symm ▸ d.1
    have ik := h.inner a b ne
    have hn := h.size
    have a₁ := a.2.1
    have a₂ := (h.bounds j).1
    have k₁ : (v k).1 ≤ 9 := b.2.2.1
    have t₁ : (n:ℤ)-8 ≤ (v t).1 := d.2.2.2
    have it : i ≠ t := by intro e; subst t; omega
    rcases ji.two jt jk it with r|r
    · exact ne r.symm
    · subst t; omega
  have g' := h.transpose.more b a ne.symm (fun r => nk r.sym) nJ
  have q (x y : ℤ) : fee (tr v) (x,y) = fee v (y,x) := tr_fee h.sep (y,x)
  rw [q,q] at g'
  change 2 ≤ fee v (3,2) ∨ (v k).2 = 2 ∧ 2 ≤ fee v (3,3) at g'
  have cap : bill v ≤ 4 := by omega
  unfold bill at cap
  have x₂ : (v i).1 = 2 := by omega
  have y₂ : (v k).2 = 2 := by omega
  have eq₁ : (v i).1 + (v j).1 = 3 := a.2.1
  have eq₂ : (v k).2 + (v l).2 = 3 := b.2.1
  have eq₃ := c.2.1
  have eq₄ := d.2.1
  have w₁ := z₁.2
  have w₂ := z₂.2
  have w₃ := z₃.2
  simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap]
    at w₁ w₂ w₃ eq₃ eq₄
  omega

omit [NeZero n] in
lemma Loose.flipY (e : Loose v i) : Loose (rev v) i :=
  e.transpose.flipX.transpose

lemma Board.stuck (h : Board v) (e : Loose v i) : 3 ≤ (v i).1 := by
  obtain ⟨j,k,a⟩ := h.along
  by_contra! g
  rcases h.first a (t:=i) (by omega) with rfl|rfl
  · exact h.closed a e
  · exact h.flipY.closed a.back e.flipY

-- The cycle would be confined to the eight outer coordinate levels.
lemma Board.absurd (h : Board v) : False := by
  let inner (i : ZMod n) := 3 ≤ (v i).1 ∧ (v i).1 ≤ (n:ℤ)-2 ∧
      3 ≤ (v i).2 ∧ (v i).2 ≤ (n:ℤ)-2
  have step (i : ZMod n) (hi : inner (i+1)) : inner i := by
    have e : Loose v i := ⟨i+1,.inl rfl,hi⟩
    have a := h.flipX.stuck e.flipX
    have b := h.flipY.transpose.stuck e.flipY.transpose
    simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap] at a b
    exact ⟨h.stuck e,by omega,h.transpose.stuck e.transpose,by omega⟩
  obtain ⟨a,b,f⟩ := h.along
  have out (i : ZMod n) : ¬ inner i := by
    have r (k : ℕ) : ¬ inner (a+k) := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero,add_zero]
        intro hh
        have := hh.1
        have := h.bounds b
        have := f.2.1
        omega
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact fun g => ih (step _ g)
    simpa only [ZMod.natCast_zmod_val,show a+(i-a) = i by abel] using r (i-a).val
  obtain ⟨c,d,g⟩ := h.flipX.along
  obtain ⟨s,t,p⟩ := h.transpose.along
  obtain ⟨u,w,q⟩ := h.flipY.transpose.along
  have sub : (univ : Finset (ZMod n)) ⊆ {a,b,c,d,s,t,u,w} := by
    intro i _
    have o := out i
    unfold inner at o
    simp only [mem_insert,mem_singleton]
    by_cases hx : (v i).1 ≤ 2
    · rcases h.first f hx with z|z <;> tauto
    by_cases rx : (mir v i).1 ≤ 2
    · rcases h.flipX.first g rx with z|z <;> tauto
    by_cases hy : (tr v i).1 ≤ 2
    · rcases h.transpose.first p hy with z|z <;> tauto
    have ry : (tr (rev v) i).1 ≤ 2 := by
      simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap] at rx hy ⊢
      omega
    rcases h.flipY.transpose.first q ry with z|z <;> tauto
  have le := card_le_card sub
  rw [card_univ,ZMod.card] at le
  have hn := h.size
  have cap : ({a,b,c,d,s,t,u,w} : Finset (ZMod n)).card ≤ 8 := by
    calc
      _ ≤ ({b,c,d,s,t,u,w} : Finset (ZMod n)).card + 1 := card_insert_le _ _
      _ ≤ 8 := by
        have e₁ := card_insert_le b ({c,d,s,t,u,w} : Finset (ZMod n))
        have e₂ := card_insert_le c ({d,s,t,u,w} : Finset (ZMod n))
        have e₃ := card_insert_le d ({s,t,u,w} : Finset (ZMod n))
        have e₄ := card_insert_le s ({t,u,w} : Finset (ZMod n))
        have e₅ := card_insert_le t ({u,w} : Finset (ZMod n))
        have e₆ := card_insert_le u ({w} : Finset (ZMod n))
        rw [card_singleton] at e₆
        omega
  omega

def tips (n : ℕ) := ({1,(n:ℤ)} : Finset ℤ)

def bonus (v : ZMod n → Pt) (p : Pt) : ℤ := if p ∈ vertices v then 2 else 0

-- Count horizontal and vertical extremes separately. An occupied
-- corner is counted in both sets.
lemma tip_bound (hn : 22 < n)
    (bounds : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n)
    (xi : Function.Injective (fun i => (v i).1)) (yi : Function.Injective (fun i => (v i).2)) :
    2*((outer v).card:ℤ) + (∑ p ∈ tips n ×ˢ tips n, bonus v p) ≤ 8 := by
  let X := (vertices v).filter fun p => p.1 ∈ tips n
  let Y := (vertices v).filter fun p => p.2 ∈ tips n
  have sx : Set.InjOn Prod.fst (X : Set Pt) := by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact congrArg v (xi he)
  have sy : Set.InjOn Prod.snd (Y : Set Pt) := by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact congrArg v (yi he)
  have xsub : X.image Prod.fst ⊆ tips n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hp).2
  have ysub : Y.image Prod.snd ⊆ tips n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hp).2
  have ts : (tips n).card = 2 := by
    have hn' : (1:ℤ) ∉ ({(n:ℤ)} : Finset ℤ) := by simp; omega
    rw [tips,card_insert_of_notMem hn',card_singleton]
  have cx := card_le_card xsub
  have cy := card_le_card ysub
  rw [card_image_of_injOn sx,ts] at cx
  rw [card_image_of_injOn sy,ts] at cy
  have sub : outer v ⊆ X ∪ Y := by
    intro p hp
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hp
    obtain ⟨i,_,he⟩ := mem_image.mp hv
    have bg := bounds i
    rw [he] at bg
    simp only [inside,grid,mem_Icc,mem_product,mem_Ioo] at bg ho
    simp only [X,Y,mem_union,mem_filter,hv,true_and,tips,mem_insert,mem_singleton]
    omega
  have e : (tips n ×ˢ tips n).filter (fun p => p ∈ vertices v) = X ∩ Y := by
    ext p; simp [X,Y]; tauto
  have c := card_union_add_card_inter X Y
  have d := card_le_card sub
  unfold bonus
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]
  omega

def nearSet (n : ℕ) := ({2,3,reflect n 2,reflect n 3} : Finset ℤ)

omit [NeZero n] in
lemma sum_near (hn : 22 < n) (f : ℤ → ℤ) :
    ∑ u ∈ nearSet n, f u = f 2 + (f 3 + (f (reflect n 2) + f (reflect n 3))) := by
  have a : (2 : ℤ) ∉ ({3,reflect n 2,reflect n 3} : Finset ℤ) := by simp [reflect];omega
  have b : (3 : ℤ) ∉ ({reflect n 2,reflect n 3} : Finset ℤ) := by simp [reflect];omega
  have c : reflect n 2 ∉ ({reflect n 3} : Finset ℤ) := by simp [reflect]
  rw [nearSet,sum_insert a,sum_insert b,sum_insert c,sum_singleton]

lemma sum_bills (hn : 22 < n) (h : Separate v) :
    bill v + bill (rev v) + bill (mir v) + bill (rev (mir v)) =
      (∑ p ∈ tips n ×ˢ tips n, bonus v p) +
      ∑ p ∈ nearSet n ×ˢ nearSet n, fee v p := by
  have n1 : (1:ℤ) ∉ ({(n:ℤ)} : Finset ℤ) := by simp; omega
  have R (v : ZMod n → Pt) (a b : ℤ) :
      fee (rev v) (a,b) = fee v (a,reflect n b) := by
    have e := rev_fee (v:=v) (a,reflect n b)
    rw [show up n (a,reflect n b) = (a,b) by simp [up,reflect]] at e
    exact e
  have M (a b : ℤ) : fee (mir v) (a,b) = fee v (reflect n a,b) := by
    have e := mir_fee h (reflect n a,b)
    rw [show mirrorPt n (reflect n a,b) = (a,b) by simp [mirrorPt,reflect]] at e
    exact e
  have r (v : ZMod n → Pt) (a : ℤ) :
      bonus (rev v) (a,1) = bonus v (a,n) := by
    have e := rev_mem (v:=v) (a,n)
    rw [show up n (a,n) = (a,1) by simp [up,reflect]] at e
    simp only [bonus,e]
  have m (b : ℤ) : bonus (mir v) (1,b) = bonus v (n,b) := by
    have e : (1,b) ∈ vertices (mir v) ↔ ((n:ℤ),b) ∈ vertices v := by
      have g := (tr_mem (v:=rev (tr v)) (b,1)).trans
        ((show (b,1) ∈ vertices (rev (tr v)) ↔ (b,(n:ℤ)) ∈ vertices (tr v) by
          simpa [up,reflect] using rev_mem (v:=tr v) (b,(n:ℤ))).trans (tr_mem (v:=v) ((n:ℤ),b)))
      exact g
    simp only [bonus,e]
  have bot_eq (w : ZMod n → Pt) : bot w = bonus w (1,1) := rfl
  rw [sum_product,sum_product]
  simp only [bill,bot_eq,r,m,R,M,tips,sum_insert n1,sum_singleton,sum_near hn]
  abel

lemma fee_total (v : ZMod n → Pt) : ∑ p ∈ inside n, fee v p = loss v := by
  rw [← sum_subset (show free v ⊆ inside n from sdiff_subset) (f:=fee v) (by
    intro p hp he
    have hv : p ∈ vertices v := by
      by_contra nv
      exact he (mem_sdiff.mpr ⟨hp,nv⟩)
    simp [fee,hv])]
  exact sum_congr rfl fun p hp => if_neg (mem_sdiff.mp hp).2

lemma corner_loss (hn : 22 < n) (h : Valid n x y) :
    2*((outer (polygon n x y)).card:ℤ)-3 ≤ loss (polygon n x y) := by
  let v := polygon n x y
  have b : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n := polygon_mem h
  have hx : Function.Injective (fun i => (v i).1) := (polygon_simple hn h).unique
  have hy : Function.Injective (fun i => (v i).2) := by
    intro i j e
    have he : y i.val = y j.val := Nat.cast_injective (R := ℤ) e
    exact of_not_not fun ne => index_ne ne (h.2.1.injOn (ZMod.val_lt i) (ZMod.val_lt j) he)
  have hs : Separate v := fun i => ⟨fun e => next_ne hn i (hx e.symm),fun e => next_ne hn i (hy e.symm)⟩
  have nn (p : Pt) : 0 ≤ fee v p := by
    unfold fee
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (winding_bound (polygon_simple hn h) (polygon_turns hn h) b p)
  have sub (S : Finset Pt) (he : S ⊆ inside n) : ∑ p ∈ S, fee v p ≤ loss v :=
    (sum_le_sum_of_subset_of_nonneg he fun p _ _ => nn p).trans_eq (fee_total v)
  by_contra! bad
  change loss v < 2*((outer v).card:ℤ)-3 at bad
  have z := tip_bound hn b hx hy
  have nb : 0 ≤ ∑ p ∈ tips n ×ˢ tips n, bonus v p := by
    apply sum_nonneg
    intro p _
    unfold bonus
    split <;> omega
  apply Board.absurd (v:=v)
  refine ⟨hn,?_,hx,hy,nn,?_,?_⟩
  · intro i
    simpa only [grid,mem_Icc,and_assoc] using b i
  · intro S he
    have := sub S he
    omega
  · rw [sum_bills hn hs]
    have nears : nearSet n ⊆ Ioo (1:ℤ) n := by
      intro a ha
      simp only [nearSet,mem_insert,mem_singleton,reflect] at ha
      rw [mem_Ioo]
      omega
    have u := sub (nearSet n ×ˢ nearSet n) (product_subset_product nears nears)
    apply le_trans (add_le_add le_rfl u)
    omega

end

end LatinPolygon

open LatinPolygon

theorem OMA.solution : OMA.R_oeis_a288249_R1.H1 := by
  intro n hn x y hv
  let : NeZero n := ⟨by omega⟩
  have bound := area_loss hn hv
  have deficit := corner_loss hn hv
  omega
