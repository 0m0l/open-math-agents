import OMAReductions.R_oeis_a127081_R1

-- Reduction oeis-a127081.R1.H1.R1 of step oeis-a127081.R1.H1
-- Credit: @Falcury

/-!
Musin's one-sided kissing problem in dimension five. The 32-point
construction below is the half D₅ root system. For the upper bound we
prove a stability result in a neighborhood of an equatorial 4-cube,
and constrain the exceptional points in a hypothetical 33-point code.
See cube_bound for an unconditional statement.

References
* O. Musin, https://arxiv.org/abs/math/0511071 (lower bound and conjecture)
* C. Bachoc and F. Vallentin, https://arxiv.org/abs/math/0610856
  (in particular Table 1 for the one-sided upper bound 33)
* https://www.mefyi.com/papers/kissing-numbers-five-seven/
  (certificate approach to the separate ordinary kissing bound H1)
-/
namespace OMA.R_oeis_a127081_R1_H1_R1

open OMA.S_oeis_a127081
open Finset

-- The configuration lemmas come from the dimension 24 reduction
-- (itself following PR 194183 and note 1326660).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/reductions/oeis-a127081.R1.H2.R1.lean#L23-L47 (via LTS Wiki)
theorem config_bdd (n : ℕ) :
    BddAbove {k : ℕ | ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y} := by
  classical
  have compact := isCompact_closedBall (c n) (2 : ℝ)
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp compact.totallyBounded 1 (by norm_num)
  let := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  rintro k ⟨y, hy⟩
  have assign (i : Fin k) : ∃ z : t, dist (y i) z < 1 := by
    have hi := hcover (Metric.mem_closedBall.mpr (le_of_eq (hy.1 i).2))
    simp only [Set.mem_iUnion, Metric.mem_ball] at hi
    obtain ⟨z, hz, hdist⟩ := hi
    exact ⟨⟨z, hz⟩, hdist⟩
  choose f hf using assign
  have injective : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [heq] at hi
    have htriangle := dist_triangle (y i) (f j : EuclideanSpace ℝ (Fin (n + 1))) (y j)
    rw [dist_comm (f j : EuclideanSpace ℝ (Fin (n + 1))) (y j)] at htriangle
    linarith [hy.2 i j hne]
  simpa using Fintype.card_le_of_injective f injective
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/reductions/oeis-a127081.R1.H2.R1.lean#L49-L52 (via LTS Wiki)
theorem restrict_config {n k m : ℕ} {y : Fin k → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsConfig n k y) (hm : m ≤ k) :
    IsConfig n m (fun i => y (Fin.castLE hm i)) := by
  exact ⟨fun i => hy.1 _, fun _ _ hne => hy.2 _ _ (fun h => hne (Fin.castLE_injective hm h))⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/reductions/oeis-a127081.R1.H2.R1.lean#L54-L61 (via LTS Wiki)
theorem config_upper {n m : ℕ}
    (h : ¬ ∃ y : Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n (m + 1) y) :
    B n ≤ m := by
  apply csSup_le
  · exact ⟨0, fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · rintro k ⟨y, hy⟩
    by_contra! hlt
    exact h ⟨_, restrict_config hy hlt⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/reductions/oeis-a127081.R1.H2.R1.lean#L63-L102 (via LTS Wiki)
theorem config_of_scaled {n k : ℕ} {m : ℝ} (hm : 0 < m)
    (x : Fin k → Fin (n + 1) → ℝ)
    (hsize : ∀ i, 0 ≤ x i 0 ∧ ∑ j, x i j ^ 2 = m)
    (hsep : ∀ i j, i ≠ j → m ≤ ∑ l, (x i l - x j l) ^ 2) :
    ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y := by
  let s := Real.sqrt (4 / m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 / m := Real.sq_sqrt (by positivity)
  let y (i : Fin k) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun j => c n j + s * x i j)
  have scaled_dist (u v : EuclideanSpace ℝ (Fin (n + 1))) (d : Fin (n + 1) → ℝ)
      (hd : ∀ j, u j - v j = s * d j) :
      dist u v ^ 2 = (4 / m) * ∑ j, d j ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    simp only [Real.dist_eq, sq_abs, hd, mul_pow, hs2]
  refine ⟨y, ⟨?_, ?_⟩⟩
  · intro i
    constructor
    · change 1 ≤ c n 0 + s * x i 0
      have hc : c n 0 = 1 := by simp [c]
      rw [hc]
      linarith [mul_nonneg hs0 (hsize i).1]
    · have hd := scaled_dist (y i) (c n) (x i) (by
        intro j
        change c n j + s * x i j - c n j = _
        ring)
      rw [(hsize i).2, div_mul_cancel₀ _ hm.ne'] at hd
      nlinarith [dist_nonneg (x := y i) (y := c n)]
  · intro i j hij
    have hd := scaled_dist (y i) (y j) (fun l => x i l - x j l) (by
      intro l
      change c n l + s * x i l - (c n l + s * x j l) = _
      ring)
    have hsq : (4 : ℝ) ≤ dist (y i) (y j) ^ 2 := by
      rw [hd]
      calc
        (4 : ℝ) = (4 / m) * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsep i j hij) (by positivity)
    by_contra! hlt
    nlinarith [dist_nonneg (x := y i) (y := y j)]
set_option maxHeartbeats 2400000 in
theorem lower : 32 ≤ a 5 := by
  let v : Fin 32 → Fin 5 → ℤ := ![
    ![1, -1, 0, 0, 0],
    ![1, 1, 0, 0, 0],
    ![1, 0, -1, 0, 0],
    ![1, 0, 1, 0, 0],
    ![1, 0, 0, -1, 0],
    ![1, 0, 0, 1, 0],
    ![1, 0, 0, 0, -1],
    ![1, 0, 0, 0, 1],
    ![0, -1, -1, 0, 0],
    ![0, -1, 1, 0, 0],
    ![0, 1, -1, 0, 0],
    ![0, 1, 1, 0, 0],
    ![0, -1, 0, -1, 0],
    ![0, -1, 0, 1, 0],
    ![0, 1, 0, -1, 0],
    ![0, 1, 0, 1, 0],
    ![0, -1, 0, 0, -1],
    ![0, -1, 0, 0, 1],
    ![0, 1, 0, 0, -1],
    ![0, 1, 0, 0, 1],
    ![0, 0, -1, -1, 0],
    ![0, 0, -1, 1, 0],
    ![0, 0, 1, -1, 0],
    ![0, 0, 1, 1, 0],
    ![0, 0, -1, 0, -1],
    ![0, 0, -1, 0, 1],
    ![0, 0, 1, 0, -1],
    ![0, 0, 1, 0, 1],
    ![0, 0, 0, -1, -1],
    ![0, 0, 0, -1, 1],
    ![0, 0, 0, 1, -1],
    ![0, 0, 0, 1, 1]]
  have size : ∀ i, 0 ≤ v i 0 ∧ ∑ j, v i j ^ 2 = 2 := by decide +kernel
  have sep : ∀ i j, i ≠ j → 2 ≤ ∑ l, (v i l - v j l) ^ 2 := by decide +kernel
  change 32 ≤ B 4
  apply le_csSup (config_bdd 4)
  apply config_of_scaled (m := 2) (by norm_num) (fun i j => (v i j : ℝ))
  · intro i
    exact_mod_cast size i
  · intro i j h
    exact_mod_cast sep i j h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/proofs/mo-85126.lean#L18-L39 (via LTS Wiki)
-- Adapted to a rectangular coordinate array.
private lemma gram_sum_sq {V : Type} (X : V → Fin 4 → ℝ) (S : Finset V) :
    ∑ i : Fin 4, ∑ j : Fin 4, (∑ u ∈ S, X u i * X u j) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (∑ j, X u j * X v j) ^ 2 := by
  have h1 : ∀ i j : Fin 4, (∑ u ∈ S, X u i * X u j) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (X u i * X v i) * (X u j * X v j) := by
    intro i j
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  simp_rw [h1]
  trans (∑ i : Fin 4, ∑ u ∈ S, ∑ v ∈ S, ∑ j : Fin 4, (X u i * X v i) * (X u j * X v j))
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]

/-- The degree two linear programming bound on the horizontal sphere. -/
theorem eight {k : ℕ} (X : Fin k → Fin 4 → ℝ) (s : Finset (Fin k))
    (hu : ∀ i ∈ s, ∑ j, X i j ^ 2 = 1)
    (hp : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → ∑ j, X i j * X l j ≤ 1/32) :
    s.card ≤ 8 := by
  let G (i l) := ∑ j, X i j * X l j
  have pos : 0 ≤ ∑ i ∈ s, ∑ l ∈ s, G i l := by
    have e : (∑ i ∈ s, ∑ l ∈ s, G i l) = ∑ j, (∑ i ∈ s, X i j)^2 := by
      symm
      trans ∑ i ∈ s, ∑ j, ∑ l ∈ s, X i j * X l j
      · rw [sum_comm (s := s) (t := univ)]
        refine sum_congr rfl fun j _ => ?_
        rw [sq, sum_mul]
        exact sum_congr rfl fun i _ => mul_sum _ _ _
      exact sum_congr rfl fun _ _ => sum_comm
    rw [e]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have gram : (s.card : ℝ)^2 ≤ 4 * ∑ i ∈ s, ∑ l ∈ s, (G i l)^2 := by
    let A (p q : Fin 4) := ∑ i ∈ s, X i p * X i q
    have et : ∑ p, A p p = s.card := by
      unfold A
      rw [sum_comm]
      simp only [← sq, sum_congr rfl hu, sum_const, nsmul_eq_mul, mul_one]
    have g : (∑ p, A p p)^2 ≤ 4 * ∑ p, (A p p)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4))
        (fun _ => (1 : ℝ)) (fun p => A p p)
    have h : ∑ p, (A p p)^2 ≤ ∑ p, ∑ q, (A p q)^2 :=
      sum_le_sum fun p _ => single_le_sum (f := fun q => (A p q)^2)
        (fun q _ => sq_nonneg _) (mem_univ p)
    rw [et] at g
    apply g.trans
    unfold G
    rw [← gram_sum_sq X s]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have bd (i) (hi : i ∈ s) (l) (hl : l ∈ s) :
      32 * (G i l)^2 + 31 * G i l - 1 ≤ if l = i then 62 else 0 := by
    split_ifs with he
    · subst l
      simp only [G, ← sq, hu i hi]
      norm_num
    · have h : 0 ≤ ∑ j, (X i j + X l j)^2 := sum_nonneg fun _ _ => sq_nonneg _
      simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, hu i hi, hu l hl] at h
      have hh : 0 ≤ G i l + 1 := by unfold G; linarith
      have hh' : G i l ≤ 1/32 := hp i hi l hl (Ne.symm he)
      nlinarith
  have total := sum_le_sum (s := s) (fun i hi => sum_le_sum (s := s) (bd i hi))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_one, sum_ite_eq'] at total
  have rhs : (∑ i ∈ s, if i ∈ s then (62 : ℝ) else 0) = s.card * 62 := by simp
  by_contra! h
  have hn : (9 : ℝ) ≤ s.card := by exact_mod_cast (show 9 ≤ s.card by omega)
  nlinarith

/-- Horizontal projections of points in this enlarged cap still satisfy
the hypotheses of the eight point bound. -/
theorem cap {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ z i ∧ z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, 97/200 ≤ z i ^ 2) : s.card ≤ 8 := by
  by_cases small : s.card ≤ 1
  · omega
  let r (i) := Real.sqrt (∑ j, x i j ^ 2)
  have hr (i) : r i ^ 2 = ∑ j, x i j ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have rp (i) (hi : i ∈ s) : 0 < r i := by
    refine Real.sqrt_pos.mpr ?_
    by_contra! h
    obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne (lt_of_not_ge small) i
    have iz (p) : x i p = 0 := by
      have ha := single_le_sum (s := univ) (f := fun j => x i j ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ p)
      nlinarith
    have d := hd i l hne.symm
    simp only [iz, zero_mul, sum_const_zero, add_zero] at d
    have e : 1 ≤ z i := by nlinarith [(hu i).1, (hu i).2]
    nlinarith [hs l hl, (hu l).1, mul_le_mul_of_nonneg_right e (hu l).1]
  apply eight (fun i j => x i j / r i) s
  · intro i hi
    simp only [div_pow, ← sum_div, ← hr i, div_self (pow_ne_zero 2 (rp i hi).ne')]
  intro i hi l hl hne
  simp only [div_mul_div_comm, ← sum_div]
  rw [div_le_iff₀ (mul_pos (rp i hi) (rp l hl))]
  have d := hd i l hne
  by_cases h : 1/2 ≤ z i * z l
  · linarith [mul_pos (rp i hi) (rp l hl)]
  have hb (a b) (ha : a ∈ s) (hb : b ∈ s) (hz : z a * z b < 1/2) :
      12/25 ≤ r a ^ 2 := by
    have h1 : (z a)^2*(z b)^2 < 1/4 := by
      rw [← mul_pow]
      nlinarith [mul_nonneg (hu a).1 (hu b).1]
    nlinarith [hr a, (hu a).2, mul_le_mul_of_nonneg_left (hs b hb) (sq_nonneg (z a))]
  have hh : 12/25 ≤ r i * r l := by
    rcases le_total (r i) (r l) with ht|ht
    · nlinarith [rp i hi, hb i l hi hl (not_le.mp h)]
    · nlinarith [rp l hl, hb l i hl hi (by rw [mul_comm]; exact not_le.mp h)]
  rcases le_total (z i) (z l) with ht|ht
  · nlinarith [hs i hi, (hu i).1]
  · nlinarith [hs l hl, (hu l).1]

private lemma height (x : Fin 4 → ℝ) (z : ℝ)
    (hu : z^2 + ∑ j, x j ^ 2 = 1) (hs : ∑ j, |x j| ≤ 201/200) (p : Fin 4) :
    0 ≤ 201/200 - |x p| ∧ 1 - |x p|^2 - (201/200-|x p|)^2 ≤ z^2 := by
  let t := univ.erase p
  have ht : ∑ j ∈ t, |x j| ≤ 201/200 - |x p| := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ p)]
    exact hs
  have hn : 0 ≤ ∑ j ∈ t, |x j| := sum_nonneg fun _ _ => abs_nonneg _
  have hx := sum_sq_le_sq_sum_of_nonneg (s := t) (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at hx
  have hq : ∑ j ∈ t, x j ^ 2 ≤ (201/200 - |x p|)^2 := hx.trans (by gcongr)
  have he : ∑ j ∈ t, x j ^ 2 + x p ^ 2 = ∑ j, x j ^ 2 :=
    sum_erase_add _ _ (mem_univ p)
  exact ⟨hn.trans ht, by nlinarith [sq_abs (x p)]⟩

private lemma same_axis (x y : Fin 4 → ℝ) (z w : ℝ)
    (ux : z^2 + ∑ j, x j ^ 2 = 1) (uy : w^2 + ∑ j, y j ^ 2 = 1)
    (sx : ∑ j, |x j| ≤ 201/200) (sy : ∑ j, |y j| ≤ 201/200)
    (hp : 0 ≤ z*w) (p : Fin 4) (hx : 64/125 < |x p|) (hy : 64/125 < |y p|)
    (he : x p * y p = |x p| * |y p|) :
    1/2 < z*w + ∑ j, x j * y j := by
  let t := univ.erase p
  obtain ⟨ax, bx⟩ := height x z ux sx p
  obtain ⟨ay, by'⟩ := height y w uy sy p
  have h : 1/2 < |x p| * |y p| - (201/200-|x p|)*(201/200-|y p|) + z*w := by
    by_cases small : |x p| ≤ 124/125 ∧ |y p| ≤ 124/125
    · have h1 : 2*(201/200-|x p|)^2 ≤ z^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr small.1)]
      have h2 : 2*(201/200-|y p|)^2 ≤ w^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr small.2)]
      have ht : (2*(201/200-|x p|)*(201/200-|y p|))^2 ≤ (z*w)^2 := by
        rw [mul_pow z w]
        apply le_trans _ (mul_le_mul h1 h2 (by positivity) (sq_nonneg _))
        exact le_of_eq (by ring)
      have hr : 2*(201/200-|x p|)*(201/200-|y p|) ≤ z*w := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy.le)]
    · push Not at small
      by_cases ha : |x p| ≤ 124/125
      · nlinarith [small ha]
      · nlinarith
  have ht : ∑ j ∈ t, |y j| ≤ 201/200 - |y p| := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ p)]
    exact sy
  have hs : ∑ j ∈ t, |x j| ≤ 201/200 - |x p| := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ p)]
    exact sx
  have hl : ∑ j ∈ t, -(x j * y j) ≤ (201/200-|x p|)*(201/200-|y p|) := by
    calc
      _ ≤ ∑ j ∈ t, |x j| * (201/200-|y p|) := by
        apply sum_le_sum
        intro j hj
        have hj' : |y j| ≤ 201/200-|y p| :=
          (single_le_sum (f := fun l => |y l|) (fun _ _ => abs_nonneg _) hj).trans ht
        exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs ay
  rw [sum_neg_distrib] at hl
  have hd : ∑ j ∈ t, x j * y j + x p * y p = ∑ j, x j * y j :=
    sum_erase_add _ _ (mem_univ p)
  nlinarith

/-- The portion inside the enlarged horizontal cross-polytope or the cap has at most sixteen
points. No assumptions on any of the other points are needed. -/
theorem inside {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ z i ∧ z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, z i ^ 2 < 97/200 → ∑ j, |x i j| ≤ 201/200) : s.card ≤ 16 := by
  classical
  let t := s.filter (fun i => ¬ 97/200 ≤ z i ^ 2)
  have ex (i : t) : ∃ j, 64/125 < |x i j| := by
    obtain ⟨hi, hz⟩ := mem_filter.mp i.property
    by_contra! h
    have hc : ∑ j, x i j ^ 2 ≤ ∑ j, (64/125)*|x i j| := by
      apply sum_le_sum
      intro j _
      nlinarith [mul_le_mul_of_nonneg_right (h j) (abs_nonneg (x i j)), sq_abs (x i j)]
    rw [← mul_sum] at hc
    linarith [(hu i).2, hs i hi (not_le.mp hz)]
  choose p hp using ex
  let f (i : t) := (p i, decide (0 ≤ x i (p i)))
  have inj : Function.Injective f := by
    intro i l e
    have ep : p i = p l := congrArg Prod.fst e
    have eq : decide (0 ≤ x i (p i)) = decide (0 ≤ x l (p l)) := congrArg Prod.snd e
    rw [← ep] at eq
    have same : x i (p i) * x l (p i) = |x i (p i)| * |x l (p i)| := by
      rw [← abs_mul, abs_of_nonneg]
      by_cases hi : 0 ≤ x i (p i)
      · exact mul_nonneg hi (by simpa [hi] using eq)
      · have hl : ¬ 0 ≤ x l (p i) := by simpa [hi] using eq
        exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp hi).le (not_le.mp hl).le
    apply Subtype.ext
    by_contra hn
    exact (hd i l hn).not_gt (same_axis _ _ _ _ (hu i).2 (hu l).2
      (hs i (mem_filter.mp i.property).1 (not_le.mp (mem_filter.mp i.property).2)) (hs l (mem_filter.mp l.property).1 (not_le.mp (mem_filter.mp l.property).2))
      (mul_nonneg (hu i).1 (hu l).1) (p i) (hp i) (ep.symm ▸ hp l) same)
  have ht : t.card ≤ 8 := by simpa using Fintype.card_le_of_injective f inj
  have hc := cap x z hu hd (s.filter (fun i => 97/200 ≤ z i ^ 2))
    (fun _ hi => (mem_filter.mp hi).2)
  have hsum : (s.filter (fun i => 97/200 ≤ z i ^ 2)).card + t.card = s.card :=
    card_filter_add_card_filter_not _
  omega

/-- A robust form of the cube obstruction. Each of the 16 horizontal orthants
contains a point with all four coordinate magnitudes at least 100/201.
The points need not be exactly equatorial or form a regular cube. -/
theorem cube_bound {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ z i ∧ z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (hc : ∀ b : Fin 4 → Bool, ∃ l, ∀ j,
      if b j then 100/201 ≤ x l j else x l j ≤ -(100/201)) :
    k ≤ 32 := by
  classical
  choose f hf using hc
  let B := univ.image f
  have hb : B.card ≤ 16 := by
    apply card_image_le.trans
    norm_num [Fintype.card_fun]
  have hi : Bᶜ.card ≤ 16 := by
    apply inside x z hu hd
    intro i hi _
    let b (j) := decide (0 ≤ x i j)
    have ne : i ≠ f b := by
      intro he
      exact mem_compl.mp hi (mem_image.mpr ⟨b, mem_univ _, he.symm⟩)
    have ht : (100/201) * ∑ j, |x i j| ≤ ∑ j, x i j * x (f b) j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have h := hf b j
      by_cases hj : 0 ≤ x i j
      · rw [if_pos (show b j = true from decide_eq_true hj)] at h
        rw [abs_of_nonneg hj, mul_comm]
        exact mul_le_mul_of_nonneg_left h hj
      · rw [if_neg (show ¬ b j = true from fun e => hj (of_decide_eq_true e))] at h
        rw [abs_of_neg (not_le.mp hj), mul_comm, neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonpos_left h (not_le.mp hj).le
    linarith only [ht, hd i (f b) ne, mul_nonneg (hu i).1 (hu (f b)).1]
  have hc' := card_add_card_compl B
  rw [Fintype.card_fin] at hc'
  omega

/-- Reflect each point at height at least one half to get a full spherical
code. Use both signs only on the indicated subset. -/
theorem reflect_code {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ z i ∧ z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, 1/2 ≤ z i) :
    ∃ (y : Fin k ⊕ ↥s → Fin 4 → ℝ) (w : Fin k ⊕ ↥s → ℝ),
      (∀ i, w i ^ 2 + ∑ j, y i j ^ 2 = 1) ∧
      ∀ i l, i ≠ l → w i * w l + ∑ j, y i j * y l j ≤ 1/2 := by
  refine ⟨Sum.elim x (fun i => x i), Sum.elim z (fun i => -z i), ?_, ?_⟩
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr, neg_sq] <;> exact (hu i).2
  have mix (i : Fin k) (l : s) : z i * -z l + ∑ j, x i j * x l j ≤ 1/2 := by
    by_cases h : i = l.val
    · subst i
      simp only [← sq]
      nlinarith [(hu l).2, hs l l.property]
    · nlinarith [hd i l h, (hu i).1, (hu l).1]
  rintro (i|i) (l|l) hn <;> simp only [Sum.elim_inl, Sum.elim_inr, neg_mul_neg]
  · exact hd i l (fun e => hn (congrArg Sum.inl e))
  · exact mix i l
  · simpa only [mul_comm] using mix l i
  · exact hd i l (fun e => hn (congrArg Sum.inr (Subtype.ext e)))

/-- Normalize the vectors from the central sphere to the contact centers. -/
theorem normalize {k : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin 5))
    (h : IsConfig 4 k y) :
    ∃ (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ),
      (∀ i, 0 ≤ z i ∧ z i ^ 2 + ∑ j, x i j ^ 2 = 1) ∧
      ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2 := by
  let v (i : Fin k) (j : Fin 5) := (y i j - c 4 j)/2
  have unit (i) : ∑ j, v i j ^ 2 = 1 := by
    have d := congrArg (fun r : ℝ => r^2) (h.1 i).2
    simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs] at d
    unfold v
    simp only [div_pow, ← sum_div]
    linarith
  refine ⟨fun i j => v i j.succ, fun i => v i 0, ?_, ?_⟩
  · intro i
    refine ⟨?_, by simpa only [Fin.sum_univ_succ] using unit i⟩
    have e : c 4 0 = 1 := by simp [c]
    unfold v
    rw [e]
    linarith [(h.1 i).1]
  intro i l hn
  have hsq : 4 ≤ dist (y i) (y l) ^ 2 := by nlinarith [h.2 i l hn]
  rw [EuclideanSpace.dist_sq_eq] at hsq
  simp only [Real.dist_eq, sq_abs] at hsq
  have idn (j) : (y i j - y l j)^2 =
      4 * (v i j ^ 2 + v l j ^ 2 - 2 * (v i j * v l j)) := by unfold v; ring
  simp only [idn, ← mul_sum, sum_sub_distrib, sum_add_distrib, unit] at hsq
  rw [Fin.sum_univ_succ] at hsq
  linarith

/-- The ordinary full-sphere bound in dimension five. Coordinates have
been split as four horizontal coordinates and one unrestricted height. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → Fin 4 → ℝ) (z : I → ℝ),
    (∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1) →
    (∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2) →
    Fintype.card I ≤ 43

/-- A completion obstruction. Start with at least seventeen points below
the enlarged cap and outside the enlarged horizontal cross-polytope.
Any completion to 33 points must have eleven points that can be reflected. -/
def H2 : Prop :=
  ∀ (x : Fin 33 → Fin 4 → ℝ) (z : Fin 33 → ℝ),
    (∀ i, 0 ≤ z i ∧ z i ^ 2 + ∑ j, x i j ^ 2 = 1) →
    (∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2) →
    ∀ s : Finset (Fin 33), 17 ≤ s.card →
      (∀ i ∈ s, z i ^ 2 < 97/200 ∧ 201/200 < ∑ j, |x i j|) →
      11 ≤ (Finset.univ.filter (fun i => 1/2 ≤ z i)).card

theorem main : H1 → H2 → OMA.R_oeis_a127081_R1.H1 := by
  intro full completion
  apply le_antisymm _ lower
  apply config_upper (n := 4) (m := 32)
  rintro ⟨y, hy⟩
  obtain ⟨x, z, hu, hd⟩ := normalize y hy
  let s := univ.filter (fun i => z i ^ 2 < 97/200 ∧ 201/200 < ∑ j, |x i j|)
  have hi : sᶜ.card ≤ 16 := by
    refine inside x z hu hd _ ?_
    intro i hi hz
    exact le_of_not_gt fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, hz, h⟩)
  have hs : 17 ≤ s.card := by
    have hc := card_add_card_compl s
    rw [Fintype.card_fin] at hc
    omega
  let t := univ.filter (fun i => 1/2 ≤ z i)
  have ht : 11 ≤ t.card := completion x z hu hd s hs (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨u, w, h, h'⟩ := reflect_code x z hu hd t (fun _ hi => (mem_filter.mp hi).2)
  have hb := full _ u w h h'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hb
  omega

end OMA.R_oeis_a127081_R1_H1_R1
