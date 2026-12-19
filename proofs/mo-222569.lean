import OMAStatements.S_mo_222569
import Mathlib


namespace OMA.S_mo_222569

lemma conv_step {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f)
    {M : ℝ} (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) {a b : Fin n → ℝ}
    (ha : a ∈ stdSimplex ℝ (Fin n)) (hb : b ∈ stdSimplex ℝ (Fin n)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hab : ∀ i, (1 - t) * b i ≤ a i) : f a ≤ (1 - t) * f b + t * M := by
  set w : Fin n → ℝ := t⁻¹ • (a - (1 - t) • b) with hwd
  have hw : w ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hwd, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht0.le) (by linarith [hab i])
    · simp only [hwd, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.2, hb.2]
      field_simp; ring
  have hab' : a = (1 - t) • b + t • w := by
    funext i
    simp only [hwd, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp; ring
  have h1 : f ((1 - t) • b + t • w) ≤ (1 - t) • f b + t • f w :=
    hf.2 hb hw (by linarith) ht0.le (by ring)
  rw [← hab'] at h1
  have h2 := (abs_le.1 (hM w hw)).2
  simp only [smul_eq_mul] at h1
  nlinarith

lemma exists_pos_le {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (hx : ∀ i ∈ S, 0 < x i) :
    ∃ c > 0, ∀ i ∈ S, c ≤ x i := by
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS x, ?_, fun i hi => Finset.inf'_le _ hi⟩
    show 0 < _
    rw [Finset.lt_inf'_iff]; exact hx
  · refine ⟨1, one_pos, fun i hi => absurd ⟨i, hi⟩ hS⟩

lemma lemL {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) (S : Finset (Fin n))
    {p x : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) (hpS : ∀ i ∉ S, p i = 0)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hxS : ∀ i ∈ S, 0 < x i) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l ≤ 1) (hxp : ∀ i, (1 - l) * p i ≤ x i) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ q ∈ stdSimplex ℝ (Fin n), (∀ i ∉ S, q i = 0) → (∀ i, |q i - p i| < r) →
      f x ≤ (1 - l) * f q + l * M + ε := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_le S x hxS
  set μ := min 1 (ε / (2 * M)) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμ2 : μ * (2 * M) ≤ ε := by
    have : μ ≤ ε / (2 * M) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨μ * c, by positivity, fun q hq hqS hqp => ?_⟩
  set z : Fin n → ℝ := l⁻¹ • (x - (1 - l) • p) with hzd
  have hz : z ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hzd, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hl0.le) (by linarith [hxp i])
    · simp only [hzd, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2, hp.2]
      field_simp; ring
  set xq : Fin n → ℝ := (1 - l) • q + l • z with hxqd
  have hxq_i : ∀ i, xq i = x i + (1 - l) * (q i - p i) := by
    intro i; simp only [hxqd, hzd, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp; ring
  have hxq : xq ∈ stdSimplex ℝ (Fin n) := (convex_stdSimplex ℝ (Fin n)) hq hz
    (by linarith) hl0.le (by ring)
  have h1 : f xq ≤ (1 - l) * f q + l * f z := by
    have : f ((1 - l) • q + l • z) ≤ (1 - l) • f q + l • f z :=
      hf.2 hq hz (by linarith) hl0.le (by ring)
    simpa [smul_eq_mul] using this
  have h2 : f x ≤ (1 - μ) * f xq + μ * M := by
    refine conv_step hf hM hx hxq hμ0 hμ1 (fun i => ?_)
    rw [hxq_i]
    by_cases hi : i ∈ S
    · have h3 : (1 - l) * (q i - p i) ≤ μ * x i := by
        have h4 : (1 - l) * (q i - p i) ≤ |q i - p i| := by
          calc (1 - l) * (q i - p i) ≤ (1 - l) * |q i - p i| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
            _ ≤ 1 * |q i - p i| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ = _ := one_mul _
        have h5 := hqp i
        have h6 : μ * c ≤ μ * x i := mul_le_mul_of_nonneg_left (hc i hi) hμ0.le
        linarith
      have h7 := hxS i hi
      have h8 : (1 - μ) * (x i + (1 - l) * (q i - p i)) ≤ (1 - μ) * (x i + μ * x i) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hμ0.le hμ0.le) h7.le]
    · rw [hqS i hi, hpS i hi]
      have := hx.1 i
      nlinarith
  have hz' := (abs_le.1 (hM z hz)).2
  have hq' := abs_le.1 (hM q hq)
  have hxq' := abs_le.1 (hM xq hxq)
  nlinarith

lemma local_osc {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) (S : Finset (Fin n))
    {p : Fin n → ℝ} (hp : p ∈ stdSimplex ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x y : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) → (∀ i ∈ S, 0 < x i) →
      (∀ i ∉ S, x i = 0) → y ∈ stdSimplex ℝ (Fin n) → (∀ i ∈ S, 0 < y i) →
      (∀ i ∉ S, y i = 0) → (∀ i, |x i - p i| < r) → (∀ i, |y i - p i| < r) →
      f x ≤ f y + ε := by
  by_cases hpS : ∀ i ∉ S, p i = 0
  swap
  · push Not at hpS
    obtain ⟨i, hiS, hpi⟩ := hpS
    refine ⟨|p i|, abs_pos.2 hpi, fun x y _ _ hx0 _ _ _ hxp _ => ?_⟩
    have := hxp i
    rw [hx0 i hiS, zero_sub, abs_neg] at this
    exact absurd this (lt_irrefl _)
  set l := min 1 (ε / (8 * M)) with hld
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hlM : l * M ≤ ε / 8 := by
    have : l ≤ ε / (8 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨c, hc0, hc⟩ := exists_pos_le (Finset.univ.filter (fun i => 0 < p i)) p (by simp)
  set r1 := l * c with hr1
  have hr10 : 0 < r1 := by positivity
  have hnear : ∀ x : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) → (∀ i, |x i - p i| < r1) →
      ∀ i, (1 - l) * p i ≤ x i := by
    intro x hx hxp i
    rcases lt_or_eq_of_le (hp.1 i) with h | h
    · have h1 := hc i (by simp [h])
      have h2 := (abs_lt.1 (hxp i)).1
      have h3 : l * c ≤ l * p i := mul_le_mul_of_nonneg_left h1 hl0.le
      linarith
    · rw [← h]; simp [hx.1 i]
  by_contra H
  push Not at H
  have iter : ∀ k : ℕ, ∃ x : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) ∧ (∀ i ∈ S, 0 < x i) ∧
      (∀ i, |x i - p i| < r1) ∧ -M + k * (ε / 2) ≤ f x := by
    intro k
    induction k with
    | zero =>
      obtain ⟨x, y, hx, hxS, _, _, _, _, hxp, _, _⟩ := H r1 hr10
      exact ⟨x, hx, hxS, hxp, by simpa using (abs_le.1 (hM x hx)).1⟩
    | succ k ih =>
      obtain ⟨x, hx, hxS, hxp, hfx⟩ := ih
      obtain ⟨r', hr'0, hr'⟩ := lemL hf hM0 hM S hp hpS hx hxS hl0 hl1 (hnear x hx hxp)
        (ε := ε / 4) (by positivity)
      obtain ⟨x', y', hx', hx'S, _, hy', _, hy'0, hx'p, hy'p, hlt⟩ :=
        H (min r1 r') (lt_min hr10 hr'0)
      have h1 := hr' y' hy' hy'0 (fun i => lt_of_lt_of_le (hy'p i) (min_le_right _ _))
      have h2 := abs_le.1 (hM y' hy')
      refine ⟨x', hx', hx'S, fun i => lt_of_lt_of_le (hx'p i) (min_le_left _ _), ?_⟩
      push_cast
      have h3 : (1 - l) * f y' + l * M ≤ f y' + 2 * (l * M) := by nlinarith
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * M / ε)
  obtain ⟨x, hx, _, _, hfx⟩ := iter k
  have h1 := (abs_le.1 (hM x hx)).2
  have h2 : 4 * M < k * ε := by rwa [div_lt_iff₀ hε] at hk
  linarith

lemma uc_S {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) (S : Finset (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) → (∀ i ∈ S, 0 < x i) →
      (∀ i ∉ S, x i = 0) → y ∈ stdSimplex ℝ (Fin n) → (∀ i ∈ S, 0 < y i) →
      (∀ i ∉ S, y i = 0) → (∀ i, |x i - y i| < δ) → |f x - f y| ≤ ε := by
  have hloc := fun p : stdSimplex ℝ (Fin n) => local_osc hf hM0 hM S p.2 hε
  choose r hr0 hr using hloc
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_stdSimplex ℝ (Fin n))
    (c := fun p : stdSimplex ℝ (Fin n) => Metric.ball p.1 (r p)) (fun p => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 _)⟩)
  refine ⟨δ, hδ0, fun x y hx hxS hx0 hy hyS hy0 hxy => ?_⟩
  obtain ⟨p, hp⟩ := hδ x hx
  have hxb : x ∈ Metric.ball p.1 (r p) := hp (Metric.mem_ball_self hδ0)
  have hyb : y ∈ Metric.ball p.1 (r p) := by
    apply hp
    rw [Metric.mem_ball, dist_pi_lt_iff hδ0]
    intro i; rw [Real.dist_eq, abs_sub_comm]; exact hxy i
  rw [Metric.mem_ball, dist_pi_lt_iff (hr0 p)] at hxb hyb
  simp only [Real.dist_eq] at hxb hyb
  have h1 := hr p x y hx hxS hx0 hy hyS hy0 hxb hyb
  have h2 := hr p y x hy hyS hy0 hx hxS hx0 hyb hxb
  rw [abs_le]; constructor <;> linarith

open Classical in
noncomputable def supp {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

lemma mem_supp {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : i ∈ supp x ↔ x i ≠ 0 := by
  classical
  unfold supp; simp

lemma uc_all {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Fin n → ℝ, x ∈ stdSimplex ℝ (Fin n) → y ∈ stdSimplex ℝ (Fin n) →
      supp x = supp y → (∀ i, |x i - y i| < δ) → |f x - f y| ≤ ε := by
  have h := fun S : Finset (Fin n) => uc_S hf hM0 hM S hε
  choose d hd0 hd using h
  have hne : (Finset.univ : Finset (Finset (Fin n))).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne d, ?_, fun x y hx hy hxy hd' => ?_⟩
  · show 0 < _
    rw [Finset.lt_inf'_iff]; exact fun S _ => hd0 S
  · set S := supp x
    have hxS : ∀ i ∈ S, 0 < x i := fun i hi =>
      lt_of_le_of_ne (hx.1 i) (Ne.symm ((mem_supp x i).1 hi))
    have hx0 : ∀ i ∉ S, x i = 0 := fun i hi => by
      by_contra h; exact hi ((mem_supp x i).2 h)
    have hyS : ∀ i ∈ S, 0 < y i := fun i hi => by
      rw [hxy] at hi; exact lt_of_le_of_ne (hy.1 i) (Ne.symm ((mem_supp y i).1 hi))
    have hy0 : ∀ i ∉ S, y i = 0 := fun i hi => by
      rw [hxy] at hi; by_contra h; exact hi ((mem_supp y i).2 h)
    refine hd S x y hx hxS hx0 hy hyS hy0 (fun i => lt_of_lt_of_le (hd' i) ?_)
    exact Finset.inf'_le _ (Finset.mem_univ S)

noncomputable def cell {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℕ :=
  fun i => ⌊((k : ℝ) + 1) * x i⌋₊

lemma cell_close {n : ℕ} (k : ℕ) (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : cell k x = cell k y) (i : Fin n) : |x i - y i| < 1 / ((k : ℝ) + 1) := by
  have hi := congrFun h i
  simp only [cell] at hi
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have a1 := Nat.floor_le (mul_nonneg hk.le (hx i))
  have a2 := Nat.lt_floor_add_one (((k : ℝ) + 1) * x i)
  have b1 := Nat.floor_le (mul_nonneg hk.le (hy i))
  have b2 := Nat.lt_floor_add_one (((k : ℝ) + 1) * y i)
  rw [hi] at a1 a2
  rw [lt_div_iff₀ hk]
  have e : |x i - y i| * ((k : ℝ) + 1) = |((k : ℝ) + 1) * x i - ((k : ℝ) + 1) * y i| := by
    rw [← mul_sub, abs_mul, abs_of_pos hk, mul_comm]
  rw [e, abs_lt]
  constructor <;> linarith

abbrev Ent (n : ℕ) := Finset (Fin n) × (Fin n → ℕ) × ℚ

open Classical in
noncomputable def geval {n : ℕ} (I : ℕ × List (Ent n)) (x : Fin n → ℝ) : ℝ :=
  match I.2.find? (fun e => decide (e.1 = supp x ∧ e.2.1 = cell I.1 x)) with
  | some e => (e.2.2 : ℝ)
  | none => 0

lemma geval_mem {n : ℕ} (I : ℕ × List (Ent n)) (x : Fin n → ℝ)
    (h : ∃ e ∈ I.2, e.1 = supp x ∧ e.2.1 = cell I.1 x) :
    ∃ e ∈ I.2, e.1 = supp x ∧ e.2.1 = cell I.1 x ∧ geval I x = e.2.2 := by
  obtain ⟨e0, he0, hp0⟩ := h
  unfold geval
  split
  · next e heq =>
    have h1 := List.mem_of_find?_eq_some heq
    have h2 := List.find?_some heq
    simp only [decide_eq_true_eq] at h2
    exact ⟨e, h1, h2.1, h2.2, rfl⟩
  · next heq =>
    have := List.find?_eq_none.1 heq e0 he0
    simp only [decide_eq_true_eq] at this
    exact absurd hp0 this

lemma approx {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (stdSimplex ℝ (Fin n)) f)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ x ∈ stdSimplex ℝ (Fin n), |f x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : ℕ × List (Ent n), ∀ x ∈ stdSimplex ℝ (Fin n), |f x - geval I x| ≤ ε := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := uc_all hf hM0 hM (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ0
  have hq : ∀ y : Fin n → ℝ, ∃ q : ℚ, |f y - q| < ε / 2 := fun y => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show f y - ε / 2 < f y + ε / 2 by linarith)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  choose qf hqf using hq
  let v : Finset (Fin n) × (Fin n → Fin (k + 2)) → ℚ := fun sc =>
    if h : ∃ y, y ∈ stdSimplex ℝ (Fin n) ∧ supp y = sc.1 ∧ cell k y = (fun i => (sc.2 i : ℕ))
    then qf (Classical.choose h) else 0
  let L : List (Ent n) := (Finset.univ : Finset (Finset (Fin n) × (Fin n → Fin (k + 2)))).toList.map
    (fun sc => (sc.1, (fun i => (sc.2 i : ℕ)), v sc))
  refine ⟨(k, L), fun x hx => ?_⟩
  have hcell : ∀ i, cell k x i < k + 2 := by
    intro i
    have h1 : x i ≤ 1 := by
      rw [← hx.2]; exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    have h2 : cell k x i ≤ k + 1 := by
      unfold cell
      apply Nat.floor_le_of_le
      push_cast
      nlinarith [hx.1 i]
    omega
  set cx : Fin n → Fin (k + 2) := fun i => ⟨cell k x i, hcell i⟩
  have hmem : (supp x, cell k x, v (supp x, cx)) ∈ L :=
    List.mem_map.2 ⟨(supp x, cx), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  obtain ⟨e, he, he1, he2, hev⟩ := geval_mem (k, L) x ⟨_, hmem, rfl, rfl⟩
  rw [hev]
  obtain ⟨sc, -, rfl⟩ := List.mem_map.1 he
  simp only at he1 he2 ⊢
  have h : ∃ y, y ∈ stdSimplex ℝ (Fin n) ∧ supp y = sc.1 ∧ cell k y = (fun i => (sc.2 i : ℕ)) :=
    ⟨x, hx, he1.symm, he2.symm⟩
  have hv : v sc = qf (Classical.choose h) := by simp only [v, dif_pos h]
  rw [hv]
  obtain ⟨hy, hy1, hy2⟩ := Classical.choose_spec h
  set y := Classical.choose h
  have h1 : |f x - f y| ≤ ε / 2 := by
    refine hδ x y hx hy (by rw [hy1, he1]) (fun i => ?_)
    exact lt_of_lt_of_le (cell_close k x y hx.1 hy.1 (by rw [hy2, he2]) i) hk.le
  have h2 := hqf y
  calc |f x - (qf y : ℝ)| = |(f x - f y) + (f y - qf y)| := by ring_nf
    _ ≤ |f x - f y| + |f y - qf y| := abs_add_le _ _
    _ ≤ ε := by linarith


end OMA.S_mo_222569

open OMA.S_mo_222569

theorem OMA.solution : type_of% @OMA.S_mo_222569.main := by
  intro D
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × List (Ent (D + 1)))
  refine ⟨fun j x => geval (e j) x.val, fun f hf hb ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hb
  have hM' : ∀ x ∈ stdSimplex ℝ (Fin (D + 1)), |f x| ≤ max M 1 :=
    fun x hx => (hM x hx).trans (le_max_left _ _)
  obtain ⟨I, hI⟩ := approx hf (lt_of_lt_of_le one_pos (le_max_right M 1)) hM' hε
  obtain ⟨j, rfl⟩ := he I
  refine ⟨j + 1, fun m hm => ⟨fun i => if i = j then 1 else 0, fun x => ?_⟩⟩
  have hj : j ∈ Finset.range m := Finset.mem_range.2 (by omega)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hj, if_true]
  exact hI x.val x.2
