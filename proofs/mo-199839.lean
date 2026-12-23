import OMAStatements.S_mo_199839

-- Problem: Is there a projective metric on a projective space induced by a p-norm?
-- Upstream: formal-conjectures statements/mo-199839.lean:0 (declaration OMA.S_mo_199839.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

namespace OMA.Sol199839

open OMA.S_mo_199839
open scoped ENNReal

/-- The vector (a, b, c, 0, ..., 0). -/
noncomputable def vec (k : ℕ) (a b c : ℝ) : Coordinates (k + 3) :=
  fun i => if i.val = 0 then (a : ℂ) else if i.val = 1 then (b : ℂ)
    else if i.val = 2 then (c : ℂ) else 0

lemma vec_sub (k : ℕ) (a b c a' b' c' : ℝ) :
    vec k a b c - vec k a' b' c' = vec k (a - a') (b - b') (c - c') := by
  funext i
  simp only [vec, Pi.sub_apply]
  split_ifs <;> simp

lemma two_mod (k : ℕ) : 2 % (k + 3) = 2 := Nat.mod_eq_of_lt (by omega)

lemma vec_zero (k : ℕ) (a b c : ℝ) : vec k a b c 0 = a := by simp [vec]
lemma vec_one (k : ℕ) (a b c : ℝ) : vec k a b c 1 = b := by
  simp [vec]
lemma vec_two (k : ℕ) (a b c : ℝ) : vec k a b c 2 = c := by
  simp [vec, two_mod]

lemma norm_vec {k : ℕ} {p : ℝ≥0∞} (hp : 0 < p.toReal) (a b c : ℝ) :
    ‖WithLp.toLp p (vec k a b c)‖ =
      (|a| ^ p.toReal + |b| ^ p.toReal + |c| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp [vec, add_assoc, two_mod]
  · intro i _
    simp [vec, Real.zero_rpow hp.ne']

lemma norm_vec_top_le {k : ℕ} {a b c C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C) :
    ‖WithLp.toLp ∞ (vec k a b c)‖ ≤ C := by
  rw [PiLp.norm_eq_ciSup]
  apply ciSup_le
  intro i
  have h0 : 0 ≤ C := (abs_nonneg a).trans ha
  simp only [vec]
  split_ifs <;> simp [ha, hb, hc, h0]

lemma le_norm_top {n : ℕ} (u : Coordinates n) (i : Fin n) :
    ‖u i‖ ≤ ‖WithLp.toLp ∞ u‖ := by
  rw [PiLp.norm_eq_ciSup]
  exact le_ciSup (f := fun i => ‖u i‖) (Set.finite_range _).bddAbove i

lemma norm_vec_top_eq {k : ℕ} {a b c C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C)
    (h : |a| = C ∨ |b| = C ∨ |c| = C) : ‖WithLp.toLp ∞ (vec k a b c)‖ = C := by
  apply le_antisymm (norm_vec_top_le ha hb hc)
  rcases h with h | h | h
  · have := le_norm_top (vec k a b c) 0
    rw [vec_zero] at this; simpa [h] using this
  · have := le_norm_top (vec k a b c) 1
    rw [vec_one] at this; simpa [h] using this
  · have := le_norm_top (vec k a b c) 2
    rw [vec_two] at this; simpa [h] using this

lemma norm_vec_one {k : ℕ} (a b c : ℝ) :
    ‖WithLp.toLp 1 (vec k a b c)‖ = |a| + |b| + |c| := by
  rw [norm_vec (by simp)]; simp

/-- Curves controlled by a monotone function have controlled length. -/
lemma length_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : Curve n) (g : unitInterval → ℝ)
    (hg : ∀ s t, s ≤ t → ‖WithLp.toLp p (γ t - γ s)‖ ≤ g t - g s) :
    curveLength p γ ≤ ENNReal.ofReal (g 1 - g 0) := by
  have hm : Monotone g := fun s t h => by
    have := hg s t h
    have h2 := norm_nonneg (WithLp.toLp p (γ t - γ s))
    linarith
  unfold curveLength eVariationOn
  apply iSup_le
  rintro ⟨m, u, hu, -⟩
  simp only
  calc ∑ i ∈ Finset.range m, edist (WithLp.toLp p (γ (u (i + 1)))) (WithLp.toLp p (γ (u i)))
      ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (g (u (i + 1)) - g (u i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [edist_dist, dist_eq_norm]
        apply ENNReal.ofReal_le_ofReal
        exact hg _ _ (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (g (u m) - g (u 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · rw [Finset.sum_range_sub (fun i => g (u i))]
        · intro i _
          exact sub_nonneg.2 (hm (hu (Nat.le_succ i)))
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : g (u m) ≤ g 1 := hm unitInterval.le_one'
        have h2 : g 0 ≤ g (u 0) := hm unitInterval.nonneg'
        linarith

lemma le_length {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : Curve n) (s t : unitInterval) :
    ENNReal.ofReal ‖WithLp.toLp p (γ s - γ t)‖ ≤ curveLength p γ := by
  have := eVariationOn.edist_le (fun t => WithLp.toLp p (γ t)) (Set.mem_univ s) (Set.mem_univ t)
  rw [edist_dist, dist_eq_norm] at this
  exact this

lemma le_length3 {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : Curve n) (t : unitInterval) :
    ENNReal.ofReal (‖WithLp.toLp p (γ 0 - γ t)‖ + ‖WithLp.toLp p (γ t - γ 1)‖)
      ≤ curveLength p γ := by
  have h1 := eVariationOn.edist_le (fun t => WithLp.toLp p (γ t)) (s := Set.Icc 0 t)
    (x := 0) (y := t) ⟨le_rfl, unitInterval.nonneg'⟩ ⟨unitInterval.nonneg', le_rfl⟩
  have h2 := eVariationOn.edist_le (fun t => WithLp.toLp p (γ t)) (s := Set.Icc t 1)
    (x := t) (y := 1) ⟨le_rfl, unitInterval.le_one'⟩ ⟨unitInterval.le_one', le_rfl⟩
  rw [edist_dist, dist_eq_norm] at h1 h2
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add h1 h2).trans ?_
  refine (eVariationOn.add_le_union _ ?_).trans (eVariationOn.mono _ (Set.subset_univ _))
  intro a ha b hb
  exact ha.2.trans hb.1

/-- General form of the refutation: an explicit shortest path outside the span. -/
lemma refute {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Coordinates (k + 3))
    (hx : ‖WithLp.toLp q x‖ = 1) (hy : ‖WithLp.toLp q y‖ = 1)
    (hxy : ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • y) (L : ℝ)
    (hL : ∀ c : ℂ, ‖c‖ = 1 → L ≤ ‖WithLp.toLp p (x - c • y)‖)
    (γ : Curve (k + 3)) (hγ : ∀ t, ‖WithLp.toLp q (γ t)‖ = 1) (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hlen : curveLength p γ ≤ ENNReal.ofReal L)
    (t : unitInterval) (ht : γ t ∉ Submodule.span ℂ ({x, y} : Set (Coordinates (k + 3)))) :
    ¬ HasProjectiveGeodesics (k + 3) p q := by
  intro H
  refine ht ((H x y hx hy hxy).2 γ ⟨⟨hγ, h0, 1, by simp, by simp [h1]⟩, ?_, ?_⟩ t)
  · exact hlen.trans_lt ENNReal.ofReal_lt_top
  · rintro δ ⟨-, hd0, c, hc, hd1⟩
    refine hlen.trans (le_trans ?_ (le_length p δ 0 1))
    rw [hd0, hd1]
    exact ENNReal.ofReal_le_ofReal (hL c hc)

/-- A curve given by three real coordinate functions. -/
noncomputable def mk (k : ℕ) (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Curve (k + 3) where
  toFun t := vec k (a t) (b t) (c t)
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    simp only [vec]
    split_ifs <;> fun_prop

lemma mk_apply (k : ℕ) (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (t : unitInterval) :
    mk k a b c ha hb hc t = vec k (a t) (b t) (c t) := rfl

noncomputable def half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

/-- Case p = 1, q = 1. -/
lemma case_one_one (k : ℕ) [Fact ((1 : ℝ≥0∞) ≤ 1)] : ¬ HasProjectiveGeodesics (k + 3) 1 1 := by
  refine refute 1 1 (vec k (1/2) (1/2) 0) (vec k 0 0 1) ?_ ?_ ?_ 2 ?_
    (mk k (fun t => (1 - t)^2/2) (fun t => (1 - t^2)/2) (fun t => t)
      (by fun_prop) (by fun_prop) (by fun_prop)) ?_ ?_ ?_ ?_ half ?_
  · rw [norm_vec_one]; norm_num [abs_of_pos]
  · rw [norm_vec_one]; norm_num
  · rintro ⟨c, -, h⟩
    have := congrFun h 0
    simp [vec] at this
  · intro c hc
    have h : ∀ i : Fin (k + 3), 0 ≤ ‖(vec k (1/2) (1/2) 0 - c • vec k 0 0 1) i‖ :=
      fun i => norm_nonneg _
    rw [PiLp.norm_eq_sum (by simp)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h2 : 0 ≤ ∑ i : Fin k, ‖(vec k (1/2) (1/2) 0 - c • vec k 0 0 1) i.succ.succ.succ‖ :=
      Finset.sum_nonneg fun i _ => h _
    simp [vec, hc, two_mod] at h2 ⊢
    linarith
  · intro t
    have h0 := t.2.1
    have h1 := t.2.2
    rw [mk_apply, norm_vec_one, abs_of_nonneg, abs_of_nonneg, abs_of_nonneg h0]
    · ring
    · nlinarith
    · positivity
  · rw [mk_apply]; norm_num
  · rw [mk_apply]; norm_num
  · refine (length_le 1 _ (fun t => 2 * t) ?_).trans (by simp)
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    have h0 := s.2.1
    have h1 := t.2.2
    rw [mk_apply, mk_apply, vec_sub, norm_vec_one, abs_of_nonpos, abs_of_nonpos, abs_of_nonneg]
    · linarith
    · linarith
    · nlinarith
    · nlinarith
  · rw [Submodule.mem_span_pair]
    rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [mk_apply] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, vec_zero, vec_one] at h0 h1
    rw [h0] at h1
    simp [half] at h1
    norm_num at h1

/-- Case p = 1, q = ∞. -/
lemma case_one_top (k : ℕ) [Fact ((1 : ℝ≥0∞) ≤ 1)] : ¬ HasProjectiveGeodesics (k + 3) 1 ∞ := by
  refine refute 1 ∞ (vec k 1 1 0) (vec k 0 0 1) ?_ ?_ ?_ 3 ?_
    (mk k (fun t => min 1 (2 - 2 * t)) (fun t => 1 - t) (fun t => min 1 (2 * t))
      (by fun_prop) (by fun_prop) (by fun_prop)) ?_ ?_ ?_ ?_ half ?_
  · apply norm_vec_top_eq <;> norm_num
  · apply norm_vec_top_eq <;> norm_num
  · rintro ⟨c, -, h⟩
    have := congrFun h 0
    simp [vec] at this
  · intro c hc
    have h : ∀ i : Fin (k + 3), 0 ≤ ‖(vec k 1 1 0 - c • vec k 0 0 1) i‖ :=
      fun i => norm_nonneg _
    rw [PiLp.norm_eq_sum (by simp)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h2 : 0 ≤ ∑ i : Fin k, ‖(vec k 1 1 0 - c • vec k 0 0 1) i.succ.succ.succ‖ :=
      Finset.sum_nonneg fun i _ => h _
    simp [vec, hc, two_mod] at h2 ⊢
    linarith
  · intro t
    have h0 := t.2.1
    have h1 := t.2.2
    rw [mk_apply]
    have e1 : 0 ≤ min (1 : ℝ) (2 - 2 * (t : ℝ)) := le_min (by norm_num) (by linarith)
    have e2 : 0 ≤ min (1 : ℝ) (2 * (t : ℝ)) := le_min (by norm_num) (by linarith)
    apply norm_vec_top_eq
    · rw [abs_of_nonneg e1]; exact min_le_left _ _
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg e2]; exact min_le_left _ _
    · rw [abs_of_nonneg e1, abs_of_nonneg e2]
      rcases le_total (t : ℝ) (1/2) with h | h
      · left; exact min_eq_left (by linarith)
      · right; right; exact min_eq_left (by linarith)
  · rw [mk_apply]; norm_num
  · rw [mk_apply]; norm_num
  · refine (length_le 1 _ (fun t => min 1 (2 * (t : ℝ)) - min 1 (2 - 2 * (t : ℝ)) + t) ?_).trans
      (by norm_num)
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    have h0 := s.2.1
    have h1 := t.2.2
    have e1 : min (1 : ℝ) (2 - 2 * (t : ℝ)) ≤ min 1 (2 - 2 * (s : ℝ)) := min_le_min le_rfl (by linarith)
    have e2 : min (1 : ℝ) (2 * (s : ℝ)) ≤ min 1 (2 * (t : ℝ)) := min_le_min le_rfl (by linarith)
    rw [mk_apply, mk_apply, vec_sub, norm_vec_one, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [Submodule.mem_span_pair]
    rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [mk_apply] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, vec_zero, vec_one] at h0 h1
    rw [h0] at h1
    simp [half] at h1
    norm_num at h1

/-- Case p = ∞, q = 1. -/
lemma case_top_one (k : ℕ) [Fact ((1 : ℝ≥0∞) ≤ ∞)] : ¬ HasProjectiveGeodesics (k + 3) ∞ 1 := by
  refine refute ∞ 1 (vec k 1 0 0) (vec k 0 (1/2) (1/2)) ?_ ?_ ?_ 1 ?_
    (mk k (fun t => 1 - t) (fun t => t^2/2) (fun t => t - t^2/2)
      (by fun_prop) (by fun_prop) (by fun_prop)) ?_ ?_ ?_ ?_ half ?_
  · rw [norm_vec_one]; norm_num
  · rw [norm_vec_one]; norm_num [abs_of_pos]
  · rintro ⟨c, -, h⟩
    have := congrFun h 0
    simp [vec] at this
  · intro c hc
    refine le_trans ?_ (le_norm_top _ 0)
    simp [vec]
  · intro t
    have h0 := t.2.1
    have h1 := t.2.2
    rw [mk_apply, norm_vec_one, abs_of_nonneg, abs_of_nonneg, abs_of_nonneg]
    · ring
    · nlinarith
    · positivity
    · linarith
  · rw [mk_apply]; norm_num
  · rw [mk_apply]; norm_num
  · refine (length_le ∞ _ (fun t => t) ?_).trans (by simp)
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    have h0 := s.2.1
    have h1 := t.2.2
    rw [mk_apply, mk_apply, vec_sub]
    apply norm_vec_top_le <;> rw [abs_le] <;> constructor <;> nlinarith
  · rw [Submodule.mem_span_pair]
    rintro ⟨a, b, h⟩
    have h0 := congrFun h 1
    have h1 := congrFun h 2
    rw [mk_apply] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, vec_two, vec_one] at h0 h1
    rw [h0] at h1
    simp [half] at h1
    norm_num at h1

/-- Case p = ∞, q = ∞. -/
lemma case_top_top (k : ℕ) [Fact ((1 : ℝ≥0∞) ≤ ∞)] : ¬ HasProjectiveGeodesics (k + 3) ∞ ∞ := by
  refine refute ∞ ∞ (vec k 1 1 0) (vec k 1 0 0) ?_ ?_ ?_ 1 ?_
    (mk k (fun t => 1) (fun t => 1 - t) (fun t => t * (1 - t))
      (by fun_prop) (by fun_prop) (by fun_prop)) ?_ ?_ ?_ ?_ half ?_
  · apply norm_vec_top_eq <;> norm_num
  · apply norm_vec_top_eq <;> norm_num
  · rintro ⟨c, -, h⟩
    have := congrFun h 1
    simp [vec_one] at this
  · intro c hc
    refine le_trans ?_ (le_norm_top _ 1)
    simp [vec_one]
  · intro t
    have h0 := t.2.1
    have h1 := t.2.2
    rw [mk_apply]
    apply norm_vec_top_eq
    · norm_num
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> nlinarith
    · left; norm_num
  · rw [mk_apply]; norm_num
  · rw [mk_apply]; norm_num
  · refine (length_le ∞ _ (fun t => t) ?_).trans (by simp)
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    have h0 := s.2.1
    have h1 := t.2.2
    rw [mk_apply, mk_apply, vec_sub]
    apply norm_vec_top_le <;> rw [abs_le] <;> constructor <;> nlinarith
  · rw [Submodule.mem_span_pair]
    rintro ⟨a, b, h⟩
    have h1 := congrFun h 2
    rw [mk_apply] at h1
    simp only [Pi.add_apply, Pi.smul_apply, vec_two] at h1
    simp [half] at h1
    norm_num at h1

/-! ### The modulus of a curve and the lower bound for the planar arc -/

/-- Coordinatewise modulus of a curve. -/
noncomputable def absC {n : ℕ} (γ : Curve n) : Curve n where
  toFun t := fun i => ((‖γ t i‖ : ℝ) : ℂ)
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    exact Complex.continuous_ofReal.comp (((continuous_apply i).comp γ.continuous).norm)

lemma absC_apply {n : ℕ} (γ : Curve n) (t : unitInterval) (i : Fin n) :
    absC γ t i = ((‖γ t i‖ : ℝ) : ℂ) := rfl

lemma norm_mono {n : ℕ} {p : ℝ≥0∞} (hp : 0 < p.toReal) (u v : Coordinates n)
    (h : ∀ i, ‖u i‖ ≤ ‖v i‖) : ‖WithLp.toLp p u‖ ≤ ‖WithLp.toLp p v‖ := by
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) _ (by positivity)
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le

lemma absC_length {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) (γ : Curve n) :
    curveLength p (absC γ) ≤ curveLength p γ := by
  unfold curveLength eVariationOn
  apply iSup_mono
  intro s
  apply Finset.sum_le_sum
  intro j _
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  refine norm_mono hp (absC γ _ - absC γ _) (γ _ - γ _) (fun i => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, absC_apply, absC_apply, ← Complex.ofReal_sub,
    Complex.norm_real]
  exact abs_norm_sub_norm_le _ _

lemma key_lower {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) (hq : 0 < q.toReal)
    (H : HasProjectiveGeodesics (k + 3) p q) (A B h : ℝ) (hA : 0 < A) (hB : 0 < B)
    (h0 : 0 < h) (h1 : h < 1)
    (hx : ‖WithLp.toLp q (vec k (A * (1 + h)) (A * (1 - h)) (A * 1))‖ = 1)
    (hy : ‖WithLp.toLp q (vec k (A * (1 - h)) (A * (1 + h)) (A * 1))‖ = 1)
    (hB1 : ‖WithLp.toLp q (vec k B B B)‖ = 1)
    (δ : Curve (k + 3)) (hδ : ∀ t, ‖WithLp.toLp q (δ t)‖ = 1)
    (hδ0 : δ 0 = vec k (A * (1 + h)) (A * (1 - h)) (A * 1))
    (hδ1 : δ 1 = vec k (A * (1 - h)) (A * (1 + h)) (A * 1)) :
    ENNReal.ofReal (‖WithLp.toLp p (vec k (A * (1 + h) - B) (A * (1 - h) - B) (A * 1 - B))‖ +
      ‖WithLp.toLp p (vec k (B - A * (1 - h)) (B - A * (1 + h)) (B - A * 1))‖)
      ≤ curveLength p δ := by
  have hAh : 0 < A * h := by positivity
  have hm : 0 < A * (1 - h) := mul_pos hA (by linarith)
  have hpl : 0 < A * (1 + h) := by positivity
  have hxy : ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ vec k (A * (1 + h)) (A * (1 - h)) (A * 1) =
      c • vec k (A * (1 - h)) (A * (1 + h)) (A * 1) := by
    rintro ⟨c, hc, h⟩
    have h2 := congrArg norm (congrFun h 0)
    rw [Pi.smul_apply, vec_zero, vec_zero, norm_smul, hc, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hpl.le] at h2
    nlinarith
  obtain ⟨⟨γ, ⟨hγq, hγ0, c, hc, hγ1⟩, hfin, hmin⟩, hall⟩ := H _ _ hx hy hxy
  have e0 : absC γ 0 = vec k (A * (1 + h)) (A * (1 - h)) (A * 1) := by
    funext i
    rw [absC_apply, hγ0]
    simp only [vec]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hpl.le]
    · rw [Complex.norm_real, Real.norm_of_nonneg hm.le]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · simp
  have e1 : absC γ 1 = vec k (A * (1 - h)) (A * (1 + h)) (A * 1) := by
    funext i
    rw [absC_apply, hγ1, Pi.smul_apply, norm_smul, hc, one_mul]
    simp only [vec]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hm.le]
    · rw [Complex.norm_real, Real.norm_of_nonneg hpl.le]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · simp
  have hq1 : ∀ t, ‖WithLp.toLp q (absC γ t)‖ = 1 := by
    intro t
    rw [← hγq t]
    apply le_antisymm <;> apply norm_mono hq <;> intro i <;>
      rw [absC_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hshort : IsShortest p q (vec k (A * (1 + h)) (A * (1 - h)) (A * 1))
      (vec k (A * (1 - h)) (A * (1 + h)) (A * 1)) (absC γ) := by
    refine ⟨⟨hq1, e0, 1, by simp, by simp [e1]⟩, (absC_length p hp γ).trans_lt hfin, ?_⟩
    intro δ hδ
    exact (absC_length p hp γ).trans (hmin δ hδ)
  have hspan := hall _ hshort
  -- the middle point
  have hcont : Continuous fun t : unitInterval => ‖γ t 0‖ - ‖γ t 1‖ :=
    (((continuous_apply _).comp γ.continuous).norm).sub
      (((continuous_apply _).comp γ.continuous).norm)
  have z0 : ‖γ 0 0‖ = A * (1 + h) := by
    have := congrFun e0 0
    rw [absC_apply, vec_zero] at this
    exact_mod_cast this
  have z1 : ‖γ 0 1‖ = A * (1 - h) := by
    have := congrFun e0 1
    rw [absC_apply, vec_one] at this
    exact_mod_cast this
  have z2 : ‖γ 1 0‖ = A * (1 - h) := by
    have := congrFun e1 0
    rw [absC_apply, vec_zero] at this
    exact_mod_cast this
  have z3 : ‖γ 1 1‖ = A * (1 + h) := by
    have := congrFun e1 1
    rw [absC_apply, vec_one] at this
    exact_mod_cast this
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, ‖γ t 0‖ - ‖γ t 1‖ = 0 := by
    have := mem_range_of_exists_le_of_exists_ge hcont (c := 0)
      ⟨1, by simp only [z2, z3]; nlinarith⟩ ⟨0, by simp only [z0, z1]; nlinarith⟩
    exact this
  have hmid : absC γ t = vec k ‖γ t 0‖ ‖γ t 0‖ ‖γ t 0‖ := by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hspan t)
    have i0 := congrFun hab 0
    have i1 := congrFun hab 1
    rw [absC_apply] at i0 i1
    simp only [Pi.add_apply, Pi.smul_apply, vec_zero, vec_one, smul_eq_mul] at i0 i1
    have ht' : ‖γ t 1‖ = ‖γ t 0‖ := by linarith
    rw [ht'] at i1
    have hAhc : ((A : ℂ) * (h : ℂ)) ≠ 0 := by exact_mod_cast hAh.ne'
    push_cast at i0 i1
    have hab' : a = b := by
      have : (a - b) * ((A : ℂ) * h) = 0 := by linear_combination (i0 - i1) / 2
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hAhc
    subst hab'
    funext i
    rw [← hab]
    simp only [vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [← i0]; push_cast; ring
    · rw [← i0]; push_cast; ring
    · rw [← i0]; push_cast; ring
    · simp
  have hr : ‖γ t 0‖ = B := by
    have h3 := hq1 t
    rw [hmid, ← hB1, norm_vec hq, norm_vec hq] at h3
    have h4 := (Real.rpow_left_inj (by positivity) (by positivity)
      (one_div_pos.2 hq).ne').1 h3
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hB] at h4
    have h5 : ‖γ t 0‖ ^ q.toReal = B ^ q.toReal := by linarith
    exact (Real.rpow_left_inj (norm_nonneg _) hB.le hq.ne').1 h5
  have hfinal := le_length3 p (absC γ) t
  rw [hmid, hr, e0, e1, vec_sub, vec_sub] at hfinal
  exact hfinal.trans (hshort.2.2 δ ⟨hδ, hδ0, 1, by simp, by simp [hδ1]⟩)

lemma norm_vec_mul {k : ℕ} {p : ℝ≥0∞} (hp : 0 < p.toReal) {A : ℝ} (hA : 0 ≤ A) (a b c : ℝ) :
    ‖WithLp.toLp p (vec k (A * a) (A * b) (A * c))‖ =
      A * (|a| ^ p.toReal + |b| ^ p.toReal + |c| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [norm_vec hp]
  simp only [abs_mul, abs_of_nonneg hA]
  rw [Real.mul_rpow hA (abs_nonneg _), Real.mul_rpow hA (abs_nonneg _),
    Real.mul_rpow hA (abs_nonneg _), ← mul_add, ← mul_add,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA,
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The scaled comparison: every competitor is at least as long as the chord polygon through
the middle point of the planar arc. -/
lemma key {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) (hq : 0 < q.toReal)
    (H : HasProjectiveGeodesics (k + 3) p q) (d h : ℝ) (hd : 0 ≤ d)
    (h0 : 0 < h) (h1 : h < 1)
    (hE : 3 * (1 + d) ^ q.toReal = (1 + h) ^ q.toReal + (1 - h) ^ q.toReal + 1)
    (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hD : ∀ t : unitInterval, |a t| ^ q.toReal + |b t| ^ q.toReal + |c t| ^ q.toReal =
      (1 + h) ^ q.toReal + (1 - h) ^ q.toReal + 1)
    (a0 : a 0 = 1 + h) (b0 : b 0 = 1 - h) (c0 : c 0 = 1)
    (a1 : a 1 = 1 - h) (b1 : b 1 = 1 + h) (c1 : c 1 = 1)
    (g : ℝ → ℝ) (hg : ∀ s t : unitInterval, s ≤ t →
      (|a t - a s| ^ p.toReal + |b t - b s| ^ p.toReal + |c t - c s| ^ p.toReal) ^
        (1 / p.toReal) ≤ g t - g s) :
    2 * (|h - d| ^ p.toReal + |h + d| ^ p.toReal + d ^ p.toReal) ^ (1 / p.toReal)
      ≤ g 1 - g 0 := by
  set Q := q.toReal with hQ
  set P := p.toReal with hP
  set D := (1 + h) ^ Q + (1 - h) ^ Q + 1 with hDdef
  have hm : 0 < 1 - h := by linarith
  have hDpos : 0 < D := by positivity
  set A := (D ^ (1 / Q))⁻¹ with hAdef
  have hA : 0 < A := by positivity
  have hAD : A * D ^ (1 / Q) = 1 := inv_mul_cancel₀ (by positivity)
  have hnorm : ∀ u v w : ℝ, |u| ^ Q + |v| ^ Q + |w| ^ Q = D →
      ‖WithLp.toLp q (vec k (A * u) (A * v) (A * w))‖ = 1 := by
    intro u v w huvw
    rw [norm_vec_mul hq hA.le, huvw, hAD]
  have hlow := key_lower p q hp hq H A (A * (1 + d)) h hA (by positivity) h0 h1
    (hnorm _ _ _ (by rw [abs_of_pos (by linarith), abs_of_pos hm]; simp [hDdef]))
    (hnorm _ _ _ (by rw [abs_of_pos hm, abs_of_pos (by linarith)]; simp [hDdef, add_comm]))
    (hnorm _ _ _ (by rw [abs_of_pos (by linarith)]; linarith))
    (mk k (fun t => A * a t) (fun t => A * b t) (fun t => A * c t)
      (by fun_prop) (by fun_prop) (by fun_prop))
    (fun t => hnorm _ _ _ (hD t))
    (by rw [mk_apply]; simp [a0, b0, c0]) (by rw [mk_apply]; simp [a1, b1, c1])
  have hup := length_le p (mk k (fun t => A * a t) (fun t => A * b t) (fun t => A * c t)
      (by fun_prop) (by fun_prop) (by fun_prop)) (fun t => A * g t) (by
    intro s t hst
    rw [mk_apply, mk_apply, vec_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub,
      norm_vec_mul hp hA.le]
    exact mul_le_mul_of_nonneg_left (hg s t hst) hA.le)
  have h3 := hlow.trans hup
  rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub,
    norm_vec_mul hp hA.le, norm_vec_mul hp hA.le] at h3
  have e1 : |1 + h - (1 + d)| = |h - d| := by congr 1; ring
  have e2 : |1 - h - (1 + d)| = |h + d| := by
    rw [show 1 - h - (1 + d) = -(h + d) by ring, abs_neg]
  have e3 : |1 - (1 + d)| = d := by
    rw [show 1 - (1 + d) = -d by ring, abs_neg, abs_of_nonneg hd]
  have e4 : |1 + d - (1 - h)| = |h + d| := by congr 1; ring
  have e5 : |1 + d - (1 + h)| = |h - d| := by rw [abs_sub_comm, add_sub_add_left_eq_sub]
  have e6 : |1 + d - 1| = d := by rw [add_sub_cancel_left, abs_of_nonneg hd]
  rw [e1, e2, e3, e4, e5, e6, add_comm (|h + d| ^ P) (|h - d| ^ P)] at h3
  have hnn : 0 ≤ (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P) := by positivity
  by_contra hcon
  push Not at hcon
  have hpos : 0 < A * (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P) +
      A * (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P) := by
    have : 0 ≤ g 1 - g 0 := by
      have := hg 0 1 (by exact zero_le_one)
      refine le_trans ?_ this
      positivity
    have h5 : 0 < (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P) := by linarith
    positivity
  have h4 := (ENNReal.ofReal_le_ofReal_iff' ).1 h3
  rcases h4 with h4 | h4
  · have : A * (2 * (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P)) ≤ A * (g 1 - g 0) := by
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at h4
      linarith
    exact absurd (le_of_mul_le_mul_left this hA) (not_le.2 hcon)
  · linarith
/-! ### Elementary estimates for real powers -/

lemma mvt (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ b ^ r - a ^ r = r * x ^ (r - 1) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨a, le_rfl, le_rfl, by simp⟩
  · obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ r)
      (fun x => r * x ^ (r - 1)) hlt
      (fun x hx => (Real.continuousAt_rpow_const x r
        (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne'))
    refine ⟨x, hx.1.le, hx.2.le, ?_⟩
    rw [h, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']

lemma pow_bounds {r : ℝ} (hr : 0 < r) : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ a b : ℝ,
    1 / 2 ≤ a → a ≤ b → b ≤ 3 / 2 →
      m * (b - a) ≤ b ^ r - a ^ r ∧ b ^ r - a ^ r ≤ M * (b - a) := by
  have key : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 →
      m ≤ x ^ (r - 1) ∧ x ^ (r - 1) ≤ M := by
    rcases le_total 0 (r - 1) with h | h
    · refine ⟨(1 / 2) ^ (r - 1), (3 / 2) ^ (r - 1), by positivity, by positivity,
        fun x h1 h2 => ⟨Real.rpow_le_rpow (by norm_num) h1 h, Real.rpow_le_rpow (by linarith) h2 h⟩⟩
    · refine ⟨(3 / 2) ^ (r - 1), (1 / 2) ^ (r - 1), by positivity, by positivity,
        fun x h1 h2 => ⟨Real.rpow_le_rpow_of_nonpos (by linarith) h2 h,
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1 h⟩⟩
  obtain ⟨m, M, hm, hM, hx⟩ := key
  refine ⟨r * m, r * M, by positivity, by positivity, fun a b h1 h2 h3 => ?_⟩
  obtain ⟨x, hx1, hx2, he⟩ := mvt r (by linarith : 0 < a) h2
  obtain ⟨h4, h5⟩ := hx x (by linarith) (by linarith)
  have h6 : 0 ≤ b - a := by linarith
  rw [he]
  constructor
  · gcongr
  · gcongr

lemma f_lower {Q : ℝ} (hQ : 1 < Q) : ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 →
    2 + c * h ^ 2 ≤ (1 + h) ^ Q + (1 - h) ^ Q := by
  obtain ⟨m, M, hm, hM, hb⟩ := pow_bounds (sub_pos.2 hQ)
  refine ⟨Q * m / 2, by positivity, fun h h0 h1 => ?_⟩
  obtain ⟨x1, a1, b1, e1⟩ := mvt Q (by linarith : 0 < 1 + h / 2) (by linarith : 1 + h / 2 ≤ 1 + h)
  obtain ⟨x2, a2, b2, e2⟩ := mvt Q (by linarith : (0 : ℝ) < 1) (by linarith : 1 ≤ 1 + h / 2)
  obtain ⟨x3, a3, b3, e3⟩ := mvt Q (by linarith : 0 < 1 - h / 2) (by linarith : 1 - h / 2 ≤ 1)
  obtain ⟨x4, a4, b4, e4⟩ := mvt Q (by linarith : 0 < 1 - h) (by linarith : 1 - h ≤ 1 - h / 2)
  have hQ1 : 0 ≤ Q - 1 := by linarith
  have c1 : (1 + h / 2) ^ (Q - 1) ≤ x1 ^ (Q - 1) := Real.rpow_le_rpow (by linarith) a1 hQ1
  have c2 : 1 ≤ x2 ^ (Q - 1) := Real.one_le_rpow a2 hQ1
  have c3 : x3 ^ (Q - 1) ≤ 1 := Real.rpow_le_one (by linarith) b3 hQ1
  have c4 : x4 ^ (Q - 1) ≤ (1 - h / 2) ^ (Q - 1) := Real.rpow_le_rpow (by linarith) b4 hQ1
  have c5 := (hb (1 - h / 2) (1 + h / 2) (by linarith) (by linarith) (by linarith)).1
  rw [Real.one_rpow] at e2 e3
  have hQh : 0 ≤ Q * (h / 2) := by positivity
  have d : (x1 ^ (Q - 1) + x2 ^ (Q - 1) - x3 ^ (Q - 1) - x4 ^ (Q - 1)) ≥ m * h := by linarith
  have d2 := mul_le_mul_of_nonneg_left d hQh
  have e : (1 + h) ^ Q + (1 - h) ^ Q - 2 = Q * (h / 2) *
      (x1 ^ (Q - 1) + x2 ^ (Q - 1) - x3 ^ (Q - 1) - x4 ^ (Q - 1)) := by
    linear_combination e1 + e2 - e3 - e4
  nlinarith

lemma f_lip {Q : ℝ} (hQ : 1 < Q) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 →
    ∀ s t : ℝ, -h ≤ s → s ≤ t → t ≤ h →
      |((1 + t) ^ Q + (1 - t) ^ Q) - ((1 + s) ^ Q + (1 - s) ^ Q)| ≤ K * h * (t - s) := by
  obtain ⟨m, M, hm, hM, hb⟩ := pow_bounds (sub_pos.2 hQ)
  refine ⟨Q * (2 * M), by positivity, fun h h0 h1 s t hs hst ht => ?_⟩
  obtain ⟨x1, a1, b1, e1⟩ := mvt Q (by linarith : 0 < 1 + s) (by linarith : 1 + s ≤ 1 + t)
  obtain ⟨x2, a2, b2, e2⟩ := mvt Q (by linarith : 0 < 1 - t) (by linarith : 1 - t ≤ 1 - s)
  have hQ1 : 0 ≤ Q - 1 := by linarith
  have c1 : (1 - h) ^ (Q - 1) ≤ x1 ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c2 : (1 - h) ^ (Q - 1) ≤ x2 ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c3 : x1 ^ (Q - 1) ≤ (1 + h) ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c4 : x2 ^ (Q - 1) ≤ (1 + h) ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c5 := (hb (1 - h) (1 + h) (by linarith) (by linarith) (by linarith)).2
  have e : ((1 + t) ^ Q + (1 - t) ^ Q) - ((1 + s) ^ Q + (1 - s) ^ Q) =
      Q * (t - s) * (x1 ^ (Q - 1) - x2 ^ (Q - 1)) := by
    linear_combination e1 - e2
  have hQt : 0 ≤ Q * (t - s) := mul_nonneg (by linarith) (by linarith)
  have d : |x1 ^ (Q - 1) - x2 ^ (Q - 1)| ≤ 2 * M * h := by
    rw [abs_le]; constructor <;> linarith
  rw [e, abs_mul, abs_of_nonneg hQt]
  calc _ ≤ Q * (t - s) * (2 * M * h) := mul_le_mul_of_nonneg_left d hQt
    _ = _ := by ring

lemma f_max {Q : ℝ} (hQ : 1 < Q) {h t : ℝ} (h1 : h < 1) (ht1 : -h ≤ t) (ht2 : t ≤ h) :
    (1 + t) ^ Q + (1 - t) ^ Q ≤ (1 + h) ^ Q + (1 - h) ^ Q := by
  have main : ∀ t : ℝ, 0 ≤ t → t ≤ h →
      (1 + t) ^ Q + (1 - t) ^ Q ≤ (1 + h) ^ Q + (1 - h) ^ Q := by
    intro t h0 ht
    obtain ⟨x1, a1, b1, e1⟩ := mvt Q (by linarith : 0 < 1 + t) (by linarith : 1 + t ≤ 1 + h)
    obtain ⟨x2, a2, b2, e2⟩ := mvt Q (by linarith : 0 < 1 - h) (by linarith : 1 - h ≤ 1 - t)
    have hQ1 : 0 ≤ Q - 1 := by linarith
    have c2 : 1 ≤ x1 ^ (Q - 1) := Real.one_le_rpow (by linarith) hQ1
    have c3 : x2 ^ (Q - 1) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hQ1
    have hQt : 0 ≤ Q * (h - t) := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left (c3.trans c2) hQt
    linarith
  rcases le_total 0 t with h0 | h0
  · exact main t h0 ht2
  · have := main (-t) (by linarith) (by linarith)
    rw [← sub_eq_add_neg, sub_neg_eq_add] at this
    linarith

lemma d_lower {Q : ℝ} (hQ : 1 < Q) : ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 →
    ∃ d : ℝ, c * h ^ 2 ≤ d ∧ 3 * (1 + d) ^ Q = (1 + h) ^ Q + (1 - h) ^ Q + 1 := by
  obtain ⟨c, hc, hf⟩ := f_lower hQ
  obtain ⟨m, M, hm, hM, hb⟩ := pow_bounds (by linarith : 0 < Q)
  refine ⟨min (1 / 2) (c / 3 / M), by positivity, fun h h0 h1 => ?_⟩
  have hf' := hf h h0 h1
  set c' := min (1 / 2) (c / 3 / M) with hc'
  have hc'0 : 0 < c' := by positivity
  have hh : h ^ 2 ≤ 1 := by nlinarith
  have hc1 : c' * h ^ 2 ≤ 1 / 2 := by
    have : c' ≤ 1 / 2 := min_le_left _ _
    nlinarith [sq_nonneg h]
  have hc2 : M * c' ≤ c / 3 := by
    have : c' ≤ c / 3 / M := min_le_right _ _
    calc M * c' ≤ M * (c / 3 / M) := mul_le_mul_of_nonneg_left this hM.le
      _ = c / 3 := by field_simp
  have hX : 0 ≤ ((1 + h) ^ Q + (1 - h) ^ Q + 1) / 3 := by
    have : 0 ≤ c * h ^ 2 := by positivity
    linarith
  refine ⟨(((1 + h) ^ Q + (1 - h) ^ Q + 1) / 3) ^ Q⁻¹ - 1, ?_, ?_⟩
  · have h2 : 1 + c' * h ^ 2 ≤ (((1 + h) ^ Q + (1 - h) ^ Q + 1) / 3) ^ Q⁻¹ := by
      rw [Real.le_rpow_inv_iff_of_pos (by positivity) hX (by linarith)]
      have := (hb 1 (1 + c' * h ^ 2) (by norm_num) (by nlinarith [sq_nonneg h])
        (by linarith)).2
      rw [Real.one_rpow] at this
      have h3 : M * (1 + c' * h ^ 2 - 1) ≤ c / 3 * h ^ 2 := by
        have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg h)
        linarith
      linarith
    linarith
  · rw [add_sub_cancel, ← Real.rpow_mul hX, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    ring

lemma small {r e : ℝ} (hr : 0 < r) (he : 0 < e) : ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ h ^ r < e := by
  refine ⟨min (1 / 2) ((e / 2) ^ r⁻¹), by positivity, min_le_left _ _, ?_⟩
  calc (min (1 / 2) ((e / 2) ^ r⁻¹)) ^ r ≤ ((e / 2) ^ r⁻¹) ^ r :=
        Real.rpow_le_rpow (by positivity) (min_le_right _ _) hr.le
    _ = e / 2 := by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr.ne', Real.rpow_one]
    _ < e := by linarith

lemma sq_rpow (x P : ℝ) : (x ^ 2) ^ (P / 2) = |x| ^ P := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  push_cast
  ring

lemma rmean (w₁ w₂ z₁ z₂ : ℝ) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hz1 : 0 ≤ z₁) (hz2 : 0 ≤ z₂) {r : ℝ} (hr : 1 ≤ r) :
    (w₁ * z₁ + w₂ * z₂) ^ r ≤ w₁ * z₁ ^ r + w₂ * z₂ ^ r := by
  have := (convexOn_rpow hr).2 (x := z₁) hz1 (y := z₂) hz2 h1 h2 hw
  simpa [smul_eq_mul] using this

lemma sub_le_rpow_sub {Q : ℝ} (hQ : 1 < Q) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b - a ≤ b ^ Q - a ^ Q := by
  obtain ⟨x, h1, h2, e⟩ := mvt Q (by linarith : 0 < a) hab
  have c2 : 1 ≤ x ^ (Q - 1) := Real.one_le_rpow (by linarith) (by linarith)
  rw [e]
  have : 1 ≤ Q * x ^ (Q - 1) := by nlinarith
  nlinarith

lemma abs_sub_le_rpow_sub {Q : ℝ} (hQ : 1 < Q) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |a - b| ≤ |a ^ Q - b ^ Q| := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_sub_comm (a ^ Q)]
    rw [abs_of_nonneg (by linarith)]
    exact (sub_le_rpow_sub hQ ha h).trans (le_abs_self _)
  · rw [abs_of_nonneg (by linarith)]
    exact (sub_le_rpow_sub hQ hb h).trans (le_abs_self _)

/-! ### Case 2 < p < ∞ -/

lemma case_large {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) (hq : 1 < q.toReal) :
    ¬ HasProjectiveGeodesics (k + 3) p q := by
  intro H
  have hkey := key (k := k) p q (by linarith) (by linarith) H
  set Q := q.toReal with hQ
  set P := p.toReal with hP
  obtain ⟨K, hK, hKf⟩ := f_lip hq
  obtain ⟨c, hc, hcd⟩ := d_lower hq
  have hK2 : 0 < (2 * K) ^ P := by positivity
  have hP0 : 0 < P := by linarith
  obtain ⟨h, h0, h1, hh⟩ := small (r := P - 2) (e := P * c ^ 2 / K ^ P) (by linarith)
    (by positivity)
  obtain ⟨d, hd1, hd2⟩ := hcd h h0.le h1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  set D := (1 + h) ^ Q + (1 - h) ^ Q with hD
  have hτ : ∀ t : unitInterval, -h ≤ h * (1 - 2 * t) ∧ h * (1 - 2 * t) ≤ h := by
    intro t
    have h2 := t.2.1
    have h3 := t.2.2
    constructor <;> nlinarith
  let W : ℝ → ℝ := fun t =>
    (1 + D - ((1 + h * (1 - 2 * t)) ^ Q + (1 - h * (1 - 2 * t)) ^ Q)) ^ Q⁻¹
  have hWc : Continuous W := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    refine continuous_const.sub (Continuous.add ?_ ?_)
    · exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))
    · exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))
  have hbase : ∀ t : unitInterval,
      1 ≤ 1 + D - ((1 + h * (1 - 2 * t)) ^ Q + (1 - h * (1 - 2 * t)) ^ Q) := by
    intro t
    have := f_max hq (by linarith : h < 1) (hτ t).1 (hτ t).2
    linarith
  have hW1 : ∀ t : unitInterval, 1 ≤ W t := fun t =>
    Real.one_le_rpow (hbase t) (by positivity)
  have hWQ : ∀ t : unitInterval, (W t) ^ Q =
      1 + D - ((1 + h * (1 - 2 * t)) ^ Q + (1 - h * (1 - 2 * t)) ^ Q) := by
    intro t
    have := hbase t
    simp only [W]
    rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ (by linarith), Real.rpow_one]
  have hlip : ∀ s t : unitInterval, s ≤ t → |W t - W s| ≤ K * h * (2 * h * (t - s)) := by
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    refine (abs_sub_le_rpow_sub hq (hW1 t) (hW1 s)).trans ?_
    rw [hWQ, hWQ]
    have := hKf h h0.le h1 (h * (1 - 2 * t)) (h * (1 - 2 * s)) (hτ t).1 (by nlinarith) (hτ s).2
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1
    ring
  have hres := hkey d h hd0.le h0 (by linarith) hd2 (fun t => 1 + h * (1 - 2 * t))
    (fun t => 1 - h * (1 - 2 * t)) W (by fun_prop) (by fun_prop) hWc
    (by
      intro t
      have h2 := hτ t
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [hW1 t]), hWQ t]
      ring)
    (by ring) (by ring)
    (by simp only [W]; rw [show 1 + D - ((1 + h * (1 - 2 * 0)) ^ Q + (1 - h * (1 - 2 * 0)) ^ Q) = 1
          by rw [hD]; ring_nf]; exact Real.one_rpow _)
    (by ring) (by ring)
    (by simp only [W]; rw [show 1 + D - ((1 + h * (1 - 2 * 1)) ^ Q + (1 - h * (1 - 2 * 1)) ^ Q) = 1
          by rw [hD]; ring_nf]; exact Real.one_rpow _)
    (fun t => 2 * h * (2 + (K * h) ^ P) ^ (1 / P) * t)
    (by
      intro s t hst
      have hst' : (s : ℝ) ≤ t := hst
      have hu : 0 ≤ 2 * h * ((t : ℝ) - s) := mul_nonneg (by linarith) (by linarith)
      have e1 : |1 + h * (1 - 2 * (t : ℝ)) - (1 + h * (1 - 2 * (s : ℝ)))| = 2 * h * (t - s) := by
        rw [show 1 + h * (1 - 2 * (t : ℝ)) - (1 + h * (1 - 2 * (s : ℝ))) = -(2 * h * (t - s)) by
          ring, abs_neg, abs_of_nonneg hu]
      have e2 : |1 - h * (1 - 2 * (t : ℝ)) - (1 - h * (1 - 2 * (s : ℝ)))| = 2 * h * (t - s) := by
        rw [show 1 - h * (1 - 2 * (t : ℝ)) - (1 - h * (1 - 2 * (s : ℝ))) = (2 * h * (t - s)) by
          ring, abs_of_nonneg hu]
      rw [e1, e2]
      have e3 : |W t - W s| ^ P ≤ (K * h) ^ P * (2 * h * (t - s)) ^ P := by
        rw [← Real.mul_rpow (by positivity) hu]
        exact Real.rpow_le_rpow (abs_nonneg _) (hlip s t hst) hP0.le
      calc ((2 * h * ((t : ℝ) - s)) ^ P + (2 * h * ((t : ℝ) - s)) ^ P + |W t - W s| ^ P) ^ (1 / P)
          ≤ ((2 * h * ((t : ℝ) - s)) ^ P * (2 + (K * h) ^ P)) ^ (1 / P) := by
            apply Real.rpow_le_rpow (by positivity) _ (by positivity)
            linarith
        _ = 2 * h * (t - s) * (2 + (K * h) ^ P) ^ (1 / P) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu,
              mul_one_div_cancel hP0.ne', Real.rpow_one]
        _ = _ := by ring)
  -- final comparison
  have h2 : (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P) ≤ h * (2 + (K * h) ^ P) ^ (1 / P) := by
    linarith
  have h3 : |h - d| ^ P + |h + d| ^ P + d ^ P ≤ h ^ P * (2 + (K * h) ^ P) := by
    have := Real.rpow_le_rpow (by positivity) h2 hP0.le
    rwa [Real.mul_rpow h0.le (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hP0.ne', Real.rpow_one,
      Real.rpow_one] at this
  have h4 : 2 * (h ^ 2 + d ^ 2) ^ (P / 2) ≤ |h - d| ^ P + |h + d| ^ P := by
    have := rmean (1 / 2) (1 / 2) ((h - d) ^ 2) ((h + d) ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (sq_nonneg _) (sq_nonneg _)
      (by linarith : 1 ≤ P / 2)
    rw [sq_rpow, sq_rpow, show 1 / 2 * (h - d) ^ 2 + 1 / 2 * (h + d) ^ 2 = h ^ 2 + d ^ 2 by ring]
      at this
    linarith
  have h5 : h ^ P * (1 + P / 2 * (c * h) ^ 2) ≤ (h ^ 2 + d ^ 2) ^ (P / 2) := by
    have e1 : h ^ 2 * (1 + (c * h) ^ 2) ≤ h ^ 2 + d ^ 2 := by
      have : (c * h ^ 2) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
      nlinarith
    calc h ^ P * (1 + P / 2 * (c * h) ^ 2) ≤ h ^ P * (1 + (c * h) ^ 2) ^ (P / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_add_mul_self_le_rpow_one_add (by nlinarith [sq_nonneg (c * h)]) (by linarith)
      _ = (h ^ 2 * (1 + (c * h) ^ 2)) ^ (P / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), sq_rpow, abs_of_pos h0]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) e1 (by linarith)
  have hdP : 0 < d ^ P := by positivity
  have h6 : h ^ P * (P * (c * h) ^ 2) < h ^ P * (K * h) ^ P := by linarith
  have h7 : P * (c * h) ^ 2 < (K * h) ^ P := lt_of_mul_lt_mul_left h6 (by positivity)
  have h8 : (K * h) ^ P = K ^ P * h ^ (P - 2) * h ^ 2 := by
    rw [Real.mul_rpow hK.le h0.le, mul_assoc, ← Real.rpow_natCast h 2, ← Real.rpow_add h0]
    congr 2
    push_cast
    ring
  have h9 : K ^ P * h ^ (P - 2) < P * c ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at hh
    linarith
  have h10 := mul_lt_mul_of_pos_right h9 (by positivity : 0 < h ^ 2)
  rw [h8] at h7
  linarith [mul_pow c h 2]

/-! ### Case 1 < p < 2 -/

lemma ratio {Q : ℝ} (hQ : 1 < Q) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 2 →
    ∀ a a' b b' : ℝ, 1 - h ≤ a' → a' ≤ a → a ≤ 1 + h → 1 - h ≤ b → b ≤ b' → b' ≤ 1 + h →
      a ^ Q - a' ^ Q = b' ^ Q - b ^ Q →
      |(a - a') - (b' - b)| ≤ K * h * ((a - a') + (b' - b)) := by
  obtain ⟨m, M, hm, hM, hb⟩ := pow_bounds (sub_pos.2 hQ)
  have hm0 : 0 < (1 / 2 : ℝ) ^ (Q - 1) := by positivity
  refine ⟨2 * M / (1 / 2) ^ (Q - 1), by positivity, ?_⟩
  intro h h0 h1 a a' b b' h2 h3 h4 h5 h6 h7 he
  obtain ⟨x1, a1, b1, e1⟩ := mvt Q (by linarith : 0 < a') h3
  obtain ⟨x2, a2, b2, e2⟩ := mvt Q (by linarith : 0 < b) h6
  have hQ1 : 0 ≤ Q - 1 := by linarith
  have c1 : (1 - h) ^ (Q - 1) ≤ x1 ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c2 : (1 - h) ^ (Q - 1) ≤ x2 ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c3 : x1 ^ (Q - 1) ≤ (1 + h) ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c4 : x2 ^ (Q - 1) ≤ (1 + h) ^ (Q - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hQ1
  have c5 := (hb (1 - h) (1 + h) (by linarith) (by linarith) (by linarith)).2
  have c6 : (1 / 2) ^ (Q - 1) ≤ (1 - h) ^ (Q - 1) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) hQ1
  set m0 := (1 / 2 : ℝ) ^ (Q - 1)
  set u := a - a' with hu
  set v := b' - b with hv
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have e3 : x1 ^ (Q - 1) * u = x2 ^ (Q - 1) * v := by
    have : Q * (x1 ^ (Q - 1) * u) = Q * (x2 ^ (Q - 1) * v) := by
      linear_combination he - e1 + e2
    exact mul_left_cancel₀ (by linarith) this
  have e4 : x1 ^ (Q - 1) * (u - v) = (x2 ^ (Q - 1) - x1 ^ (Q - 1)) * v := by
    linear_combination e3
  have d : |x2 ^ (Q - 1) - x1 ^ (Q - 1)| ≤ 2 * M * h := by
    rw [abs_le]; constructor <;> linarith
  have e5 : m0 * |u - v| ≤ 2 * M * h * v := by
    calc m0 * |u - v| ≤ x1 ^ (Q - 1) * |u - v| :=
          mul_le_mul_of_nonneg_right (c6.trans c1) (abs_nonneg _)
      _ = |x1 ^ (Q - 1) * (u - v)| := by
          rw [abs_mul, abs_of_nonneg (hm0.le.trans (c6.trans c1))]
      _ = |x2 ^ (Q - 1) - x1 ^ (Q - 1)| * v := by rw [e4, abs_mul, abs_of_nonneg hv0]
      _ ≤ _ := mul_le_mul_of_nonneg_right d hv0
  have e6 : 2 * M * h * v ≤ 2 * M * h * (u + v) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e7 : |u - v| ≤ (2 * M * h * (u + v)) / m0 := by
    rw [le_div_iff₀ hm0]; linarith
  refine e7.trans (le_of_eq (by ring))

lemma two_norm_bound {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2) {u v e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : 0 ≤ e) (huv : |u - v| ≤ e * (u + v)) :
    (u ^ P + v ^ P) ^ (1 / P) ≤ 2 ^ (1 / P) * ((1 + e ^ 2) * ((u + v) / 2)) := by
  have hP0 : 0 < P := by linarith
  have hz : ((u ^ 2 + v ^ 2) / 2) ≤ ((1 + e ^ 2) * ((u + v) / 2)) ^ 2 := by
    have h1 : (u - v) ^ 2 ≤ (e * (u + v)) ^ 2 := by
      rw [← sq_abs (u - v)]
      exact pow_le_pow_left₀ (abs_nonneg _) huv 2
    have h2 : 0 ≤ e ^ 2 * (u + v) ^ 2 := by positivity
    have h3 : 0 ≤ e ^ 4 * (u + v) ^ 2 := by positivity
    nlinarith
  have h1 := rmean (1 / 2) (1 / 2) (u ^ P) (v ^ P)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      (by rw [le_div_iff₀ hP0]; linarith : 1 ≤ 2 / P)
  have e1 : ∀ x : ℝ, 0 ≤ x → (x ^ P) ^ (2 / P) = x ^ 2 := by
    intro x hx
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hP0.ne']
    exact Real.rpow_natCast x 2
  rw [e1 u hu, e1 v hv] at h1
  have h2 : ((u ^ P + v ^ P) / 2) ^ (2 / P) ≤ ((1 + e ^ 2) * ((u + v) / 2)) ^ 2 := by
    rw [show (u ^ P + v ^ P) / 2 = 1 / 2 * u ^ P + 1 / 2 * v ^ P by ring]
    linarith
  have h3 : (((u ^ P + v ^ P) / 2) ^ (1 / P)) ^ 2 = ((u ^ P + v ^ P) / 2) ^ (2 / P) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [← h3] at h2
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h2
  calc (u ^ P + v ^ P) ^ (1 / P) = (2 * ((u ^ P + v ^ P) / 2)) ^ (1 / P) := by congr 1; ring
    _ = 2 ^ (1 / P) * ((u ^ P + v ^ P) / 2) ^ (1 / P) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

lemma case_small {k : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hq : 1 < q.toReal) : ¬ HasProjectiveGeodesics (k + 3) p q := by
  intro H
  have hkey := key (k := k) p q (by linarith) (by linarith) H
  set Q := q.toReal with hQ
  set P := p.toReal with hP
  obtain ⟨K, hK, hKf⟩ := ratio hq
  obtain ⟨c, hc, hcd⟩ := d_lower hq
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  obtain ⟨h, h0, h1, hh⟩ := small (r := 2 - P) (e := c ^ P / (2 * (2 * K ^ 2 + K ^ 4)))
    (by linarith) (by positivity)
  obtain ⟨d, hd1, hd2⟩ := hcd h h0.le h1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  set D := (1 + h) ^ Q + (1 - h) ^ Q with hD
  have hm : 0 < 1 - h := by linarith
  have hτ : ∀ t : unitInterval, 1 - h ≤ 1 + h * (1 - 2 * t) ∧ 1 + h * (1 - 2 * t) ≤ 1 + h := by
    intro t
    have h2 := t.2.1
    have h3 := t.2.2
    constructor <;> nlinarith
  let V : ℝ → ℝ := fun t => (D - (1 + h * (1 - 2 * t)) ^ Q) ^ Q⁻¹
  have hVc : Continuous V := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
    refine continuous_const.sub ?_
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))
  have hbase : ∀ t : unitInterval, (1 - h) ^ Q ≤ D - (1 + h * (1 - 2 * t)) ^ Q ∧
      D - (1 + h * (1 - 2 * t)) ^ Q ≤ (1 + h) ^ Q := by
    intro t
    have h2 := Real.rpow_le_rpow hm.le (hτ t).1 hQ0.le
    have h3 := Real.rpow_le_rpow (by linarith [(hτ t).1]) (hτ t).2 hQ0.le
    constructor <;> linarith
  have hroot : ∀ x : ℝ, 0 ≤ x → (x ^ Q) ^ Q⁻¹ = x := fun x hx =>
    Real.rpow_rpow_inv hx hQ0.ne'
  have hpm : 0 < (1 - h) ^ Q := by positivity
  have hV1 : ∀ t : unitInterval, 1 - h ≤ V t := fun t => by
    have := Real.rpow_le_rpow hpm.le (hbase t).1 (by positivity : 0 ≤ Q⁻¹)
    rwa [hroot _ hm.le] at this
  have hV2 : ∀ t : unitInterval, V t ≤ 1 + h := fun t => by
    have := Real.rpow_le_rpow (hpm.le.trans (hbase t).1) (hbase t).2 (by positivity : 0 ≤ Q⁻¹)
    rwa [hroot _ (by linarith)] at this
  have hVQ : ∀ t : unitInterval, (V t) ^ Q = D - (1 + h * (1 - 2 * t)) ^ Q := by
    intro t
    exact Real.rpow_inv_rpow (hpm.le.trans (hbase t).1) hQ0.ne'
  have hVm : ∀ s t : unitInterval, s ≤ t → V s ≤ V t := by
    intro s t hst
    have hst' : (s : ℝ) ≤ t := hst
    apply Real.rpow_le_rpow (hpm.le.trans (hbase s).1) _ (by positivity)
    have := Real.rpow_le_rpow (by linarith [(hτ t).1])
      (by nlinarith : 1 + h * (1 - 2 * (t : ℝ)) ≤ 1 + h * (1 - 2 * (s : ℝ))) hQ0.le
    linarith
  have hV0 : V 0 = 1 - h := by
    simp only [V]
    rw [show D - (1 + h * (1 - 2 * 0)) ^ Q = (1 - h) ^ Q by rw [hD]; ring_nf]
    exact hroot _ hm.le
  have hV01 : V 1 = 1 + h := by
    simp only [V]
    rw [show D - (1 + h * (1 - 2 * 1)) ^ Q = (1 + h) ^ Q by rw [hD]; ring_nf]
    exact hroot _ (by linarith)
  have hres := hkey d h hd0.le h0 (by linarith) hd2 (fun t => 1 + h * (1 - 2 * t))
    V (fun _ => 1) (by fun_prop) hVc (by fun_prop)
    (by
      intro t
      rw [abs_of_nonneg (by linarith [hτ t]), abs_of_nonneg (by linarith [hV1 t]), hVQ t,
        abs_one, Real.one_rpow]
      ring)
    (by ring) hV0 rfl (by ring) hV01 rfl
    (fun t => 2 ^ (1 / P) * ((1 + (K * h) ^ 2) * ((V t - (1 + h * (1 - 2 * t))) / 2)))
    (by
      intro s t hst
      have hst' : (s : ℝ) ≤ t := hst
      have hle : 1 + h * (1 - 2 * (t : ℝ)) ≤ 1 + h * (1 - 2 * (s : ℝ)) := by nlinarith
      have hVle := hVm s t hst
      have hr := hKf h h0.le h1 _ _ _ _ (hτ t).1 hle (hτ s).2 (hV1 s) hVle (hV2 t)
        (by rw [hVQ, hVQ]; ring)
      have hb := two_norm_bound hp1 hp2 (sub_nonneg.2 hle) (sub_nonneg.2 hVle)
        (by positivity : 0 ≤ K * h) hr
      rw [sub_self, abs_zero, Real.zero_rpow hP0.ne', add_zero, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (sub_nonneg.2 hVle)]
      refine hb.trans (le_of_eq ?_)
      ring)
  -- final comparison
  have h2 : (|h - d| ^ P + |h + d| ^ P + d ^ P) ^ (1 / P) ≤
      2 ^ (1 / P) * ((1 + (K * h) ^ 2) * h) := by
    simp only [hV0, hV01] at hres
    linarith
  have h3 : |h - d| ^ P + |h + d| ^ P + d ^ P ≤ 2 * ((1 + (K * h) ^ 2) ^ P * h ^ P) := by
    have := Real.rpow_le_rpow (by positivity) h2 hP0.le
    rwa [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) h0.le,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hP0.ne', Real.rpow_one, Real.rpow_one] at this
  have h4 : 2 * h ^ P ≤ |h - d| ^ P + |h + d| ^ P := by
    have := rmean (1 / 2) (1 / 2) |h - d| |h + d|
      (by norm_num) (by norm_num) (by norm_num) (abs_nonneg _) (abs_nonneg _) hp1.le
    have h5 : h ^ P ≤ (1 / 2 * |h - d| + 1 / 2 * |h + d|) ^ P := by
      apply Real.rpow_le_rpow h0.le _ hP0.le
      linarith [le_abs_self (h - d), le_abs_self (h + d)]
    linarith
  have h5 : (1 + (K * h) ^ 2) ^ P ≤ 1 + (2 * K ^ 2 + K ^ 4) * h ^ 2 := by
    calc (1 + (K * h) ^ 2) ^ P ≤ (1 + (K * h) ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (K * h)]) hp2.le
      _ = (1 + (K * h) ^ 2) ^ 2 := Real.rpow_natCast _ 2
      _ ≤ _ := by
          have h6 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
          have h7 : K ^ 4 * h ^ 4 ≤ K ^ 4 * h ^ 2 :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
          nlinarith
  have h6 : (c * h ^ 2) ^ P ≤ d ^ P := Real.rpow_le_rpow (by positivity) hd1 hP0.le
  have hhP : 0 < h ^ P := by positivity
  have h7 := mul_le_mul_of_nonneg_right h5 hhP.le
  have h8 : (c * h ^ 2) ^ P = c ^ P * h ^ P * h ^ P := by
    rw [Real.mul_rpow hc.le (by positivity), sq, Real.mul_rpow h0.le h0.le]
    ring
  have h9 : c ^ P * h ^ P * h ^ P ≤ 2 * ((2 * K ^ 2 + K ^ 4) * h ^ 2) * h ^ P := by linarith
  have h10 : c ^ P * h ^ P ≤ 2 * ((2 * K ^ 2 + K ^ 4) * h ^ 2) := le_of_mul_le_mul_right h9 hhP
  have h11 : h ^ 2 = h ^ (2 - P) * h ^ P := by
    rw [← Real.rpow_add h0, sub_add_cancel]
    exact (Real.rpow_natCast h 2).symm
  rw [h11] at h10
  have h12 : c ^ P ≤ 2 * (2 * K ^ 2 + K ^ 4) * h ^ (2 - P) := by
    refine le_of_mul_le_mul_right (h10.trans (le_of_eq (by ring))) hhP
  rw [lt_div_iff₀ (by positivity)] at hh
  linarith

end OMA.Sol199839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199839.main) := by
  rintro ⟨n, p, q, hp, hn, hq, hp2, hpq, H⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rcases hpq with rfl | hc
    · exact OMA.Sol199839.case_top_top k H
    · have : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).1 rfl
      subst this
      exact OMA.Sol199839.case_top_one k H
  rcases eq_or_ne p 1 with rfl | hp1
  · rcases hpq with rfl | hc
    · exact OMA.Sol199839.case_one_one k H
    · have : q = ⊤ := by
        have := hc.symm
        exact (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
      subst this
      exact OMA.Sol199839.case_one_top k H
  have h1p : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hP1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 h1p
  have hQ1 : 1 < q.toReal := by
    rcases hpq with rfl | hc
    · exact hP1
    · have hq1 : q ≠ 1 := fun h => hpt ((ENNReal.HolderConjugate.eq_top_iff_eq_one p q).2 h)
      have hqt : q ≠ ⊤ := by
        have := hc.symm
        exact fun h => hp1 ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 h)
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt).2 (lt_of_le_of_ne hq (Ne.symm hq1))
  rcases lt_trichotomy p.toReal 2 with h | h | h
  · exact OMA.Sol199839.case_small p q hP1 h hQ1 H
  · apply hp2
    rw [← ENNReal.ofReal_toReal hpt, h]
    simp
  · exact OMA.Sol199839.case_large p q h hQ1 H