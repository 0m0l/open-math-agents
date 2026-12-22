import OMAStatements.S_arxiv_2109_15167
import Mathlib
open Set Metric Filter Topology MeasureTheory

namespace OMA.X_arxiv_2109_15167

abbrev Pl := EuclideanSpace ℝ (Fin 2)

noncomputable def om : ℝ := (volume (ball (0 : Pl) 1)).toReal

lemma om_pos : 0 < om :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Pl) one_pos).ne' measure_ball_lt_top.ne

lemma vol_ball (P : Pl) {r : ℝ} (hr : 0 < r) :
    volume (ball P r) = ENNReal.ofReal (r ^ 2 * om) := by
  rw [Measure.addHaar_ball_of_pos volume P hr, ENNReal.ofReal_mul (by positivity)]
  unfold om
  rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  simp

lemma coord_le (P Q : Pl) (i : Fin 2) : |P i - Q i| ≤ dist P Q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  apply Real.abs_le_sqrt
  simp only [Real.dist_eq, sq_abs]
  fin_cases i
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (P 1 - Q 1)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (P 0 - Q 0)]

lemma dist_le_coord (P Q : Pl) : dist P Q ≤ |P 0 - Q 0| + |P 1 - Q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  simp only [Real.dist_eq, sq_abs]
  nlinarith [abs_nonneg (P 0 - Q 0), abs_nonneg (P 1 - Q 1), sq_abs (P 0 - Q 0),
    sq_abs (P 1 - Q 1)]

lemma pack {ι : Type} [Fintype ι] (P : ι → Pl) (S : Set Pl) {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ i, P i ∈ S) (hsep : ∀ i j, i ≠ j → ε ≤ dist (P i) (P j)) :
    ENNReal.ofReal (Fintype.card ι * ((ε / 2) ^ 2 * om)) ≤ volume (thickening ε S) := by
  have hsub : (⋃ i, ball (P i) (ε / 2)) ⊆ thickening ε S := by
    intro Q hQ
    obtain ⟨i, hi⟩ := mem_iUnion.1 hQ
    exact mem_thickening_iff.2 ⟨P i, hP i, by have := mem_ball.1 hi; linarith⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i => ball (P i) (ε / 2)) := by
    intro i j hij
    exact ball_disjoint_ball (by have := hsep i j hij; linarith)
  have hom := om_pos
  calc ENNReal.ofReal (Fintype.card ι * ((ε / 2) ^ 2 * om))
      = ∑ i : ι, volume (ball (P i) (ε / 2)) := by
        simp only [vol_ball _ (half_pos hε), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (p := (Fintype.card ι : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    _ = volume (⋃ i, ball (P i) (ε / 2)) := by
        rw [measure_iUnion hdisj (fun i => measurableSet_ball), tsum_fintype]
    _ ≤ _ := measure_mono hsub

lemma cover_balls {N : ℕ} (P : ℕ → Pl) (S : Set Pl) {r : ℝ} (hr : 0 < r)
    (hS : S ⊆ ⋃ i ∈ Finset.range N, ball (P i) r) :
    volume S ≤ ENNReal.ofReal (N * (r ^ 2 * om)) := by
  calc volume S ≤ volume (⋃ i ∈ Finset.range N, ball (P i) r) := measure_mono hS
    _ ≤ ∑ i ∈ Finset.range N, volume (ball (P i) r) := measure_biUnion_finset_le _ _
    _ = _ := by
        simp only [vol_ball _ hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (p := (N:ℝ)) (by positivity), ENNReal.ofReal_natCast]

lemma cover_clock (c : ℝ → Pl) (Λ : ℝ → ℝ) {T ε : ℝ} (hε : 0 < ε)
    (hΛ : ContinuousOn Λ (Icc 0 T))
    (hL : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → dist (c t) (c s) ≤ Λ t - Λ s) :
    volume (thickening ε (c '' Icc 0 T))
      ≤ ENNReal.ofReal (((Λ T - Λ 0) / ε + 1) * ((2 * ε) ^ 2 * om)) := by
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → Λ s ≤ Λ t := fun s t h1 h2 h3 => by
    have := hL s t h1 h2 h3
    have := dist_nonneg (x := c t) (y := c s)
    linarith
  have hom := om_pos
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (not_le.2 hT), image_empty, thickening_empty, measure_empty]
    exact bot_le
  have hex : ∀ i : ℕ, ∃ τ, i < ⌊(Λ T - Λ 0) / ε⌋₊ + 1 → τ ∈ Icc 0 T ∧ Λ τ = Λ 0 + i * ε := by
    intro i
    by_cases hi : i < ⌊(Λ T - Λ 0) / ε⌋₊ + 1
    · have h0 : 0 ≤ (Λ T - Λ 0) / ε := div_nonneg (sub_nonneg.2 (hmono 0 T le_rfl hT le_rfl)) hε.le
      have h1 : (i:ℝ) ≤ (Λ T - Λ 0) / ε :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hi) (Nat.floor_le h0)
      rw [le_div_iff₀ hε] at h1
      have h2 : Λ 0 + i * ε ∈ Icc (Λ 0) (Λ T) := ⟨by nlinarith [show (0:ℝ) ≤ i by positivity], by linarith⟩
      obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc hT hΛ h2
      exact ⟨τ, fun _ => ⟨hτ, hτe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τ hτ using hex
  refine (cover_balls (fun i => c (τ i)) _ (by positivity : (0:ℝ) < 2 * ε)
    (N := ⌊(Λ T - Λ 0) / ε⌋₊ + 1) ?_).trans ?_
  · intro Q hQ
    obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := mem_thickening_iff.1 hQ
    have h0 : 0 ≤ (Λ t - Λ 0) / ε := div_nonneg (sub_nonneg.2 (hmono 0 t le_rfl ht.1 ht.2)) hε.le
    have hi : ⌊(Λ t - Λ 0) / ε⌋₊ < ⌊(Λ T - Λ 0) / ε⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right
        (by linarith [hmono t T ht.1 ht.2 le_rfl]) hε.le))
    have h1 : (⌊(Λ t - Λ 0) / ε⌋₊ : ℝ) ≤ (Λ t - Λ 0) / ε := Nat.floor_le h0
    have h2 : (Λ t - Λ 0) / ε < ⌊(Λ t - Λ 0) / ε⌋₊ + 1 := Nat.lt_floor_add_one _
    obtain ⟨hτm, hτe⟩ := hτ _ hi
    rw [le_div_iff₀ hε] at h1
    rw [div_lt_iff₀ hε] at h2
    have h3 : dist (c t) (c (τ ⌊(Λ t - Λ 0) / ε⌋₊)) < ε := by
      rcases le_total (τ ⌊(Λ t - Λ 0) / ε⌋₊) t with hle | hle
      · have := hL _ t hτm.1 hle ht.2
        linarith
      · have := hL t _ ht.1 hle hτm.2
        rw [dist_comm] at this
        linarith
    simp only [mem_iUnion, Finset.mem_range, mem_ball, exists_prop]
    exact ⟨_, hi, lt_of_le_of_lt (dist_triangle _ (c t) _) (by linarith)⟩
  · apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ (Λ T - Λ 0) / ε := div_nonneg (sub_nonneg.2 (hmono 0 T le_rfl hT le_rfl)) hε.le
    have := Nat.floor_le h0
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith

lemma vol_box {A B : ℝ} (hA : 0 ≤ A) :
    volume {P : Pl | |P 0| < A ∧ |P 1| < B} = ENNReal.ofReal (4 * A * B) := by
  have e : {P : Pl | |P 0| < A ∧ |P 1| < B}
      = (WithLp.ofLp : Pl → (Fin 2 → ℝ)) ⁻¹' (Set.pi univ fun i => Ioo (-(![A, B] i)) (![A, B] i)) := by
    ext P
    simp [Fin.forall_fin_two, abs_lt]
  rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi (fun i => measurableSet_Ioo)).nullMeasurableSet, Real.volume_pi_Ioo,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma thick_box (S : Set Pl) {A B ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hS : ∀ P ∈ S, |P 0| ≤ A ∧ |P 1| ≤ B) :
    volume (thickening ε S) ≤ ENNReal.ofReal (4 * (A + ε) * (B + ε)) := by
  rw [← vol_box (by linarith)]
  apply measure_mono
  intro Q hQ
  obtain ⟨P, hP, hd⟩ := mem_thickening_iff.1 hQ
  have h0 := coord_le Q P 0
  have h1 := coord_le Q P 1
  have a0 := abs_sub_abs_le_abs_sub (Q 0) (P 0)
  have a1 := abs_sub_abs_le_abs_sub (Q 1) (P 1)
  have := hS P hP
  exact ⟨by linarith, by linarith⟩



/-- hypotheses on a trajectory, in coordinates -/
structure Traj (m n k : ℕ) (σ : ℝ) (x y : ℝ → ℝ) : Prop where
  hn : 0 < n
  hnm : n ≤ m
  hmo : Odd m
  hno : Odd n
  hk : 0 < k
  hσ : σ * σ = 1
  cx : Continuous x
  cy : Continuous y
  dx : ∀ t, 0 < t → HasDerivAt x (-σ * n * y t ^ (2 * n - 1)
      - n * x t ^ m * y t ^ (n - 1) * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k) t
  dy : ∀ t, 0 < t → HasDerivAt y (σ * m * x t ^ (2 * m - 1)
      - m * x t ^ (m - 1) * y t ^ n * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k) t

lemma pw (z : ℝ) {N : ℕ} (hN : 0 < N) : z ^ N = z ^ (N - 1) * z ∧
    z ^ (2 * N) = (z ^ (N - 1) * z) ^ 2 ∧ z ^ (2 * N - 1) = (z ^ (N - 1)) ^ 2 * z ∧
    z ^ (2 * N + 1) = (z ^ (N - 1) * z) ^ 2 * z := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  simp only [Nat.add_sub_cancel, e1]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma pw_nonneg (z : ℝ) {N : ℕ} (hN : Odd N) : 0 ≤ z ^ (N - 1) := by
  obtain ⟨j, rfl⟩ := hN
  simp only [Nat.add_sub_cancel]
  rw [pow_mul]; positivity

section Dyn
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

/-- the quasi-homogeneous energy -/
def Hf (m n : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ := x t ^ (2 * m) + y t ^ (2 * n)
def pf (m : ℕ) (x : ℝ → ℝ) (t : ℝ) : ℝ := x t ^ (m - 1)
def qf (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ := y t ^ (n - 1)
def rf (m n k : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ := Hf m n x y t ^ k * pf m x t * qf n y t

lemma Hf_eq (h : Traj m n k σ x y) (t : ℝ) :
    Hf m n x y t = (pf m x t * x t) ^ 2 + (qf n y t * y t) ^ 2 := by
  have hm : 0 < m := lt_of_lt_of_le h.hn h.hnm
  rw [Hf, (pw (x t) hm).2.1, (pw (y t) h.hn).2.1]; rfl

lemma pf_nonneg (h : Traj m n k σ x y) (t : ℝ) : 0 ≤ pf m x t := pw_nonneg _ h.hmo
lemma qf_nonneg (h : Traj m n k σ x y) (t : ℝ) : 0 ≤ qf n y t := pw_nonneg _ h.hno
lemma Hf_nonneg (h : Traj m n k σ x y) (t : ℝ) : 0 ≤ Hf m n x y t := by
  rw [Hf_eq h]; positivity
lemma rf_nonneg (h : Traj m n k σ x y) (t : ℝ) : 0 ≤ rf m n k x y t :=
  mul_nonneg (mul_nonneg (pow_nonneg (Hf_nonneg h t) _) (pf_nonneg h t)) (qf_nonneg h t)

lemma dx' (h : Traj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (-σ * n * (qf n y t ^ 2 * y t) - n * rf m n k x y t * x t) t := by
  have hm : 0 < m := lt_of_lt_of_le h.hn h.hnm
  have := h.dx t ht
  rw [(pw (y t) h.hn).2.2.1, (pw (x t) hm).1] at this
  convert this using 1
  simp only [rf, Hf, pf, qf]; ring

lemma dy' (h : Traj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (σ * m * (pf m x t ^ 2 * x t) - m * rf m n k x y t * y t) t := by
  have hm : 0 < m := lt_of_lt_of_le h.hn h.hnm
  have := h.dy t ht
  rw [(pw (x t) hm).2.2.1, (pw (y t) h.hn).1] at this
  convert this using 1
  simp only [rf, Hf, pf, qf]; ring

lemma dH (h : Traj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Hf m n x y) (-(2 * m * n) * rf m n k x y t * Hf m n x y t) t := by
  have hm : 0 < m := lt_of_lt_of_le h.hn h.hnm
  have h1 : HasDerivAt (fun t => x t ^ (2 * m) + y t ^ (2 * n)) _ t :=
    ((dx' h ht).pow (2 * m)).add ((dy' h ht).pow (2 * n))
  refine HasDerivAt.congr_deriv h1 ?_
  rw [(pw (x t) hm).2.2.1, (pw (y t) h.hn).2.2.1, Hf_eq h]
  simp only [pf, qf, rf]
  push_cast
  ring

lemma cH (h : Traj m n k σ x y) : Continuous (Hf m n x y) := by
  have := h.cx; have := h.cy
  unfold Hf; fun_prop

lemma H_anti (h : Traj m n k σ x y) : AntitoneOn (Hf m n x y) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (cH h).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    exact (dH h ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(dH h ht).deriv]
    have := rf_nonneg h t; have := Hf_nonneg h t
    have hmn : (0:ℝ) ≤ 2 * m * n := by positivity
    nlinarith [mul_nonneg (mul_nonneg hmn (rf_nonneg h t)) (Hf_nonneg h t)]

end Dyn



section Dyn2
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

lemma H_le_one (h : Traj m n k σ x y) (h1 : Hf m n x y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Hf m n x y t ≤ 1 :=
  (H_anti h (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht).trans h1

lemma px_sq_le (h : Traj m n k σ x y) (t : ℝ) : (pf m x t * x t) ^ 2 ≤ Hf m n x y t := by
  rw [Hf_eq h]; nlinarith [sq_nonneg (qf n y t * y t)]

lemma qy_sq_le (h : Traj m n k σ x y) (t : ℝ) : (qf n y t * y t) ^ 2 ≤ Hf m n x y t := by
  rw [Hf_eq h]; nlinarith [sq_nonneg (pf m x t * x t)]

lemma abs_x_le_one (h : Traj m n k σ x y) (h1 : Hf m n x y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ 1 := by
  have hm : 0 < m := lt_of_lt_of_le h.hn h.hnm
  have h2 : x t ^ (2 * m) ≤ 1 := by
    have := H_le_one h h1 ht
    have h3 : 0 ≤ y t ^ (2 * n) := by rw [pow_mul]; positivity
    unfold Hf at this; linarith
  by_contra hc
  rw [not_le] at hc
  have : 1 < |x t| ^ (2 * m) := one_lt_pow₀ hc (by omega)
  rw [pow_mul, sq_abs, ← pow_mul] at this
  linarith

lemma abs_y_le_one (h : Traj m n k σ x y) (h1 : Hf m n x y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |y t| ≤ 1 := by
  have h2 : y t ^ (2 * n) ≤ 1 := by
    have := H_le_one h h1 ht
    have h3 : 0 ≤ x t ^ (2 * m) := by rw [pow_mul]; positivity
    unfold Hf at this; linarith
  by_contra hc
  rw [not_le] at hc
  have : 1 < |y t| ^ (2 * n) := one_lt_pow₀ hc (by have := h.hn; omega)
  rw [pow_mul, sq_abs, ← pow_mul] at this
  linarith

lemma pf_le_one (h : Traj m n k σ x y) (h1 : Hf m n x y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    pf m x t ≤ 1 := by
  have h2 := abs_x_le_one h h1 ht
  have : |pf m x t| ≤ 1 := by
    unfold pf; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h2
  exact (le_abs_self _).trans this

lemma qf_le_one (h : Traj m n k σ x y) (h1 : Hf m n x y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    qf n y t ≤ 1 := by
  have h2 := abs_y_le_one h h1 ht
  have : |qf n y t| ≤ 1 := by
    unfold qf; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h2
  exact (le_abs_self _).trans this

lemma rf_le_one (h : Traj m n k σ x y) (h1 : Hf m n x y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    rf m n k x y t ≤ 1 := by
  have a1 := pow_le_one₀ (n := k) (Hf_nonneg h t) (H_le_one h h1 ht)
  have a2 := pf_le_one h h1 ht
  have a3 := qf_le_one h h1 ht
  have b1 := pow_nonneg (Hf_nonneg h t) k
  have b2 := pf_nonneg h t
  have b3 := qf_nonneg h t
  unfold rf
  calc Hf m n x y t ^ k * pf m x t * qf n y t ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

lemma H_pos (h : Traj m n k σ x y) (h0 : 0 < Hf m n x y 0) (h1 : Hf m n x y 0 ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 < Hf m n x y t := by
  have hmono : MonotoneOn (fun t => Hf m n x y t * Real.exp (2 * m * n * t)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · have := cH h; fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      exact ((dH h ht).mul (((hasDerivAt_id t).const_mul ((2:ℝ) * m * n)).exp)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd := (dH h ht).mul (((hasDerivAt_id t).const_mul ((2:ℝ) * m * n)).exp)
      have hd' : HasDerivAt (fun t => Hf m n x y t * Real.exp (2 * m * n * t)) _ t := hd
      rw [hd'.deriv]
      have e : -(2 * (m:ℝ) * n) * rf m n k x y t * Hf m n x y t * Real.exp (2 * m * n * id t)
          + Hf m n x y t * (Real.exp (2 * m * n * id t) * (2 * m * n * 1))
          = 2 * m * n * (Hf m n x y t * Real.exp (2 * m * n * t)) * (1 - rf m n k x y t) := by
        simp only [id]; ring
      rw [e]
      have := rf_le_one h h1 ht.le
      have := Hf_nonneg h t
      have := Real.exp_pos (2 * m * n * t)
      positivity
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  have he := Real.exp_pos (2 * m * n * t)
  by_contra hc
  rw [not_lt] at hc
  nlinarith

end Dyn2



section Dyn3
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

/-- a trajectory starting at a small positive energy -/
structure STraj (m n k : ℕ) (σ : ℝ) (x y : ℝ → ℝ) : Prop extends Traj m n k σ x y where
  h0 : 0 < Hf m n x y 0
  h1 : Hf m n x y 0 ≤ 1

noncomputable def af (m n : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ := Hf m n x y t ^ (1 / (2 * (m:ℝ)))
noncomputable def bf (m n : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ := Hf m n x y t ^ (1 / (2 * (n:ℝ)))

lemma STraj.hm (h : STraj m n k σ x y) : 0 < m := lt_of_lt_of_le h.hn h.hnm

lemma STraj.Hpos (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : 0 < Hf m n x y t :=
  H_pos h.toTraj h.h0 h.h1 ht

lemma STraj.Hle (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : Hf m n x y t ≤ 1 :=
  H_le_one h.toTraj h.h1 ht

lemma a_pos (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : 0 < af m n x y t :=
  Real.rpow_pos_of_pos (h.Hpos ht) _

lemma b_pos (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : 0 < bf m n x y t :=
  Real.rpow_pos_of_pos (h.Hpos ht) _

lemma a_pow (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    af m n x y t ^ (2 * m) = Hf m n x y t := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.hm
  unfold af
  rw [← Real.rpow_natCast, ← Real.rpow_mul (h.Hpos ht).le]
  have : 1 / (2 * (m:ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

lemma b_pow (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    bf m n x y t ^ (2 * n) = Hf m n x y t := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  unfold bf
  rw [← Real.rpow_natCast, ← Real.rpow_mul (h.Hpos ht).le]
  have : 1 / (2 * (n:ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

lemma am_sq (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    (af m n x y t ^ m) ^ 2 = Hf m n x y t := by
  rw [← pow_mul, mul_comm]; exact a_pow h ht

lemma bn_sq (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    (bf m n x y t ^ n) ^ 2 = Hf m n x y t := by
  rw [← pow_mul, mul_comm]; exact b_pow h ht

lemma am_eq_bn (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    af m n x y t ^ m = bf m n x y t ^ n := by
  have h1 := am_sq h ht
  have h2 := bn_sq h ht
  have ha := pow_pos (a_pos h ht) m
  have hb := pow_pos (b_pos h ht) n
  nlinarith

lemma am_mul_bn (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    af m n x y t ^ m * bf m n x y t ^ n = Hf m n x y t := by
  rw [← am_eq_bn h ht, ← sq]; exact am_sq h ht

lemma x_le_a (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : |x t| ≤ af m n x y t := by
  have hm := h.hm
  have h2 : |x t| ^ (2 * m) ≤ af m n x y t ^ (2 * m) := by
    rw [a_pow h ht, pow_mul, sq_abs, ← pow_mul]
    have h3 : 0 ≤ y t ^ (2 * n) := by rw [pow_mul]; positivity
    unfold Hf; linarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (a_pos h ht).le (by omega)).1 h2

lemma y_le_b (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : |y t| ≤ bf m n x y t := by
  have hn := h.hn
  have h2 : |y t| ^ (2 * n) ≤ bf m n x y t ^ (2 * n) := by
    rw [b_pow h ht, pow_mul, sq_abs, ← pow_mul]
    have h3 : 0 ≤ x t ^ (2 * m) := by rw [pow_mul]; positivity
    unfold Hf; linarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (b_pos h ht).le (by omega)).1 h2

lemma pa_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    pf m x t * af m n x y t ≤ af m n x y t ^ m := by
  have hm := h.hm
  have h1 : pf m x t ≤ af m n x y t ^ (m - 1) := by
    have : pf m x t ≤ |x t| ^ (m - 1) := by
      unfold pf; rw [← abs_pow]; exact le_abs_self _
    exact this.trans (pow_le_pow_left₀ (abs_nonneg _) (x_le_a h ht) _)
  calc pf m x t * af m n x y t ≤ af m n x y t ^ (m - 1) * af m n x y t :=
        mul_le_mul_of_nonneg_right h1 (a_pos h ht).le
    _ = af m n x y t ^ m := by rw [← pow_succ]; congr 1; omega

lemma qb_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    qf n y t * bf m n x y t ≤ bf m n x y t ^ n := by
  have hn := h.hn
  have h1 : qf n y t ≤ bf m n x y t ^ (n - 1) := by
    have : qf n y t ≤ |y t| ^ (n - 1) := by
      unfold qf; rw [← abs_pow]; exact le_abs_self _
    exact this.trans (pow_le_pow_left₀ (abs_nonneg _) (y_le_b h ht) _)
  calc qf n y t * bf m n x y t ≤ bf m n x y t ^ (n - 1) * bf m n x y t :=
        mul_le_mul_of_nonneg_right h1 (b_pos h ht).le
    _ = bf m n x y t ^ n := by rw [← pow_succ]; congr 1; omega

lemma px_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    pf m x t * |x t| ≤ af m n x y t ^ m :=
  (mul_le_mul_of_nonneg_left (x_le_a h ht) (pf_nonneg h.toTraj t)).trans (pa_le h ht)

lemma qy_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    qf n y t * |y t| ≤ bf m n x y t ^ n :=
  (mul_le_mul_of_nonneg_left (y_le_b h ht) (qf_nonneg h.toTraj t)).trans (qb_le h ht)

lemma b_le_a (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : bf m n x y t ≤ af m n x y t := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast h.hnm
  unfold af bf
  apply Real.rpow_le_rpow_of_exponent_ge (h.Hpos ht) (h.Hle ht)
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma a_le_one (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : af m n x y t ≤ 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.hm
  exact Real.rpow_le_one (h.Hpos ht).le (h.Hle ht) (by positivity)

/-- `p q ≤ H / (a b)` -/
lemma pq_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    pf m x t * qf n y t * (af m n x y t * bf m n x y t) ≤ Hf m n x y t := by
  have h1 := pa_le h ht
  have h2 := qb_le h ht
  have h3 := mul_le_mul h1 h2 (mul_nonneg (qf_nonneg h.toTraj t) (b_pos h ht).le)
    (pow_pos (a_pos h ht) m).le
  rw [am_mul_bn h ht] at h3
  linarith

/-- `X Y ≤ H a b p q` -/
lemma XY_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2
      ≤ Hf m n x y t * (af m n x y t * bf m n x y t) * (pf m x t * qf n y t) := by
  have hp := pf_nonneg h.toTraj t
  have hq := qf_nonneg h.toTraj t
  have ha := (a_pos h ht).le
  have hb := (b_pos h ht).le
  have e1 : (pf m x t * x t) ^ 2 = (pf m x t * |x t|) * (pf m x t * |x t|) := by
    rw [← sq, mul_pow, mul_pow, sq_abs]
  have e2 : (qf n y t * y t) ^ 2 = (qf n y t * |y t|) * (qf n y t * |y t|) := by
    rw [← sq, mul_pow, mul_pow, sq_abs]
  have h1 : (pf m x t * |x t|) * (pf m x t * |x t|) ≤ af m n x y t ^ m * (pf m x t * af m n x y t) :=
    mul_le_mul (px_le h ht) (mul_le_mul_of_nonneg_left (x_le_a h ht) hp) (by positivity)
      (pow_pos (a_pos h ht) m).le
  have h2 : (qf n y t * |y t|) * (qf n y t * |y t|) ≤ bf m n x y t ^ n * (qf n y t * bf m n x y t) :=
    mul_le_mul (qy_le h ht) (mul_le_mul_of_nonneg_left (y_le_b h ht) hq) (by positivity)
      (pow_pos (b_pos h ht) n).le
  rw [e1, e2]
  calc _ ≤ (af m n x y t ^ m * (pf m x t * af m n x y t)) *
        (bf m n x y t ^ n * (qf n y t * bf m n x y t)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (af m n x y t ^ m * bf m n x y t ^ n) * (af m n x y t * bf m n x y t)
        * (pf m x t * qf n y t) := by ring
    _ = _ := by rw [am_mul_bn h ht]

lemma da (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (af m n x y) (-(n:ℝ) * rf m n k x y t * af m n x y t) t := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.hm
  have hH := h.Hpos ht.le
  have h1 := (dH h.toTraj ht).rpow_const (p := 1 / (2 * (m:ℝ))) (Or.inl hH.ne')
  refine HasDerivAt.congr_deriv h1 ?_
  have e : Hf m n x y t ^ (1 / (2 * (m:ℝ)) - 1) = af m n x y t / Hf m n x y t := by
    unfold af; rw [Real.rpow_sub_one hH.ne']
  rw [e]
  field_simp

lemma db (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bf m n x y) (-(m:ℝ) * rf m n k x y t * bf m n x y t) t := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  have hH := h.Hpos ht.le
  have h1 := (dH h.toTraj ht).rpow_const (p := 1 / (2 * (n:ℝ))) (Or.inl hH.ne')
  refine HasDerivAt.congr_deriv h1 ?_
  have e : Hf m n x y t ^ (1 / (2 * (n:ℝ)) - 1) = bf m n x y t / Hf m n x y t := by
    unfold bf; rw [Real.rpow_sub_one hH.ne']
  rw [e]
  field_simp

end Dyn3



section Dyn4
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

noncomputable def Phf (m n : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * y t ^ (2 * n + 1) - (n:ℝ) / ((m:ℝ) + n) * Hf m n x y t * (x t * y t)
noncomputable def Df (m n : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Hf m n x y t * (af m n x y t * bf m n x y t)
noncomputable def Wf (m n : ℕ) (σ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  σ * Phf m n x y t / Df m n x y t
noncomputable def gf (m n k : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ := (Hf m n x y t ^ k)⁻¹
noncomputable def Rf (m n : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Hf m n x y t / (af m n x y t * bf m n x y t)
def kap (m n : ℕ) : ℝ := m + n + 2 * m * n

lemma kap_pos (m n : ℕ) (hn : 0 < n) : 0 < kap m n := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  unfold kap; positivity

lemma STraj.mR (h : STraj m n k σ x y) : (0:ℝ) < m := by exact_mod_cast h.hm
lemma STraj.nR (h : STraj m n k σ x y) : (0:ℝ) < n := by exact_mod_cast h.hn
lemma STraj.kR (h : STraj m n k σ x y) : (0:ℝ) < k := by exact_mod_cast h.hk
lemma STraj.nmR (h : STraj m n k σ x y) : (n:ℝ) ≤ m := by exact_mod_cast h.hnm

lemma D_pos (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : 0 < Df m n x y t :=
  mul_pos (h.Hpos ht) (mul_pos (a_pos h ht) (b_pos h ht))

lemma R_pos (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : 0 < Rf m n x y t :=
  div_pos (h.Hpos ht) (mul_pos (a_pos h ht) (b_pos h ht))

lemma dPh (h : Traj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Phf m n x y)
      (σ * (kap m n * ((pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2)
          - (m:ℝ) * n / ((m:ℝ) + n) * Hf m n x y t ^ 2)
        - kap m n * rf m n k x y t * Phf m n x y t) t := by
  have hm : 0 < m := lt_of_lt_of_le h.hn h.hnm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hmn : (m:ℝ) + n ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t => x t * y t ^ (2 * n + 1)
      - (n:ℝ) / ((m:ℝ) + n) * Hf m n x y t * (x t * y t)) _ t :=
    ((dx' h ht).mul ((dy' h ht).pow (2 * n + 1))).sub
      (((dH h ht).const_mul ((n:ℝ) / ((m:ℝ) + n))).mul ((dx' h ht).mul (dy' h ht)))
  refine HasDerivAt.congr_deriv h1 ?_
  simp only [Phf, kap, Nat.add_sub_cancel, Pi.pow_apply]
  rw [(pw (y t) h.hn).2.2.2, (pw (y t) h.hn).2.1, Hf_eq h]
  simp only [rf, pf, qf]
  rw [Hf_eq h]
  simp only [pf, qf]
  push_cast
  field_simp
  ring

lemma dD (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Df m n x y) (-(kap m n) * rf m n k x y t * Df m n x y t) t := by
  have h1 : HasDerivAt (fun t => Hf m n x y t * (af m n x y t * bf m n x y t)) _ t :=
    (dH h.toTraj ht).mul ((da h ht).mul (db h ht))
  refine h1.congr_deriv ?_
  simp only [Df, kap]; ring

lemma dW (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Wf m n σ x y)
      (kap m n * ((pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2) / Df m n x y t
        - (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y t) t := by
  have hD : Df m n x y t ≠ 0 := (D_pos h ht.le).ne'
  have hH := (h.Hpos ht.le).ne'
  have ha := (a_pos h ht.le).ne'
  have hb := (b_pos h ht.le).ne'
  have hmn : (m:ℝ) + n ≠ 0 := by have := h.mR; positivity
  have e1 : HasDerivAt (fun t => σ * Phf m n x y t)
      ((kap m n * ((pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2)
          - (m:ℝ) * n / ((m:ℝ) + n) * Hf m n x y t ^ 2)
        - σ * (kap m n * rf m n k x y t * Phf m n x y t)) t :=
    ((dPh h.toTraj ht).const_mul σ).congr_deriv (by rw [mul_sub, ← mul_assoc, h.hσ, one_mul])
  have h2 := e1.div (dD h ht) hD
  refine h2.congr_deriv ?_
  simp only [Rf]
  have e : Df m n x y t = Hf m n x y t * (af m n x y t * bf m n x y t) := rfl
  rw [e]
  field_simp
  ring

lemma dg (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gf m n k x y) (2 * m * n * k * (pf m x t * qf n y t)) t := by
  have hH := h.Hpos ht.le
  have h1 : HasDerivAt (fun t => (Hf m n x y t ^ k)⁻¹) _ t :=
    ((dH h.toTraj ht).pow k).inv (pow_pos hH k).ne'
  refine h1.congr_deriv ?_
  have hk := h.hk
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [rf, hj, Nat.add_sub_cancel, Pi.pow_apply]
  push_cast
  field_simp
  ring

lemma sig_abs (h : Traj m n k σ x y) : |σ| = 1 := by
  have : |σ| * |σ| = 1 := by rw [← abs_mul, h.hσ, abs_one]
  nlinarith [abs_nonneg σ]

lemma W_abs (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : |Wf m n σ x y t| ≤ 2 := by
  have hD := D_pos h ht
  have hH := (h.Hpos ht).le
  have ha := (a_pos h ht).le
  have hb := (b_pos h ht).le
  unfold Wf
  rw [abs_div, abs_mul, sig_abs h.toTraj, one_mul, abs_of_pos hD, div_le_iff₀ hD]
  have hx := x_le_a h ht
  have hy := y_le_b h ht
  have hν0 : (0:ℝ) ≤ (n:ℝ) / ((m:ℝ) + n) := by positivity
  have hν1 : (n:ℝ) / ((m:ℝ) + n) ≤ 1 := by
    have := h.mR
    rw [div_le_one (by positivity)]; linarith
  have hY : |y t| ^ (2 * n) ≤ Hf m n x y t := by
    have e : |y t| ^ (2 * n) = y t ^ (2 * n) := by rw [pow_mul, pow_mul, sq_abs]
    have h3 : 0 ≤ x t ^ (2 * m) := by rw [pow_mul]; positivity
    rw [e]; unfold Hf; linarith
  have h4 := abs_add_le (x t * y t ^ (2 * n + 1))
    (-((n:ℝ) / ((m:ℝ) + n) * Hf m n x y t * (x t * y t)))
  rw [abs_neg, ← sub_eq_add_neg] at h4
  have e1 : |x t * y t ^ (2 * n + 1)| = |x t| * (|y t| ^ (2 * n) * |y t|) := by
    rw [abs_mul, abs_pow, pow_succ]
  have e2 : |(n:ℝ) / ((m:ℝ) + n) * Hf m n x y t * (x t * y t)|
      = (n:ℝ) / ((m:ℝ) + n) * Hf m n x y t * (|x t| * |y t|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hν0, abs_of_nonneg hH]
  have b1 : |x t| * (|y t| ^ (2 * n) * |y t|) ≤ af m n x y t * (Hf m n x y t * bf m n x y t) := by
    gcongr
  have b2 : (n:ℝ) / ((m:ℝ) + n) * Hf m n x y t * (|x t| * |y t|)
      ≤ 1 * Hf m n x y t * (af m n x y t * bf m n x y t) := by
    gcongr
  unfold Phf
  rw [e1, e2] at h4
  unfold Df
  linarith

lemma pq_le_R (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    pf m x t * qf n y t ≤ Rf m n x y t := by
  unfold Rf
  rw [le_div_iff₀ (mul_pos (a_pos h ht) (b_pos h ht))]
  exact pq_le h ht

lemma XYD_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t ≤ pf m x t * qf n y t := by
  rw [div_le_iff₀ (D_pos h ht)]
  have := XY_le h ht
  unfold Df; linarith

lemma XYD_nonneg (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t :=
  div_nonneg (by positivity) (D_pos h ht).le

lemma rf_le_R (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    rf m n k x y t ≤ Hf m n x y t ^ k * Rf m n x y t := by
  unfold rf
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pq_le_R h ht) (pow_nonneg (h.Hpos ht).le k)

lemma Hk_le (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    Hf m n x y t ^ k ≤ Hf m n x y t :=
  pow_le_of_le_one (h.Hpos ht).le (h.Hle ht) (by have := h.hk; omega)

/-- speed bounds -/
lemma vx (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    |-σ * n * (qf n y t ^ 2 * y t) - n * rf m n k x y t * x t|
      ≤ 2 * n * (af m n x y t * Rf m n x y t) := by
  have ha := a_pos h ht
  have hb := b_pos h ht
  have hq := qf_nonneg h.toTraj t
  have hp := pf_nonneg h.toTraj t
  have hH := h.Hpos ht
  have hn := h.nR
  have e : af m n x y t * Rf m n x y t = Hf m n x y t / bf m n x y t := by
    unfold Rf; field_simp
  rw [e, mul_div_assoc', le_div_iff₀ hb]
  have h1 : qf n y t ^ 2 * |y t| * bf m n x y t ≤ Hf m n x y t := by
    have := mul_le_mul (qb_le h ht) (qy_le h ht) (by positivity) (pow_pos hb n).le
    rw [← sq, bn_sq h ht] at this
    nlinarith
  have h2 : rf m n k x y t * |x t| * bf m n x y t ≤ Hf m n x y t := by
    have h3 := mul_le_mul (px_le h ht) (qb_le h ht) (by positivity) (pow_pos ha m).le
    rw [am_mul_bn h ht] at h3
    have h4 : Hf m n x y t ^ k ≤ 1 := pow_le_one₀ hH.le (h.Hle ht)
    have h5 : rf m n k x y t * |x t| * bf m n x y t
        = Hf m n x y t ^ k * (pf m x t * |x t| * (qf n y t * bf m n x y t)) := by
      unfold rf; ring
    rw [h5]
    have h6 : 0 ≤ pf m x t * |x t| * (qf n y t * bf m n x y t) := by positivity
    nlinarith
  have h7 : |-σ * n * (qf n y t ^ 2 * y t) - n * rf m n k x y t * x t|
      ≤ n * (qf n y t ^ 2 * |y t|) + n * (rf m n k x y t * |x t|) := by
    have := abs_add_le (-σ * n * (qf n y t ^ 2 * y t)) (-(n * rf m n k x y t * x t))
    rw [abs_neg, ← sub_eq_add_neg] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, sig_abs h.toTraj,
      abs_of_pos hn, abs_of_nonneg (rf_nonneg h.toTraj t), abs_of_nonneg (sq_nonneg _)]
    ring
  calc _ ≤ (n * (qf n y t ^ 2 * |y t|) + n * (rf m n k x y t * |x t|)) * bf m n x y t :=
        mul_le_mul_of_nonneg_right h7 hb.le
    _ = n * (qf n y t ^ 2 * |y t| * bf m n x y t) + n * (rf m n k x y t * |x t| * bf m n x y t) := by
        ring
    _ ≤ n * Hf m n x y t + n * Hf m n x y t := by gcongr
    _ = _ := by ring

lemma vy (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    |σ * m * (pf m x t ^ 2 * x t) - m * rf m n k x y t * y t|
      ≤ 2 * m * (bf m n x y t * Rf m n x y t) := by
  have ha := a_pos h ht
  have hb := b_pos h ht
  have hq := qf_nonneg h.toTraj t
  have hp := pf_nonneg h.toTraj t
  have hH := h.Hpos ht
  have hm := h.mR
  have e : bf m n x y t * Rf m n x y t = Hf m n x y t / af m n x y t := by
    unfold Rf; field_simp
  rw [e, mul_div_assoc', le_div_iff₀ ha]
  have h1 : pf m x t ^ 2 * |x t| * af m n x y t ≤ Hf m n x y t := by
    have := mul_le_mul (pa_le h ht) (px_le h ht) (by positivity) (pow_pos ha m).le
    rw [← sq, am_sq h ht] at this
    nlinarith
  have h2 : rf m n k x y t * |y t| * af m n x y t ≤ Hf m n x y t := by
    have h3 := mul_le_mul (pa_le h ht) (qy_le h ht) (by positivity) (pow_pos ha m).le
    rw [am_mul_bn h ht] at h3
    have h4 : Hf m n x y t ^ k ≤ 1 := pow_le_one₀ hH.le (h.Hle ht)
    have h5 : rf m n k x y t * |y t| * af m n x y t
        = Hf m n x y t ^ k * (pf m x t * af m n x y t * (qf n y t * |y t|)) := by
      unfold rf; ring
    rw [h5]
    have h6 : 0 ≤ pf m x t * af m n x y t * (qf n y t * |y t|) := by positivity
    nlinarith
  have h7 : |σ * m * (pf m x t ^ 2 * x t) - m * rf m n k x y t * y t|
      ≤ m * (pf m x t ^ 2 * |x t|) + m * (rf m n k x y t * |y t|) := by
    have := abs_add_le (σ * m * (pf m x t ^ 2 * x t)) (-(m * rf m n k x y t * y t))
    rw [abs_neg, ← sub_eq_add_neg] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, sig_abs h.toTraj,
      abs_of_pos hm, abs_of_nonneg (rf_nonneg h.toTraj t), abs_of_nonneg (sq_nonneg _)]
    ring
  calc _ ≤ (m * (pf m x t ^ 2 * |x t|) + m * (rf m n k x y t * |y t|)) * af m n x y t :=
        mul_le_mul_of_nonneg_right h7 ha.le
    _ = m * (pf m x t ^ 2 * |x t| * af m n x y t) + m * (rf m n k x y t * |y t| * af m n x y t) := by
        ring
    _ ≤ m * Hf m n x y t + m * Hf m n x y t := by gcongr
    _ = _ := by ring

end Dyn4



lemma lip_of_deriv {f L f' L' : ℝ → ℝ} {s e : ℝ} (hse : s ≤ e)
    (hf : ContinuousOn f (Icc s e)) (hL : ContinuousOn L (Icc s e))
    (hf' : ∀ t ∈ Ioo s e, HasDerivAt f (f' t) t) (hL' : ∀ t ∈ Ioo s e, HasDerivAt L (L' t) t)
    (hb : ∀ t ∈ Ioo s e, |f' t| ≤ L' t) : |f e - f s| ≤ L e - L s := by
  have m1 : MonotoneOn (fun t => L t - f t) (Icc s e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s e) (hL.sub hf)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hL' t ht).sub (hf' t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((hL' t ht).sub (hf' t ht)).deriv]
      have := abs_le.1 (hb t ht)
      linarith
  have m2 : MonotoneOn (fun t => L t + f t) (Icc s e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s e) (hL.add hf)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hL' t ht).add (hf' t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((hL' t ht).add (hf' t ht)).deriv]
      have := abs_le.1 (hb t ht)
      linarith
  have a1 := m1 (left_mem_Icc.2 hse) (right_mem_Icc.2 hse) hse
  have a2 := m2 (left_mem_Icc.2 hse) (right_mem_Icc.2 hse) hse
  simp only at a1 a2
  rw [abs_le]; constructor <;> linarith

lemma mono_of_deriv {L L' : ℝ → ℝ} {s e : ℝ} (hse : s ≤ e)
    (hL : ContinuousOn L (Icc s e))
    (hL' : ∀ t ∈ Ioo s e, HasDerivAt L (L' t) t)
    (hb : ∀ t ∈ Ioo s e, 0 ≤ L' t) : L s ≤ L e := by
  have m1 : MonotoneOn L (Icc s e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s e) hL
    · intro t ht
      rw [interior_Icc] at ht
      exact (hL' t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hL' t ht).deriv]
      exact hb t ht
  exact m1 (left_mem_Icc.2 hse) (right_mem_Icc.2 hse) hse

section Dyn5
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

noncomputable def mu (m n k : ℕ) : ℝ := kap m n / (n * (2 * m * k - 1))
noncomputable def c1 (m n k : ℕ) : ℝ := 2 * m * n * k / kap m n
noncomputable def c2 (m n k : ℕ) : ℝ := c1 m n k * (m * n / ((m:ℝ) + n))
noncomputable def c3 (m n k : ℕ) : ℝ := 2 * m * n * k + c2 m n k

noncomputable def Lf (m n k : ℕ) (σ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  af m n x y t * (mu m n k * gf m n k x y t - Wf m n σ x y t)
noncomputable def Psf (m n k : ℕ) (σ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  gf m n k x y t - c1 m n k * Wf m n σ x y t

lemma STraj.mk1 (h : STraj m n k σ x y) : (1:ℝ) ≤ 2 * m * k - 1 := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast h.hm
  have h2 : (1:ℝ) ≤ k := by exact_mod_cast h.hk
  nlinarith

lemma mu_pos (h : STraj m n k σ x y) : 0 < mu m n k := by
  have := h.mk1; have := h.nR; have := kap_pos m n h.hn
  unfold mu; positivity

lemma c1_pos (h : STraj m n k σ x y) : 0 < c1 m n k := by
  have := h.mR; have := h.nR; have := h.kR; have := kap_pos m n h.hn
  unfold c1; positivity

lemma c2_pos (h : STraj m n k σ x y) : 0 < c2 m n k := by
  have := h.mR; have := h.nR; have := c1_pos h
  unfold c2; positivity

lemma c3_pos (h : STraj m n k σ x y) : 0 < c3 m n k := by
  have := h.mR; have := h.nR; have := h.kR; have := c2_pos h
  unfold c3; positivity

lemma dL (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Lf m n k σ x y)
      (af m n x y t * (kap m n * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y t
        + n * rf m n k x y t * Wf m n σ x y t)) t := by
  have hD : Df m n x y t ≠ 0 := (D_pos h ht.le).ne'
  have hH := (pow_pos (h.Hpos ht.le) k).ne'
  have hmn : (m:ℝ) + n ≠ 0 := by have := h.mR; positivity
  have hn := h.nR.ne'
  have hmk : (2:ℝ) * m * k - 1 ≠ 0 := by have := h.mk1; positivity
  have h1 : HasDerivAt (fun t => af m n x y t * (mu m n k * gf m n k x y t - Wf m n σ x y t)) _ t :=
    (da h ht).mul (((dg h ht).const_mul (mu m n k)).sub (dW h ht))
  refine h1.congr_deriv ?_
  simp only [rf, gf, mu]
  field_simp
  ring

lemma dPs (h : STraj m n k σ x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Psf m n k σ x y)
      (2 * m * n * k * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + c2 m n k * Rf m n x y t) t := by
  have hD : Df m n x y t ≠ 0 := (D_pos h ht.le).ne'
  have hmn : (m:ℝ) + n ≠ 0 := by have := h.mR; positivity
  have hκ := (kap_pos m n h.hn).ne'
  have h1 : HasDerivAt (fun t => gf m n k x y t - c1 m n k * Wf m n σ x y t) _ t :=
    (dg h ht).sub ((dW h ht).const_mul (c1 m n k))
  refine h1.congr_deriv ?_
  simp only [c2, c1]
  field_simp
  ring

lemma dPs_lower (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    c2 m n k * Rf m n x y t ≤ 2 * m * n * k * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + c2 m n k * Rf m n x y t := by
  have := XYD_le h ht
  have h2 : (0:ℝ) ≤ 2 * m * n * k := by positivity
  nlinarith [mul_nonneg h2 (sub_nonneg.2 this)]

lemma dPs_upper (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    2 * m * n * k * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + c2 m n k * Rf m n x y t ≤ c3 m n k * Rf m n x y t := by
  have h1 := XYD_nonneg h ht
  have h3 := pq_le_R h ht
  have h2 : (0:ℝ) ≤ 2 * m * n * k := by positivity
  unfold c3
  nlinarith [mul_le_mul_of_nonneg_left (show pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t ≤ Rf m n x y t by linarith) h2]

/-- the clock `L` grows at least like `(n/4) a R` once `H ≤ 1/8` -/
lemma dL_lower (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) (h8 : Hf m n x y t ≤ 1 / 8) :
    (n:ℝ) / 4 * (af m n x y t * Rf m n x y t) ≤
      af m n x y t * (kap m n * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y t
        + n * rf m n k x y t * Wf m n σ x y t) := by
  have ha := (a_pos h ht).le
  have hR := (R_pos h ht).le
  have hn := h.nR
  have hm := h.mR
  have hnm := h.nmR
  rw [← mul_assoc, mul_comm ((n:ℝ) / 4) (af m n x y t), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  have b1 : 0 ≤ kap m n * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t) :=
    mul_nonneg (kap_pos m n h.hn).le (sub_nonneg.2 (XYD_le h ht))
  have b2 : (n:ℝ) / 2 * Rf m n x y t ≤ (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y t := by
    apply mul_le_mul_of_nonneg_right _ hR
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have b3 : -((n:ℝ) / 4 * Rf m n x y t) ≤ n * rf m n k x y t * Wf m n σ x y t := by
    have hW := abs_le.1 (W_abs (σ := σ) h ht)
    have hr := rf_nonneg h.toTraj t
    have hr2 : rf m n k x y t ≤ 1 / 8 * Rf m n x y t :=
      (rf_le_R h ht).trans (mul_le_mul_of_nonneg_right ((Hk_le h ht).trans h8) hR)
    have h5 : -(2 * rf m n k x y t) ≤ rf m n k x y t * Wf m n σ x y t := by nlinarith
    have h6 : n * rf m n k x y t * Wf m n σ x y t = n * (rf m n k x y t * Wf m n σ x y t) := by ring
    rw [h6]
    nlinarith
  linarith

lemma Ps_sub_g (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    |Psf m n k σ x y t - gf m n k x y t| ≤ 2 * c1 m n k := by
  have hW := W_abs (σ := σ) h ht
  have hc := c1_pos h
  unfold Psf
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hc]
  nlinarith

lemma c_a (h : Traj m n k σ x y) : Continuous (af m n x y) :=
  (Real.continuous_rpow_const (by positivity)).comp (cH h)

lemma c_b (h : Traj m n k σ x y) : Continuous (bf m n x y) :=
  (Real.continuous_rpow_const (by positivity)).comp (cH h)

lemma c_W (h : STraj m n k σ x y) : ContinuousOn (Wf m n σ x y) (Ici 0) := by
  have hx := h.cx; have hy := h.cy; have hH := cH h.toTraj
  have ha := c_a h.toTraj; have hb := c_b h.toTraj
  apply ContinuousOn.div
  · unfold Phf; fun_prop
  · unfold Df; fun_prop
  · intro t ht; exact (D_pos h ht).ne'

lemma c_g (h : STraj m n k σ x y) : ContinuousOn (gf m n k x y) (Ici 0) := by
  have hH := cH h.toTraj
  apply ContinuousOn.inv₀
  · fun_prop
  · intro t ht; exact (pow_pos (h.Hpos ht) k).ne'

lemma c_L (h : STraj m n k σ x y) : ContinuousOn (Lf m n k σ x y) (Ici 0) :=
  (c_a h.toTraj).continuousOn.mul ((continuousOn_const.mul (c_g h)).sub (c_W h))

lemma c_Ps (h : STraj m n k σ x y) : ContinuousOn (Psf m n k σ x y) (Ici 0) :=
  (c_g h).sub (continuousOn_const.mul (c_W h))

end Dyn5



section Up
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

noncomputable def dl (m n : ℕ) : ℝ := m * n / (2 * ((m:ℝ) + n) * kap m n)
noncomputable def eta (m n : ℕ) : ℝ := min (1 / 8) ((dl m n / 2) ^ (2 * n - 1) / 2)

/-- a trajectory starting at small energy and converging to the origin -/
structure SS (m n k : ℕ) (σ : ℝ) (x y : ℝ → ℝ) : Prop extends STraj m n k σ x y where
  h8 : Hf m n x y 0 ≤ eta m n
  lim : ∀ v : ℝ, 0 < v → ∃ t, 0 ≤ t ∧ Hf m n x y t < v

noncomputable def cur (x y : ℝ → ℝ) (t : ℝ) : Pl := WithLp.toLp 2 ![x t, y t]

lemma cur0 (x y : ℝ → ℝ) (t : ℝ) : cur x y t 0 = x t := rfl
lemma cur1 (x y : ℝ → ℝ) (t : ℝ) : cur x y t 1 = y t := rfl

lemma H_anti' (h : STraj m n k σ x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Hf m n x y t ≤ Hf m n x y s :=
  H_anti h.toTraj (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst

lemma SS.Heta (h : SS m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : Hf m n x y t ≤ eta m n :=
  (H_anti' h.toSTraj le_rfl ht).trans h.h8

lemma SS.H8 (h : SS m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : Hf m n x y t ≤ 1 / 8 :=
  (h.Heta ht).trans (min_le_left _ _)

lemma a_anti (h : STraj m n k σ x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    af m n x y t ≤ af m n x y s :=
  Real.rpow_le_rpow (h.Hpos (hs.trans hst)).le (H_anti' h hs hst) (by positivity)

lemma b_anti (h : STraj m n k σ x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    bf m n x y t ≤ bf m n x y s :=
  Real.rpow_le_rpow (h.Hpos (hs.trans hst)).le (H_anti' h hs hst) (by positivity)

lemma b_le_one (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) : bf m n x y t ≤ 1 :=
  (b_le_a h ht).trans (a_le_one h ht)

lemma R_eq (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    Rf m n x y t = af m n x y t ^ (m - 1) * bf m n x y t ^ (n - 1) := by
  have ha := (a_pos h ht).ne'
  have hb := (b_pos h ht).ne'
  unfold Rf
  rw [div_eq_iff (mul_ne_zero ha hb), ← am_mul_bn h ht, (pw (af m n x y t) h.hm).1,
    (pw (bf m n x y t) h.hn).1]
  ring

lemma R_anti (h : STraj m n k σ x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Rf m n x y t ≤ Rf m n x y s := by
  rw [R_eq h hs, R_eq h (hs.trans hst)]
  have ha := (a_pos h (hs.trans hst)).le
  have hb := (b_pos h (hs.trans hst)).le
  have ha' := (a_pos h hs).le
  have hb' := (b_pos h hs).le
  have := a_anti h hs hst
  have := b_anti h hs hst
  gcongr

/-- `g * b^(2nk+1) = b` -/
lemma g_mul (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    gf m n k x y t * bf m n x y t ^ (2 * n * k + 1) = bf m n x y t := by
  have hH := (pow_pos (h.Hpos ht) k).ne'
  unfold gf
  rw [pow_succ, pow_mul, b_pow h ht, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]

lemma eps_s (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    (bf m n x y t ^ (2 * n * k + 1)) ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k))
      = af m n x y t * bf m n x y t := by
  have hH := h.Hpos ht
  have hm := h.mR; have hn := h.nR; have hk := h.kR
  unfold af bf
  rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_mul hH.le, ← Real.rpow_add hH]
  congr 1
  push_cast
  field_simp
  ring

lemma exT (h : SS m n k σ x y) {v : ℝ} (hv : 0 < v)
    (hv0 : v ≤ bf m n x y 0 ^ (2 * n * k + 1)) :
    ∃ T, 0 ≤ T ∧ bf m n x y T ^ (2 * n * k + 1) = v := by
  have hn := h.hn
  have hw : 0 < min v 1 ^ (2 * n) := by positivity
  obtain ⟨t', ht', hlt⟩ := h.lim _ hw
  have hb := b_pos h.toSTraj ht'
  have h1 : bf m n x y t' < min v 1 := by
    rw [← b_pow h.toSTraj ht'] at hlt
    exact lt_of_pow_lt_pow_left₀ _ (by positivity) hlt
  have h2 : bf m n x y t' ^ (2 * n * k + 1) ≤ v := by
    have : bf m n x y t' ^ (2 * n * k + 1) ≤ bf m n x y t' :=
      pow_le_of_le_one hb.le (b_le_one h.toSTraj ht') (by omega)
    have := min_le_left v 1
    linarith
  have hc : ContinuousOn (fun t => bf m n x y t ^ (2 * n * k + 1)) (Icc 0 t') :=
    ((c_b h.toTraj).pow _).continuousOn
  obtain ⟨T, hT, hTe⟩ := intermediate_value_Icc' ht' hc ⟨h2, hv0⟩
  exact ⟨T, hT.1, hTe⟩

theorem upper (h : SS m n k σ x y) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
    volume (thickening ε (cur x y '' Ici 0))
      ≤ ENNReal.ofReal (C * ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k))) := by
  have hm := h.mR; have hn := h.nR; have hnm := h.nmR
  have hom := om_pos
  have hmu := mu_pos h.toSTraj
  refine ⟨4 * om * (2 * (8 * m / n) * (mu m n k + 2) + 4 * (8 * m / n) + 1) + 16,
    bf m n x y 0 ^ (2 * n * k + 1), by positivity, pow_pos (b_pos h.toSTraj le_rfl) _, ?_⟩
  intro ε hε hεδ
  obtain ⟨T, hT, hTe⟩ := exT h hε hεδ.le
  have e_s := eps_s h.toSTraj hT
  rw [hTe] at e_s
  rw [e_s]
  have haT := a_pos h.toSTraj hT
  have hbT := b_pos h.toSTraj hT
  have hbT1 := b_le_one h.toSTraj hT
  have hba := b_le_a h.toSTraj hT
  have hεb : ε ≤ bf m n x y T := by
    rw [← hTe]; exact pow_le_of_le_one hbT.le hbT1 (by omega)
  have hεab : ε ≤ af m n x y T * bf m n x y T := by
    have h2 : bf m n x y T ^ (2 * n * k + 1) ≤ bf m n x y T ^ 2 :=
      pow_le_pow_of_le_one hbT.le hbT1 (by have := h.hn; have := h.hk; nlinarith)
    rw [hTe] at h2
    nlinarith
  have hsplit : cur x y '' Ici 0 = cur x y '' Icc 0 T ∪ cur x y '' Ici T := by
    rw [← image_union, Icc_union_Ici_eq_Ici hT]
  rw [hsplit, thickening_union]
  refine (measure_union_le _ _).trans ?_
  have hp1 : volume (thickening ε (cur x y '' Icc 0 T)) ≤ ENNReal.ofReal
      (4 * om * (2 * (8 * m / n) * (mu m n k + 2) + 4 * (8 * m / n) + 1)
        * (af m n x y T * bf m n x y T)) := by
    have hlip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → dist (cur x y t) (cur x y s)
        ≤ 2 * (8 * m / n) * Lf m n k σ x y t - 2 * (8 * m / n) * Lf m n k σ x y s := by
      intro s t hs hst htT
      have hcL : ContinuousOn (fun u => 8 * (m:ℝ) / n * Lf m n k σ x y u) (Icc s t) :=
        (continuousOn_const.mul (c_L h.toSTraj)).mono
          ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 hs))
      have hdL : ∀ u ∈ Ioo s t, HasDerivAt (fun u => 8 * (m:ℝ) / n * Lf m n k σ x y u)
          (8 * (m:ℝ) / n * (af m n x y u * (kap m n * (pf m x u * qf n y u
            - (pf m x u * x u) ^ 2 * (qf n y u * y u) ^ 2 / Df m n x y u)
          + (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y u
          + n * rf m n k x y u * Wf m n σ x y u))) u := fun u hu =>
        (dL h.toSTraj (lt_of_le_of_lt hs hu.1)).const_mul _
      have hkey : ∀ u ∈ Ioo s t, 2 * (m:ℝ) * (af m n x y u * Rf m n x y u) ≤
          8 * (m:ℝ) / n * (af m n x y u * (kap m n * (pf m x u * qf n y u
            - (pf m x u * x u) ^ 2 * (qf n y u * y u) ^ 2 / Df m n x y u)
          + (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y u
          + n * rf m n k x y u * Wf m n σ x y u)) := by
        intro u hu
        have hu0 : 0 ≤ u := hs.trans hu.1.le
        have := dL_lower (σ := σ) h.toSTraj hu0 (h.H8 hu0)
        have h3 := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 8 * (m:ℝ) / n by positivity)
        refine le_trans (le_of_eq ?_) h3
        field_simp
        ring
      have hx : |x t - x s| ≤ 8 * (m:ℝ) / n * Lf m n k σ x y t
          - 8 * (m:ℝ) / n * Lf m n k σ x y s :=
        lip_of_deriv hst h.cx.continuousOn hcL
          (fun u hu => dx' h.toTraj (lt_of_le_of_lt hs hu.1)) hdL (fun u hu => by
            have hu0 : 0 ≤ u := hs.trans hu.1.le
            have h1 := vx h.toSTraj hu0
            have h2 := hkey u hu
            have hRa : 0 ≤ af m n x y u * Rf m n x y u :=
              (mul_pos (a_pos h.toSTraj hu0) (R_pos h.toSTraj hu0)).le
            nlinarith)
      have hy : |y t - y s| ≤ 8 * (m:ℝ) / n * Lf m n k σ x y t
          - 8 * (m:ℝ) / n * Lf m n k σ x y s :=
        lip_of_deriv hst h.cy.continuousOn hcL
          (fun u hu => dy' h.toTraj (lt_of_le_of_lt hs hu.1)) hdL (fun u hu => by
            have hu0 : 0 ≤ u := hs.trans hu.1.le
            have h1 := vy h.toSTraj hu0
            have h2 := hkey u hu
            have hR := (R_pos h.toSTraj hu0).le
            have hba := b_le_a h.toSTraj hu0
            nlinarith [mul_le_mul_of_nonneg_right hba hR])
      have := dist_le_coord (cur x y t) (cur x y s)
      simp only [cur0, cur1] at this
      linarith
    have hcΛ : ContinuousOn (fun u => 2 * (8 * (m:ℝ) / n) * Lf m n k σ x y u) (Icc 0 T) :=
      (continuousOn_const.mul (c_L h.toSTraj)).mono Icc_subset_Ici_self
    refine (cover_clock (cur x y) (fun u => 2 * (8 * (m:ℝ) / n) * Lf m n k σ x y u) hε hcΛ
      hlip).trans (ENNReal.ofReal_le_ofReal ?_)
    have hW0 := abs_le.1 (W_abs (σ := σ) h.toSTraj (le_refl (0:ℝ)))
    have hWT := abs_le.1 (W_abs (σ := σ) h.toSTraj hT)
    have ha0 := a_pos h.toSTraj (le_refl (0:ℝ))
    have ha01 := a_le_one h.toSTraj (le_refl (0:ℝ))
    have hg0 : 0 < gf m n k x y 0 := inv_pos.2 (pow_pos (h.Hpos le_rfl) k)
    have hgT : gf m n k x y T * ε = bf m n x y T := by rw [← hTe]; exact g_mul h.toSTraj hT
    have hgTpos : 0 < gf m n k x y T := inv_pos.2 (pow_pos (h.Hpos hT) k)
    have hC : (0:ℝ) < 8 * m / n := by positivity
    -- bound for the clock difference times eps
    have hL0 : -(Lf m n k σ x y 0) ≤ 2 := by
      unfold Lf
      have : 0 ≤ af m n x y 0 * (mu m n k * gf m n k x y 0) := by positivity
      nlinarith
    have hLT : Lf m n k σ x y T * ε ≤ (mu m n k + 2) * (af m n x y T * bf m n x y T) := by
      unfold Lf
      have e : af m n x y T * (mu m n k * gf m n k x y T - Wf m n σ x y T) * ε
          = af m n x y T * (mu m n k * (gf m n k x y T * ε) - Wf m n σ x y T * ε) := by ring
      rw [e, hgT]
      have : -(Wf m n σ x y T * ε) ≤ 2 * bf m n x y T := by nlinarith
      nlinarith
    have hε1 : ε ≤ 1 := hεb.trans hbT1
    have e2 : ((2 * (8 * (m:ℝ) / n) * Lf m n k σ x y T - 2 * (8 * (m:ℝ) / n) * Lf m n k σ x y 0) / ε
        + 1) * ((2 * ε) ^ 2 * om)
        = 4 * om * (2 * (8 * (m:ℝ) / n) * (Lf m n k σ x y T * ε)
          + 2 * (8 * (m:ℝ) / n) * (-(Lf m n k σ x y 0)) * ε + ε ^ 2) := by
      field_simp
      ring
    rw [e2, mul_assoc (4 * om)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have t1 : 2 * (8 * (m:ℝ) / n) * (Lf m n k σ x y T * ε)
        ≤ 2 * (8 * (m:ℝ) / n) * ((mu m n k + 2) * (af m n x y T * bf m n x y T)) :=
      mul_le_mul_of_nonneg_left hLT (by positivity)
    have t2 : 2 * (8 * (m:ℝ) / n) * (-(Lf m n k σ x y 0)) * ε
        ≤ 4 * (8 * (m:ℝ) / n) * (af m n x y T * bf m n x y T) := by
      have : 2 * (8 * (m:ℝ) / n) * (-(Lf m n k σ x y 0)) ≤ 4 * (8 * (m:ℝ) / n) := by nlinarith
      calc _ ≤ 4 * (8 * (m:ℝ) / n) * ε := mul_le_mul_of_nonneg_right this hε.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hεab (by positivity)
    have t3 : ε ^ 2 ≤ af m n x y T * bf m n x y T := by nlinarith
    linarith
  have hp2 : volume (thickening ε (cur x y '' Ici T)) ≤ ENNReal.ofReal
      (16 * (af m n x y T * bf m n x y T)) := by
    refine (thick_box (cur x y '' Ici T) (A := af m n x y T) (B := bf m n x y T) haT.le hε
      ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rintro _ ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := hT.trans ht
      exact ⟨(x_le_a h.toSTraj ht0).trans (a_anti h.toSTraj hT ht),
        (y_le_b h.toSTraj ht0).trans (b_anti h.toSTraj hT ht)⟩
    · nlinarith
  calc _ ≤ _ + _ := add_le_add hp1 hp2
    _ = ENNReal.ofReal (4 * om * (2 * (8 * m / n) * (mu m n k + 2) + 4 * (8 * m / n) + 1)
        * (af m n x y T * bf m n x y T) + 16 * (af m n x y T * bf m n x y T)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = _ := by congr 1; ring

end Up



lemma pow_diff (u v M : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ M) (N : ℕ) :
    |u ^ (N + 1) - v ^ (N + 1)| ≤ (N + 1) * M ^ N * |u - v| := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  induction N with
  | zero => simp
  | succ N ih =>
    have e : u ^ (N + 1 + 1) - v ^ (N + 1 + 1)
        = u ^ (N + 1) * (u - v) + (u ^ (N + 1) - v ^ (N + 1)) * v := by ring
    rw [e]
    have h1 : |u ^ (N + 1) * (u - v)| ≤ M ^ (N + 1) * |u - v| := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu _) (abs_nonneg _)
    have h2 : |(u ^ (N + 1) - v ^ (N + 1)) * v| ≤ (N + 1) * M ^ N * |u - v| * M := by
      rw [abs_mul]
      exact mul_le_mul ih hv (abs_nonneg _) (by positivity)
    have h3 := abs_add_le (u ^ (N + 1) * (u - v)) ((u ^ (N + 1) - v ^ (N + 1)) * v)
    have e3 : ((N + 1 : ℕ) + 1 : ℝ) * M ^ (N + 1) * |u - v|
        = M ^ (N + 1) * |u - v| + (N + 1) * M ^ N * |u - v| * M := by push_cast; ring
    rw [e3]
    linarith

lemma ivt_pts {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) (I : ℕ) (hI : ((I:ℝ) - 1) * ε ≤ |f b - f a|) :
    ∃ pt : Fin I → ℝ, (∀ i, pt i ∈ Icc a b) ∧ ∀ i i', i ≠ i' → ε ≤ |f (pt i) - f (pt i')| := by
  have hi1 : ∀ i : Fin I, ((i:ℕ):ℝ) * ε ≤ |f b - f a| := by
    intro i
    have : ((i:ℕ):ℝ) + 1 ≤ I := by exact_mod_cast i.2
    have : ((i:ℕ):ℝ) * ε ≤ ((I:ℝ) - 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    linarith
  have hex : ∃ ς : ℝ, |ς| = 1 ∧ ∀ i : Fin I, ∃ t ∈ Icc a b, f t = f a + ς * (((i:ℕ):ℝ) * ε) := by
    rcases le_total (f a) (f b) with hle | hle
    · refine ⟨1, abs_one, fun i => ?_⟩
      have h2 := hi1 i
      rw [abs_of_nonneg (sub_nonneg.2 hle)] at h2
      have h3 : (0:ℝ) ≤ ((i:ℕ):ℝ) * ε := by positivity
      exact intermediate_value_Icc hab hf ⟨by linarith, by linarith⟩
    · refine ⟨-1, by simp, fun i => ?_⟩
      have h2 := hi1 i
      rw [abs_of_nonpos (sub_nonpos.2 hle)] at h2
      have h3 : (0:ℝ) ≤ ((i:ℕ):ℝ) * ε := by positivity
      exact intermediate_value_Icc' hab hf ⟨by linarith, by linarith⟩
  obtain ⟨ς, hς, hex⟩ := hex
  choose pt hpt hpte using hex
  refine ⟨pt, hpt, fun i i' hii => ?_⟩
  rw [hpte, hpte]
  have hne : (i:ℕ) ≠ i' := fun hc => hii (Fin.ext hc)
  have h1 : (1:ℝ) ≤ |((i:ℕ):ℝ) - ((i':ℕ):ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : ((i:ℕ):ℝ) + 1 ≤ ((i':ℕ):ℝ) := by exact_mod_cast hlt
      exact le_abs.2 (Or.inr (by linarith))
    · have : ((i':ℕ):ℝ) + 1 ≤ ((i:ℕ):ℝ) := by exact_mod_cast hlt
      exact le_abs.2 (Or.inl (by linarith))
  have e : f a + ς * (((i:ℕ):ℝ) * ε) - (f a + ς * (((i':ℕ):ℝ) * ε))
      = ς * ((((i:ℕ):ℝ) - ((i':ℕ):ℝ)) * ε) := by ring
  rw [e, abs_mul, hς, one_mul, abs_mul, abs_of_pos hε]
  nlinarith

section Low
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

noncomputable def L0 (m n k : ℕ) : ℝ := 8 * c3 m n k * ((m:ℝ) + n) / (m * n)
noncomputable def th (m n k : ℕ) : ℝ := dl m n * c2 m n k / (4 * m)
noncomputable def c5 (m n : ℕ) : ℝ := (n:ℝ) / 2 * (dl m n / 2) ^ (2 * n - 1)
noncomputable def c6 (m n k : ℕ) : ℝ := c5 m n * th m n k / c3 m n k
noncomputable def L1 (m n k : ℕ) : ℝ := L0 m n k + th m n k + 1
noncomputable def Lg (m n k : ℕ) : ℝ := L1 m n k + 4 * c1 m n k + 1
noncomputable def Kc (m n k : ℕ) : ℝ := 2 ^ (k + 2) * k * ((m:ℝ) + n)

lemma dl_pos (h : STraj m n k σ x y) : 0 < dl m n := by
  have := h.mR; have := h.nR; have := kap_pos m n h.hn
  unfold dl; positivity

lemma dl_le_one (h : STraj m n k σ x y) : dl m n ≤ 1 := by
  have hm := h.mR; have hn := h.nR; have hκ := kap_pos m n h.hn
  unfold dl
  rw [div_le_one (by positivity)]
  have h1 : (m:ℝ) * n ≤ kap m n := by unfold kap; nlinarith
  have h2 : (1:ℝ) ≤ m := by exact_mod_cast h.hm
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * ((m:ℝ) + n) by linarith) hκ.le]

lemma L0_pos (h : STraj m n k σ x y) : 0 < L0 m n k := by
  have := h.mR; have := h.nR; have := c3_pos h
  unfold L0; positivity

lemma th_pos (h : STraj m n k σ x y) : 0 < th m n k := by
  have := h.mR; have := dl_pos h; have := c2_pos h
  unfold th; positivity

lemma c5_pos (h : STraj m n k σ x y) : 0 < c5 m n := by
  have := h.nR; have := dl_pos h
  unfold c5; positivity

lemma c6_pos (h : STraj m n k σ x y) : 0 < c6 m n k := by
  have := c5_pos h; have := th_pos h; have := c3_pos h
  unfold c6; positivity

lemma L1_pos (h : STraj m n k σ x y) : 0 < L1 m n k := by
  have := L0_pos h; have := th_pos h
  unfold L1; positivity

lemma Lg_pos (h : STraj m n k σ x y) : 0 < Lg m n k := by
  have := L1_pos h; have := c1_pos h
  unfold Lg; positivity

lemma Kc_pos (h : STraj m n k σ x y) : 0 < Kc m n k := by
  have := h.mR; have := h.kR
  unfold Kc; positivity

lemma Kc_ge (h : STraj m n k σ x y) : 4 * ((m:ℝ) + n) ≤ Kc m n k := by
  have hm := h.mR; have hn := h.nR
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.hk
  have h2 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have e : Kc m n k = 4 * (2 ^ k * k) * ((m:ℝ) + n) := by unfold Kc; ring
  have h3 : (1:ℝ) ≤ 2 ^ k * k := by nlinarith
  rw [e]
  nlinarith

lemma Ps_mono (h : STraj m n k σ x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Psf m n k σ x y s ≤ Psf m n k σ x y t :=
  mono_of_deriv hst ((c_Ps h).mono ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 hs)))
    (fun u hu => dPs h (lt_of_le_of_lt hs hu.1))
    (fun u hu => le_trans (mul_nonneg (c2_pos h).le (R_pos h (hs.trans hu.1.le)).le)
      (dPs_lower h (hs.trans hu.1.le)))

lemma good_time (h : STraj m n k σ x y) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (hΨ : L0 m n k < Psf m n k σ x y t₂ - Psf m n k σ x y t₁) :
    ∃ t, t₁ < t ∧ t < t₂ ∧
      dl m n * Hf m n x y t ^ 2 ≤ (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 := by
  by_contra hne
  push Not at hne
  have hm := h.mR; have hn := h.nR; have hc3 := c3_pos h
  have hκ := kap_pos m n h.hn
  have hmono := mono_of_deriv
    (L := fun t => -(Wf m n σ x y t) - (m:ℝ) * n / (2 * ((m:ℝ) + n) * c3 m n k) * Psf m n k σ x y t)
    (L' := fun t => -(kap m n * ((pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2) / Df m n x y t
        - (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y t)
      - (m:ℝ) * n / (2 * ((m:ℝ) + n) * c3 m n k) * (2 * m * n * k * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + c2 m n k * Rf m n x y t)) h12
    (((c_W h).neg.sub (continuousOn_const.mul (c_Ps h))).mono
      ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 h1)))
    (fun _ hu => ((dW h (lt_of_le_of_lt h1 hu.1)).neg.sub
      ((dPs h (lt_of_le_of_lt h1 hu.1)).const_mul _)))
    (fun u hu => ?_)
  · beta_reduce at hmono
    have hW1 := abs_le.1 (W_abs (σ := σ) h h1)
    have hW2 := abs_le.1 (W_abs (σ := σ) h (h1.trans h12))
    have e : (m:ℝ) * n / (2 * ((m:ℝ) + n) * c3 m n k) * L0 m n k = 4 := by
      unfold L0; field_simp; ring
    have hcF : 0 < (m:ℝ) * n / (2 * ((m:ℝ) + n) * c3 m n k) := by positivity
    nlinarith
  · have hu0 : 0 ≤ u := h1.trans hu.1.le
    have hgood := hne u hu.1 hu.2
    have hD := D_pos h hu0
    have hR := R_pos h hu0
    have hH := h.Hpos hu0
    have ha := a_pos h hu0
    have hb := b_pos h hu0
    have hup := dPs_upper h hu0
    have eA : kap m n * (dl m n * Hf m n x y u ^ 2) / Df m n x y u
        = (m:ℝ) * n / (2 * ((m:ℝ) + n)) * Rf m n x y u := by
      unfold dl Rf Df; field_simp
    have hA : kap m n * ((pf m x u * x u) ^ 2 * (qf n y u * y u) ^ 2) / Df m n x y u
        ≤ kap m n * (dl m n * Hf m n x y u ^ 2) / Df m n x y u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgood.le hκ.le) hD.le
    have eB : (m:ℝ) * n / (2 * ((m:ℝ) + n) * c3 m n k) * (c3 m n k * Rf m n x y u)
        = (m:ℝ) * n / (2 * ((m:ℝ) + n)) * Rf m n x y u := by field_simp
    have hB := mul_le_mul_of_nonneg_left hup
      (show (0:ℝ) ≤ (m:ℝ) * n / (2 * ((m:ℝ) + n) * c3 m n k) by positivity)
    have eC : (m:ℝ) * n / ((m:ℝ) + n) * Rf m n x y u
        = 2 * ((m:ℝ) * n / (2 * ((m:ℝ) + n)) * Rf m n x y u) := by field_simp
    rw [eA] at hA
    rw [eB] at hB
    rw [eC]
    linarith

end Low



section Low2
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

lemma H_split (h : STraj m n k σ x y) {t : ℝ} (ht : 0 ≤ t) :
    Hf m n x y t = bf m n x y t ^ (2 * n - 1) * bf m n x y t := by
  have hn := h.hn
  rw [← pow_succ, ← b_pow h ht]; congr 1; omega

/-- inside a long enough stretch of the clock there is a piece on which `x` moves by a
fixed fraction of the scale `a` -/
lemma piece (h : SS m n k σ x y) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (hΨ : L1 m n k ≤ Psf m n k σ x y t₂ - Psf m n k σ x y t₁) :
    ∃ t₀ e, t₁ ≤ t₀ ∧ t₀ ≤ e ∧ e ≤ t₂ ∧ c6 m n k * af m n x y t₀ ≤ |x e - x t₀| := by
  have hS := h.toSTraj
  have hm := hS.mR; have hn := hS.nR
  have hdl := dl_pos hS; have hdl1 := dl_le_one hS
  have hc2 := c2_pos hS; have hc3 := c3_pos hS
  have hth := th_pos hS
  have hL0 := L0_pos hS
  have hc5 := c5_pos hS
  unfold L1 at hΨ
  have hcP : ContinuousOn (Psf m n k σ x y) (Icc t₁ t₂) :=
    (c_Ps hS).mono ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 h1))
  obtain ⟨t₂', ht₂', hΨ'⟩ := intermediate_value_Icc h12 hcP
    (show Psf m n k σ x y t₁ + L0 m n k + 1 / 2 ∈ Icc (Psf m n k σ x y t₁) (Psf m n k σ x y t₂)
      from ⟨by linarith, by linarith⟩)
  obtain ⟨t₀, ht₀1, ht₀2, hgood⟩ := good_time hS h1 ht₂'.1 (by rw [hΨ']; linarith)
  have ht₀ : 0 < t₀ := lt_of_le_of_lt h1 ht₀1
  have hΨ0 : Psf m n k σ x y t₀ ≤ Psf m n k σ x y t₂' := Ps_mono hS ht₀.le ht₀2.le
  have hcP2 : ContinuousOn (Psf m n k σ x y) (Icc t₀ t₂) :=
    (c_Ps hS).mono ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 ht₀.le))
  obtain ⟨e, he, hΨe⟩ := intermediate_value_Icc (ht₀2.le.trans ht₂'.2) hcP2
    (show Psf m n k σ x y t₀ + th m n k ∈ Icc (Psf m n k σ x y t₀) (Psf m n k σ x y t₂)
      from ⟨by linarith, by linarith⟩)
  refine ⟨t₀, e, ht₀1.le, he.1, he.2, ?_⟩
  have hb₀ : 0 < bf m n x y t₀ := b_pos hS ht₀.le
  have ha₀ : 0 < af m n x y t₀ := a_pos hS ht₀.le
  have hH₀ := hS.Hpos ht₀.le
  -- Step A
  have hA : dl m n * bf m n x y t₀ ≤ |y t₀| := by
    have hX := px_sq_le h.toTraj t₀
    have hY0 : 0 ≤ (qf n y t₀ * y t₀) ^ 2 := sq_nonneg _
    have h3 : dl m n * Hf m n x y t₀ ≤ (qf n y t₀ * y t₀) ^ 2 := by
      have h30 : dl m n * Hf m n x y t₀ ^ 2 ≤ Hf m n x y t₀ * (qf n y t₀ * y t₀) ^ 2 :=
        hgood.trans (mul_le_mul_of_nonneg_right hX hY0)
      have h31 : Hf m n x y t₀ * (dl m n * Hf m n x y t₀)
          ≤ Hf m n x y t₀ * (qf n y t₀ * y t₀) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h31 hH₀
    have h4 : (qf n y t₀ * y t₀) ^ 2 = |y t₀| ^ (2 * n) := by
      show (y t₀ ^ (n - 1) * y t₀) ^ 2 = _
      rw [← (pw (y t₀) h.hn).2.1, pow_mul, pow_mul, sq_abs]
    have h5 : (dl m n * bf m n x y t₀) ^ (2 * n) ≤ |y t₀| ^ (2 * n) := by
      rw [← h4, mul_pow, b_pow hS ht₀.le]
      have h50 : dl m n ^ (2 * n) ≤ dl m n :=
        pow_le_of_le_one hdl.le hdl1 (by have := h.hn; omega)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by have := h.hn; omega)).1 h5
  -- Step B
  have hB : ∀ t ∈ Icc t₀ e, |y t - y t₀| ≤ dl m n / 2 * bf m n x y t₀ := by
    intro t ht
    have hl := lip_of_deriv (f := y)
      (L := fun u => 2 * m * bf m n x y t₀ / c2 m n k * Psf m n k σ x y u)
      (f' := fun u => σ * m * (pf m x u ^ 2 * x u) - m * rf m n k x y u * y u)
      (L' := fun u => 2 * m * bf m n x y t₀ / c2 m n k * (2 * m * n * k * (pf m x u * qf n y u
          - (pf m x u * x u) ^ 2 * (qf n y u * y u) ^ 2 / Df m n x y u)
        + c2 m n k * Rf m n x y u)) ht.1 h.cy.continuousOn
      ((continuousOn_const.mul (c_Ps hS)).mono
        ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 ht₀.le)))
      (fun u hu => dy' h.toTraj (ht₀.trans hu.1))
      (fun u hu => (dPs hS (ht₀.trans hu.1)).const_mul _) (fun u hu => ?_)
    · beta_reduce at hl
      have hΨt : Psf m n k σ x y t ≤ Psf m n k σ x y e := Ps_mono hS (ht₀.le.trans ht.1) ht.2
      have e1 : 2 * m * bf m n x y t₀ / c2 m n k * th m n k = dl m n / 2 * bf m n x y t₀ := by
        unfold th; field_simp; ring
      have hCpos : 0 ≤ 2 * m * bf m n x y t₀ / c2 m n k := by positivity
      have := mul_le_mul_of_nonneg_left
        (show Psf m n k σ x y t - Psf m n k σ x y t₀ ≤ th m n k by linarith) hCpos
      rw [e1] at this
      linarith
    · have hu0 : 0 ≤ u := (ht₀.trans hu.1).le
      have h1 := vy hS hu0
      have h2 := dPs_lower hS hu0
      have hbu : bf m n x y u ≤ bf m n x y t₀ := b_anti hS ht₀.le hu.1.le
      have hR := R_pos hS hu0
      have e2 : 2 * m * bf m n x y t₀ / c2 m n k * (c2 m n k * Rf m n x y u)
          = 2 * m * (bf m n x y t₀ * Rf m n x y u) := by field_simp
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ 2 * m * bf m n x y t₀ / c2 m n k by positivity)
      have h4 : 2 * m * (bf m n x y u * Rf m n x y u)
          ≤ 2 * m * (bf m n x y t₀ * Rf m n x y u) := by gcongr
      rw [e2] at h3
      linarith
  -- Step C
  obtain ⟨ς, hς, hςy⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ς * y t₀ = |y t₀| := by
    rcases le_total 0 (y t₀) with hy | hy
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg hy]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos hy]⟩
  have hC : ∀ t ∈ Icc t₀ e, dl m n / 2 * bf m n x y t₀ ≤ ς * y t := by
    intro t ht
    have := abs_le.1 (hB t ht)
    rcases hς with rfl | rfl
    · rw [one_mul] at hςy ⊢; linarith
    · rw [neg_one_mul] at hςy ⊢; linarith
  have hσς : |σ * ς| = 1 := by
    rw [abs_mul, sig_abs h.toTraj]
    rcases hς with rfl | rfl <;> simp
  -- Steps D, E, F
  have hmono := mono_of_deriv
    (L := fun t => -(σ * ς) * x t - c5 m n / c3 m n k * af m n x y t₀ * Psf m n k σ x y t)
    (L' := fun t => -(σ * ς) * (-σ * n * (qf n y t ^ 2 * y t) - n * rf m n k x y t * x t)
      - c5 m n / c3 m n k * af m n x y t₀ * (2 * m * n * k * (pf m x t * qf n y t
          - (pf m x t * x t) ^ 2 * (qf n y t * y t) ^ 2 / Df m n x y t)
        + c2 m n k * Rf m n x y t)) he.1
    (((continuousOn_const.mul h.cx.continuousOn).sub (continuousOn_const.mul (c_Ps hS))).mono
      ((Icc_subset_Ici_self).trans (Ici_subset_Ici.2 ht₀.le)))
    (fun u hu => ((dx' h.toTraj (ht₀.trans hu.1)).const_mul _).sub
      ((dPs hS (ht₀.trans hu.1)).const_mul _))
    (fun u hu => ?_)
  · beta_reduce at hmono
    have e3 : c5 m n / c3 m n k * af m n x y t₀ * th m n k = c6 m n k * af m n x y t₀ := by
      unfold c6; field_simp
    have habs : -(σ * ς) * (x e - x t₀) ≤ |x e - x t₀| := by
      calc _ ≤ |-(σ * ς) * (x e - x t₀)| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_neg, hσς, one_mul]
    rw [hΨe] at hmono
    rw [← e3]
    linarith
  · have hu0 : 0 ≤ u := (ht₀.trans hu.1).le
    have hut : u ∈ Icc t₀ e := ⟨hu.1.le, hu.2.le⟩
    have hy := hC u hut
    have hbu := b_pos hS hu0
    have hau := a_pos hS hu0
    have e4 : -(σ * ς) * (-σ * n * (qf n y u ^ 2 * y u) - n * rf m n k x y u * x u)
        = n * (qf n y u ^ 2 * (ς * y u)) + σ * ς * n * rf m n k x y u * x u := by
      have : -(σ * ς) * (-σ * n * (qf n y u ^ 2 * y u) - n * rf m n k x y u * x u)
          = (σ * σ) * (n * (qf n y u ^ 2 * (ς * y u))) + σ * ς * n * rf m n k x y u * x u := by
        ring
      rw [this, h.hσ, one_mul]
    have e5 : qf n y u ^ 2 * (ς * y u) = (ς * y u) ^ (2 * n - 1) := by
      rw [(pw (ς * y u) h.hn).2.2.1]
      unfold qf
      rcases hς with rfl | rfl
      · simp
      · congr 1
        rw [neg_one_mul, ← pow_mul, ← pow_mul]
        exact (Even.neg_pow (even_two.mul_left (n - 1)) _).symm
    have h7 : (dl m n / 2 * bf m n x y t₀) ^ (2 * n - 1) ≤ (ς * y u) ^ (2 * n - 1) :=
      pow_le_pow_left₀ (by positivity) hy _
    have h8 : rf m n k x y u * |x u|
        ≤ (dl m n / 2) ^ (2 * n - 1) / 2 * bf m n x y t₀ ^ (2 * n - 1) := by
      have h9 := mul_le_mul (px_le hS hu0) (qb_le hS hu0)
        (mul_nonneg (qf_nonneg h.toTraj u) hbu.le) (pow_pos hau m).le
      rw [am_mul_bn hS hu0] at h9
      have hHk : Hf m n x y u ^ k ≤ (dl m n / 2) ^ (2 * n - 1) / 2 :=
        (Hk_le hS hu0).trans ((h.Heta hu0).trans (min_le_right _ _))
      have h10 : rf m n k x y u * |x u| * bf m n x y u
          ≤ Hf m n x y u ^ k * bf m n x y u ^ (2 * n - 1) * bf m n x y u := by
        have e10 : rf m n k x y u * |x u| * bf m n x y u
            = Hf m n x y u ^ k * (pf m x u * |x u| * (qf n y u * bf m n x y u)) := by
          unfold rf; ring
        have e11 : Hf m n x y u ^ k * bf m n x y u ^ (2 * n - 1) * bf m n x y u
            = Hf m n x y u ^ k * Hf m n x y u := by rw [mul_assoc, ← H_split hS hu0]
        rw [e10, e11]
        exact mul_le_mul_of_nonneg_left h9 (pow_nonneg (hS.Hpos hu0).le k)
      have h11 := le_of_mul_le_mul_right h10 hbu
      have h12 : bf m n x y u ^ (2 * n - 1) ≤ bf m n x y t₀ ^ (2 * n - 1) :=
        pow_le_pow_left₀ hbu.le (b_anti hS ht₀.le hu.1.le) _
      exact h11.trans (mul_le_mul hHk h12 (by positivity) (by positivity))
    have h13 : -(n * (rf m n k x y u * |x u|)) ≤ σ * ς * n * rf m n k x y u * x u := by
      have e13 : |σ * ς * n * rf m n k x y u * x u| = n * (rf m n k x y u * |x u|) := by
        rw [abs_mul, abs_mul, abs_mul, hσς, abs_of_pos hn, abs_of_nonneg (rf_nonneg h.toTraj u)]
        ring
      have := neg_abs_le (σ * ς * n * rf m n k x y u * x u)
      rw [e13] at this
      exact this
    have h14 := dPs_upper hS hu0
    have h15 : Rf m n x y u ≤ Rf m n x y t₀ := R_anti hS ht₀.le hu.1.le
    have e7 : af m n x y t₀ * Rf m n x y t₀ = bf m n x y t₀ ^ (2 * n - 1) := by
      unfold Rf
      rw [H_split hS ht₀.le]
      field_simp
    have h16 : c5 m n / c3 m n k * af m n x y t₀ * (2 * m * n * k * (pf m x u * qf n y u
          - (pf m x u * x u) ^ 2 * (qf n y u * y u) ^ 2 / Df m n x y u)
        + c2 m n k * Rf m n x y u) ≤ c5 m n * bf m n x y t₀ ^ (2 * n - 1) := by
      have hc : 0 ≤ c5 m n / c3 m n k * af m n x y t₀ := by positivity
      calc _ ≤ c5 m n / c3 m n k * af m n x y t₀ * (c3 m n k * Rf m n x y t₀) :=
            mul_le_mul_of_nonneg_left (h14.trans (mul_le_mul_of_nonneg_left h15 hc3.le)) hc
        _ = c5 m n * (af m n x y t₀ * Rf m n x y t₀) := by field_simp
        _ = _ := by rw [e7]
    rw [e4, e5]
    have e8 : (dl m n / 2 * bf m n x y t₀) ^ (2 * n - 1)
        = (dl m n / 2) ^ (2 * n - 1) * bf m n x y t₀ ^ (2 * n - 1) := mul_pow _ _ _
    rw [e8] at h7
    have h17 := mul_le_mul_of_nonneg_left h7 hn.le
    have h18 := mul_le_mul_of_nonneg_left h8 hn.le
    have e16 : c5 m n * bf m n x y t₀ ^ (2 * n - 1)
        = n * ((dl m n / 2) ^ (2 * n - 1) / 2 * bf m n x y t₀ ^ (2 * n - 1)) := by
      unfold c5; ring
    have e17 : (n:ℝ) * ((dl m n / 2) ^ (2 * n - 1) * bf m n x y t₀ ^ (2 * n - 1))
        = 2 * (n * ((dl m n / 2) ^ (2 * n - 1) / 2 * bf m n x y t₀ ^ (2 * n - 1))) := by ring
    rw [e16] at h16
    rw [e17] at h17
    linarith

lemma sep (h : STraj m n k σ x y) {T ε t t' : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (ht' : 0 ≤ t')
    (hg : gf m n k x y t + 1 ≤ gf m n k x y t')
    (hε : Kc m n k * ε ≤ bf m n x y T ^ (2 * n * k + 1)) :
    ε ≤ dist (cur x y t) (cur x y t') := by
  by_contra hd
  push Not at hd
  have hm := h.mR; have hn := h.nR; have hk := h.kR
  have hH := h.Hpos ht; have hH' := h.Hpos ht'
  have hK := Kc_pos h
  have hApos : 0 < Hf m n x y t ^ k := pow_pos hH k
  have hA'pos : 0 < Hf m n x y t' ^ k := pow_pos hH' k
  have h1 : Hf m n x y t ^ k * Hf m n x y t' ^ k ≤ Hf m n x y t ^ k - Hf m n x y t' ^ k := by
    have h0 : (Hf m n x y t ^ k)⁻¹ + 1 ≤ (Hf m n x y t' ^ k)⁻¹ := hg
    have h2 := mul_le_mul_of_nonneg_left h0 (mul_pos hApos hA'pos).le
    have e1 : Hf m n x y t ^ k * Hf m n x y t' ^ k * ((Hf m n x y t ^ k)⁻¹ + 1)
        = Hf m n x y t' ^ k + Hf m n x y t ^ k * Hf m n x y t' ^ k := by field_simp
    have e2 : Hf m n x y t ^ k * Hf m n x y t' ^ k * (Hf m n x y t' ^ k)⁻¹
        = Hf m n x y t ^ k := by field_simp
    rw [e1, e2] at h2
    linarith
  have hAA : Hf m n x y t' ^ k < Hf m n x y t ^ k := by nlinarith [mul_pos hApos hA'pos]
  have hHH : Hf m n x y t' < Hf m n x y t := lt_of_pow_lt_pow_left₀ k hH.le hAA
  have htt : t < t' := by
    by_contra hc
    push Not at hc
    have := H_anti' h ht' hc
    linarith
  have hx := lt_of_le_of_lt (coord_le (cur x y t) (cur x y t') 0) hd
  have hy := lt_of_le_of_lt (coord_le (cur x y t) (cur x y t') 1) hd
  simp only [cur0, cur1] at hx hy
  have ha := a_pos h ht
  have hb := b_pos h ht
  have hxa : |x t| ≤ af m n x y t := x_le_a h ht
  have hxa' : |x t'| ≤ af m n x y t := (x_le_a h ht').trans (a_anti h ht htt.le)
  have hyb : |y t| ≤ bf m n x y t := y_le_b h ht
  have hyb' : |y t'| ≤ bf m n x y t := (y_le_b h ht').trans (b_anti h ht htt.le)
  obtain ⟨M, hM⟩ : ∃ M, 2 * m = M + 1 := ⟨2 * m - 1, by have := h.hm; omega⟩
  obtain ⟨N, hN⟩ : ∃ N, 2 * n = N + 1 := ⟨2 * n - 1, by have := h.hn; omega⟩
  have dX := pow_diff (x t) (x t') _ hxa hxa' M
  have dY := pow_diff (y t) (y t') _ hyb hyb' N
  have hMR : ((M:ℝ) + 1) = 2 * m := by exact_mod_cast hM.symm
  have hNR : ((N:ℝ) + 1) = 2 * n := by exact_mod_cast hN.symm
  rw [hMR] at dX
  rw [hNR] at dY
  have eHa : af m n x y t ^ M * af m n x y t = Hf m n x y t := by
    rw [← pow_succ, ← hM]; exact a_pow h ht
  have eHb : bf m n x y t ^ N * bf m n x y t = Hf m n x y t := by
    rw [← pow_succ, ← hN]; exact b_pow h ht
  have hab : bf m n x y t ≤ af m n x y t := b_le_a h ht
  have haM : af m n x y t ^ M ≤ bf m n x y t ^ N := by
    have : af m n x y t ^ M * bf m n x y t ≤ bf m n x y t ^ N * bf m n x y t := by
      rw [eHb, ← eHa]; exact mul_le_mul_of_nonneg_left hab (by positivity)
    exact le_of_mul_le_mul_right this hb
  have hz2 : Hf m n x y t - Hf m n x y t' ≤ 2 * ((m:ℝ) + n) * bf m n x y t ^ N * ε := by
    have e : Hf m n x y t - Hf m n x y t'
        = (x t ^ (M + 1) - x t' ^ (M + 1)) + (y t ^ (N + 1) - y t' ^ (N + 1)) := by
      unfold Hf; rw [hM, hN]; ring
    rw [e]
    have a1 := le_abs_self (x t ^ (M + 1) - x t' ^ (M + 1))
    have a2 := le_abs_self (y t ^ (N + 1) - y t' ^ (N + 1))
    have a3 : 2 * (m:ℝ) * af m n x y t ^ M * |x t - x t'| ≤ 2 * m * bf m n x y t ^ N * ε :=
      mul_le_mul (mul_le_mul_of_nonneg_left haM (by positivity)) hx.le (abs_nonneg _)
        (by positivity)
    have a4 : 2 * (n:ℝ) * bf m n x y t ^ N * |y t - y t'| ≤ 2 * n * bf m n x y t ^ N * ε :=
      mul_le_mul_of_nonneg_left hy.le (by positivity)
    linarith
  have hbT : bf m n x y T ^ (2 * n * k + 1) ≤ bf m n x y t ^ (2 * n * k + 1) :=
    pow_le_pow_left₀ (b_pos h (ht.trans hT)).le (b_anti h ht hT) _
  have eb : bf m n x y t ^ N * bf m n x y t ^ (2 * n * k + 1)
      = Hf m n x y t * Hf m n x y t ^ k := by
    rw [pow_succ, pow_mul, b_pow h ht, ← eHb]; ring
  have hz3 : Kc m n k * (Hf m n x y t - Hf m n x y t')
      ≤ 2 * ((m:ℝ) + n) * (Hf m n x y t * Hf m n x y t ^ k) := by
    calc Kc m n k * (Hf m n x y t - Hf m n x y t')
        ≤ Kc m n k * (2 * ((m:ℝ) + n) * bf m n x y t ^ N * ε) :=
          mul_le_mul_of_nonneg_left hz2 hK.le
      _ = 2 * ((m:ℝ) + n) * bf m n x y t ^ N * (Kc m n k * ε) := by ring
      _ ≤ 2 * ((m:ℝ) + n) * bf m n x y t ^ N * bf m n x y t ^ (2 * n * k + 1) :=
          mul_le_mul_of_nonneg_left (hε.trans hbT) (by positivity)
      _ = _ := by rw [mul_assoc, eb]
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := h.hk; omega⟩
  have dA := pow_diff (Hf m n x y t) (Hf m n x y t') (Hf m n x y t) (by rw [abs_of_pos hH])
    (by rw [abs_of_pos hH']; exact hHH.le) j
  rw [← hj] at dA
  have hjk : ((j:ℝ) + 1) = k := by exact_mod_cast hj.symm
  rw [abs_of_pos (sub_pos.2 hAA), abs_of_pos (sub_pos.2 hHH), hjk] at dA
  have eHj : Hf m n x y t ^ j * Hf m n x y t = Hf m n x y t ^ k := by rw [← pow_succ, ← hj]
  have h5 : Kc m n k * (Hf m n x y t ^ k - Hf m n x y t' ^ k)
      ≤ 2 * k * ((m:ℝ) + n) * (Hf m n x y t ^ k * Hf m n x y t ^ k) := by
    calc Kc m n k * (Hf m n x y t ^ k - Hf m n x y t' ^ k)
        ≤ Kc m n k * (k * Hf m n x y t ^ j * (Hf m n x y t - Hf m n x y t')) :=
          mul_le_mul_of_nonneg_left dA hK.le
      _ = k * Hf m n x y t ^ j * (Kc m n k * (Hf m n x y t - Hf m n x y t')) := by ring
      _ ≤ k * Hf m n x y t ^ j * (2 * ((m:ℝ) + n) * (Hf m n x y t * Hf m n x y t ^ k)) :=
          mul_le_mul_of_nonneg_left hz3 (by positivity)
      _ = 2 * k * ((m:ℝ) + n) * ((Hf m n x y t ^ j * Hf m n x y t) * Hf m n x y t ^ k) := by ring
      _ = _ := by rw [eHj]
  have h6 : Kc m n k * Hf m n x y t' ^ k ≤ 2 * k * ((m:ℝ) + n) * Hf m n x y t ^ k := by
    have : Hf m n x y t ^ k * (Kc m n k * Hf m n x y t' ^ k)
        ≤ Hf m n x y t ^ k * (2 * k * ((m:ℝ) + n) * Hf m n x y t ^ k) := by
      have := mul_le_mul_of_nonneg_left h1 hK.le
      nlinarith
    exact le_of_mul_le_mul_left this hApos
  have h7 : Hf m n x y t ≤ 2 * Hf m n x y t' := by
    have hA1 : Hf m n x y t ^ k ≤ 1 := pow_le_one₀ hH.le (h.Hle ht)
    have hK4 := Kc_ge h
    have p1 : 4 * ((m:ℝ) + n) * (Hf m n x y t - Hf m n x y t')
        ≤ Kc m n k * (Hf m n x y t - Hf m n x y t') :=
      mul_le_mul_of_nonneg_right hK4 (sub_pos.2 hHH).le
    have p2 : 2 * ((m:ℝ) + n) * (Hf m n x y t * Hf m n x y t ^ k)
        ≤ 2 * ((m:ℝ) + n) * (Hf m n x y t * 1) := by gcongr
    have p3 : ((m:ℝ) + n) * (2 * (Hf m n x y t - Hf m n x y t'))
        ≤ ((m:ℝ) + n) * Hf m n x y t := by linarith
    have := le_of_mul_le_mul_left p3 (by positivity)
    linarith
  have h8 : Hf m n x y t ^ k ≤ 2 ^ k * Hf m n x y t' ^ k := by
    calc Hf m n x y t ^ k ≤ (2 * Hf m n x y t') ^ k := pow_le_pow_left₀ hH.le h7 k
      _ = _ := mul_pow _ _ _
  have h9 : Kc m n k * Hf m n x y t' ^ k
      = 2 * (2 * k * ((m:ℝ) + n) * (2 ^ k * Hf m n x y t' ^ k)) := by unfold Kc; ring
  have h10 : 0 < 2 * k * ((m:ℝ) + n) * (2 ^ k * Hf m n x y t' ^ k) := by positivity
  have h11 := mul_le_mul_of_nonneg_left h8 (show (0:ℝ) ≤ 2 * k * ((m:ℝ) + n) by positivity)
  linarith

end Low2



section Low3
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

lemma shell (h : SS m n k σ x y) {T ε : ℝ} (hε : 0 < ε) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T)
    (hΨ : L1 m n k ≤ Psf m n k σ x y t₂ - Psf m n k σ x y t₁) (I : ℕ)
    (hI : ((I:ℝ) - 1) * ε ≤ c6 m n k * af m n x y T) :
    ∃ pt : Fin I → ℝ, (∀ i, pt i ∈ Icc t₁ t₂) ∧
      ∀ i i', i ≠ i' → ε ≤ |x (pt i) - x (pt i')| := by
  obtain ⟨t₀, e, h10, h0e, he2, hvar⟩ := piece h h1 h12 hΨ
  have haT : af m n x y T ≤ af m n x y t₀ :=
    a_anti h.toSTraj (h1.trans h10) (h0e.trans (he2.trans h2T))
  have hc6 := c6_pos h.toSTraj
  have hvar' : ((I:ℝ) - 1) * ε ≤ |x e - x t₀| :=
    hI.trans ((mul_le_mul_of_nonneg_left haT hc6.le).trans hvar)
  obtain ⟨pt, hpt, hsep⟩ := ivt_pts h0e h.cx.continuousOn hε I hvar'
  exact ⟨pt, fun i => ⟨h10.trans (hpt i).1, (hpt i).2.trans he2⟩, hsep⟩

theorem lower (h : SS m n k σ x y) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
    ENNReal.ofReal (c * ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k)))
      ≤ volume (thickening ε (cur x y '' Ici 0)) := by
  have hS := h.toSTraj
  have hm := hS.mR; have hn := hS.nR; have hk := hS.kR
  have hom := om_pos
  have hc6 := c6_pos hS
  have hc1 := c1_pos hS
  have hLg := Lg_pos hS
  have hL1 := L1_pos hS
  have hK := Kc_pos hS
  have hK1 : 1 ≤ Kc m n k := by
    have := Kc_ge hS
    have : (1:ℝ) ≤ m := by exact_mod_cast hS.hm
    linarith
  have hg0 : 0 < gf m n k x y 0 := inv_pos.2 (pow_pos (hS.Hpos le_rfl) k)
  have hG0 : 0 < 2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k) := by positivity
  have hb0 := b_pos hS (le_refl (0:ℝ))
  refine ⟨c6 m n k * om / (8 * Lg m n k * Kc m n k),
    min (bf m n x y 0 ^ (2 * n * k + 1))
      ((1 / (2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k))) ^ (2 * n * k + 1)) / Kc m n k,
    by positivity, by positivity, ?_⟩
  intro ε hε hεδ
  have hKε : Kc m n k * ε < min (bf m n x y 0 ^ (2 * n * k + 1))
      ((1 / (2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k))) ^ (2 * n * k + 1)) := by
    rw [lt_div_iff₀ hK] at hεδ
    linarith
  obtain ⟨T, hT, hTe⟩ := exT h (mul_pos hK hε) (hKε.le.trans (min_le_left _ _))
  have e_s := eps_s hS hT
  rw [hTe] at e_s
  have haT := a_pos hS hT
  have hbT := b_pos hS hT
  have hbT1 := b_le_one hS hT
  have hbG : bf m n x y T ≤ 1 / (2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k)) := by
    have h1 : bf m n x y T ^ (2 * n * k + 1)
        ≤ (1 / (2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k))) ^ (2 * n * k + 1) := by
      rw [hTe]; exact hKε.le.trans (min_le_right _ _)
    exact (pow_le_pow_iff_left₀ hbT.le (by positivity) (by omega)).1 h1
  have hgT : gf m n k x y T * (Kc m n k * ε) = bf m n x y T := by
    rw [← hTe]; exact g_mul hS hT
  have hgG : 2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k) ≤ gf m n k x y T := by
    have e : Hf m n x y T ^ k = bf m n x y T ^ (2 * n * k) := by rw [pow_mul, b_pow hS hT]
    have h1 : Hf m n x y T ^ k ≤ 1 / (2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k)) := by
      rw [e]
      refine (pow_le_of_le_one hbT.le hbT1 ?_).trans hbG
      have := hS.hn; have := hS.hk
      positivity
    show 2 * (gf m n k x y 0 + 4 * c1 m n k + Lg m n k) ≤ (Hf m n x y T ^ k)⁻¹
    rw [le_inv_comm₀ hG0 (pow_pos (hS.Hpos hT) k)]
    rwa [one_div] at h1
  have hgTpos : 0 < gf m n k x y T := lt_of_lt_of_le hG0 hgG
  have hΨ0T : gf m n k x y T - gf m n k x y 0 - 4 * c1 m n k
      ≤ Psf m n k σ x y T - Psf m n k σ x y 0 := by
    have a1 := abs_le.1 (Ps_sub_g (σ := σ) hS hT)
    have a2 := abs_le.1 (Ps_sub_g (σ := σ) hS (le_refl (0:ℝ)))
    linarith
  have hJ0 : 0 ≤ (Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k :=
    div_nonneg (by linarith) hLg.le
  have hJle : (⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊ : ℝ) * Lg m n k
      ≤ Psf m n k σ x y T - Psf m n k σ x y 0 := by
    have := Nat.floor_le hJ0
    rwa [le_div_iff₀ hLg] at this
  have hJge : gf m n k x y T / (2 * Lg m n k)
      ≤ (⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k)
    rw [div_lt_iff₀ hLg] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hI0 : 0 ≤ c6 m n k * af m n x y T / ε := by positivity
  have hIge : c6 m n k * af m n x y T ≤ ((⌊c6 m n k * af m n x y T / ε⌋₊ + 1 : ℕ) : ℝ) * ε := by
    have := Nat.lt_floor_add_one (c6 m n k * af m n x y T / ε)
    rw [div_lt_iff₀ hε] at this
    push_cast
    linarith
  have hIle : (((⌊c6 m n k * af m n x y T / ε⌋₊ + 1 : ℕ) : ℝ) - 1) * ε
      ≤ c6 m n k * af m n x y T := by
    have := Nat.floor_le hI0
    rw [le_div_iff₀ hε] at this
    push_cast
    linarith
  have hcP : ContinuousOn (Psf m n k σ x y) (Icc 0 T) := (c_Ps hS).mono Icc_subset_Ici_self
  have hsh : ∀ j : Fin ⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊,
      ∃ pt : Fin (⌊c6 m n k * af m n x y T / ε⌋₊ + 1) → ℝ,
        (∀ i, pt i ∈ Icc 0 T ∧ Psf m n k σ x y 0 + ((j:ℕ):ℝ) * Lg m n k ≤ Psf m n k σ x y (pt i)
          ∧ Psf m n k σ x y (pt i) ≤ Psf m n k σ x y 0 + ((j:ℕ):ℝ) * Lg m n k + L1 m n k) ∧
        ∀ i i', i ≠ i' → ε ≤ |x (pt i) - x (pt i')| := by
    intro j
    have hj1 : ((j:ℕ):ℝ) + 1 ≤ (⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊ : ℝ) := by
      exact_mod_cast j.2
    have hj0 : (0:ℝ) ≤ ((j:ℕ):ℝ) * Lg m n k := by positivity
    have hjL : ((j:ℕ):ℝ) * Lg m n k + Lg m n k
        ≤ (⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊ : ℝ) * Lg m n k := by
      have := mul_le_mul_of_nonneg_right hj1 hLg.le
      linarith
    have hL1g : L1 m n k ≤ Lg m n k := by unfold Lg; linarith
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc hT hcP
      (show Psf m n k σ x y 0 + ((j:ℕ):ℝ) * Lg m n k
        ∈ Icc (Psf m n k σ x y 0) (Psf m n k σ x y T) from ⟨by linarith, by linarith⟩)
    obtain ⟨τ', hτ', hτ'e⟩ := intermediate_value_Icc hT hcP
      (show Psf m n k σ x y 0 + ((j:ℕ):ℝ) * Lg m n k + L1 m n k
        ∈ Icc (Psf m n k σ x y 0) (Psf m n k σ x y T) from ⟨by linarith, by linarith⟩)
    have hττ : τ ≤ τ' := by
      by_contra hc
      push Not at hc
      have := Ps_mono (σ := σ) hS hτ'.1 hc.le
      rw [hτe, hτ'e] at this
      linarith
    obtain ⟨pt, hpt, hsep⟩ := shell h hε hτ.1 hττ hτ'.2 (by rw [hτe, hτ'e]; linarith) _ hIle
    refine ⟨pt, fun i => ⟨⟨hτ.1.trans (hpt i).1, (hpt i).2.trans hτ'.2⟩, ?_, ?_⟩, hsep⟩
    · rw [← hτe]; exact Ps_mono hS hτ.1 (hpt i).1
    · rw [← hτ'e]; exact Ps_mono hS (hτ.1.trans (hpt i).1) (hpt i).2
  choose pt hpt hsep using hsh
  have key : ∀ (j j' : Fin ⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊)
      (i i' : Fin (⌊c6 m n k * af m n x y T / ε⌋₊ + 1)), (j:ℕ) < j' →
      ε ≤ dist (cur x y (pt j i)) (cur x y (pt j' i')) := by
    intro j j' i i' hlt
    have hjr : ((j:ℕ):ℝ) + 1 ≤ ((j':ℕ):ℝ) := by exact_mod_cast hlt
    obtain ⟨hm1, _, hu1⟩ := hpt j i
    obtain ⟨hm2, hl2, _⟩ := hpt j' i'
    apply sep hS (T := T) hm1.1 hm1.2 hm2.1 ?_ hTe.ge
    have a1 := abs_le.1 (Ps_sub_g (σ := σ) hS hm1.1)
    have a2 := abs_le.1 (Ps_sub_g (σ := σ) hS hm2.1)
    have := mul_le_mul_of_nonneg_right hjr hLg.le
    unfold Lg at this hl2 hu1
    linarith
  have hpack := pack (ι := Fin ⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊
      × Fin (⌊c6 m n k * af m n x y T / ε⌋₊ + 1))
    (fun q => cur x y (pt q.1 q.2)) (cur x y '' Ici 0) hε
    (fun q => ⟨_, (hpt q.1 q.2).1.1, rfl⟩) (by
      rintro ⟨j, i⟩ ⟨j', i'⟩ hne
      by_cases hjj : j = j'
      · subst hjj
        have hii : i ≠ i' := fun hc => hne (by rw [hc])
        have h1 := hsep j i i' hii
        have h2 := coord_le (cur x y (pt j i)) (cur x y (pt j i')) 0
        simp only [cur0] at h2
        exact h1.trans h2
      · rcases lt_or_gt_of_ne (fun hc => hjj (Fin.ext hc)) with hlt | hlt
        · exact key j j' i i' hlt
        · rw [dist_comm]; exact key j' j i' i hlt)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpack
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs : ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k)) ≤ af m n x y T * bf m n x y T := by
    rw [← e_s]
    exact Real.rpow_le_rpow hε.le (by nlinarith) (by positivity)
  have h1 : gf m n k x y T / (2 * Lg m n k) * (c6 m n k * af m n x y T)
      ≤ (⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊ : ℝ)
        * (((⌊c6 m n k * af m n x y T / ε⌋₊ + 1 : ℕ) : ℝ) * ε) :=
    mul_le_mul hJge hIge (by positivity) (by positivity)
  have h2 : gf m n k x y T * ε = bf m n x y T / Kc m n k := by
    rw [← hgT]; field_simp
  calc c6 m n k * om / (8 * Lg m n k * Kc m n k) * ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k))
      ≤ c6 m n k * om / (8 * Lg m n k * Kc m n k) * (af m n x y T * bf m n x y T) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (gf m n k x y T / (2 * Lg m n k) * (c6 m n k * af m n x y T)) * (ε * (om / 4)) := by
        have e : gf m n k x y T / (2 * Lg m n k) * (c6 m n k * af m n x y T) * (ε * (om / 4))
            = c6 m n k * af m n x y T / (2 * Lg m n k) * (om / 4) * (gf m n k x y T * ε) := by
          ring
        rw [e, h2]
        field_simp
        ring
    _ ≤ ((⌊(Psf m n k σ x y T - Psf m n k σ x y 0) / Lg m n k⌋₊ : ℝ)
        * (((⌊c6 m n k * af m n x y T / ε⌋₊ + 1 : ℕ) : ℝ) * ε)) * (ε * (om / 4)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by push_cast; ring

end Low3



section Fin
variable {m n k : ℕ} {σ : ℝ} {x y : ℝ → ℝ}

lemma eta_pos (hn : 0 < n) (hm : 0 < m) : 0 < eta m n := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < m := by exact_mod_cast hm
  have h3 := kap_pos m n hn
  have h4 : 0 < dl m n := by unfold dl; positivity
  unfold eta
  exact lt_min (by norm_num) (by positivity)

lemma H_pos_gen (h : Traj m n k σ x y) (h0 : 0 < Hf m n x y 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < Hf m n x y t := by
  have hcr : Continuous (rf m n k x y) := by
    have := h.cx; have := h.cy
    unfold rf Hf pf qf; fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcr.continuousOn (s := Icc 0 t))
  have hmono := mono_of_deriv (L := fun s => Hf m n x y s * Real.exp (2 * m * n * C * s))
    (L' := fun s => -(2 * m * n) * rf m n k x y s * Hf m n x y s * Real.exp (2 * m * n * C * s)
      + Hf m n x y s * (Real.exp (2 * m * n * C * s) * (2 * m * n * C))) ht
    (by have := cH h; fun_prop)
    (fun s hs => by
      have hd := (dH h hs.1).mul (((hasDerivAt_id s).const_mul ((2:ℝ) * m * n * C)).exp)
      have hd' : HasDerivAt (fun s => Hf m n x y s * Real.exp (2 * m * n * C * s)) _ s := hd
      exact hd'.congr_deriv (by simp only [id]; ring))
    (fun s hs => ?_)
  · beta_reduce at hmono
    simp only [mul_zero, Real.exp_zero, mul_one] at hmono
    have he := Real.exp_pos (2 * m * n * C * t)
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  · have hr := hC s ⟨hs.1.le, hs.2.le⟩
    rw [Real.norm_eq_abs] at hr
    have hr' : rf m n k x y s ≤ C := (le_abs_self _).trans hr
    have hH := Hf_nonneg h s
    have he := Real.exp_pos (2 * m * n * C * s)
    have e : -(2 * m * n) * rf m n k x y s * Hf m n x y s * Real.exp (2 * m * n * C * s)
        + Hf m n x y s * (Real.exp (2 * m * n * C * s) * (2 * m * n * C))
        = 2 * m * n * (Hf m n x y s * Real.exp (2 * m * n * C * s)) * (C - rf m n k x y s) := by
      ring
    rw [e]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hr')

lemma Traj.shift (h : Traj m n k σ x y) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Traj m n k σ (fun t => x (t₀ + max t 0)) (fun t => y (t₀ + max t 0)) := by
  refine ⟨h.hn, h.hnm, h.hmo, h.hno, h.hk, h.hσ, by have := h.cx; fun_prop,
    by have := h.cy; fun_prop, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := h.dx (t₀ + t) (by linarith)
    have h2 := HasDerivAt.comp_const_add t₀ t h1
    have h3 : (fun s => x (t₀ + max s 0)) =ᶠ[𝓝 t] (fun s => x (t₀ + s)) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [max_eq_left hs.le]
    have h4 := h2.congr_of_eventuallyEq h3
    simp only [max_eq_left ht.le]
    exact h4
  · have h1 := h.dy (t₀ + t) (by linarith)
    have h2 := HasDerivAt.comp_const_add t₀ t h1
    have h3 : (fun s => y (t₀ + max s 0)) =ᶠ[𝓝 t] (fun s => y (t₀ + s)) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [max_eq_left hs.le]
    have h4 := h2.congr_of_eventuallyEq h3
    simp only [max_eq_left ht.le]
    exact h4

lemma arc (h : Traj m n k σ x y) (t₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε → ε < 1 →
    volume (thickening ε (cur x y '' Icc 0 t₀)) ≤ ENNReal.ofReal (C * ε) := by
  have hcx := h.cx; have hcy := h.cy
  have c1 : Continuous (fun t => -σ * n * y t ^ (2 * n - 1)
      - n * x t ^ m * y t ^ (n - 1) * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k) := by fun_prop
  have c2 : Continuous (fun t => σ * m * x t ^ (2 * m - 1)
      - m * x t ^ (m - 1) * y t ^ n * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k) := by fun_prop
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (c1.continuousOn (s := Icc 0 t₀))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (c2.continuousOn (s := Icc 0 t₀))
  have hom := om_pos
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ t₀ → dist (cur x y t) (cur x y s)
      ≤ 2 * (|M1| + |M2| + 1) * t - 2 * (|M1| + |M2| + 1) * s := by
    intro s t hs hst ht
    have hcL : ContinuousOn (fun u => (|M1| + |M2| + 1) * u) (Icc s t) := by fun_prop
    have hdL : ∀ u ∈ Ioo s t, HasDerivAt (fun u => (|M1| + |M2| + 1) * u) (|M1| + |M2| + 1) u :=
      fun u _ => by simpa using (hasDerivAt_id u).const_mul (|M1| + |M2| + 1)
    have hx := lip_of_deriv hst hcx.continuousOn hcL
      (fun u hu => h.dx u (lt_of_le_of_lt hs hu.1)) hdL (fun u hu => by
        have := hM1 u ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩
        rw [Real.norm_eq_abs] at this
        have := le_abs_self M1
        have := abs_nonneg M2
        linarith)
    have hy := lip_of_deriv hst hcy.continuousOn hcL
      (fun u hu => h.dy u (lt_of_le_of_lt hs hu.1)) hdL (fun u hu => by
        have := hM2 u ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩
        rw [Real.norm_eq_abs] at this
        have := le_abs_self M2
        have := abs_nonneg M1
        linarith)
    have := dist_le_coord (cur x y t) (cur x y s)
    simp only [cur0, cur1] at this
    linarith
  refine ⟨4 * om * (2 * (|M1| + |M2| + 1) * |t₀| + 1), by positivity, fun ε hε hε1 => ?_⟩
  refine (cover_clock (cur x y) (fun u => 2 * (|M1| + |M2| + 1) * u) hε (by fun_prop)
    hlip).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ((2 * (|M1| + |M2| + 1) * t₀ - 2 * (|M1| + |M2| + 1) * 0) / ε + 1)
      * ((2 * ε) ^ 2 * om) = 4 * om * (2 * (|M1| + |M2| + 1) * t₀ * ε + ε ^ 2) := by
    field_simp
    ring
  rw [e, mul_assoc (4 * om)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : 2 * (|M1| + |M2| + 1) * t₀ * ε ≤ 2 * (|M1| + |M2| + 1) * |t₀| * ε := by
    have := le_abs_self t₀
    gcongr
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  linarith

lemma dG (hn : 0 < n) (hm : 0 < m) {d τ : ℝ} {t : ℝ}
    (hx : HasDerivAt x (-d * n * y t ^ (2 * n - 1)
      + τ * (n * x t ^ m * y t ^ (n - 1) * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k)) t)
    (hy : HasDerivAt y (d * m * x t ^ (2 * m - 1)
      + τ * (m * x t ^ (m - 1) * y t ^ n * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k)) t) :
    HasDerivAt (fun t => x t ^ (2 * m) + y t ^ (2 * n))
      (2 * m * n * τ * (x t ^ (m - 1) * y t ^ (n - 1) * (x t ^ (2 * m) + y t ^ (2 * n)) ^ k
        * (x t ^ (2 * m) + y t ^ (2 * n)))) t := by
  refine ((hx.pow (2 * m)).add (hy.pow (2 * n))).congr_deriv ?_
  rw [(pw (x t) hm).2.2.1, (pw (y t) hn).2.2.1, (pw (x t) hm).2.1, (pw (y t) hn).2.1,
    (pw (x t) hm).1, (pw (y t) hn).1]
  push_cast
  ring

noncomputable def cx (u : ℝ → Pl) (t : ℝ) : ℝ := u (max t 0) 0
noncomputable def cy (u : ℝ → Pl) (t : ℝ) : ℝ := u (max t 0) 1

lemma coord_deriv {u : ℝ → Pl} {u' : Pl} {t : ℝ} (h : HasDerivAt u u' t) (i : Fin 2) :
    HasDerivAt (fun s => u s i) (u' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp_hasDerivAt t h

lemma gen_deriv {s d : ℝ} {u : ℝ → Pl}
    (hder : ∀ t ∈ Ici (0:ℝ),
      HasDerivWithinAt u (d • OMA.S_arxiv_2109_15167.field m n k s (u t)) (Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cx u) (-d * n * cy u t ^ (2 * n - 1)
      + d * s * (n * cx u t ^ m * cy u t ^ (n - 1) * (cx u t ^ (2 * m) + cy u t ^ (2 * n)) ^ k)) t
    ∧ HasDerivAt (cy u) (d * m * cx u t ^ (2 * m - 1)
      + d * s * (m * cx u t ^ (m - 1) * cy u t ^ n * (cx u t ^ (2 * m) + cy u t ^ (2 * n)) ^ k)) t := by
  have h0 := (hder t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have e : ∀ i : Fin 2, (fun r => u (max r 0) i) =ᶠ[𝓝 t] (fun r => u r i) := fun i => by
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [max_eq_left hr.le]
  have hmax : max t 0 = t := max_eq_left ht.le
  constructor
  · have h1 := (coord_deriv h0 0).congr_of_eventuallyEq (e 0)
    refine h1.congr_deriv ?_
    simp only [cx, cy, hmax, OMA.S_arxiv_2109_15167.field, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · have h1 := (coord_deriv h0 1).congr_of_eventuallyEq (e 1)
    refine h1.congr_deriv ?_
    simp only [cx, cy, hmax, OMA.S_arxiv_2109_15167.field, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

end Fin

theorem final (m n k : ℕ) (hn : 0 < n) (hnm : n ≤ m) (hmo : Odd m) (hno : Odd n) (hk : 0 < k)
    (sign : ℝ) (hs : sign = -1 ∨ sign = 1) (direction : ℝ)
    (hd : direction = -1 ∨ direction = 1) (u : ℝ → Pl) (hu0 : u 0 ≠ 0)
    (hder : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt u
      (direction • OMA.S_arxiv_2109_15167.field m n k sign (u t)) (Ici 0) t)
    (hlim : Tendsto u atTop (nhds 0)) :
    OMA.S_arxiv_2109_15167.MinkowskiNondegenerateAt (OMA.S_arxiv_2109_15167.dimension m n k)
      (u '' Ici 0) := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hdd : direction * direction = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hcu : ContinuousOn u (Ici 0) := fun t ht => (hder t ht).continuousWithinAt
  have hcm : Continuous (fun t : ℝ => u (max t 0)) :=
    hcu.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have cX : Continuous (cx u) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hcm
  have cY : Continuous (cy u) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp hcm
  have hXY := fun (t : ℝ) (ht : 0 < t) => gen_deriv hder ht
  have hG0 : 0 < Hf m n (cx u) (cy u) 0 := by
    show 0 < u (max 0 0) 0 ^ (2 * m) + u (max 0 0) 1 ^ (2 * n)
    rw [max_self]
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ u 0 0 ^ (2 * m) := by rw [pow_mul]; positivity
    have h2 : 0 ≤ u 0 1 ^ (2 * n) := by rw [pow_mul]; positivity
    have z1 : u 0 0 = 0 := (pow_eq_zero_iff (by omega)).1 (by linarith : u 0 0 ^ (2 * m) = 0)
    have z2 : u 0 1 = 0 := (pow_eq_zero_iff (by omega)).1 (by linarith : u 0 1 ^ (2 * n) = 0)
    apply hu0
    ext i
    fin_cases i
    · simpa using z1
    · simpa using z2
  have hlimG : ∀ v : ℝ, 0 < v → ∀ T₀ : ℝ, ∃ t, T₀ ≤ t ∧ 0 ≤ t ∧ Hf m n (cx u) (cy u) t < v := by
    intro v hv T₀
    have hc : Continuous (fun P : Pl => P 0 ^ (2 * m) + P 1 ^ (2 * n)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.pow _).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.pow _)
    have h1 := (hc.tendsto 0).comp hlim
    have h0 : (WithLp.ofLp (0 : Pl) 0) ^ (2 * m) + (WithLp.ofLp (0 : Pl) 1) ^ (2 * n) = (0:ℝ) := by
      simp [hm.ne', hn.ne']
    rw [h0] at h1
    have h2 := (tendsto_order.1 h1).2 v hv
    obtain ⟨t, ht1, ht2⟩ := (h2.and (eventually_ge_atTop (max T₀ 0))).exists
    refine ⟨t, (le_max_left _ _).trans ht2, (le_max_right _ _).trans ht2, ?_⟩
    show u (max t 0) 0 ^ (2 * m) + u (max t 0) 1 ^ (2 * n) < v
    rw [max_eq_left ((le_max_right _ _).trans ht2)]
    exact ht1
  rcases (show direction * sign = 1 ∨ direction * sign = -1 by
    rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num) with hτ | hτ
  · exfalso
    obtain ⟨t, _, ht0, htv⟩ := hlimG (Hf m n (cx u) (cy u) 0) hG0 0
    have hmono := mono_of_deriv (L := Hf m n (cx u) (cy u))
      (L' := fun t => 2 * m * n * 1 * (cx u t ^ (m - 1) * cy u t ^ (n - 1)
        * (cx u t ^ (2 * m) + cy u t ^ (2 * n)) ^ k * (cx u t ^ (2 * m) + cy u t ^ (2 * n)))) ht0
      (by unfold Hf; fun_prop)
      (fun s hs => by
        have := hXY s hs.1
        rw [hτ] at this
        exact dG hn hm this.1 this.2)
      (fun s hs => by
        have := pw_nonneg (cx u s) hmo
        have := pw_nonneg (cy u s) hno
        have : 0 ≤ cx u s ^ (2 * m) := by rw [pow_mul]; positivity
        have : 0 ≤ cy u s ^ (2 * n) := by rw [pow_mul]; positivity
        positivity)
    linarith
  · have hT : Traj m n k direction (cx u) (cy u) :=
      ⟨hn, hnm, hmo, hno, hk, hdd, cX, cY,
        fun t ht => by
          have := (hXY t ht).1
          rw [hτ] at this
          exact this.congr_deriv (by ring),
        fun t ht => by
          have := (hXY t ht).2
          rw [hτ] at this
          exact this.congr_deriv (by ring)⟩
    obtain ⟨t₀, _, ht₀, hη⟩ := hlimG (eta m n) (eta_pos hn hm) 0
    have hTs := hT.shift ht₀
    have eH : ∀ t, 0 ≤ t → Hf m n (fun t => cx u (t₀ + max t 0)) (fun t => cy u (t₀ + max t 0)) t
        = Hf m n (cx u) (cy u) (t₀ + t) := fun t ht => by
      simp only [Hf, max_eq_left ht]
    have hSS : SS m n k direction (fun t => cx u (t₀ + max t 0)) (fun t => cy u (t₀ + max t 0)) :=
      ⟨⟨hTs, by rw [eH 0 le_rfl, add_zero]; exact H_pos_gen hT hG0 ht₀,
        by
          rw [eH 0 le_rfl, add_zero]
          exact hη.le.trans ((min_le_left _ _).trans (by norm_num))⟩,
        by rw [eH 0 le_rfl, add_zero]; exact hη.le,
        fun v hv => by
          obtain ⟨t, h1, h2, h3⟩ := hlimG v hv t₀
          refine ⟨t - t₀, by linarith, ?_⟩
          rw [eH _ (by linarith), add_sub_cancel]
          exact h3⟩
    obtain ⟨C, δ₁, hC, hδ₁, hup⟩ := upper hSS
    obtain ⟨c, δ₂, hc, hδ₂, hlow⟩ := lower hSS
    obtain ⟨C₁, hC₁, harc⟩ := arc hT t₀
    have hcur1 : ∀ t, 0 ≤ t → cur (cx u) (cy u) t = u t := by
      intro t ht
      ext i
      fin_cases i
      · show u (max t 0) 0 = u t 0
        rw [max_eq_left ht]
      · show u (max t 0) 1 = u t 1
        rw [max_eq_left ht]
    have hcur2 : ∀ t, 0 ≤ t →
        cur (fun t => cx u (t₀ + max t 0)) (fun t => cy u (t₀ + max t 0)) t = u (t₀ + t) := by
      intro t ht
      ext i
      fin_cases i
      · show u (max (t₀ + max t 0) 0) 0 = u (t₀ + t) 0
        rw [max_eq_left ht, max_eq_left (by linarith)]
      · show u (max (t₀ + max t 0) 0) 1 = u (t₀ + t) 1
        rw [max_eq_left ht, max_eq_left (by linarith)]
    have hset2 : cur (fun t => cx u (t₀ + max t 0)) (fun t => cy u (t₀ + max t 0)) '' Ici 0
        = u '' Ici t₀ := by
      ext P
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t₀ + t, by have := mem_Ici.1 ht; exact mem_Ici.2 (by linarith), (hcur2 t ht).symm⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t - t₀, mem_Ici.2 (sub_nonneg.2 ht), ?_⟩
        rw [hcur2 _ (sub_nonneg.2 ht), add_sub_cancel]
    have hset1 : cur (cx u) (cy u) '' Icc 0 t₀ = u '' Icc 0 t₀ :=
      image_congr (fun t ht => hcur1 t ht.1)
    have hS : u '' Ici 0 = u '' Icc 0 t₀ ∪ u '' Ici t₀ := by
      rw [← image_union, Icc_union_Ici_eq_Ici ht₀]
    have hs1 : (1 + (n:ℝ) / m) / (1 + 2 * n * k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (n:ℝ) / m ≤ 1 := by
        rw [div_le_one hmR]; exact_mod_cast hnm
      have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h3 : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    refine ⟨c, C₁ + C, min (min δ₁ δ₂) 1, hc, by positivity, by positivity, fun ε hε hεδ => ?_⟩
    have e : 2 - OMA.S_arxiv_2109_15167.dimension m n k
        = (1 + (n:ℝ) / m) / (1 + 2 * n * k) := by
      unfold OMA.S_arxiv_2109_15167.dimension; ring
    rw [e]
    have hε1 : ε < 1 := hεδ.trans_le (min_le_right _ _)
    have hεδ₁ : ε < δ₁ := hεδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hεδ₂ : ε < δ₂ := hεδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    constructor
    · refine (hlow ε hε hεδ₂).trans (measure_mono (thickening_subset_of_subset ε ?_))
      rw [hset2, hS]
      exact subset_union_right
    · rw [hS, thickening_union]
      refine (measure_union_le _ _).trans ?_
      have h1 := harc ε hε hε1
      rw [hset1] at h1
      have h2 := hup ε hε hεδ₁
      rw [hset2] at h2
      have h3 : ε ≤ ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k)) := by
        have := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hs1
        rwa [Real.rpow_one] at this
      have h4 := Real.rpow_nonneg hε.le ((1 + (n:ℝ) / m) / (1 + 2 * n * k))
      calc _ ≤ ENNReal.ofReal (C₁ * ε)
            + ENNReal.ofReal (C * ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k))) := add_le_add h1 h2
        _ = ENNReal.ofReal (C₁ * ε + C * ε ^ ((1 + (n:ℝ) / m) / (1 + 2 * n * k))) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

end OMA.X_arxiv_2109_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_15167.main := by
  intro m n k hn hnm hmo hno hk sign hs direction hd u hu0 hder hlim
  exact OMA.X_arxiv_2109_15167.final m n k hn hnm hmo hno hk sign hs direction hd u hu0 hder hlim
