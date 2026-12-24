import OMAStatements.S_mo_429966
import Mathlib

namespace OMA.P_mo_429966

open Filter Set MeasureTheory
open scoped Topology

/-- distance to the nearest integer -/
noncomputable def phi (t : ℝ) : ℝ := |t - round t|

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := abs_nonneg _

lemma phi_le (t : ℝ) : phi t ≤ 1 / 2 := abs_sub_round t

lemma phi_le_abs (t : ℝ) (z : ℤ) : phi t ≤ |t - z| := round_le t z

lemma phi_lip (s t : ℝ) : |phi s - phi t| ≤ |s - t| := by
  have h1 : phi s ≤ |s - t| + phi t := by
    have := phi_le_abs s (round t)
    unfold phi at *
    rcases abs_cases (s - t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (t - round t) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases abs_cases (s - round t) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> linarith
  have h2 : phi t ≤ |s - t| + phi s := by
    have := phi_le_abs t (round s)
    unfold phi at *
    rcases abs_cases (s - t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (s - round s) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases abs_cases (t - round s) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> linarith
  rw [abs_le]; constructor <;> linarith

lemma phi_add_int (t : ℝ) (z : ℤ) : phi (t + z) = phi t := by
  unfold phi; rw [round_add_intCast]; push_cast; ring_nf

lemma phi_eq (w : ℝ) (z : ℤ) (h : |w - z| ≤ 1 / 2) : phi w = |w - z| := by
  apply le_antisymm (phi_le_abs w z)
  by_cases hz : round w = z
  · unfold phi; rw [hz]
  · have h1 : (1 : ℝ) ≤ |(round w : ℝ) - z| := by
      have : (1 : ℤ) ≤ |round w - z| := Int.one_le_abs (sub_ne_zero.mpr hz)
      exact_mod_cast this
    unfold phi
    rcases abs_cases (w - z) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases (w - round w) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rcases abs_cases ((round w : ℝ) - z) with ⟨e'', _⟩ | ⟨e'', _⟩ <;> linarith

lemma phi_cont : Continuous phi := by
  have : LipschitzWith 1 phi := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    simpa using phi_lip s t
  exact this.continuous

/-- one of two consecutive steps of length 1/16 stays inside a linear piece -/
lemma phi_clean (u : ℝ) :
    |phi (u + 1 / 16) - phi u| = 1 / 16 ∨ |phi (u + 1 / 8) - phi (u + 1 / 16)| = 1 / 16 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round u := ⟨_, rfl⟩
  have hr : |u - k| ≤ 1 / 2 := by rw [hk]; exact abs_sub_round u
  rw [abs_le] at hr
  have hk1 : ((k + 1 : ℤ) : ℝ) = k + 1 := by push_cast; ring
  by_cases c1 : u - k ≤ -(1 / 16)
  · left
    rw [phi_eq (u + 1 / 16) k (by rw [abs_le]; constructor <;> linarith),
      phi_eq u k (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith : u + 1 / 16 - k ≤ 0), abs_of_nonpos (by linarith : u - k ≤ 0)]
    rw [abs_of_nonpos (by linarith)]; ring
  by_cases c2 : u - k < 0
  · right
    rw [phi_eq (u + 1 / 8) k (by rw [abs_le]; constructor <;> linarith),
      phi_eq (u + 1 / 16) k (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith : 0 ≤ u + 1 / 8 - k),
      abs_of_nonneg (by linarith : 0 ≤ u + 1 / 16 - k)]
    rw [abs_of_nonneg (by linarith)]; ring
  by_cases c3 : u - k ≤ 7 / 16
  · left
    rw [phi_eq (u + 1 / 16) k (by rw [abs_le]; constructor <;> linarith),
      phi_eq u k (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith : 0 ≤ u + 1 / 16 - k), abs_of_nonneg (by linarith : 0 ≤ u - k)]
    rw [abs_of_nonneg (by linarith)]; ring
  · right
    rw [phi_eq (u + 1 / 8) (k + 1) (by rw [hk1, abs_le]; constructor <;> linarith),
      phi_eq (u + 1 / 16) (k + 1) (by rw [hk1, abs_le]; constructor <;> linarith), hk1,
      abs_of_nonpos (by linarith : u + 1 / 8 - (k + 1) ≤ 0),
      abs_of_nonpos (by linarith : u + 1 / 16 - (k + 1) ≤ 0)]
    rw [abs_of_nonpos (by linarith)]; ring

/-- the Takagi type function with base 16 and exponent 1/2 -/
noncomputable def F (x : ℝ) : ℝ := ∑' n : ℕ, (1 / 4 : ℝ) ^ n * phi (16 ^ n * x)

lemma geo : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma term_le (x : ℝ) (n : ℕ) : (1 / 4 : ℝ) ^ n * phi (16 ^ n * x) ≤ (1 / 4 : ℝ) ^ n := by
  have h1 := phi_le (16 ^ n * x)
  have h2 : (0 : ℝ) < (1 / 4 : ℝ) ^ n := by positivity
  nlinarith

lemma term_nonneg (x : ℝ) (n : ℕ) : 0 ≤ (1 / 4 : ℝ) ^ n * phi (16 ^ n * x) :=
  mul_nonneg (by positivity) (phi_nonneg _)

lemma summ (x : ℝ) : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n * phi (16 ^ n * x)) :=
  Summable.of_nonneg_of_le (term_nonneg x) (term_le x) geo

lemma F_nonneg (x : ℝ) : 0 ≤ F x := tsum_nonneg (term_nonneg x)

lemma F_le (x : ℝ) : F x ≤ 4 / 3 := by
  have h := tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have h2 : F x ≤ ∑' n : ℕ, (1 / 4 : ℝ) ^ n := (summ x).tsum_le_tsum (term_le x) geo
  rw [h] at h2
  norm_num at h2
  linarith

lemma F_cont : Continuous F := by
  apply continuous_tsum (u := fun n : ℕ => (1 / 4 : ℝ) ^ n)
  · intro n
    exact continuous_const.mul (phi_cont.comp (continuous_const.mul continuous_id))
  · exact geo
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg x n)]
    exact term_le x n

lemma F_eq (x : ℝ) : F x = phi x + (1 / 4) * F (16 * x) := by
  have h := (summ x).tsum_eq_zero_add
  unfold F
  rw [h, ← tsum_mul_left]
  simp only [pow_zero, one_mul]
  congr 1
  apply tsum_congr
  intro n
  have e : (16 : ℝ) ^ (n + 1) * x = 16 ^ n * (16 * x) := by ring
  rw [e]; ring

lemma F_add_one (x : ℝ) : F (x + 1) = F x := by
  unfold F
  apply tsum_congr
  intro n
  have e : (16 : ℝ) ^ n * (x + 1) = 16 ^ n * x + ((16 ^ n : ℤ) : ℝ) := by push_cast; ring
  rw [e, phi_add_int]

/-- the top term controls the increment over one step of length 16^-(m+1) -/
lemma top_term : ∀ (m : ℕ) (x : ℝ),
    |F (x + (1 / 16) ^ (m + 1)) - F x
        - (1 / 4) ^ m * (phi (16 ^ m * x + 1 / 16) - phi (16 ^ m * x))|
      ≤ (1 / 4) ^ (m + 1) / 12 - (1 / 16) ^ (m + 1) / 3 := by
  intro m
  induction m with
  | zero =>
    intro x
    have e : 16 * (x + (1 / 16) ^ (0 + 1)) = 16 * x + 1 := by ring
    rw [F_eq (x + (1 / 16) ^ (0 + 1)), F_eq x, e, F_add_one]
    have e2 : x + (1 / 16 : ℝ) ^ (0 + 1) = x + 1 / 16 := by ring
    rw [e2]
    have e3 : phi (x + 1 / 16) + 1 / 4 * F (16 * x) - (phi x + 1 / 4 * F (16 * x))
        - (1 / 4) ^ 0 * (phi (16 ^ 0 * x + 1 / 16) - phi (16 ^ 0 * x)) = 0 := by
      simp
    rw [e3]; norm_num
  | succ m ih =>
    intro x
    have e : 16 * (x + (1 / 16) ^ (m + 1 + 1)) = 16 * x + (1 / 16) ^ (m + 1) := by ring
    have e2 : (16 : ℝ) ^ (m + 1) * x = 16 ^ m * (16 * x) := by ring
    have hi := ih (16 * x)
    have hl : |phi (x + (1 / 16) ^ (m + 1 + 1)) - phi x| ≤ (1 / 16) ^ (m + 1 + 1) := by
      have h0 := phi_lip (x + (1 / 16) ^ (m + 1 + 1)) x
      rwa [add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < (1 / 16) ^ (m + 1 + 1))] at h0
    rw [F_eq (x + (1 / 16) ^ (m + 1 + 1)), F_eq x, e, e2]
    have p1 : (1 / 16 : ℝ) ^ (m + 1 + 1) = (1 / 16) ^ (m + 1) / 16 := by ring
    have p2 : (1 / 4 : ℝ) ^ (m + 1 + 1) = (1 / 4) ^ (m + 1) / 4 := by ring
    have p3 : (1 / 4 : ℝ) ^ (m + 1) * (phi (16 ^ m * (16 * x) + 1 / 16) - phi (16 ^ m * (16 * x)))
        = (1 / 4) * ((1 / 4 : ℝ) ^ m * (phi (16 ^ m * (16 * x) + 1 / 16)
          - phi (16 ^ m * (16 * x)))) := by ring
    rw [p3, p2]
    rw [p1] at hl ⊢
    rw [abs_le] at hi hl ⊢
    constructor <;> linarith [hi.1, hi.2, hl.1, hl.2]

lemma pow_cancel (m : ℕ) : (16 : ℝ) ^ m * (1 / 16) ^ (m + 1) = 1 / 16 := by
  rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

/-- a large increment at every scale, to the right -/
lemma low (x : ℝ) (m : ℕ) :
    ∃ h : ℝ, (h = (1 / 16) ^ (m + 1) ∨ h = 2 * (1 / 16) ^ (m + 1)) ∧
      (1 / 4) ^ (m + 1) / 12 ≤ |F (x + h) - F x| := by
  have q : (0 : ℝ) < (1 / 16 : ℝ) ^ (m + 1) := by positivity
  have p2 : (1 / 4 : ℝ) ^ (m + 1) = (1 / 4) ^ m / 4 := by ring
  rcases phi_clean (16 ^ m * x) with hc | hc
  · refine ⟨(1 / 16) ^ (m + 1), Or.inl rfl, ?_⟩
    have ht := top_term m x
    have hA : |(1 / 4 : ℝ) ^ m * (phi (16 ^ m * x + 1 / 16) - phi (16 ^ m * x))|
        = (1 / 4) ^ m / 16 := by
      rw [abs_mul, hc, abs_of_pos (by positivity)]; ring
    rcases abs_cases ((1 / 4 : ℝ) ^ m * (phi (16 ^ m * x + 1 / 16) - phi (16 ^ m * x)))
      with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
    rcases abs_cases (F (x + (1 / 16) ^ (m + 1)) - F x) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
    rw [abs_le] at ht <;> linarith [ht.1, ht.2]
  · have ht := top_term m (x + (1 / 16) ^ (m + 1))
    have e1 : (16 : ℝ) ^ m * (x + (1 / 16) ^ (m + 1)) = 16 ^ m * x + 1 / 16 := by
      rw [mul_add, pow_cancel]
    have e2 : (16 : ℝ) ^ m * x + 1 / 16 + 1 / 16 = 16 ^ m * x + 1 / 8 := by ring
    have e3 : x + (1 / 16 : ℝ) ^ (m + 1) + (1 / 16) ^ (m + 1) = x + 2 * (1 / 16) ^ (m + 1) := by
      ring
    rw [e1, e2, e3] at ht
    have hA : |(1 / 4 : ℝ) ^ m * (phi (16 ^ m * x + 1 / 8) - phi (16 ^ m * x + 1 / 16))|
        = (1 / 4) ^ m / 16 := by
      rw [abs_mul, hc, abs_of_pos (by positivity)]; ring
    have key : (1 / 4 : ℝ) ^ (m + 1) / 6
        ≤ |F (x + 2 * (1 / 16) ^ (m + 1)) - F (x + (1 / 16) ^ (m + 1))| := by
      rcases abs_cases ((1 / 4 : ℝ) ^ m * (phi (16 ^ m * x + 1 / 8) - phi (16 ^ m * x + 1 / 16)))
        with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases (F (x + 2 * (1 / 16) ^ (m + 1)) - F (x + (1 / 16) ^ (m + 1)))
        with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
      rw [abs_le] at ht <;> linarith [ht.1, ht.2]
    by_cases hb : (1 / 4 : ℝ) ^ (m + 1) / 12 ≤ |F (x + (1 / 16) ^ (m + 1)) - F x|
    · exact ⟨_, Or.inl rfl, hb⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      push_neg at hb
      rcases abs_cases (F (x + 2 * (1 / 16) ^ (m + 1)) - F (x + (1 / 16) ^ (m + 1)))
        with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases (F (x + (1 / 16) ^ (m + 1)) - F x) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
      rcases abs_cases (F (x + 2 * (1 / 16) ^ (m + 1)) - F x) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
      linarith

lemma sq_quarter (m : ℕ) : ((1 / 4 : ℝ) ^ m) ^ 2 = (1 / 16) ^ m := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- the form of the lower bound used below -/
lemma H2F (x : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ h, 0 < h ∧ h < ε ∧ (1 / 24) * Real.sqrt h ≤ |F (x + h) - F x| := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := ε / 2) (y := (1 / 16 : ℝ)) (by positivity)
    (by norm_num)
  have q : (0 : ℝ) < (1 / 16 : ℝ) ^ (m + 1) := by positivity
  have q' : (1 / 16 : ℝ) ^ (m + 1) = (1 / 16) ^ m / 16 := by ring
  have q4 : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h, hh, hl⟩ := low x m
  have hpos : 0 < h := by rcases hh with rfl | rfl <;> positivity
  have hle : h ≤ 2 * (1 / 16) ^ (m + 1) := by rcases hh with rfl | rfl <;> linarith
  refine ⟨h, hpos, by linarith, ?_⟩
  have hs : Real.sqrt h ≤ 2 * (1 / 4) ^ (m + 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := sq_quarter (m + 1)
    nlinarith
  linarith

lemma hold_k : ∀ (k : ℕ) (x y : ℝ), (1 / 16) ^ k ≤ |x - y| →
    |F x - F y| ≤ (4 - (4 / 3) * (1 / 4) ^ k) * Real.sqrt |x - y| := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp only [pow_zero] at h ⊢
    have h1 : (1 : ℝ) ≤ Real.sqrt |x - y| := by
      have h0 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_one] at h0
    have := F_le x; have := F_le y; have := F_nonneg x; have := F_nonneg y
    have h2 : |F x - F y| ≤ 4 / 3 := by rw [abs_le]; constructor <;> linarith
    linarith
  | succ k ih =>
    intro x y h
    have hs0 : 0 ≤ Real.sqrt |x - y| := Real.sqrt_nonneg _
    have pk : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have p2 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4) ^ k / 4 := by ring
    have p1 : (1 / 16 : ℝ) ^ (k + 1) = (1 / 16) ^ k / 16 := by ring
    by_cases hc : (1 / 16 : ℝ) ^ k ≤ |x - y|
    · have := ih x y hc
      nlinarith
    · push_neg at hc
      have e16 : |16 * x - 16 * y| = 16 * |x - y| := by
        rw [← mul_sub, abs_mul]; norm_num
      have hi := ih (16 * x) (16 * y) (by rw [e16]; linarith)
      have es : Real.sqrt |16 * x - 16 * y| = 4 * Real.sqrt |x - y| := by
        rw [e16, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [this]
      rw [es] at hi
      have hl := phi_lip x y
      have hsq : Real.sqrt |x - y| * Real.sqrt |x - y| = |x - y| :=
        Real.mul_self_sqrt (abs_nonneg _)
      have hsle : Real.sqrt |x - y| ≤ (1 / 4) ^ k := by
        rw [Real.sqrt_le_iff]
        exact ⟨pk.le, by rw [sq_quarter]; exact hc.le⟩
      have hphi : |phi x - phi y| ≤ (1 / 4) ^ k * Real.sqrt |x - y| := by nlinarith
      rw [F_eq x, F_eq y, p2]
      rw [abs_le] at hi hphi ⊢
      constructor <;> nlinarith [hi.1, hi.2, hphi.1, hphi.2]

lemma hold (x y : ℝ) : |F x - F y| ≤ 4 * Real.sqrt |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := |x - y|) (y := (1 / 16 : ℝ)) hp (by norm_num)
    have := hold_k k x y hk.le
    have pk : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have hs0 : 0 ≤ Real.sqrt |x - y| := Real.sqrt_nonneg _
    nlinarith

/-- points of strict increase with radius d -/
def Inc (G : ℝ → ℝ) (d : ℝ) : Set ℝ :=
  {x | ∀ y, (x - d < y → y < x → G y < G x) ∧ (x < y → y < x + d → G x < G y)}

/-- strict local minima with radius d -/
def Ext (G : ℝ → ℝ) (d : ℝ) : Set ℝ :=
  {x | ∀ y, y ≠ x → |y - x| < d → G x < G y}

lemma null_of_windows (E : Set ℝ) (d : ℝ) (hd : 0 < d)
    (h : ∀ p, volume (E ∩ Icc p (p + d / 2)) = 0) : volume E = 0 := by
  have sub : E ⊆ ⋃ n : ℤ, E ∩ Icc ((n : ℝ) * (d / 2)) ((n : ℝ) * (d / 2) + d / 2) := by
    intro x hx
    rw [mem_iUnion]
    refine ⟨⌊x / (d / 2)⌋, hx, ?_, ?_⟩
    · have := Int.floor_le (x / (d / 2))
      rw [le_div_iff₀ (by positivity)] at this
      exact this
    · have := Int.lt_floor_add_one (x / (d / 2))
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
  exact measure_mono_null sub (measure_iUnion_null (fun n => h _))

lemma null_window (G : ℝ → ℝ) (M c : ℝ) (hc : 0 < c) (hM : ∀ x, G x ≤ M) (hm : ∀ x, -M ≤ G x)
    (H2 : ∀ x, ∀ ε > 0, ∃ h, 0 < h ∧ h < ε ∧ c * Real.sqrt h ≤ |G (x + h) - G x|)
    (d : ℝ) (hd : 0 < d) (p : ℝ) :
    volume (Inc G d ∩ Icc p (p + d / 2)) = 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = Inc G d ∩ Icc p (p + d / 2) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => sInf (insert M (G '' (S ∩ Ici t))) := ⟨_, rfl⟩
  have bdd : ∀ t, BddBelow (insert M (G '' (S ∩ Ici t))) := by
    intro t
    refine ⟨-M, ?_⟩
    rintro v (rfl | ⟨x', -, rfl⟩)
    · have := hm 0; have := hM 0; linarith
    · exact hm x'
  have gmono : Monotone g := by
    intro t1 t2 h12
    rw [hg]
    apply csInf_le_csInf (bdd t1) (Set.insert_nonempty _ _)
    apply Set.insert_subset_insert
    apply Set.image_mono
    exact Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.mpr h12)
  have gS : ∀ x ∈ S, g x = G x := by
    intro x hx
    have hx0 := hx
    rw [hS] at hx
    rw [hg]
    apply le_antisymm
    · exact csInf_le (bdd x) (Set.mem_insert_of_mem _ ⟨x, ⟨hx0, Set.mem_Ici.mpr le_rfl⟩, rfl⟩)
    · apply le_csInf (Set.insert_nonempty _ _)
      rintro v (rfl | ⟨x', ⟨hx'S, hx'⟩, rfl⟩)
      · exact hM x
      · rw [hS] at hx'S
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hx') with h | h
        · rw [h]
        · have := hx'S.2.2
          have := hx.2.1
          exact le_of_lt ((hx.1 x').2 h (by linarith))
  have gup : ∀ x ∈ S, ∀ h > 0, G (x + h) ≤ g (x + h) := by
    intro x hx h hh
    rw [hS] at hx
    rw [hg]
    apply le_csInf (Set.insert_nonempty _ _)
    rintro v (rfl | ⟨x', ⟨hx'S, hx'⟩, rfl⟩)
    · exact hM _
    · rw [hS] at hx'S
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx') with h1 | h1
      · rw [h1]
      · have := hx'S.2.2
        have := hx.2.1
        exact le_of_lt ((hx'S.1 (x + h)).1 (by linarith) h1)
  have sub : S ⊆ {x | ¬ DifferentiableAt ℝ g x} := by
    intro x hx hdiff
    obtain ⟨K, hK⟩ := hdiff.isBigO_sub.bound
    rw [Metric.eventually_nhds_iff] at hK
    obtain ⟨e, he, hK⟩ := hK
    have hKp : 0 < |K| + 1 := by positivity
    obtain ⟨h, hh0, hhlt, hhc⟩ := H2 x (min (min e d) ((c / (|K| + 1)) ^ 2))
      (lt_min (lt_min he hd) (by positivity))
    have h1 : h < e := lt_of_lt_of_le hhlt (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : h < d := lt_of_lt_of_le hhlt (le_trans (min_le_left _ _) (min_le_right _ _))
    have h3 : h < (c / (|K| + 1)) ^ 2 := lt_of_lt_of_le hhlt (min_le_right _ _)
    have hb := hK (y := x + h) (by rw [Real.dist_eq]; simpa [abs_of_pos hh0] using h1)
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hb
    rw [gS x hx, abs_of_pos hh0] at hb
    have hx' := hx
    rw [hS] at hx'
    have hGpos : G x < G (x + h) := (hx'.1 (x + h)).2 (by linarith) (by linarith)
    have hle : G (x + h) ≤ g (x + h) := gup x hx h hh0
    rw [abs_of_pos (by linarith)] at hhc
    rw [abs_of_nonneg (by linarith)] at hb
    have hKK : K ≤ |K| := le_abs_self K
    have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
    have hs2 : Real.sqrt h < c / (|K| + 1) := by
      rw [Real.sqrt_lt' (by positivity)]; exact h3
    have hs3 : (|K| + 1) * Real.sqrt h < c := by
      rw [lt_div_iff₀ hKp] at hs2; linarith
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    have hfin : c * Real.sqrt h ≤ (|K| + 1) * h := by nlinarith
    rw [← hsq] at hfin
    nlinarith
  have hae := gmono.ae_differentiableAt
  rw [ae_iff] at hae
  exact measure_mono_null sub hae

lemma null_Inc (G : ℝ → ℝ) (M c : ℝ) (hc : 0 < c) (hM : ∀ x, G x ≤ M) (hm : ∀ x, -M ≤ G x)
    (H2 : ∀ x, ∀ ε > 0, ∃ h, 0 < h ∧ h < ε ∧ c * Real.sqrt h ≤ |G (x + h) - G x|)
    (d : ℝ) (hd : 0 < d) : volume (Inc G d) = 0 :=
  null_of_windows _ d hd (null_window G M c hc hM hm H2 d hd)

lemma null_Ext (G : ℝ → ℝ) (d : ℝ) (hd : 0 < d) : volume (Ext G d) = 0 := by
  apply null_of_windows _ d hd
  intro p
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  by_contra hne
  have h1 : |y - x| < d := by
    rw [abs_lt]; constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  have h2 : |x - y| < d := by rw [abs_sub_comm]; exact h1
  have a := hx.1 y (Ne.symm hne) h1
  have b := hy.1 x hne h2
  linarith

lemma side (G : ℝ → ℝ) (hG : Continuous G) (a b v : ℝ)
    (hne : ∀ y ∈ Ioo a b, G y ≠ v) :
    (∀ y ∈ Ioo a b, v < G y) ∨ (∀ y ∈ Ioo a b, G y < v) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨y1, hy1, h1⟩, ⟨y2, hy2, h2⟩⟩ := hcon
  have h1' : G y1 < v := lt_of_le_of_ne h1 (hne y1 hy1)
  have h2' : v < G y2 := lt_of_le_of_ne h2 (Ne.symm (hne y2 hy2))
  have hv : v ∈ uIcc (G y1) (G y2) := by
    rw [Set.mem_uIcc]; left; exact ⟨h1'.le, h2'.le⟩
  obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (hG.continuousOn) hv
  exact hne y (Set.ordConnected_Ioo.uIcc_subset hy1 hy2 hy) hyv

lemma cover (G : ℝ → ℝ) (hG : Continuous G) (x d : ℝ)
    (hne : ∀ y, y ≠ x → |y - x| < d → G y ≠ G x) :
    x ∈ Inc G d ∪ Inc (-G) d ∪ Ext G d ∪ Ext (-G) d := by
  have hR := side G hG x (x + d) (G x) (by
    intro y hy
    exact hne y (ne_of_gt hy.1) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]))
  have hL := side G hG (x - d) x (G x) (by
    intro y hy
    exact hne y (ne_of_lt hy.2) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]))
  rcases hR with hR | hR <;> rcases hL with hL | hL
  · -- minimum
    left; right
    intro y hy hyd
    rw [abs_lt] at hyd
    rcases lt_or_gt_of_ne hy with h | h
    · exact hL y ⟨by linarith, h⟩
    · exact hR y ⟨h, by linarith⟩
  · left; left; left
    intro y
    exact ⟨fun h1 h2 => hL y ⟨h1, h2⟩, fun h1 h2 => hR y ⟨h1, h2⟩⟩
  · left; left; right
    intro y
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · have := hL y ⟨h1, h2⟩
      simp only [Pi.neg_apply]; linarith
    · have := hR y ⟨h1, h2⟩
      simp only [Pi.neg_apply]; linarith
  · right
    intro y hy hyd
    rw [abs_lt] at hyd
    simp only [Pi.neg_apply]
    rcases lt_or_gt_of_ne hy with h | h
    · have := hL y ⟨by linarith, h⟩; linarith
    · have := hR y ⟨h, by linarith⟩; linarith

/-- the set of points where F does not return to its value nearby -/
def B : Set ℝ := {x | ∃ d > 0, ∀ y, y ≠ x → |y - x| < d → F y ≠ F x}

lemma null_B : volume B = 0 := by
  have hI := null_Inc F (4 / 3) (1 / 24) (by norm_num) F_le
    (fun x => by have := F_nonneg x; linarith) (fun x ε hε => H2F x ε hε)
  have hI' := null_Inc (-F) (4 / 3) (1 / 24) (by norm_num)
    (fun x => by have := F_nonneg x; simp only [Pi.neg_apply]; linarith)
    (fun x => by have := F_le x; simp only [Pi.neg_apply]; linarith)
    (fun x ε hε => by
      obtain ⟨h, a, b, c⟩ := H2F x ε hε
      refine ⟨h, a, b, ?_⟩
      simp only [Pi.neg_apply]
      have e : -F (x + h) - -F x = -(F (x + h) - F x) := by ring
      rw [e, abs_neg]; exact c)
  have sub : B ⊆ ⋃ n : ℕ, (Inc F (1 / ((n : ℝ) + 1)) ∪ Inc (-F) (1 / ((n : ℝ) + 1))
      ∪ Ext F (1 / ((n : ℝ) + 1)) ∪ Ext (-F) (1 / ((n : ℝ) + 1))) := by
    rintro x ⟨d, hd, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    rw [mem_iUnion]
    exact ⟨n, cover F F_cont x _ (fun y hy hyd => hx y hy (lt_trans hyd hn))⟩
  apply measure_mono_null sub
  apply measure_iUnion_null
  intro n
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [measure_union_null_iff]
  exact ⟨⟨⟨hI _ hp, hI' _ hp⟩, null_Ext _ _ hp⟩, null_Ext _ _ hp⟩

/-- the function into the one dimensional Euclidean space -/
noncomputable def f (x : ℝ) : EuclideanSpace ℝ (Fin 1) := !₂[F x]

lemma qeq (x y : ℝ) :
    OMA.S_mo_429966.quotient (1 / 2) f x y = |F x - F y| / Real.sqrt |x - y| := by
  unfold OMA.S_mo_429966.quotient f
  rw [Real.sqrt_eq_rpow]
  congr 1
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

lemma q_nonneg (x y : ℝ) : 0 ≤ OMA.S_mo_429966.quotient (1 / 2) f x y := by
  rw [qeq]; exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

lemma q_le (x y : ℝ) : OMA.S_mo_429966.quotient (1 / 2) f x y ≤ 4 := by
  rw [qeq]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hp : 0 < Real.sqrt |x - y| := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hxy))
    rw [div_le_iff₀ hp]
    exact hold x y

lemma freq (x : ℝ) (p : ℝ → Prop) (h : ∀ d > 0, ∃ y, y ≠ x ∧ |y - x| < d ∧ p y) :
    ∃ᶠ y in 𝓝[≠] x, p y := by
  intro hev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨e, he, hev⟩ := hev
  obtain ⟨y, hy, hyd, hp⟩ := h e he
  exact hev (by rwa [Real.dist_eq]) hy hp

end OMA.P_mo_429966

open OMA.P_mo_429966 in
theorem OMA.solution : type_of% @OMA.S_mo_429966.main := by
  refine ⟨1, 1 / 2, f, le_rfl, by norm_num, by norm_num, ⟨4, fun x y _ => q_le x y⟩, ?_⟩
  have sub : Bᶜ ⊆ {x : ℝ | Filter.liminf (OMA.S_mo_429966.quotient (1 / 2) f x) (nhdsWithin x {x}ᶜ)
      < Filter.limsup (OMA.S_mo_429966.quotient (1 / 2) f x) (nhdsWithin x {x}ᶜ)} := by
    intro x hx
    have hx' : ∀ d > 0, ∃ y, y ≠ x ∧ |y - x| < d ∧ F y = F x := by
      intro d hd
      by_contra hcon
      apply hx
      refine ⟨d, hd, fun y hy hyd hF => hcon ⟨y, hy, hyd, hF⟩⟩
    have hlo : Filter.liminf (OMA.S_mo_429966.quotient (1 / 2) f x) (nhdsWithin x {x}ᶜ) ≤ 0 := by
      apply Filter.liminf_le_of_frequently_le
      · apply freq
        intro d hd
        obtain ⟨y, hy, hyd, hF⟩ := hx' d hd
        refine ⟨y, hy, hyd, ?_⟩
        rw [qeq, hF]; simp
      · exact Filter.isBoundedUnder_of ⟨0, fun y => q_nonneg x y⟩
    have hhi : (1 / 24 : ℝ)
        ≤ Filter.limsup (OMA.S_mo_429966.quotient (1 / 2) f x) (nhdsWithin x {x}ᶜ) := by
      apply Filter.le_limsup_of_frequently_le
      · apply freq
        intro d hd
        obtain ⟨h, h0, hlt, hb⟩ := H2F x d hd
        refine ⟨x + h, by linarith, by simpa [abs_of_pos h0] using hlt, ?_⟩
        rw [qeq]
        have e : |x - (x + h)| = h := by
          rw [sub_add_cancel_left, abs_neg, abs_of_pos h0]
        rw [e, le_div_iff₀ (Real.sqrt_pos.mpr h0), abs_sub_comm]
        exact hb
      · exact Filter.isBoundedUnder_of ⟨4, fun y => q_le x y⟩
    exact lt_of_le_of_lt hlo (lt_of_lt_of_le (by norm_num) hhi)
  by_contra h0
  have h1 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have h2 : MeasureTheory.volume (Set.univ : Set ℝ) = 0 := by
    apply MeasureTheory.measure_mono_null (t := B ∪ Bᶜ) (by rw [Set.union_compl_self])
    exact MeasureTheory.measure_union_null null_B (MeasureTheory.measure_mono_null sub h1)
  rw [Real.volume_univ] at h2
  exact ENNReal.top_ne_zero h2
