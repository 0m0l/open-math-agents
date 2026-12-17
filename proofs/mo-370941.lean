import OMAStatements.S_mo_370941

noncomputable section
namespace Discr
open Finset Real intervalIntegral OMA.S_mo_370941

def freq (j : ℕ) : ℝ := (↑j + 1) * (2 * π)

def ker (n : ℕ) (t : ℝ) : ℝ :=
  n + 2 * ∑ i ∈ range n, ∑ j ∈ range i, cos (freq j * t)

lemma ker_cont (n : ℕ) : Continuous (ker n) := by
  unfold ker
  fun_prop

lemma ker_succ (n : ℕ) (t : ℝ) :
    ker (n+1) t = ker n t + 1 + 2 * ∑ j ∈ range n, cos (freq j * t) := by
  unfold ker
  rw [sum_range_succ]
  push_cast
  ring

lemma ker_pos (n : ℕ) (t : ℝ) : 0 ≤ ker n t := by
  let z := Complex.exp (↑(2 * π * t) * Complex.I)
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    unfold z
    rw [Complex.norm_exp_ofReal_mul_I, one_pow]
  have h : ker n t = Complex.normSq (∑ j ∈ range n, z ^ j) := by
    induction n with
    | zero => simp [ker]
    | succ n ih =>
      rw [ker_succ, ih, sum_range_succ']
      simp_rw [pow_succ' z]
      rw [← mul_sum, pow_zero, Complex.normSq_add,
        map_mul, hz, one_mul, Complex.normSq_one, map_one, mul_one, mul_sum _ _ z, Complex.re_sum]
      congr 2
      apply sum_congr rfl
      intro j _
      rw [← pow_succ', show z ^ (j+1) =
          Complex.exp (↑(freq j * t) * Complex.I) by
            unfold z freq
            rw [← Complex.exp_nat_mul]
            push_cast
            ring_nf, Complex.exp_ofReal_mul_I_re]
  rw [h]
  exact Complex.normSq_nonneg _

lemma cos_lower (j : ℕ) (t : ℝ) :
    1 - 20 * ((j : ℝ) + 1)^2 * t^2 ≤ cos (freq j * t) := by
  apply le_trans _ one_sub_sq_div_two_le_cos
  have hp : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  unfold freq
  linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ ((j : ℝ) + 1)^2 * t^2 by positivity)]

lemma cos_sum_lower (n : ℕ) (t : ℝ) :
    (n : ℝ) - 10/3 * n * (n+1) * (2*n+1) * t^2 ≤
      ∑ j ∈ range n, cos (freq j * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith only [ih, cos_lower n t]

lemma ker_lower (n : ℕ) (t : ℝ) :
    (n : ℝ)^2 - 4 * n^4 * t^2 ≤ ker n t := by
  induction n with
  | zero => simp [ker]
  | succ n ih =>
    rw [ker_succ]
    push_cast
    linarith only [ih, cos_sum_lower n t, sq_nonneg t,
      show 0 ≤ (n:ℝ)^3 * t^2 by positivity,
      show 0 ≤ (n:ℝ)^2 * t^2 by positivity,
      show 0 ≤ (n:ℝ) * t^2 by positivity]

lemma freq_pos (j : ℕ) : 0 < freq j := by unfold freq; positivity

lemma cos_int (j : ℕ) (a : ℝ) :
    (∫ t in a..a+1, cos (freq j * t)) = 0 := by
  have h := (freq_pos j).ne'
  have der (x : ℝ) : HasDerivAt (fun t => sin (freq j * t) / freq j)
      (cos (freq j * x)) x := by
    simpa [h] using (((hasDerivAt_id' x).const_mul (freq j)).sin.div_const (freq j))
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => der x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [mul_add, mul_one, show freq j = ↑(j+1 : ℕ) * (2 * π) by simp [freq],
    sin_add_nat_mul_two_pi, sub_self]

lemma ker_int (n : ℕ) (a : ℝ) : (∫ t in a..a+1, ker n t) = n := by
  induction n with
  | zero => simp [ker]
  | succ n ih =>
    simp_rw [ker_succ n]
    rw [integral_add, integral_add, ih, integral_const_mul, integral_finsetSum]
    · simp [cos_int]
    · intros; exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact (ker_cont n).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · exact ((ker_cont n).add continuous_const).intervalIntegrable _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma ker_core {n : ℕ} (hn : 0 < n) (r : ℝ) (hr : r = 1 / (2 * n)) :
    2 / 3 * (n : ℝ) ≤ ∫ t in -r..r, ker n t := by
  have h : 0 < (n:ℝ) := by positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have der (x : ℝ) : HasDerivAt
      (fun t : ℝ => (n:ℝ)^2 * t - 4 * n^4 * (t^3 / 3))
      ((n:ℝ)^2 - 4 * n^4 * x^2) x := by
    convert! (((hasDerivAt_id' x).const_mul ((n:ℝ)^2)).sub
      ((((hasDerivAt_id' x).pow 3).div_const 3).const_mul (4 * (n:ℝ)^4))) using 1
    norm_num
  refine le_trans ?_ (integral_mono_on (by linarith : -r ≤ r)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ((ker_cont n).intervalIntegrable _ _)
    (fun t _ => ker_lower n t))
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hr]
  field_simp
  linarith

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

lemma smooth_upper (g : ℝ → ℝ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (a D : ℝ) (hg : IntervalIntegrable g volume a (a+1))
    (hD : (∫ t in a..a+1, g t) = D)
    (hc : ∀ j, (∫ t in a..a+1, g t * cos (freq j * t)) ≤ 2 * w j)
    (n : ℕ) :
    (∫ t in a..a+1, g t * ker n t) ≤ n * (D + 4 * ∑ j ∈ range n, w j) := by
  induction n with
  | zero => simp [ker]
  | succ n ih =>
    have h (t : ℝ) : g t * ker (n+1) t = g t * ker n t + g t +
        2 * ∑ j ∈ range n, g t * cos (freq j * t) := by
      rw [ker_succ, ← mul_sum]
      ring
    have hint (j : ℕ) : IntervalIntegrable (fun t => g t * cos (freq j * t)) volume a (a+1) :=
      hg.mul_continuousOn (by fun_prop)
    have hi := hg.mul_continuousOn (ker_cont n).continuousOn
    have hs : IntervalIntegrable (fun t => ∑ j ∈ range n, g t * cos (freq j * t))
        volume a (a+1) := by
      convert! IntervalIntegrable.sum (range n) (fun j _ => hint j) using 1
      ext t
      rw [Finset.sum_apply]
    simp_rw [h]
    rw [integral_add (hi.add hg) (hs.const_mul _), integral_add hi hg, hD,
      integral_const_mul, integral_finsetSum (fun j _ => hint j)]
    have hle := sum_le_sum (s := range n) (fun j _ => hc j)
    rw [← mul_sum] at hle
    rw [sum_range_succ w]
    push_cast
    linarith only [ih, hle, hw n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hw n)]

lemma smooth_lower (g : ℝ → ℝ) (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hpos : ∀ t, 0 ≤ g t) {n : ℕ} (hn : 0 < n)
    (r : ℝ) (hr : r = 1 / (2 * n)) (L : ℝ)
    (hl : ∀ t ∈ Set.Icc (-r) r, L ≤ g t) :
    L * (2 / 3 * n) ≤ ∫ t in -r..-r+1, g t * ker n t := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ -r+1 := by
    have : r ≤ 1/2 := by rw [hr]; gcongr; linarith
    linarith
  have hi (a b : ℝ) := (hg a b).mul_continuousOn (ker_cont n).continuousOn
  have hn0 (t : ℝ) := mul_nonneg (hpos t) (ker_pos n t)
  rcases le_total L 0 with hL | hL
  · exact (mul_nonpos_of_nonpos_of_nonneg hL (by positivity)).trans
      (integral_nonneg_of_forall (by linarith) hn0)
  calc
    _ ≤ L * (∫ t in -r..r, ker n t) := mul_le_mul_of_nonneg_left (ker_core hn r hr) hL
    _ = ∫ t in -r..r, L * ker n t := (integral_const_mul _ _).symm
    _ ≤ ∫ t in -r..r, g t * ker n t :=
      integral_mono_on (by linarith) (((ker_cont n).intervalIntegrable _ _).const_mul _)
        (hi _ _) fun t ht => mul_le_mul_of_nonneg_right (hl t ht) (ker_pos n t)
    _ ≤ _ := integral_mono_interval le_rfl (by linarith) hr1
      (Filter.Eventually.of_forall hn0) (hi _ _)

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

lemma fract_int (x a b : ℝ) :
    IntervalIntegrable (fun t => Int.fract (t - x)) volume a b := by
  have h : Monotone (fun t : ℝ => (⌊t - x⌋ : ℝ)) := by
    intro s t hst
    exact Int.cast_le.mpr (Int.floor_mono (sub_le_sub_right hst _))
  exact (Continuous.intervalIntegrable (u := fun t : ℝ => t - x) (by fun_prop) a b).sub
    h.intervalIntegrable

lemma shift_fract (x a : ℝ) (g : ℝ → ℝ) (hg : Function.Periodic g 1) :
    (∫ t in a..a+1, Int.fract (t-x) * g t) = ∫ u in (0:ℝ)..1, u * g (u+x) := by
  have hp : Function.Periodic (fun t => Int.fract (t-x) * g t) 1 := by
    intro t
    dsimp
    rw [show t+1-x = t-x+1 by ring, Int.fract_add_one, hg t]
  rw [hp.intervalIntegral_add_eq a x]
  have h := integral_comp_add_right (a := (0:ℝ)) (b := 1)
    (fun t => Int.fract (t-x) * g t) x
  rw [zero_add, add_comm 1] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (1:ℝ)] with u hu hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  rw [add_sub_cancel_right, Int.fract_eq_self.mpr ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hu⟩]

lemma wave_int (j : ℕ) (x a : ℝ) :
    (∫ t in a..a+1, Int.fract (t-x) * cos (freq j * t)) =
      sin (freq j * x) / freq j := by
  have hp : Function.Periodic (fun t => cos (freq j * t)) 1 := by
    intro t
    dsimp
    rw [mul_add, mul_one, show freq j = ↑(j+1 : ℕ) * (2 * π) by simp [freq],
      cos_add_nat_mul_two_pi]
  rw [shift_fract x a _ hp]
  have hw := (freq_pos j).ne'
  have der (t : ℝ) : HasDerivAt
      (fun u => u * (sin (freq j * (u+x)) / freq j) + cos (freq j * (u+x)) / freq j ^ 2)
      (t * cos (freq j * (t+x))) t := by
    have hd := ((hasDerivAt_id' t).add_const x).const_mul (freq j)
    convert! (((hasDerivAt_id' t).mul (hd.sin.div_const (freq j))).add
      (hd.cos.div_const (freq j ^ 2))) using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [zero_add, add_comm 1 x, mul_add, mul_one,
    show freq j = ↑(j+1 : ℕ) * (2 * π) by simp [freq],
    sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  ring

variable {ι : Type} (s : Finset ι) (p : ι → ℝ)

def saw (x : ℝ) := ∑ i ∈ s, Int.fract (x - p i)

def wave (j : ℕ) := ∑ i ∈ s, Complex.exp (↑(freq j * p i) * Complex.I)

lemma saw_shift (x t : ℝ) :
    saw s p (x+t) = ∑ i ∈ s, Int.fract (t - (p i - x)) := by
  unfold saw
  apply sum_congr rfl
  intro i _
  rw [show x+t-p i = t-(p i-x) by ring]

lemma saw_int (x a b : ℝ) :
    IntervalIntegrable (fun t => saw s p (x+t)) volume a b := by
  simp_rw [saw_shift]
  convert! IntervalIntegrable.sum s
    (f := fun i t => Int.fract (t - (p i - x))) (fun i _ => fract_int (p i - x) a b) using 1
  ext t
  rw [Finset.sum_apply]

lemma saw_avg (x a : ℝ) :
    (∫ t in a..a+1, saw s p (x+t)) = s.card * (∫ t in (0:ℝ)..1, t) := by
  simp_rw [saw_shift]
  rw [integral_finsetSum (fun i _ => fract_int (p i - x) a (a+1))]
  have h (y : ℝ) : (∫ t in a..a+1, Int.fract (t-y)) = ∫ t in (0:ℝ)..1, t := by
    simpa using shift_fract y a (fun _ => 1) (fun _ => rfl)
  simp [h]

lemma saw_cos (x a : ℝ) (j : ℕ) :
    |∫ t in a..a+1, saw s p (x+t) * cos (freq j * t)| ≤
      ‖wave s p j‖ / ((j:ℝ)+1) := by
  simp_rw [saw_shift, sum_mul]
  rw [integral_finsetSum]
  · simp_rw [wave_int]
    rw [← sum_div, abs_div, abs_of_pos (freq_pos j)]
    have e : ∑ i ∈ s, sin (freq j * (p i - x)) =
        (wave s p j * Complex.exp (↑(-(freq j * x)) * Complex.I)).im := by
      unfold wave
      rw [sum_mul, Complex.im_sum]
      apply sum_congr rfl
      intro i _
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_im,
        mul_sub, sub_eq_add_neg]
    rw [e]
    have h : (j:ℝ)+1 ≤ freq j := by
      unfold freq
      exact le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
    exact div_le_div₀ (norm_nonneg _) (by
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        using Complex.abs_im_le_norm (wave s p j * Complex.exp (↑(-(freq j*x)) * Complex.I)))
      (by positivity) h
  · intro i _
    exact (fract_int _ _ _).mul_continuousOn (by fun_prop)

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

variable {ι : Type} (s : Finset ι) (p : ι → ℝ)

lemma saw_slope {x y : ℝ} (h : x ≤ y) :
    saw s p y - saw s p x ≤ s.card * (y-x) := by
  unfold saw
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ s, (y-x) := by
      apply sum_le_sum
      intro i _
      unfold Int.fract
      have hle : (⌊x - p i⌋ : ℝ) ≤ ⌊y - p i⌋ :=
        Int.cast_le.mpr (Int.floor_mono (sub_le_sub_right h _))
      linarith
    _ = _ := by simp [mul_sub]

def cost (n : ℕ) := ∑ j ∈ range n, ‖wave s p j‖ / ((j:ℝ)+1)

lemma saw_step (D : ℝ) (hD : ∀ x y, saw s p x - saw s p y ≤ D)
    {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    saw s p x - saw s p y ≤ D/2 + 2 * s.card / n + 6 * cost s p n := by
  let r : ℝ := 1 / (2 * n)
  let u := x-r
  let v := y+r
  let g := fun t => D + saw s p (u+t) - saw s p (v+t)
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_const.add (saw_int s p u a b)).sub (saw_int s p v a b)
  have hz (t : ℝ) : 0 ≤ g t := by
    unfold g
    linarith [hD (v+t) (u+t)]
  have hl (t : ℝ) (ht : t ∈ Set.Icc (-r) r) :
      D + (saw s p x - saw s p y) - s.card * (2*r) ≤ g t := by
    unfold g
    have hu : u+t ≤ x := by unfold u; linarith [ht.2]
    have hv : y ≤ v+t := by unfold v; linarith [ht.1]
    have h₁ := saw_slope s p hu
    have h₂ := saw_slope s p hv
    unfold u v at *
    linarith
  have ha : (∫ t in -r..-r+1, g t) = D := by
    unfold g
    rw [integral_sub (intervalIntegrable_const.add (saw_int s p u _ _)) (saw_int s p v _ _),
      integral_add intervalIntegrable_const (saw_int s p u _ _), saw_avg, saw_avg]
    simp
  have hc (j : ℕ) : (∫ t in -r..-r+1, g t * cos (freq j * t)) ≤
      2 * (‖wave s p j‖ / ((j:ℝ)+1)) := by
    have hcos : Continuous (fun t => cos (freq j * t)) := by fun_prop
    have h₁ := ((hcos.intervalIntegrable (-r) (-r+1) (μ := volume)).const_mul D)
    have h₂ (z : ℝ) := (saw_int s p z (-r) (-r+1)).mul_continuousOn hcos.continuousOn
    unfold g
    simp_rw [sub_mul, add_mul]
    rw [integral_sub (h₁.add (h₂ u)) (h₂ v), integral_add h₁ (h₂ u),
      integral_const_mul, cos_int, mul_zero]
    linarith [(abs_le.mp (saw_cos s p u (-r) j)).2, (abs_le.mp (saw_cos s p v (-r) j)).1]
  have h := (smooth_lower g hi hz hn r rfl _ hl).trans
    (smooth_upper g _ (fun _ => by positivity) _ _ (hi _ _) ha hc n)
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : 2*r*n = 1 := by unfold r; field_simp
  apply le_of_mul_le_mul_right _ hn'
  unfold cost
  rw [add_mul, add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith only [h, congrArg (fun z : ℝ => s.card * z) hr]

lemma saw_bound {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    saw s p x - saw s p y ≤ 4 * s.card / n + 12 * cost s p n := by
  let R := Set.range (fun z : ℝ × ℝ => saw s p z.1 - saw s p z.2)
  have hb : BddAbove R := by
    refine ⟨(s.card:ℝ), ?_⟩
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change saw s p a - saw s p b ≤ _
    exact (sub_le_self _ (sum_nonneg fun i _ => Int.fract_nonneg _)).trans
      ((sum_le_sum (s := s) fun i _ => (Int.fract_lt_one (a - p i)).le).trans_eq (by simp))
  have hD (a b : ℝ) : saw s p a - saw s p b ≤ sSup R :=
    le_csSup hb ⟨(a,b),rfl⟩
  have h : sSup R ≤ sSup R / 2 + 2 * s.card / n + 6 * cost s p n := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact saw_step s p _ hD hn a b
  rw [mul_div_assoc] at h ⊢
  linarith [hD x y]

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

open scoped Classical

variable {ι : Type} (s : Finset ι) (p : ι → ℝ)

lemma saw_diff (a b : ℝ) :
    saw s p a - saw s p b =
    (∑ i ∈ s, ((⌊b - p i⌋ : ℝ) - ⌊a - p i⌋)) - (b-a)*s.card := by
  unfold saw
  rw [← sum_sub_distrib]
  have h : (b-a)*s.card = ∑ _i ∈ s, (b-a) := by simp [mul_comm, sub_mul]
  rw [h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold Int.fract
  ring

lemma count_bound (a b B : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : ∀ i ∈ s, 0 < p i ∧ p i ≤ 1)
    (hB : ∀ x y, saw s p x - saw s p y ≤ B) :
    |((s.filter fun i => a ≤ p i ∧ p i ≤ b).card : ℝ) - (b-a)*s.card| ≤ B := by
  have he : ((s.filter fun i => a ≤ p i ∧ p i ≤ b).card : ℝ) =
      ∑ i ∈ s, if a ≤ p i ∧ p i ≤ b then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp
  rw [he, abs_le]
  constructor
  · have h := hB b a
    rw [saw_diff] at h
    have hle : (∑ i ∈ s, ((⌊b - p i⌋ : ℝ) - ⌊a - p i⌋)) ≤
        ∑ i ∈ s, if a ≤ p i ∧ p i ≤ b then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h₁,h₂⟩ := hp i hi
      have h₃ : ⌊b - p i⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
      have h₄ : -1 ≤ ⌊a - p i⌋ := Int.le_floor.mpr (by push_cast; linarith)
      split
      · exact_mod_cast (show ⌊b - p i⌋ - ⌊a - p i⌋ ≤ 1 by omega)
      · rename_i hnot
        by_cases h' : a ≤ p i
        · have h₅ : ⌊b - p i⌋ < 0 := Int.floor_lt.mpr (by
            push_cast; linarith [lt_of_not_ge (fun h => hnot ⟨h',h⟩)])
          exact_mod_cast (show ⌊b - p i⌋ - ⌊a - p i⌋ ≤ 0 by omega)
        · have h₅ : 0 ≤ ⌊a - p i⌋ := Int.le_floor.mpr (by push_cast; linarith)
          exact_mod_cast (show ⌊b - p i⌋ - ⌊a - p i⌋ ≤ 0 by omega)
    simp only [sum_sub_distrib] at hle h
    linarith
  · have hle (x : ℝ) (hx : x < a) :
        (∑ i ∈ s, if a ≤ p i ∧ p i ≤ b then (1:ℝ) else 0) - (b-x)*s.card ≤ B := by
      have h := hB x b
      rw [saw_diff] at h
      refine le_trans (sub_le_sub ?_ le_rfl) h
      apply sum_le_sum
      intro i _
      split
      · rename_i hi
        have h₁ : ⌊x - p i⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith [hi.1])
        have h₂ : 0 ≤ ⌊b - p i⌋ := Int.le_floor.mpr (by push_cast; linarith [hi.2])
        exact_mod_cast (show 1 ≤ ⌊b - p i⌋ - ⌊x - p i⌋ by omega)
      · exact sub_nonneg.mpr (Int.cast_le.mpr (Int.floor_mono (by linarith)))
    exact le_of_tendsto (f := fun x : ℝ =>
        (∑ i ∈ s, if a ≤ p i ∧ p i ≤ b then (1:ℝ) else 0) - (b-x)*s.card)
      (Filter.Tendsto.mono_left (Continuous.tendsto (by fun_prop) a) nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Iio a)) hle)

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def pts (f : Polynomial ℤ) (N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 N).sigma (roots f)

def posn (i : Σ _ : ℕ, ℕ) : ℝ := (i.2 : ℝ) / i.1

lemma pts_card (f : Polynomial ℤ) (N : ℕ) : (pts f N).card = rootCount f N := by
  rw [pts, card_sigma, rootCount]

lemma pts_wave (f : Polynomial ℤ) (N j : ℕ) :
    wave (pts f N) posn j = exponentialSum f N (j+1) := by
  rw [wave, pts, sum_sigma, exponentialSum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro v _
  unfold freq posn
  dsimp
  push_cast
  ring_nf

lemma shift_sum (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, g (j+1) = ∑ h ∈ Icc 1 n, g h := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

lemma transfer (f : Polynomial ℤ) (N n : ℕ) (hn : 0 < n)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    discrepancy f N a b ≤ 4 * rootCount f N / n +
      12 * ∑ h ∈ Icc 1 n, ‖exponentialSum f N h‖ / (h:ℝ) := by
  classical
  have hp (i) (hi : i ∈ pts f N) : 0 < posn i ∧ posn i ≤ 1 := by
    obtain ⟨hd,hv⟩ := mem_sigma.mp hi
    have hd' : (0:ℝ) < i.1 := by exact_mod_cast (mem_Icc.mp hd).1
    have h := mem_Icc.mp (mem_filter.mp hv).1
    exact ⟨div_pos (by exact_mod_cast h.1) hd',
      (div_le_one hd').mpr (by exact_mod_cast h.2)⟩
  have he : ((pts f N).filter fun i => a ≤ posn i ∧ posn i ≤ b).card =
      intervalCount f N a b := by
    rw [pts, filter_sigma, card_sigma]
    unfold intervalCount
    apply sum_congr rfl
    intro d _
    rw [bind_pure_comp, Finset.fmap_def, filter_image, card_image_of_injective _ (Nat.cast_injective (R := ℝ))]
    apply congrArg Finset.card
    ext v
    rw [mem_filter, mem_filter]
    rfl
  have h := count_bound (pts f N) posn a b _ ha hab hb hp (saw_bound _ _ hn)
  rw [he, pts_card, cost] at h
  simp_rw [pts_wave] at h
  rw [← shift_sum]
  simpa only [Nat.cast_add, Nat.cast_one, discrepancy] using h

lemma log_lower {N : ℕ} (hN : 2 ≤ N) : 1/2 ≤ log N := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ N by exact_mod_cast hN)
  linarith [log_two_gt_d9]

lemma harmonic_bound {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hle : n ≤ N) :
    ∑ h ∈ Icc 1 n, (h:ℝ)⁻¹ ≤ 3 * log N := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  linarith [log_lower hN, log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ N by exact_mod_cast hle)]

lemma cutoff {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (n:ℝ) ≤ (N:ℝ)^u ∧ (N:ℝ)^u ≤ 2*n := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h₁ := one_le_rpow h hu
  have h₂ : (N:ℝ)^u ≤ N := by simpa using rpow_le_rpow_of_exponent_le h hu'
  let n := ⌊(N:ℝ)^u⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr h₁
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n:ℝ) ≤ (N:ℝ)^u := Nat.floor_le (by positivity)
  exact ⟨n, hn, by exact_mod_cast hb.trans h₂, hb,
    by linarith [show (N:ℝ)^u < (n:ℝ)+1 from Nat.lt_floor_add_one _]⟩

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

lemma mass_bound {N n M : ℕ} {C u : ℝ} (hC : 0 < C) (hN : 2 ≤ N) (hn : 0 < n)
    (hm : (M:ℝ) ≤ C * N) (hx : (N:ℝ)^u ≤ 2*n) :
    4 * (M:ℝ) / n ≤ 64 * C * (N:ℝ)^(1-u) * log N ^ 3 := by
  have hp : (0:ℝ) < N := by positivity
  have hl : (1/2:ℝ)^3 ≤ log N ^ 3 := by gcongr; exact log_lower hN
  calc
    _ ≤ 4 * (C * N) / n := by gcongr
    _ ≤ 4 * (C * N) / ((N:ℝ)^u / 2) := by
      gcongr
      linarith
    _ = 64 * C * (N:ℝ)^(1-u) * (1/2:ℝ)^3 := by
      rw [rpow_sub hp, rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem first (A C : ℝ) (hA : 0 ≤ A) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ f : Polynomial ℤ, Irreducible f → f.natDegree = 2 →
        (∀ N : ℕ, 2 ≤ N → (rootCount f N : ℝ) ≤ C * (N : ℝ)) →
        (∀ N h : ℕ, 2 ≤ N → 0 < h →
          ‖exponentialSum f N h‖ ≤
            C * (h : ℝ) ^ A * (N : ℝ) ^ (2 / 3 : ℝ) * Real.log N ^ 2) →
        ∀ (N : ℕ) (a b : ℝ), 2 ≤ N → 0 ≤ a → a ≤ b → b ≤ 1 →
          discrepancy f N a b ≤
            K * (N : ℝ) ^ (1 - 1 / (3 * (A + 1))) * Real.log N ^ 3 := by
  refine ⟨100*C, by positivity, ?_⟩
  intro f _ _ hm hw N a b hN ha hab hb
  let u := 1 / (3 * (A + 1))
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨n,hn,hle,hx,hy⟩ := cutoff hN hu hu'
  have hp : (0:ℝ) < N := by positivity
  have he : ((N:ℝ)^u)^A * (N:ℝ)^(2/3:ℝ) = (N:ℝ)^(1-u) := by
    rw [← rpow_mul hp.le, ← rpow_add hp]
    congr 1
    unfold u
    field_simp
    ring
  let B := C * (N:ℝ)^(1-u) * log N ^ 2
  have hf (h : ℕ) (hh : h ∈ Icc 1 n) :
      ‖exponentialSum f N h‖ / (h:ℝ) ≤ B * (h:ℝ)⁻¹ := by
    have hh' : (h:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hh).2
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (hw N h hN (mem_Icc.mp hh).1).trans ?_
    unfold B
    rw [← he, ← mul_assoc]
    gcongr
    exact hh'.trans hx
  have hs := sum_le_sum hf
  rw [← mul_sum] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left (harmonic_bound hN hn hle)
    (by unfold B; positivity))
  refine (transfer f N n hn a b ha hab hb).trans ?_
  refine (add_le_add (mass_bound hC hN hn (hm N hN) hy)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 12))).trans_eq ?_
  unfold B u
  ring

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def quadMap (u : ℕ × ℕ × ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨u.1 * u.2.1 * u.2.2.1 * u.2.2.2, u.1 * u.2.1, u.1 * u.2.2.1⟩

def box (n : ℕ) := Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n

lemma quad_cover (n : ℕ) :
    (Icc 1 n).sigma (fun h => h.divisors ×ˢ h.divisors) ⊆ (box n).image quadMap := by
  rintro ⟨h,d,e⟩ hi
  obtain ⟨hh,hde⟩ := mem_sigma.mp hi
  obtain ⟨hd,he⟩ := mem_product.mp hde
  have hdp : 0 < d := Nat.pos_of_mem_divisors hd
  have hep : 0 < e := Nat.pos_of_mem_divisors he
  let g := d.gcd e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hdp
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left d e
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right d e
  change d = g * a at ha
  change e = g * b at hb
  have hl : d.lcm e = g * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * d.lcm e = d * e := Nat.gcd_mul_lcm _ _
      _ = g * (g * a * b) := by rw [ha,hb]; ring
  obtain ⟨c,hc⟩ := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  rw [hl] at hc
  have h₁ := mem_Icc.mp hh
  have hp : 0 < g*a*b*c := hc ▸ h₁.1
  have hcp : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hbp : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hle (k : ℕ) (hk : k ∣ g*a*b*c) : k ≤ n :=
    (Nat.le_of_dvd hp hk).trans (hc ▸ h₁.2)
  refine mem_image.mpr ⟨(g,a,b,c), ?_, ?_⟩
  · simp only [box,mem_product,mem_Icc]
    exact ⟨⟨hg, hle _ (by use a*b*c; ring)⟩, ⟨hap, hle _ (by use g*b*c; ring)⟩,
      ⟨hbp, hle _ (by use g*a*c; ring)⟩, ⟨hcp, hle _ (by use g*a*b; ring)⟩⟩
  · unfold quadMap; dsimp; rw [← hc, ← ha, ← hb]

def wt (i : Σ _ : ℕ, ℕ × ℕ) : ℝ :=
  (√(i.2.1 : ℝ))⁻¹ * (√(i.2.2 : ℝ))⁻¹ / i.1

def z (a : ℕ) : ℝ := (√(a:ℝ))⁻¹ / a

lemma wt_quad (g a b c : ℕ) :
    wt (quadMap (g,a,b,c)) = ((g:ℝ)^2)⁻¹ * z a * z b * (c:ℝ)⁻¹ := by
  unfold wt quadMap z
  dsimp
  push_cast
  rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  have h : (√(g:ℝ))⁻¹ ^ 2 = (g:ℝ)⁻¹ := by rw [inv_pow, sq_sqrt (by positivity)]
  calc
    _ = (√(g:ℝ))⁻¹ ^ 2 * (g:ℝ)⁻¹ * (√(a:ℝ))⁻¹ * (a:ℝ)⁻¹ *
        (√(b:ℝ))⁻¹ * (b:ℝ)⁻¹ * (c:ℝ)⁻¹ := by ring
    _ = _ := by rw [h]; ring

lemma weight_sum (n : ℕ) :
    ∑ h ∈ Icc 1 n, divisorWeight h ^ 2 / (h:ℝ) ≤
    (∑ g ∈ Icc 1 n, ((g:ℝ)^2)⁻¹) * (∑ a ∈ Icc 1 n, z a)^2 *
    (∑ c ∈ Icc 1 n, (c:ℝ)⁻¹) := by
  have hw (i) : 0 ≤ wt i := by unfold wt; positivity
  calc
    _ = ∑ i ∈ (Icc 1 n).sigma (fun h => h.divisors ×ˢ h.divisors), wt i := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro h _
      rw [divisorWeight, sq, sum_mul_sum, sum_product]
      simp only [wt, sum_div]
    _ ≤ ∑ i ∈ (box n).image quadMap, wt i :=
      sum_le_sum_of_subset_of_nonneg (quad_cover n) (fun i _ _ => hw i)
    _ ≤ ∑ u ∈ box n, wt (quadMap u) := sum_image_le_of_nonneg (fun i _ => hw i)
    _ = _ := by
      unfold box
      simp only [sum_product, wt_quad, ← mul_sum, ← sum_mul]
      ring

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

lemma mean_weight : ∃ W : ℝ, 0 < W ∧ ∀ n : ℕ,
    ∑ h ∈ Icc 1 n, divisorWeight h ^ 2 / (h:ℝ) ≤
    W * ∑ h ∈ Icc 1 n, (h:ℝ)⁻¹ := by
  let y := fun g : ℕ => ((g:ℝ)^2)⁻¹
  have hy : Summable y := by
    simpa only [y, rpow_natCast] using
      (summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < ↑(2:ℕ)))
  have hz : Summable z := by
    have he : z = (fun a : ℕ => ((a:ℝ)^(3/2:ℝ))⁻¹) := by
      funext a
      by_cases h : a = 0
      · simp [h,z,zero_rpow]
      have hp : (0:ℝ) < a := by positivity
      rw [z, sqrt_eq_rpow, show (3/2:ℝ) = 1/2 + 1 by norm_num, rpow_add hp, rpow_one,
        mul_inv, div_eq_mul_inv]
    rw [he]
    exact summable_nat_rpow_inv.mpr (by norm_num)
  let Y := ∑' g, y g
  let Z := ∑' a, z a
  have yn (g) : 0 ≤ y g := by unfold y; positivity
  have zn (a) : 0 ≤ z a := by unfold z; positivity
  have hy0 : 0 ≤ Y := tsum_nonneg yn
  refine ⟨Y * Z^2 + 1, by positivity, ?_⟩
  intro n
  apply (weight_sum n).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_add_of_le_of_nonneg _ zero_le_one
  exact mul_le_mul (hy.sum_le_tsum _ (fun i _ => yn i))
    (pow_le_pow_left₀ (sum_nonneg (fun i _ => zn i))
      (hz.sum_le_tsum _ (fun i _ => zn i)) 2) (sq_nonneg _) hy0

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def target (N h : ℕ) : ℝ :=
  divisorWeight h ^ 2 * ((h:ℝ)^(4/5:ℝ) + (N:ℝ)^(3/4:ℝ)) * log N ^ 2

lemma target_nonneg (N h : ℕ) : 0 ≤ target N h := by unfold target; positivity

lemma second_bound (f : Polynomial ℤ) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hm : ∀ N : ℕ, 2 ≤ N → (rootCount f N:ℝ) ≤ R*N)
    (hw : ∀ N h : ℕ, 2 ≤ N → 0 < h → (h:ℝ) ≤ (N:ℝ)^(1/4:ℝ) →
      ‖exponentialSum f N h‖ ≤ C * target N h) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (a b : ℝ), 2 ≤ N → 0 ≤ a → a ≤ b → b ≤ 1 →
      discrepancy f N a b ≤ K * (N:ℝ)^(3/4:ℝ) * log N ^ 3 := by
  obtain ⟨W,hW,hmean⟩ := mean_weight
  refine ⟨64*R+72*C*W,by positivity,?_⟩
  intro N a b hN ha hab hb
  obtain ⟨n,hn,hle,hx,hy⟩ := cutoff hN (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hM := mass_bound hR hN hn (hm N hN) hy
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num] at hM
  let B := C * (2 * (N:ℝ)^(3/4:ℝ)) * log N ^ 2
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs (h : ℕ) (hh : h ∈ Icc 1 n) : ‖exponentialSum f N h‖ / (h:ℝ) ≤
      B * (divisorWeight h ^ 2 / (h:ℝ)) := by
    have hle' : (h:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
      (show (h:ℝ) ≤ n by exact_mod_cast (mem_Icc.mp hh).2).trans hx
    have he : (h:ℝ)^(4/5:ℝ) ≤ (N:ℝ)^(3/4:ℝ) := by
      refine (rpow_le_rpow (by positivity) hle' (by norm_num : (0:ℝ) ≤ 4/5)).trans ?_
      rw [← rpow_mul (by positivity : (0:ℝ) ≤ N)]
      exact rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (hw N h hN (mem_Icc.mp hh).1 hle').trans ?_
    unfold target B
    calc
      _ ≤ C * (divisorWeight h ^ 2 * ((N:ℝ)^(3/4:ℝ) + (N:ℝ)^(3/4:ℝ)) *
          log N ^ 2) := by gcongr
      _ = _ := by ring
  have hc := sum_le_sum hs
  rw [← mul_sum] at hc
  have hcost := hc.trans (mul_le_mul_of_nonneg_left ((hmean n).trans
    (mul_le_mul_of_nonneg_left (harmonic_bound hN hn hle) hW.le)) (by unfold B; positivity))
  refine (transfer f N n hn a b ha hab hb).trans ?_
  refine (add_le_add hM (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 12))).trans_eq ?_
  unfold B
  ring

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

lemma approx_pair (d v : ℕ) (hd : 0 < d) :
    ∃ p q r : ℤ, 0 < q ∧ q ≤ d.sqrt ∧ |r| ≤ d.sqrt ∧
      r = q * v - p * d := by
  have hn : 0 < d.sqrt := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ d from hd))
  obtain ⟨p,q,hq,hqn,h⟩ := exists_int_int_abs_mul_sub_le ((v:ℝ)/d) hn
  refine ⟨p,q,q * v - p * d,hq,hqn,?_,rfl⟩
  have hd' : (0:ℝ) < d := by positivity
  have h' : |(q:ℝ)*v - p*d| < (d.sqrt:ℝ)+1 := by
    calc
      _ = |(q:ℝ)*((v:ℝ)/d) - p| * d := by
        have e : (q:ℝ)*v - p*d = ((q:ℝ)*((v:ℝ)/d) - p)*d := by field_simp
        rw [e, abs_mul, abs_of_pos hd']
      _ ≤ 1 / ((d.sqrt:ℝ)+1) * d := mul_le_mul_of_nonneg_right h hd'.le
      _ < _ := by
        have hh : (d:ℝ) < ((d.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' d
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
  have : |q * (v:ℤ) - p*d| < (d.sqrt:ℤ)+1 := by exact_mod_cast h'
  omega

lemma nonsq {Δ q r : ℤ} (hΔ : ∀ z : ℤ, z ^ 2 ≠ Δ) (hq : 0 < q) :
    r^2 - Δ*q^2 ≠ 0 := by
  intro h
  have he : (Δ:ℚ) = ((r:ℚ) / q) ^ 2 := by
    rw [div_pow, eq_div_iff (by positivity)]
    exact_mod_cast (sub_eq_zero.mp h).symm
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (Δ:ℚ) by
    rw [he, sq]; exact ⟨_,rfl⟩)
  exact hΔ z (by rw [sq,hz])

def Valid (Δ d v : ℤ) (w : ℤ × ℤ × ℤ × ℤ) : Prop :=
  let (q,r,k,m) := w
  k ≠ 0 ∧ r^2 - Δ*q^2 = k*d ∧ m = k*v / d ∧
    ∃ p s : ℤ, r = q*v - p*d ∧ r*v - q*Δ = s*d ∧ k = q*s - p*r

lemma unique_v {d k q r v w p s p' s' : ℤ} (hk : k ≠ 0)
    (he : k*v / d = k*w / d) (hr : q*(v-w) = (p-p')*d)
    (hs : r*(v-w) = (s-s')*d) (h : k = q*s-p*r) : v = w := by
  have hm : k*v ≡ k*w [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    use p*(s-s') - s*(p-p')
    rw [h]
    linear_combination p * hs - s * hr
  apply mul_left_cancel₀ hk
  have he' : k*v % d = k*w % d := hm
  have h₁ := Int.emod_add_mul_ediv (k*v) d
  rw [he, he'] at h₁
  exact h₁.symm.trans (Int.emod_add_mul_ediv (k*w) d)

lemma unique_valid {Δ d v d' v' : ℤ} {u : ℤ × ℤ × ℤ × ℤ}
    (h : Valid Δ d v u) (h' : Valid Δ d' v' u) : d = d' ∧ v = v' := by
  obtain ⟨q,r,k,m⟩ := u
  obtain ⟨hk,hk₁,hm,p,s,hp,hs,h⟩ := h
  obtain ⟨_,hk₂,hm',p',s',hp',hs',_⟩ := h'
  have hd := mul_left_cancel₀ hk (hk₁.symm.trans hk₂)
  subst d'
  exact ⟨rfl, unique_v (p' := p') (s' := s') hk (hm.symm.trans hm')
    (by linarith) (by linarith) h⟩

def codes (N : ℕ) (B : ℤ) :=
  Icc (1:ℤ) (N.sqrt:ℤ) ×ˢ Icc (-(N.sqrt:ℤ)) N.sqrt ×ˢ Icc (-B) B ×ˢ Icc (-B) B

lemma encode {Δ : ℤ} (hΔ : ∀ z : ℤ, z ^ 2 ≠ Δ) {N d v : ℕ}
    (hd : 0 < d) (hdN : d ≤ N) (hv : v ≤ d) (hdiv : (d:ℤ) ∣ (v:ℤ)^2 - Δ) :
    ∃ w ∈ codes N (1+|Δ|), Valid Δ d v w := by
  obtain ⟨p,q,r,hq,hqn,hrn,hr⟩ := approx_pair d v hd
  obtain ⟨t,ht⟩ := hdiv
  let s := q*t - p*v
  let k := q*s - p*r
  have hs : r*v - q*Δ = s*d := by
    unfold s
    rw [hr]
    linear_combination q*ht
  have he : r^2 - Δ*q^2 = k*d := by
    unfold k
    linear_combination r*hr + q*hs
  have hk : k ≠ 0 := fun h => nonsq hΔ hq (r := r) (by rw [he,h,zero_mul])
  have hd' : (0:ℤ) < d := by positivity
  have hb : |k| ≤ 1+|Δ| := by
    have hh : (d.sqrt:ℤ)^2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
    apply le_of_mul_le_mul_right _ hd'
    rw [← abs_of_pos hd', ← abs_mul, ← he, abs_of_pos hd', add_mul, one_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_pow, abs_pow, abs_of_pos hq]
    gcongr <;> exact le_trans (by gcongr) hh
  have hm : -(1+|Δ|) ≤ k*v/d ∧ k*v/d ≤ 1+|Δ| := by
    have hle : |k*v| ≤ (1+|Δ|)*d := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      gcongr
    constructor
    · rw [Int.le_ediv_iff_mul_le hd',neg_mul]
      exact (abs_le.mp hle).1
    · exact Int.ediv_le_of_le_mul hd' (by simpa only [mul_comm] using (abs_le.mp hle).2)
  have hn : (d.sqrt:ℤ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_le_sqrt hdN
  refine ⟨(q,r,k,k*v/d), ?_, hk, he, rfl,p,s,hr,hs,rfl⟩
  simp only [codes,mem_product,mem_Icc]
  exact ⟨⟨hq,hqn.trans hn⟩,abs_le.mp (hrn.trans hn),abs_le.mp hb,hm⟩

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

lemma codes_card {N : ℕ} (hN : 2 ≤ N) (B : ℤ) :
    (codes N B).card ≤ 3 * (Icc (-B) B).card^2 * N := by
  have hp : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have hq : (Icc (1:ℤ) (N.sqrt:ℤ)).card = N.sqrt := by rw [Int.card_Icc]; omega
  have hr : (Icc (-(N.sqrt:ℤ)) (N.sqrt:ℤ)).card ≤ 3 * N.sqrt := by rw [Int.card_Icc]; omega
  simp only [codes, card_product,hq]
  calc
    _ ≤ N.sqrt * (3*N.sqrt * ((Icc (-B) B).card * (Icc (-B) B).card)) := by gcongr
    _ = 3 * (Icc (-B) B).card^2 * N.sqrt^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' N)

def quad (Δ : ℤ) : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C Δ

lemma linear_count (Δ : ℤ) (hΔ : ∀ z : ℤ, z ^ 2 ≠ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → (rootCount (quad Δ) N : ℝ) ≤ C * N := by
  let B := 1+|Δ|
  let A := 3 * (Icc (-B) B).card^2
  refine ⟨(A:ℝ)+1, by positivity, ?_⟩
  intro N hN
  have h (i : pts (quad Δ) N) : ∃ w : codes N B, Valid Δ i.val.1 i.val.2 w.val := by
    obtain ⟨hd,hv⟩ := mem_sigma.mp i.property
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hv
    have hdiv : (i.val.1:ℤ) ∣ (i.val.2:ℤ)^2 - Δ := by simpa [quad] using h₄
    obtain ⟨w,hw,he⟩ := encode hΔ h₁ h₂ (mem_Icc.mp h₃).2 hdiv
    exact ⟨⟨w,hw⟩,he⟩
  choose F hF using h
  have hinj : Function.Injective F := by
    rintro ⟨⟨d,v⟩,hi⟩ ⟨⟨e,w⟩,hj⟩ h
    have h₁ := hF ⟨⟨d,v⟩,hi⟩
    rw [h] at h₁
    obtain ⟨hd,hv⟩ := unique_valid h₁ (hF ⟨⟨e,w⟩,hj⟩)
    have he : d = e := by exact_mod_cast hd
    have hw : v = w := by exact_mod_cast hv
    subst e w
    rfl
  have hle : (pts (quad Δ) N).card ≤ A*N :=
    (card_le_card_of_injective hinj).trans (codes_card hN B)
  rw [pts_card] at hle
  exact (show (rootCount (quad Δ) N:ℝ) ≤ (A:ℝ)*N by exact_mod_cast hle).trans
    (by gcongr; linarith)

lemma norm_le_count (f : Polynomial ℤ) (N h : ℕ) :
    ‖exponentialSum f N h‖ ≤ rootCount f N := by
  unfold exponentialSum rootCount
  rw [Nat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d _
  apply (norm_sum_le _ _).trans
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, mul_one, le_refl]

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def X (h : ℕ) := (h:ℝ)^(4/5:ℝ)
def P (N : ℕ) := (N:ℝ)^(3/4:ℝ)
def Q (N h : ℕ) := (h:ℝ)/(N:ℝ)^(1/4:ℝ)
def W (N h : ℕ) := divisorWeight h ^ 2 * log N ^ 2
def G (N h : ℕ) := 2 * X h + P N - Q N h

lemma weight_one {h : ℕ} (hh : 0 < h) : 1 ≤ divisorWeight h := by
  have hle := single_le_sum (f := fun d : ℕ => (√(d:ℝ))⁻¹)
    (fun _ _ => by positivity) (Nat.one_mem_divisors.mpr hh.ne')
  simpa [divisorWeight] using hle

lemma W_lower {N h : ℕ} (hn : 2 ≤ N) (hh : 0 < h) : 1/4 ≤ W N h := by
  calc
    (1:ℝ)/4 = 1^2 * (1/2:ℝ)^2 := by norm_num
    _ ≤ _ := by unfold W; gcongr; exact weight_one hh; exact log_lower hn

lemma W_mono {m N : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) (h : ℕ) : W m h ≤ W N h := by
  have h₀ : 0 ≤ log m := by linarith [log_lower hm]
  unfold W
  gcongr

lemma fourth (x : ℝ) (hx : 0 ≤ x) : (x^(1/4:ℝ))^4 = x := by
  rw [← rpow_mul_natCast hx]
  norm_num

lemma scale {m N : ℕ} (h : 2*m ≤ N) :
    9/8 * (m:ℝ)^(1/4:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
  have hn : 2*(m:ℝ) ≤ N := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, fourth _ (by positivity), fourth _ (by positivity)]
  linarith

lemma scale_P {m N : ℕ} (h : 2*m ≤ N) : P m ≤ 7/8 * P N := by
  have hc := pow_le_pow_left₀ (by positivity) (scale h) 3
  rw [mul_pow, ← rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ)),
      ← rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ))] at hc
  norm_num at hc
  unfold P
  linarith [show 0 ≤ (m:ℝ)^(3/4:ℝ) by positivity]

lemma scale_Q {m N : ℕ} (hm : 0 < m) (hn : 2*m ≤ N) (h : ℕ) :
    9/8 * Q N h ≤ Q m h := by
  have hN : 0 < N := by omega
  unfold Q
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (scale hn) (Nat.cast_nonneg (α := ℝ) h)]

lemma Q_le {N h : ℕ} (hN : 0 < N) (hx : X h ≤ N) : Q N h ≤ X h := by
  unfold Q
  rw [div_le_iff₀ (by positivity)]
  calc
    (h:ℝ) = X h * (X h)^(1/4:ℝ) := by
      unfold X
      rw [← rpow_mul (by positivity : 0 ≤ (h:ℝ)),
        ← rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := by
      have hx' : 0 ≤ X h := by unfold X; positivity
      gcongr

lemma G_le {N h : ℕ} : G N h ≤ 2 * (X h + P N) := by
  unfold G
  linarith [show 0 ≤ Q N h by unfold Q; positivity, show 0 ≤ P N by unfold P; positivity]

lemma G_lower {N h : ℕ} (hN : 0 < N) (hx : X h ≤ N) : X h ≤ G N h := by
  unfold G
  linarith [Q_le hN hx, show 0 ≤ P N by unfold P; positivity]

lemma increment {m N : ℕ} (hm : 0 < m) (hn : 2*m ≤ N) (h : ℕ) :
    G m h + (P N + Q N h)/8 ≤ G N h := by
  unfold G
  linarith [scale_P hn, scale_Q hm hn h]

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def Shell (f : Polynomial ℤ) (C : ℝ) : Prop :=
  ∀ N h : ℕ, 2 ≤ N → 0 < h → 3 * X h < N →
    ‖exponentialSum f N h - exponentialSum f (N/2) h‖ ≤
      C * W N h * (P N + Q N h)

lemma small_scale (f : Polynomial ℤ) {R K : ℝ} (hR : 0 < R) (hK : 12*R ≤ K)
    (hm : ∀ N : ℕ, 2 ≤ N → (rootCount f N:ℝ) ≤ R*N)
    {N h : ℕ} (hN : 2 ≤ N) (hh : 0 < h) (hx : (N:ℝ) ≤ 3 * X h) :
    ‖exponentialSum f N h‖ ≤ K * W N h * X h := by
  have h₁ : 0 ≤ X h := by unfold X; positivity
  calc
    _ ≤ R * N := (norm_le_count _ _ _).trans (hm N hN)
    _ ≤ R * (3 * X h) := by gcongr
    _ = 12*R * (1/4) * X h := by ring
    _ ≤ _ := by
      have hK0 : 0 ≤ K := by linarith
      gcongr
      exact W_lower hN hh

lemma dyadic (f : Polynomial ℤ) {R C K : ℝ} (hR : 0 < R)
    (hKR : 12*R ≤ K) (hKC : 8*C ≤ K)
    (hm : ∀ N : ℕ, 2 ≤ N → (rootCount f N:ℝ) ≤ R*N)
    (hw : Shell f C) (h : ℕ) (hh : 0 < h) (N : ℕ) (hN : 2 ≤ N) (hx : X h ≤ N) :
    ‖exponentialSum f N h‖ ≤ K * W N h * G N h := by
  have hK : 0 < K := by linarith
  have h₁ : 1 ≤ X h := one_le_rpow (by exact_mod_cast hh) (by norm_num)
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hW : 0 < W N h := by linarith [W_lower hN hh]
    by_cases hs : (N:ℝ) ≤ 3*X h
    · exact (small_scale f hR hKR hm hN hh hs).trans
        (mul_le_mul_of_nonneg_left (G_lower (by omega) hx) (by positivity))
    have h4 : 4 ≤ N := by
      have : (3:ℝ) < N := by linarith
      exact_mod_cast this
    let m := N/2
    have hm2 : 2 ≤ m := by unfold m; omega
    have hmN : m < N := by unfold m; omega
    have hml : 2*m ≤ N := by unfold m; omega
    have hmu : (N:ℝ) ≤ 2*m+1 := by exact_mod_cast (show N ≤ 2*m+1 by unfold m; omega)
    have hmX : X h ≤ m := by linarith
    have hmG : 0 ≤ G m h := by linarith [G_lower (by omega : 0 < m) hmX]
    have hinc := increment (by omega : 0 < m) hml h
    have hsum : 0 ≤ P N + Q N h := by unfold P Q; positivity
    calc
      _ ≤ ‖exponentialSum f m h‖ + ‖exponentialSum f N h - exponentialSum f m h‖ := by
        simpa using norm_add_le (exponentialSum f m h)
          (exponentialSum f N h - exponentialSum f m h)
      _ ≤ K * W m h * G m h + C * W N h * (P N + Q N h) :=
        add_le_add (ih m hmN hm2 hmX) (hw N h hN hh (lt_of_not_ge hs))
      _ ≤ K * W N h * G m h + K/8 * W N h * (P N + Q N h) := by
        gcongr
        · exact W_mono hm2 hmN.le h
        · linarith
      _ = K * W N h * (G m h + (P N + Q N h)/8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinc (by positivity)

lemma frequency (f : Polynomial ℤ) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hm : ∀ N : ℕ, 2 ≤ N → (rootCount f N:ℝ) ≤ R*N)
    (hw : Shell f C) :
    ∃ L : ℝ, 0 < L ∧ ∀ N h : ℕ, 2 ≤ N → 0 < h →
      ‖exponentialSum f N h‖ ≤ L * target N h := by
  let K := 12*R + 8*C
  have hKR : 12*R ≤ K := by unfold K; linarith
  have hKC : 8*C ≤ K := by unfold K; linarith
  have hK : 0 < K := by linarith
  refine ⟨2*K,by positivity,?_⟩
  intro N h hN hh
  have hW : 0 < W N h := by linarith [W_lower hN hh]
  have he : 2*K * target N h = K * W N h * (2 * (X h + P N)) := by
    unfold target W X P
    ring
  rw [he]
  by_cases hx : X h ≤ N
  · exact (dyadic f hR hKR hKC hm hw h hh N hN hx).trans
      (mul_le_mul_of_nonneg_left G_le (by positivity))
  · have h₁ : 0 ≤ X h := by unfold X; positivity
    have h₂ : 0 ≤ P N := by unfold P; positivity
    exact (small_scale f hR hKR hm hN hh (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def ShellClaim : Prop :=
  ∀ Δ : ℤ, (∀ z : ℤ, z^2 ≠ Δ) → ∃ C : ℝ, 0 < C ∧ Shell (quad Δ) C

theorem reduction (hs : ShellClaim) : type_of% @OMA.S_mo_370941.main := by
  refine ⟨first, ?_⟩
  intro Δ hΔ
  obtain ⟨R,hR,hm⟩ := linear_count Δ hΔ
  obtain ⟨C,hC,hc⟩ := hs Δ hΔ
  obtain ⟨L,hL,hl⟩ := frequency _ hR hC hm hc
  obtain ⟨K,hK,hk⟩ := second_bound _ hR hL hm (fun N h hN hh _ => hl N h hN hh)
  refine ⟨L + K, by positivity, ?_, ?_⟩
  · intro N h hN hh
    have h := (hl N h hN hh).trans (mul_le_mul_of_nonneg_right
      (show L ≤ L+K by linarith) (target_nonneg N h))
    simpa only [target,quad,mul_assoc] using h
  · intro N a b hN ha hab hb
    have hlog : 0 ≤ log N := by linarith [log_lower hN]
    refine (hk N a b hN ha hab hb).trans ?_
    gcongr
    linarith

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def Minimal (d v q : ℤ) : Prop :=
  ∀ z w : ℤ, 0 < z → |w|^2 ≤ d → d ∣ z*v-w → q ≤ z

lemma primitive_pair (d v : ℕ) (hd : 0 < d) :
    ∃ p q : ℤ, 0 < q ∧ q ≤ d.sqrt ∧ |q*v-p*d| ≤ (d.sqrt:ℤ) ∧ IsCoprime p q ∧
      Minimal d v q := by
  classical
  let S := (Icc (1:ℤ) (d.sqrt:ℤ)).filter fun z =>
    ∃ u : ℤ, |z*v-u*d| ≤ (d.sqrt:ℤ)
  have hS : S.Nonempty := by
    obtain ⟨p,q,r,hq,hqn,hr,rfl⟩ := approx_pair d v hd
    exact ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hqn⟩,p,hr⟩⟩
  let q := S.min' hS
  have hm : q ∈ S := S.min'_mem hS
  obtain ⟨hq',p,hr⟩ := mem_filter.mp hm
  obtain ⟨hq,hqn⟩ := mem_Icc.mp hq'
  have hmin (z u : ℤ) (hz : 0 < z) (hu : |z*v-u*d| ≤ (d.sqrt:ℤ)) : q ≤ z := by
    by_cases h : z ≤ d.sqrt
    · exact S.min'_le z (mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,h⟩,u,hu⟩)
    · omega
  refine ⟨p,q,hq,hqn,hr,?_,?_⟩
  · let g := p.gcd q
    obtain ⟨u,hu⟩ := Int.gcd_dvd_left p q
    obtain ⟨z,hz⟩ := Int.gcd_dvd_right p q
    change p = (g:ℤ)*u at hu
    change q = (g:ℤ)*z at hz
    have hg : (0:ℤ) < g := by
      by_contra! h
      have h0 : (g:ℤ) = 0 := by omega
      rw [h0,zero_mul] at hz
      omega
    have hz' : 0 < z := pos_of_mul_pos_right (hz ▸ hq : 0 < (g:ℤ)*z) hg.le
    have hle : q ≤ z := by
      apply hmin z u hz'
      calc
        _ ≤ (g:ℤ) * |z*v-u*d| := le_mul_of_one_le_left (abs_nonneg _) hg
        _ = |q*v-p*d| := by rw [hz,hu,mul_assoc,mul_assoc (g:ℤ) u,
          ← mul_sub, abs_mul, abs_of_pos hg]
        _ ≤ _ := hr
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change g = 1
    by_contra h
    have hgt : (1:ℤ) < g := by omega
    nlinarith
  · intro z w hz hw hdiv
    obtain ⟨u,hu⟩ := hdiv
    apply hmin z u hz
    rw [show z*v-u*d = w by linarith]
    have hl : d < (d.sqrt+1)^2 := Nat.lt_succ_sqrt' d
    have hl' : (d:ℤ) < ((d.sqrt:ℤ)+1)^2 := by exact_mod_cast hl
    by_contra! h
    have : (d.sqrt:ℤ)+1 ≤ |w| := by omega
    nlinarith

def middle (d v k q p s t : ℤ) := -d*t*p + v*(q*t+p*s) - k*q*s
def last (d v k q p : ℤ) := d*p^2 - 2*v*p*q + k*q^2

lemma choose_basis (d v k q p : ℤ) (hp : IsCoprime p q) (hc : last d v k q p ≠ 0) :
    ∃ s t : ℤ, q*t-p*s = 1 ∧
      0 ≤ middle d v k q p s t ∧ middle d v k q p s t < |last d v k q p| := by
  obtain ⟨u,w,h⟩ := hp
  let b := middle d v k q p (-u) w
  let c := last d v k q p
  let j := b/c
  refine ⟨-u+j*q,w+j*p,by linarith,?_⟩
  have he : middle d v k q p (-u+j*q) (w+j*p) = b % c := by
    rw [Int.emod_def]
    unfold j b c middle last
    ring
  rw [he]
  exact ⟨Int.emod_nonneg b hc, Int.emod_lt_abs b hc⟩

lemma form_eq {d v k Δ p q s t : ℤ} (hk : v^2 - Δ = d*k) (ht : q*t-p*s = 1) :
    let a := d*t^2 - 2*v*s*t + k*s^2
    let b := middle d v k q p s t
    let c := last d v k q p
    b^2 - a*c = Δ ∧ d = a*q^2 + 2*b*q*s + c*s^2 ∧ q*v-p*d = b*q+c*s := by
  dsimp only [middle,last]
  have hsq : (q*t-p*s)^2 = 1 := by rw [ht, one_pow]
  refine ⟨?_,?_,?_⟩
  · linear_combination hk + (v^2-d*k)*hsq
  · linear_combination -d*hsq
  · linear_combination -(q*v-p*d)*ht

lemma small_form {Δ : ℤ} (hΔ : ∀ z : ℤ, z ^ 2 ≠ Δ) {d v : ℕ}
    (hd : 0 < d) (hdiv : (d:ℤ) ∣ (v:ℤ)^2 - Δ) :
    let B := 1+|Δ|
    ∃ a b c p q s t : ℤ, c ≠ 0 ∧ |c| ≤ B ∧ 0 ≤ b ∧ b < |c| ∧ |a| ≤ B^2+|Δ| ∧
      0 < q ∧ q ≤ d.sqrt ∧ |s| ≤ (B+1)*d.sqrt ∧ q*t-p*s = 1 ∧
      b^2-a*c = Δ ∧ (d:ℤ) = a*q^2+2*b*q*s+c*s^2 ∧ q*v-p*d = b*q+c*s ∧ |q*v-p*d| ≤ (d.sqrt:ℤ) ∧ Minimal d v q := by
  intro B
  obtain ⟨p,q,hq,hqn,hr,hp,hmin⟩ := primitive_pair d v hd
  obtain ⟨k,hk⟩ := hdiv
  let c := last d v k q p
  have he : (q*v-p*d)^2 - Δ*q^2 = c*d := by
    unfold c last
    linear_combination q^2*hk
  have hc : c ≠ 0 := fun h => nonsq hΔ hq (r := q*v-p*d) (by rw [he,h,zero_mul])
  have hd' : (0:ℤ) < d := by positivity
  have hcB : |c| ≤ B := by
    have hh : (d.sqrt:ℤ)^2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
    apply le_of_mul_le_mul_right _ hd'
    unfold B
    rw [← abs_of_pos hd', ← abs_mul, ← he, abs_of_pos hd', add_mul, one_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_pow, abs_pow, abs_of_pos hq]
    gcongr <;> exact le_trans (by gcongr) hh
  obtain ⟨s,t,ht,hb₀,hb⟩ := choose_basis d v k q p hp hc
  let a := (d:ℤ)*t^2 - 2*v*s*t + k*s^2
  let b := middle d v k q p s t
  have hbB : |b| ≤ B := (abs_of_nonneg hb₀).le.trans (hb.le.trans hcB)
  have hc₁ : 1 ≤ |c| := abs_pos.mpr hc
  obtain ⟨h₁,h₂,h₃⟩ := form_eq hk ht
  change b^2-a*c = Δ at h₁
  change q*v-p*d = b*q+c*s at h₃
  refine ⟨a,b,c,p,q,s,t,hc,hcB,hb₀,hb,?_,hq,hqn,?_,ht,h₁,h₂,h₃,hr,hmin⟩
  · calc
      |a| ≤ |a| * |c| := le_mul_of_one_le_right (abs_nonneg _) hc₁
      _ = |b^2-Δ| := by rw [← abs_mul, ← h₁, sub_sub_cancel]
      _ ≤ |b|^2+|Δ| := by rw [← abs_pow]; exact abs_sub _ _
      _ ≤ _ := by gcongr
  · calc
      |s| ≤ |c| * |s| := le_mul_of_one_le_left (abs_nonneg _) hc₁
      _ = |q*v-p*d-b*q| := by rw [← abs_mul,h₃,add_sub_cancel_left]
      _ ≤ |q*v-p*d|+|b*q| := abs_sub _ _
      _ ≤ (d.sqrt:ℤ)+B*d.sqrt := by rw [abs_mul, abs_of_pos hq]; gcongr
      _ = _ := by ring

lemma phase {d v a b c q s p t : ℤ} (hd : 0 < d) (hq : 0 < q)
    (ht : q*t - p*s = 1) (he : d = a*q^2 + 2*b*q*s + c*s^2)
    (hv : q*v-p*d = b*q+c*s) :
    p*s ≡ -1 [ZMOD q] ∧
    (v:ℝ)/d = p/(q:ℝ) + (b*(q:ℝ)+c*s)/(q*d:ℝ) ∧
    (s ≠ 0 → (v:ℝ)/d = t/(s:ℝ) - (a*(q:ℝ)+b*s)/(s*d:ℝ)) := by
  have h₁ : p*s ≡ -1 [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨-t,by linarith⟩
  have h₂ : (v:ℝ)/d = p/(q:ℝ) + (b*(q:ℝ)+c*s)/(q*d:ℝ) := by
    have h : (q:ℝ)*v-p*d = b*q+c*s := by exact_mod_cast hv
    field_simp
    linarith
  refine ⟨h₁,h₂,?_⟩
  intro hs
  have hh : s*v-t*d = -(a*q+b*s) := by
    apply mul_left_cancel₀ hq.ne'
    linear_combination s*hv - d*ht - he
  have h : (s:ℝ)*v-t*d = -(a*q+b*s) := by exact_mod_cast hh
  field_simp
  linarith

lemma from_form {d Δ a b c q s p t : ℤ}
    (ht : q*t-p*s = 1) (he : d = a*q^2 + 2*b*q*s + c*s^2)
    (hΔ : b^2-a*c = Δ) :
    let v := p*(a*q+b*s) + t*(b*q+c*s)
    d ∣ v^2-Δ ∧ q*v-p*d = b*q+c*s ∧ s*v-t*d = -(a*q+b*s) := by
  dsimp
  rw [he,← hΔ]
  refine ⟨⟨a*p^2+2*b*p*t+c*t^2,?_⟩,?_,?_⟩
  · have hsq : (q*t-p*s)^2 = 1 := by rw [ht,one_pow]
    linear_combination (b^2-a*c)*hsq
  · linear_combination (b*q+c*s)*ht
  · linear_combination -(a*q+b*s)*ht

lemma lattice_iff {d q r s u v z w : ℤ} (hd : d ≠ 0)
    (he : d = q*u+s*r) (hp : d ∣ q*v-r) (ht : d ∣ s*v+u) :
    d ∣ z*v-w ↔ ∃ i j : ℤ, z = i*q+j*s ∧ w = i*r-j*u := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨p,hp⟩ := hp
    obtain ⟨t,ht⟩ := ht
    refine ⟨t*z-s*k,q*k-p*z,?_,?_⟩
    · apply mul_left_cancel₀ hd
      linear_combination z*he + z*q*ht - z*s*hp
    · apply mul_left_cancel₀ hd
      linear_combination w*he + z*r*ht + z*u*hp - (q*u+s*r)*hk
  · rintro ⟨i,j,rfl,rfl⟩
    rw [show (i*q+j*s)*v-(i*r-j*u) = i*(q*v-r)+j*(s*v+u) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right ht _)

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

structure Rep (Δ d v a b c p q s t : ℤ) : Prop where
  qpos : 0 < q
  cne : c ≠ 0
  bpos : 0 ≤ b
  bred : b < |c|
  det : q*t-p*s = 1
  disc : b^2-a*c = Δ
  value : d = a*q^2+2*b*q*s+c*s^2
  root : q*v-p*d = b*q+c*s
  small : |q*v-p*d|^2 ≤ d
  minimal : Minimal d v q

lemma rep_exists {Δ : ℤ} (hΔ : ∀ z : ℤ, z^2 ≠ Δ) {d v : ℕ}
    (hd : 0 < d) (hdiv : (d:ℤ) ∣ (v:ℤ)^2 - Δ) :
    let B := 1+|Δ|
    ∃ a b c p q s t : ℤ, Rep Δ d v a b c p q s t ∧
      |a| ≤ B^2+|Δ| ∧ |c| ≤ B ∧ q ≤ d.sqrt ∧ |s| ≤ (B+1)*d.sqrt := by
  intro B
  obtain ⟨a,b,c,p,q,s,t,hc,hcB,hb₀,hb,ha,hq,hqn,hs,ht,h₁,h₂,h₃,hr,hmin⟩ :=
    small_form hΔ hd hdiv
  have hR : (d.sqrt:ℤ)^2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
  have hsq := (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans hR
  exact ⟨a,b,c,p,q,s,t,⟨hq,hc,hb₀,hb,ht,h₁,h₂,h₃,hsq,hmin⟩,ha,hcB,hqn,hs⟩

lemma unique_rep {Δ d v a b c p q s t a' b' c' p' q' s' t' : ℤ}
    (hd : 4 < d) (x : Rep Δ d v a b c p q s t)
    (y : Rep Δ d v a' b' c' p' q' s' t') :
    a = a' ∧ b = b' ∧ c = c' ∧ p = p' ∧ q = q' ∧ s = s' ∧ t = t' := by
  have hd0 : d ≠ 0 := by omega
  have hq := x.qpos.ne'
  have hqeq := le_antisymm
    (x.minimal q' _ y.qpos y.small ⟨p',by ring⟩)
    (y.minimal q _ x.qpos x.small ⟨p,by ring⟩)
  subst q'
  have hpeq : p = p' := by
    by_contra h
    have h1 : 1 ≤ |p-p'| := abs_pos.mpr (sub_ne_zero.mpr h)
    have h2 : d ≤ |q*v-p*d| + |q*v-p'*d| := by
      calc
        d ≤ |p-p'| * d := le_mul_of_one_le_left (by omega) h1
        _ = |(q*v-p'*d) - (q*v-p*d)| := by
          rw [show q*v-p'*d-(q*v-p*d) = (p-p')*d by ring,abs_mul,abs_of_pos (by omega : 0 < d)]
        _ ≤ _ := (abs_sub _ _).trans_eq (add_comm _ _)
    have h3 := pow_le_pow_left₀ (by omega : 0 ≤ d) h2 2
    nlinarith only [x.small,y.small,h3,sq_nonneg (|q*v-p*d| - |q*v-p'*d|),
      mul_pos (by omega : 0 < d) (by omega : 0 < d-4)]
  subst p'
  have he : c*d = (q*v-p*d)^2-Δ*q^2 := by rw [x.root,x.value,← x.disc]; ring
  have he' : c'*d = (q*v-p*d)^2-Δ*q^2 := by rw [y.root,y.value,← y.disc]; ring
  have hceq := mul_right_cancel₀ hd0 (he.trans he'.symm)
  subst c'
  have hs : s-s' = q*(s*t'-s'*t) := by linear_combination s'*x.det - s*y.det
  have hm : b ≡ b' [ZMOD c] := by
    apply Int.modEq_iff_dvd.mpr
    use s*t'-s'*t
    apply mul_left_cancel₀ hq
    linear_combination x.root - y.root + c*hs
  have hbeq : b = b' := by
    change b % c = b' % c at hm
    rwa [← Int.emod_abs, ← Int.emod_abs b', Int.emod_eq_of_lt x.bpos x.bred,
      Int.emod_eq_of_lt y.bpos y.bred] at hm
  subst b'
  have hseq : s = s' := mul_left_cancel₀ x.cne (by linarith [x.root,y.root])
  subst s'
  have ha : a = a' := mul_right_cancel₀ x.cne (by linarith [x.disc,y.disc])
  have ht : t = t' := mul_left_cancel₀ hq (by linarith [x.det,y.det])
  exact ⟨ha,rfl,rfl,rfl,rfl,rfl,ht⟩

lemma coeff_bound {d R M x y z w k : ℤ} (hd : 0 < d) (hR : R^2 ≤ d) (hM : 0 ≤ M)
    (hx : |x| ≤ M*R) (hy : |y| ≤ M*R) (hz : |z| ≤ R) (hw : |w| ≤ R)
    (hk : k*d = x*z+y*w) : |k| ≤ 2*M := by
  have hMR := (abs_nonneg _).trans hx
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = |x*z+y*w| := by rw [← hk,abs_mul,abs_of_pos hd]
    _ ≤ |x| * |z| + |y| * |w| := by rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
    _ ≤ M*R*R + M*R*R := by gcongr
    _ = 2*M*R^2 := by ring
    _ ≤ _ := by gcongr

lemma minimal_iff {d R M v q r s u : ℤ}
    (hd : 0 < d) (hR : R^2 ≤ d) (hR' : d < (R+1)^2) (hM : 0 ≤ M)
    (hq : 0 < q) (hqR : q ≤ R) (hr : |r| ≤ R) (hs : |s| ≤ M*R) (hu : |u| ≤ M*R)
    (he : d = q*u+s*r) (hp : d ∣ q*v-r) (ht : d ∣ s*v+u) :
    Minimal d v q ↔ ∀ i j : ℤ, |i| ≤ 2*M → |j| ≤ 2 →
      0 < i*q+j*s → |i*r-j*u|^2 ≤ d → q ≤ i*q+j*s := by
  constructor
  · intro hm i j _ _ hz hw
    exact hm _ _ hz hw ((lattice_iff hd.ne' he hp ht).mpr ⟨i,j,rfl,rfl⟩)
  · intro h z w hz hw hv
    by_cases hzq : q ≤ z
    · exact hzq
    have hzR : |z| ≤ R := by rw [abs_of_pos hz]; omega
    have hwR : |w| ≤ R := by
      by_contra! hlt
      have : R+1 ≤ |w| := by omega
      nlinarith
    obtain ⟨i,j,hi,hj⟩ := (lattice_iff hd.ne' he hp ht).mp hv
    have hi' : |i| ≤ 2*M := by
      apply coeff_bound hd hR hM hu hs hzR hwR
      rw [hi,hj,he]
      ring
    have hj' : |j| ≤ 2 := by
      have h₁ : |r| ≤ 1*R := by simpa using hr
      have h₂ : |-q| ≤ 1*R := by simpa [abs_of_pos hq] using hqR
      have h₃ := coeff_bound hd hR zero_le_one h₁ h₂ hzR hwR
        (k := j) (by rw [hi,hj,he]; ring)
      simpa using h₃
    rw [hi] at hz ⊢
    rw [hj] at hw
    exact h i j hi' hj' hz hw

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def triples (n h : ℕ) :=
  (Icc 1 n).sigma fun l => l.divisors ×ˢ {h.gcd l}

def factors (n h : ℕ) :=
  (h.divisors ×ˢ h.divisors ×ˢ Icc 1 n).sigma fun u => Icc 1 (n / (u.1*u.2.1*u.2.2))

def pack (i : Σ _ : ℕ × ℕ × ℕ, ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨i.1.1*i.1.2.1*i.1.2.2*i.2, i.1.1*i.1.2.2, i.1.1*i.1.2.1⟩

lemma cover_triples (n h : ℕ) (hh : 0 < h) :
    triples n h ⊆ (factors n h).image pack := by
  rintro ⟨l,d,g⟩ hi
  obtain ⟨hl,hde⟩ := mem_sigma.mp hi
  obtain ⟨hd,hg⟩ := mem_product.mp hde
  have hg' : g = h.gcd l := mem_singleton.mp hg
  obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
  obtain ⟨e,he⟩ := Nat.dvd_of_mem_divisors hd
  change l = d * e at he
  have hgl : g ∣ d*e := he ▸ (hg'.symm ▸ Nat.gcd_dvd_right h l : g ∣ l)
  obtain ⟨a,b,⟨c,hc⟩,⟨k,hk⟩,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hgl
  have hdv : a*b ∣ h := by rw [← hab,hg']; exact Nat.gcd_dvd_left h l
  have ha := Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right a b) hdv,hh.ne'⟩
  have hb := Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left b a) hdv,hh.ne'⟩
  have heq : l = a*b*c*k := by rw [he,hc,hk]; ring
  have hp : 0 < a*b*c*k := heq ▸ hl₁
  have hc' : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hab' : 0 < a*b*c := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hp; omega)
  have hcn : c ≤ n := (Nat.le_of_dvd hp (by use a*b*k; ring : c ∣ a*b*c*k)).trans
    (heq ▸ hl₂)
  refine mem_image.mpr ⟨⟨(a,b,c),k⟩,?_,?_⟩
  · refine mem_sigma.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_Icc.mpr ⟨hc',hcn⟩⟩⟩,
      mem_Icc.mpr ⟨hk',(Nat.le_div_iff_mul_le hab').mpr ?_⟩⟩
    rw [mul_comm k, ← heq]
    exact hl₂
  · unfold pack
    dsimp
    rw [← heq,← hc,← hab]

lemma count_factor (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑ _k ∈ Icc 1 (n/(a*b*c)), √((a*b:ℕ):ℝ)) ≤
    (√(a:ℝ))⁻¹ * (√(b:ℝ))⁻¹ * n * (c:ℝ)⁻¹ := by
  have hle : ((n/(a*b*c) : ℕ):ℝ) ≤ (n:ℝ)/(a*b*c) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n (a*b*c)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hle (sqrt_nonneg _)).trans_eq
  rw [Nat.cast_mul,sqrt_mul (by positivity)]
  field_simp
  simp [sq_sqrt]

lemma hooley_average (n h : ℕ) (hh : 0 < h) :
    ∑ l ∈ Icc 1 n, √((h.gcd l:ℕ):ℝ) * l.divisors.card ≤
      divisorWeight h ^ 2 * n * ∑ c ∈ Icc 1 n, (c:ℝ)⁻¹ := by
  let f := fun i : Σ _ : ℕ, ℕ × ℕ => √(i.2.2:ℝ)
  calc
    _ = ∑ i ∈ triples n h, f i := by
      rw [triples,sum_sigma]
      simp [f,mul_comm]
    _ ≤ ∑ i ∈ (factors n h).image pack, f i :=
      sum_le_sum_of_subset_of_nonneg (cover_triples n h hh) (fun i _ _ => sqrt_nonneg _)
    _ ≤ ∑ i ∈ factors n h, f (pack i) := sum_image_le_of_nonneg (fun i _ => sqrt_nonneg _)
    _ ≤ ∑ a ∈ h.divisors, ∑ b ∈ h.divisors, ∑ c ∈ Icc 1 n,
          (√(a:ℝ))⁻¹ * (√(b:ℝ))⁻¹ * n * (c:ℝ)⁻¹ := by
      rw [factors, sum_sigma, sum_product]
      apply sum_le_sum
      intro a ha
      rw [sum_product]
      apply sum_le_sum
      intro b hb
      apply sum_le_sum
      intro c hc
      exact count_factor n a b c (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
        (mem_Icc.mp hc).1
    _ = _ := by
      simp only [divisorWeight, ← mul_sum, ← sum_mul, sq]

end Discr
end

noncomputable section
namespace Discr
open MeasureTheory (volume)
open Finset Real intervalIntegral OMA.S_mo_370941

def columns (f : Polynomial ℤ) (B C : ℝ) : Prop :=
  ∀ N h : ℕ, 2 ≤ N → 0 < h → 3 * X h < N →
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ B * (N:ℝ)^(1/2:ℝ) ∧
    ‖exponentialSum f N h - exponentialSum f (N/2) h‖ ≤
      C * (N:ℝ)^(1/4:ℝ) * (1+h/(N:ℝ)) * log N *
      ∑ l ∈ Icc 1 n, √((h.gcd l:ℕ):ℝ) * l.divisors.card

lemma harmonic_scaled {N n : ℕ} {B : ℝ} (hB : 0 < B) (hN : 2 ≤ N) (hn : 0 < n)
    (hle : (n:ℝ) ≤ B * (N:ℝ)^(1/2:ℝ)) :
    ∑ c ∈ Icc 1 n, (c:ℝ)⁻¹ ≤ (3 + 2*B) * log N := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have h' := log_le_log (by positivity) hle
  rw [log_mul hB.ne' (by positivity), log_rpow (by positivity)] at h'
  linarith [log_le_sub_one_of_pos hB, log_lower hN,
    mul_le_mul_of_nonneg_left (log_lower hN) hB.le]

lemma scale_identity {N : ℕ} (hN : 2 ≤ N) (h : ℕ) :
    (N:ℝ)^(1/4:ℝ) * (1+h/(N:ℝ)) * (N:ℝ)^(1/2:ℝ) = P N + Q N h := by
  have hp : 0 < (N:ℝ) := by positivity
  have h₁ : (N:ℝ)^(1/4:ℝ) * (N:ℝ)^(1/2:ℝ) = P N := by
    unfold P
    rw [← rpow_add hp]
    norm_num
  have h₂ : P N * (N:ℝ)^(1/4:ℝ) = N := by
    unfold P
    rw [← rpow_add hp]
    norm_num
  rw [mul_right_comm, h₁, Q]
  field_simp
  linear_combination (h:ℝ)*h₂

lemma shell_of_columns {f : Polynomial ℤ} {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hc : columns f B C) : Shell f (C * B * (3 + 2*B)) := by
  intro N h hN hh hx
  obtain ⟨n,hn,hle,hw⟩ := hc N h hN hh hx
  have hl : 0 ≤ log N := by linarith [log_lower hN]
  have hharm := harmonic_scaled hB hN hn hle
  have hh0 : 0 ≤ ∑ c ∈ Icc 1 n, (c:ℝ)⁻¹ := by positivity
  have hsum : (∑ l ∈ Icc 1 n, √((h.gcd l:ℕ):ℝ) * l.divisors.card) ≤
      divisorWeight h ^ 2 * (B * (N:ℝ)^(1/2:ℝ)) * ((3+2*B)*log N) := by
    apply (hooley_average n h hh).trans
    gcongr
  refine hw.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  rw [W, ← scale_identity hN]
  ring

theorem reduce_columns (hc : ∀ Δ : ℤ, (∀ z : ℤ, z^2 ≠ Δ) →
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ columns (quad Δ) B C) :
    type_of% @OMA.S_mo_370941.main := by
  apply reduction
  intro Δ hΔ
  obtain ⟨B,C,hB,hC,h⟩ := hc Δ hΔ
  exact ⟨_,by positivity,shell_of_columns hB hC h⟩

end Discr
end

noncomputable section
namespace Discr
open Finset
open scoped Classical

def Segment (s : Finset ℤ) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, ∀ y : ℤ, x ≤ y → y ≤ z → y ∈ s

def Cut (P : ℤ → Prop) (K : ℝ) : Prop :=
  ∀ (s : Finset ℤ) (f : ℤ → ℂ) (B : ℝ), Segment s → 0 ≤ B →
    (∀ t ⊆ s, Segment t → ‖∑ x ∈ t, f x‖ ≤ B) →
    ‖∑ x ∈ s.filter P, f x‖ ≤ K * B

variable {P Q : ℤ → Prop} {K L : ℝ}

lemma filter_change (s : Finset ℤ) (R : ℤ → Prop) (D E : DecidablePred R) :
    @filter ℤ R D s = @filter ℤ R E s := by rw [Subsingleton.elim D E]

lemma Cut.congr (h : Cut P K) (he : ∀ x, P x ↔ Q x) : Cut Q K := by
  rwa [show Q = P from funext fun x => propext (he x).symm]

lemma Cut.mono (h : Cut P K) (hle : K ≤ L) : Cut P L := by
  intro s f B hs hb hf
  exact (h s f B hs hb hf).trans (mul_le_mul_of_nonneg_right hle hb)

lemma Cut.inter (hp : Cut P K) (hq : Cut Q L) (hl : 0 ≤ L) :
    Cut (fun x => P x ∧ Q x) (K*L) := by
  intro s f B hs hb hf
  let g (x : ℤ) := if Q x then f x else 0
  have h (t : Finset ℤ) : ∑ x ∈ t, g x = ∑ x ∈ t.filter Q, f x :=
    (sum_filter _ _).symm
  have he : (s.filter P).filter Q = @filter ℤ (fun x => P x ∧ Q x) (fun _ => Classical.propDecidable _) s :=
    (filter_filter P Q s).trans (filter_change _ _ _ _)
  rw [← he, ← h, mul_assoc]
  apply hp _ _ _ hs (by positivity)
  intro t ht ht'
  rw [h]
  exact hq t f B ht' hb (fun u hu => hf u (Subset.trans hu ht))

lemma Cut.compl (hp : Cut P K) : Cut (fun x => ¬ P x) (1+K) := by
  intro s f B hs hb hf
  have he := sum_filter_add_sum_filter_not s P f
  have he' : s.filter (fun x => ¬ P x) = @filter ℤ (fun x => ¬ P x) (fun _ => Classical.propDecidable _) s :=
    filter_change _ _ _ _
  rw [← he',show ∑ x ∈ s.filter (fun x => ¬P x), f x =
    ∑ x ∈ s, f x - ∑ x ∈ s.filter P, f x by rw [← he, add_sub_cancel_left],
    add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf s (Subset.refl _) hs) (hp s f B hs hb hf))

lemma cut_segment (hp : ∀ x z y : ℤ, x ≤ y → y ≤ z → P x → P z → P y) :
    Cut P 1 := by
  intro s f B hs _ hf
  rw [one_mul]
  apply hf _ (filter_subset _ _)
  intro x hx z hz y hxy hyz
  obtain ⟨hx,hp₁⟩ := mem_filter.mp hx
  obtain ⟨hz,hp₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hs x hx z hz y hxy hyz,hp x z y hxy hyz hp₁ hp₂⟩

lemma cut_all {ι : Type} (u : Finset ι) (P : ι → ℤ → Prop)
    (hK : 0 ≤ K) (h : ∀ i ∈ u, Cut (P i) K) :
    Cut (fun x => ∀ i ∈ u, P i x) (K^u.card) := by
  induction u using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    apply cut_segment
    simp
  | @insert i u hi ih =>
    rw [card_insert_of_notMem hi,pow_succ']
    apply ((h i (mem_insert_self _ _)).inter
      (ih fun j hj => h j (mem_insert_of_mem hj)) (by positivity)).congr
    simp

def Quadr (f : ℤ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ x : ℤ, f x = a*x^2 + b*x + c

def Aff (f : ℤ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x : ℤ, f x = a*x + b

lemma Aff.plus {f g} (hf : Aff f) (hg : Aff g) : Aff (fun x => f x + g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact ⟨a+c,b+d,fun x => by dsimp only; rw [h,k]; ring⟩

lemma Aff.scale {f} (hf : Aff f) (c : ℝ) : Aff (fun x => c*f x) := by
  obtain ⟨a,b,h⟩ := hf
  exact ⟨c*a,c*b,fun x => by dsimp only; rw [h]; ring⟩

lemma Aff.quad {f} (hf : Aff f) : Quadr f := by
  obtain ⟨a,b,h⟩ := hf
  exact ⟨0,a,b,fun x => by rw [h]; ring⟩

lemma Aff.prod {f g} (hf : Aff f) (hg : Aff g) : Quadr (fun x => f x * g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact ⟨a*c,a*d+b*c,b*d,fun x => by dsimp only; rw [h,k]; ring⟩

lemma Quadr.plus {f g} (hf : Quadr f) (hg : Quadr g) : Quadr (fun x => f x + g x) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  exact ⟨a+d,b+e,c+k,fun x => by dsimp only; rw [h,l]; ring⟩

lemma Quadr.scale {f} (hf : Quadr f) (r : ℝ) : Quadr (fun x => r*f x) := by
  obtain ⟨a,b,c,h⟩ := hf
  exact ⟨r*a,r*b,r*c,fun x => by dsimp only; rw [h]; ring⟩

lemma cut_le {f g} (hf : Quadr f) (hg : Quadr g) : Cut (fun x => f x ≤ g x) 2 := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  have aux (x z y : ℤ) :
      ((z:ℝ)-x)*(f y-g y) = (z-y:ℝ)*(f x-g x) + (y-x:ℝ)*(f z-g z)
        - (a-d)*(z-y:ℝ)*(y-x:ℝ)*((z:ℝ)-x) := by
    simp only [h,l]
    ring
  rcases le_total d a with ha|ha
  · apply Cut.mono (K := 1) _ (by norm_num)
    apply cut_segment
    intro x z y hxy hyz hx hz
    rcases eq_or_lt_of_le (hxy.trans hyz) with he|he
    · rwa [show y = x by omega]
    have h₁ : (0:ℝ) ≤ z-y := by exact sub_nonneg.mpr (by exact_mod_cast hyz)
    have h₂ : (0:ℝ) ≤ y-x := by exact sub_nonneg.mpr (by exact_mod_cast hxy)
    have h₃ : (0:ℝ) < z-x := by exact sub_pos.mpr (by exact_mod_cast he)
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ h₃
    rw [aux]
    exact sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁ (sub_nonpos.mpr hx))
      (mul_nonpos_of_nonneg_of_nonpos h₂ (sub_nonpos.mpr hz))).trans
        (by have := sub_nonneg.mpr ha; positivity))
  · have hc : Cut (fun x => g x < f x) 1 := by
      apply cut_segment
      intro x z y hxy hyz hx hz
      rcases eq_or_lt_of_le hxy with he|he
      · rwa [← he]
      have h₁ : (0:ℝ) ≤ z-y := sub_nonneg.mpr (by exact_mod_cast hyz)
      have h₂ : (0:ℝ) < y-x := sub_pos.mpr (by exact_mod_cast he)
      have h₃ : (0:ℝ) < z-x := sub_pos.mpr (by exact_mod_cast he.trans_le hyz)
      apply sub_pos.mp
      apply pos_of_mul_pos_right _ h₃.le
      rw [aux]
      exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) h₁) h₂.le) h₃.le).trans_lt
            (add_pos_of_nonneg_of_pos (mul_nonneg h₁ (sub_pos.mpr hx).le)
              (mul_pos h₂ (sub_pos.mpr hz))))
    exact (hc.compl.congr (fun _ => not_lt)).mono (by norm_num)

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

def osc (t : ℝ) := Complex.exp (↑t * Complex.I)

lemma osc_add (t u : ℝ) : osc (t+u) = osc t * osc u := by
  rw [osc,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

lemma osc_norm (t : ℝ) : ‖osc t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma osc_dist {t u : ℝ} (h : t ≤ u) : ‖osc t - osc u‖ ≤ u-t := by
  rw [norm_sub_rev,show osc u - osc t = (osc (u-t)-1)*osc t by
    rw [sub_mul,one_mul,← osc_add,sub_add_cancel],norm_mul,osc_norm,mul_one]
  unfold osc
  rw [mul_comm]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-t))

def Below (s : Finset ℤ) (f : ℤ → ℂ) (t : ℤ → ℝ) (B : ℝ) :=
  ∀ z : ℝ, ‖∑ x ∈ s.filter (fun x => t x < z), f x‖ ≤ B

lemma Below.full {s f t B} (hf : Below s f t B) {b : ℝ} (hb : ∀ x ∈ s, t x ≤ b) :
    ‖∑ x ∈ s, f x‖ ≤ B := by
  have h := hf (b+1)
  rwa [filter_true_of_mem (fun x hx => lt_of_le_of_lt (hb x hx) (lt_add_one _))] at h

lemma abel_aux (f : ℤ → ℂ) (t : ℤ → ℝ) {B a : ℝ} (hB : 0 ≤ B) (s : Finset ℤ)
    (hf : Below s f t B) {b : ℝ} (hab : a ≤ b) (ht : ∀ x ∈ s, a ≤ t x ∧ t x ≤ b) :
    ‖∑ x ∈ s, f x * (osc (t x) - osc b)‖ ≤ B * (b-a) := by
  induction s using Finset.strongInductionOn generalizing b
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using mul_nonneg hB (sub_nonneg.mpr hab)
    obtain ⟨y,hy,hmax⟩ := exists_max_image s t hs
    obtain ⟨ha,hb⟩ := ht y hy
    let u := s.filter fun x => t x < t y
    have hu : u ⊂ s := ⟨filter_subset _ _,fun h => (lt_irrefl _ (mem_filter.mp (h hy)).2)⟩
    have hu' : Below u f t B := by
      intro z
      unfold u
      rw [filter_filter]
      simpa only [lt_min_iff] using hf (min (t y) z)
    have he : ∑ x ∈ s, f x * (osc (t x) - osc b) =
        (∑ x ∈ u, f x * (osc (t x) - osc (t y))) +
        (∑ x ∈ s, f x) * (osc (t y) - osc b) := by
      have he' : ∑ x ∈ u, f x * (osc (t x) - osc (t y)) =
          ∑ x ∈ s, f x * (osc (t x) - osc (t y)) := by
        apply sum_subset hu.1
        intro x hx hn
        have h : t x = t y := le_antisymm (hmax x hx)
          (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩))
        simp [h]
      rw [he',sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,show B*(b-a) = B*(t y-a)+B*(b-t y) by ring]
    exact add_le_add (ih u hu hu' ha (fun x hx =>
      ⟨(ht _ (hu.1 hx)).1,hmax _ (hu.1 hx)⟩))
      (mul_le_mul (hf.full (fun x hx => (ht x hx).2)) (osc_dist hb) (norm_nonneg _) hB)

lemma abel {s f t B} (hf : Below s f t B) (hB : 0 ≤ B) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ x ∈ s, |t x| ≤ A) :
    ‖∑ x ∈ s, f x * osc (t x)‖ ≤ B * (1+2*A) := by
  have he : ∑ x ∈ s, f x * osc (t x) =
      (∑ x ∈ s, f x * (osc (t x) - osc A)) + (∑ x ∈ s, f x) * osc A := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,osc_norm,mul_one,show B*(1+2*A) = B*(A- -A) + B by ring]
  exact add_le_add (abel_aux _ _ hB _ hf (by linarith) (fun x hx => abs_le.mp (ht x hx)))
    (hf.full (fun x hx => (abs_le.mp (ht x hx)).2))

lemma rational_abel {s : Finset ℤ} {P : ℤ → Prop} [DecidablePred P]
    {K B A : ℝ} {f : ℤ → ℂ} {r d : ℤ → ℝ} (hs : Segment s) (hp : Cut P K)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (ha : 0 ≤ A) (hr : Quadr r) (hd : Quadr d)
    (hf : ∀ u ⊆ s, Segment u → ‖∑ x ∈ u, f x‖ ≤ B)
    (h : ∀ x ∈ s, P x → 0 < d x ∧ |r x / d x| ≤ A) :
    ‖∑ x ∈ s.filter P, f x * osc (r x / d x)‖ ≤ K*3*B * (1+2*A) := by
  refine abel (t := fun x => r x / d x) (B := K*3*B) ?_ (by positivity) ha ?_
  swap
  · intro x hx
    exact (h x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2
  intro z
  have hc := hp.inter (cut_le (hd.scale z) hr).compl (by norm_num)
  have he : ((s.filter P).filter (fun x => r x / d x < z)) =
      @filter ℤ (fun x => P x ∧ ¬z*d x ≤ r x) (fun _ => Classical.propDecidable _) s := by
    ext x
    simp only [mem_filter, and_assoc,not_le]
    exact and_congr_right fun hx => and_congr_right fun hpx => div_lt_iff₀ (h x hx hpx).1
  dsimp only
  rw [he, show (3:ℝ) = 1+2 by norm_num]
  exact hc _ _ _ hs hb hf

end Discr
end

noncomputable section
namespace Discr
open Finset
open scoped Classical

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

def Form.r (F : Form) (q s : ℤ) := F.b*q+F.c*s
def Form.u (F : Form) (q s : ℤ) := F.a*q+F.b*s
def Form.d (F : Form) (q s : ℤ) := q*F.u q s+s*F.r q s
def Form.size (F : Form) := 1+|F.a|+|F.b|+|F.c|

lemma Form.expand (F : Form) (q s : ℤ) :
    F.d q s = F.a*q^2+2*F.b*q*s+F.c*s^2 := by unfold d u r; ring

def Form.OK (F : Form) (Δ : ℤ) :=
  F.c ≠ 0 ∧ 0 ≤ F.b ∧ F.b < |F.c| ∧ F.b^2 - F.a*F.c = Δ

def trials (M : ℤ) := Icc (-(2*M)) (2*M) ×ˢ Icc (-2:ℤ) 2

def region (F : Form) (N : ℕ) (q s : ℤ) : Prop :=
  1 ≤ q ∧ 5 ≤ F.d q s ∧ (N:ℤ) < 2*F.d q s ∧ F.d q s ≤ N ∧
  q^2 ≤ F.d q s ∧ (F.r q s)^2 ≤ F.d q s ∧
  ∀ w ∈ trials (F.size^2),
    ¬(1 ≤ w.1*q+w.2*s ∧ w.1*q+w.2*s < q ∧ (w.1*F.r q s-w.2*F.u q s)^2 ≤ F.d q s)

lemma Form.big (F : Form) : 1 ≤ F.size := by
  unfold size
  linarith [abs_nonneg F.a,abs_nonneg F.b,abs_nonneg F.c]

lemma Form.residue_bound (F : Form) {q s m : ℤ} (hq : |q| ≤ m) (hs : |s| ≤ m) :
    |F.r q s| ≤ F.size*m ∧ |F.u q s| ≤ F.size*m := by
  have hm := (abs_nonneg q).trans hq
  have aux (a b : ℤ) (h : |a|+|b| ≤ F.size) : |a*q+b*s| ≤ F.size*m := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hs (abs_nonneg b))).trans
      (by rw [← add_mul]; gcongr)
  exact ⟨aux _ _ (by unfold size; linarith [abs_nonneg F.a]),
    aux _ _ (by unfold size; linarith [abs_nonneg F.c])⟩

lemma Form.basis_bound (F : Form) {q s R : ℤ} (hc : F.c ≠ 0) (hq : |q| ≤ R)
    (hr : |F.r q s| ≤ R) :
    |s| ≤ F.size*R ∧ |F.u q s| ≤ F.size^2*R := by
  have hR := (abs_nonneg _).trans hq
  have hs : |s| ≤ F.size*R := by
    calc
      _ ≤ |F.c| *|s| := le_mul_of_one_le_left (abs_nonneg _) (abs_pos.mpr hc)
      _ = |F.r q s - F.b*q| := by rw [← abs_mul,r,add_sub_cancel_left]
      _ ≤ |F.r q s| + |F.b*q| := abs_sub _ _
      _ ≤ R + |F.b| *R := by rw [abs_mul]; gcongr
      _ = (1+|F.b|)*R := by ring
      _ ≤ _ := by gcongr; unfold size; linarith [abs_nonneg F.a,abs_nonneg F.c]
  have hq' := hq.trans (le_mul_of_one_le_left hR F.big)
  exact ⟨hs,by rw [sq,mul_assoc]; exact (F.residue_bound hq' hs).2⟩

lemma sq_floor {d : ℕ} {x : ℤ} (h : x^2 ≤ d) : |x| ≤ (d.sqrt:ℤ) := by
  have hx : x.natAbs^2 ≤ d := by
    have hh : ((x.natAbs:ℤ))^2 ≤ d := by rwa [Int.natCast_natAbs,sq_abs]
    exact_mod_cast hh
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.le_sqrt.mpr (by simpa [sq] using hx)

lemma region_iff {F : Form} {d N : ℕ} {q s v p t : ℤ}
    (hc : F.c ≠ 0) (hd : F.d q s = d) (hq : 0 < q)
    (hqd : q^2 ≤ d) (hr : (F.r q s)^2 ≤ d)
    (hp : q*v-p*d = F.r q s) (ht : s*v-t*d = -F.u q s) :
    region F N q s ↔ 4 < d ∧ N/2 < d ∧ d ≤ N ∧ Minimal d v q := by
  have hqR := sq_floor hqd
  have hrR := sq_floor hr
  obtain ⟨hs,hu⟩ := F.basis_bound hc hqR hrR
  have hss : |s| ≤ F.size^2*d.sqrt := hs.trans (by
    gcongr
    nlinarith [F.big])
  have hpos : 0 < (d:ℤ) := by nlinarith
  have hm := minimal_iff (v := v) hpos (R := d.sqrt) (by exact_mod_cast Nat.sqrt_le' d)
    (by exact_mod_cast Nat.lt_succ_sqrt' d) (sq_nonneg F.size) hq
    ((le_abs_self q).trans hqR) hrR hss hu hd.symm ⟨p,by linarith⟩ ⟨t,by linarith⟩
  unfold region
  rw [hd,hm]
  simp only [trials,mem_product,mem_Icc,Prod.forall,abs_le,sq_abs]
  constructor
  · rintro ⟨_,hd₁,hd₂,hd₃,_,_,h⟩
    refine ⟨by omega,by omega,by omega,?_⟩
    intro i j hi hj hz hw
    exact le_of_not_gt fun hlt => h i j ⟨hi,hj⟩ ⟨hz,hlt,hw⟩
  · rintro ⟨hd₁,hd₂,hd₃,h⟩
    refine ⟨hq,by omega,by omega,by omega,hqd,hr,?_⟩
    rintro i j ⟨hi,hj⟩ ⟨hz,hlt,hw⟩
    exact not_lt.mpr (h i j hi hj hz hw) hlt

lemma normalize_basis {q s : ℤ} (F : Form) (h : IsCoprime q s) (hd : 0 < F.d q s) :
    ∃ v p t : ℤ, 0 < v ∧ v ≤ F.d q s ∧ q*t-p*s = 1 ∧
      v = p*F.u q s+t*F.r q s := by
  obtain ⟨t,p,hp⟩ := h
  let v := -p*F.u q s+t*F.r q s
  let d := F.d q s
  let k := (v-1)/d
  refine ⟨(v-1)%d+1,-p-k*q,t-k*s,?_,?_,by linarith,?_⟩
  · have := Int.emod_nonneg (v-1) hd.ne'
    unfold d
    omega
  · have := Int.emod_lt_of_pos (v-1) hd
    unfold d
    omega
  · rw [Int.emod_def]
    unfold k d v Form.d
    ring

lemma realize {F : Form} {Δ : ℤ} {N : ℕ} {q s : ℤ}
    (hf : F.OK Δ) (hg : region F N q s) (h : IsCoprime q s) :
    ∃ d v : ℕ, ∃ p t : ℤ, 4 < d ∧ N/2 < d ∧ d ≤ N ∧ 0 < v ∧ v ≤ d ∧
      (d:ℤ) ∣ (v:ℤ)^2-Δ ∧ Rep Δ d v F.a F.b F.c p q s t := by
  have hd : 0 < F.d q s := lt_of_lt_of_le (by decide) hg.2.1
  obtain ⟨v,p,t,hv,hv',ht,rfl⟩ := normalize_basis F h hd
  obtain ⟨hdiv,hp,hu⟩ := from_form ht (F.expand q s) hf.2.2.2
  obtain ⟨d,he⟩ := Int.eq_ofNat_of_zero_le hd.le
  obtain ⟨v,he'⟩ := Int.eq_ofNat_of_zero_le hv.le
  rw [he',he] at hv'
  rw [he'] at hv
  change (F.d q s) ∣ (p*F.u q s+t*F.r q s)^2-Δ at hdiv
  change q*(p*F.u q s+t*F.r q s)-p*F.d q s = F.r q s at hp
  change s*(p*F.u q s+t*F.r q s)-t*F.d q s = -F.u q s at hu
  rw [he',he] at hdiv hp hu
  have hqd := hg.2.2.2.2.1
  have hr := hg.2.2.2.2.2.1
  rw [he] at hqd hr
  obtain ⟨h₁,h₂,h₃,hm⟩ := (region_iff hf.1 he hg.1 hqd hr hp hu).mp hg
  exact ⟨d,v,p,t,h₁,h₂,h₃,by omega,by omega,hdiv,hg.1,hf.1,hf.2.1,hf.2.2.1,ht,
    hf.2.2.2,he.symm.trans (F.expand q s),hp,by rw [hp,sq_abs]; exact hr,hm⟩

end Discr
end

noncomputable section
namespace Discr
open Finset
open scoped Classical

def IA (f : ℤ → ℤ) := Aff (fun x => (f x:ℝ))
def IQ (f : ℤ → ℤ) := Quadr (fun x => (f x:ℝ))

variable {f g : ℤ → ℤ}

lemma IA.const (a : ℤ) : IA (fun _ => a) := ⟨0,a,by simp⟩
lemma IA.id : IA (fun x => x) := ⟨1,0,by simp⟩
lemma IA.quad (hf : IA f) : IQ f := Aff.quad hf

lemma IA.lin (hf : IA f) (hg : IA g) (a b : ℤ) :
    IA (fun x => a*f x + b*g x) := by
  unfold IA
  push_cast
  exact ((Aff.scale hf a).plus (Aff.scale hg b))

lemma IA.sq (hf : IA f) : IQ (fun x => f x ^ 2) := by
  unfold IQ
  simp only [Int.cast_mul,pow_two]
  exact Aff.prod hf hf

lemma IQ.twice (hf : IQ f) : IQ (fun x => 2*f x) := by
  unfold IQ
  push_cast
  exact Quadr.scale hf 2

lemma IQ.le (hf : IQ f) (hg : IQ g) : Cut (fun x => f x ≤ g x) 2 :=
  (cut_le hf hg).congr fun _ => Int.cast_le

lemma IQ.lt (hf : IQ f) (hg : IQ g) : Cut (fun x => f x < g x) 3 :=
  ((hg.le hf).compl.congr fun _ => not_le).mono (by norm_num)

section
variable {q s : ℤ → ℤ}

lemma Form.r_aff (F : Form) (hq : IA q) (hs : IA s) :
    IA (fun x => F.r (q x) (s x)) := hq.lin hs _ _

lemma Form.u_aff (F : Form) (hq : IA q) (hs : IA s) :
    IA (fun x => F.u (q x) (s x)) := hq.lin hs _ _

lemma Form.d_quad (F : Form) (hq : IA q) (hs : IA s) :
    IQ (fun x => F.d (q x) (s x)) := by
  unfold IQ Form.d
  push_cast
  exact (Aff.prod hq (F.u_aff hq hs)).plus (Aff.prod hs (F.r_aff hq hs))

def Form.cost (F : Form) : ℝ := 2*(2*(3*(2*(2*(2*13^(trials (F.size^2)).card)))))

lemma Form.cost_pos (F : Form) : 0 < F.cost := by unfold cost; positivity

lemma cut_region (F : Form) (N : ℕ) (hq : IA q) (hs : IA s) :
    Cut (fun x => region F N (q x) (s x)) F.cost := by
  have hd := F.d_quad hq hs
  have hr := F.r_aff hq hs
  have hu := F.u_aff hq hs
  let A (w : ℤ × ℤ) (x : ℤ) := w.1*q x+w.2*s x
  let B (w : ℤ × ℤ) (x : ℤ) := w.1*F.r (q x) (s x)-w.2*F.u (q x) (s x)
  have hh (w : ℤ × ℤ) (_ : w ∈ trials (F.size^2)) :
      Cut (fun x => ¬(1 ≤ A w x ∧ A w x < q x ∧ B w x ^ 2 ≤ F.d (q x) (s x))) 13 := by
    have ha : IA (A w) := hq.lin hs _ _
    have hb : IA (B w) := by
      simpa only [B,neg_mul,sub_eq_add_neg] using hr.lin hu w.1 (-w.2)
    exact (((IA.const 1).quad.le ha.quad).inter
      ((ha.quad.lt hq.quad).inter (hb.sq.le hd) (by norm_num)) (by norm_num)).compl.mono
      (by norm_num)
  have h := cut_all (trials (F.size^2)) _ (by norm_num : (0:ℝ) ≤ 13) hh
  exact ((IA.const 1).quad.le hq.quad).inter
    (((IA.const 5).quad.le hd).inter
      (((IA.const N).quad.lt hd.twice).inter
        ((hd.le (IA.const N).quad).inter
          ((hq.sq.le hd).inter ((hr.sq.le hd).inter h (by positivity)) (by positivity))
            (by positivity)) (by positivity)) (by positivity)) (by positivity)

end

inductive Axis
  | horiz
  | pos
  | neg

def axes : Finset Axis := by classical exact {Axis.horiz,Axis.pos,Axis.neg}

lemma in_axes (e : Axis) : e ∈ axes := by cases e <;> simp [axes]

def Axis.q : Axis → ℤ → ℤ → ℤ
  | horiz,m,_ => m
  | _,_,x => x

def Axis.s : Axis → ℤ → ℤ → ℤ
  | horiz,_,x => x
  | pos,m,_ => m
  | neg,m,_ => -m

def Axis.win : Axis → ℤ → Finset ℤ
  | horiz,m => Icc (-m) m
  | _,m => Icc 1 (m-1)

def Axis.sign : Axis → ℤ
  | pos => 1
  | _ => -1

def Axis.err (e : Axis) (F : Form) (m x : ℤ) :=
  match e with
  | horiz => F.r m x
  | pos => -F.u x m
  | neg => F.u x (-m)

lemma Axis.affine (e : Axis) (m : ℤ) : IA (e.q m) ∧ IA (e.s m) := by
  cases e
  · exact ⟨IA.const _,IA.id⟩
  · exact ⟨IA.id,IA.const _⟩
  · exact ⟨IA.id,IA.const _⟩

lemma Axis.err_aff (e : Axis) (F : Form) (m : ℤ) : IA (e.err F m) := by
  cases e
  · exact F.r_aff (IA.const _) IA.id
  · simpa [IA,err,Form.u] using Aff.scale (F.u_aff IA.id (IA.const m)) (-1)
  · exact F.u_aff IA.id (IA.const _)

lemma Axis.segment (e : Axis) (m : ℤ) : Segment (e.win m) := by
  cases e <;> simp only [Segment,win,mem_Icc] <;> intros <;> omega

lemma Axis.bounds (e : Axis) {m x : ℤ} (hx : x ∈ e.win m) :
    |x| ≤ m ∧ |e.q m x| ≤ m ∧ |e.s m x| ≤ m := by
  cases e <;> simp only [win,mem_Icc,q,s,abs_le] at * <;> omega

lemma Axis.err_bound (e : Axis) (F : Form) {m x : ℤ} (hx : x ∈ e.win m) :
    |e.err F m x| ≤ F.size*m := by
  obtain ⟨_,hq,hs⟩ := e.bounds hx
  obtain ⟨hr,hu⟩ := F.residue_bound hq hs
  cases e
  · exact hr
  · rw [err,abs_neg]; exact hu
  · exact hu

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

lemma Axis.coprime (e : Axis) (m x : ℤ) :
    IsCoprime (e.q m x) (e.s m x) ↔ IsCoprime x m := by
  cases e
  · exact isCoprime_comm
  · exact Iff.rfl
  · exact IsCoprime.neg_right_iff _ _

lemma Axis.unique {e e' : Axis} {m x m' x' : ℤ} (hx : x ∈ e.win m) (hx' : x' ∈ e'.win m')
    (hq : e.q m x = e'.q m' x') (hs : e.s m x = e'.s m' x') :
    e = e' ∧ m = m' ∧ x = x' := by
  cases e <;> cases e' <;> simp only [q,s,win,mem_Icc] at * <;>
    first | omega | exact ⟨trivial,by omega,by omega⟩

lemma Axis.cover {q s : ℤ} {n : ℕ} (hq : 0 < q) (hq' : q ≤ n) (hs : |s| ≤ (n:ℤ)) :
    ∃ (e : Axis) (m : ℕ) (x : ℤ), m ∈ Icc 1 n ∧ x ∈ e.win m ∧ e.q m x = q ∧ e.s m x = s := by
  by_cases h : |s| ≤ q
  · obtain ⟨_,_⟩ := abs_le.mp h
    exact ⟨horiz,q.toNat,s,mem_Icc.mpr (by omega),mem_Icc.mpr (by omega),by
      simp only [Axis.q]; omega,rfl⟩
  rcases le_total 0 s with h'|h'
  · rw [abs_of_nonneg h'] at h hs
    exact ⟨pos,s.toNat,q,mem_Icc.mpr (by omega),mem_Icc.mpr (by omega),rfl,by
      simp only [Axis.s]; omega⟩
  · rw [abs_of_nonpos h'] at h hs
    exact ⟨neg,(-s).toNat,q,mem_Icc.mpr (by omega),mem_Icc.mpr (by omega),rfl,by
      simp only [Axis.s]; omega⟩

def invTerm (h : ℕ) (j m x : ℤ) :=
  if IsCoprime x m then osc (2*π*h*(j*Int.gcdA x m:ℝ)/m) else 0

lemma osc_period (h : ℕ) (a : ℝ) (k : ℤ) :
    osc (a+2*π*h*k) = osc a := by
  rw [osc_add]
  unfold osc
  have he : (↑(2*π*h*k:ℝ):ℂ)*Complex.I = (↑((h:ℤ)*k):ℂ)*(2*π*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma inv_eq {x m j p : ℤ} (h : ℕ) (hm : 0 < m) (hc : IsCoprime x m)
    (hp : m ∣ p*x-j) :
    invTerm h j m x = osc (2*π*h*p/(m:ℝ)) := by
  have he := Int.gcd_eq_gcd_ab x m
  rw [Int.isCoprime_iff_gcd_eq_one.mp hc, Nat.cast_one] at he
  obtain ⟨k,hk⟩ : m ∣ p-j*Int.gcdA x m := by
    apply hc.symm.dvd_of_dvd_mul_right
    obtain ⟨l,hl⟩ := hp
    exact ⟨l+j*Int.gcdB x m,by linear_combination hl + j*he⟩
  have hh : (p:ℝ)-j*Int.gcdA x m = m*k := by exact_mod_cast hk
  rw [invTerm,if_pos hc,← osc_period h _ k]
  congr 1
  field_simp
  linarith [congrArg (fun r => (h:ℝ)*r) hh]

def tilt (F : Form) (e : Axis) (h : ℕ) (m x : ℤ) :=
  2*π*h/(m:ℝ)*e.err F m x

def summand (F : Form) (e : Axis) (h : ℕ) (m x : ℤ) :=
  invTerm h e.sign m x * osc (tilt F e h m x / F.d (e.q m x) (e.s m x))

lemma Axis.angle (e : Axis) (F : Form) {m x d v p t Δ : ℤ} (h : ℕ)
    (hm : 0 < m) (hd : 0 < d)
    (hr : Rep Δ d v F.a F.b F.c p (e.q m x) (e.s m x) t) :
    summand F e h m x = osc (2*π*h*v/(d:ℝ)) := by
  have hc : IsCoprime x m := (e.coprime m x).mp ⟨t,-p,by linarith [hr.det]⟩
  obtain ⟨_,h₁,h₂⟩ := phase hd hr.qpos hr.det hr.value hr.root
  have he := (F.expand (e.q m x) (e.s m x)).trans hr.value.symm
  have ht := hr.det
  unfold summand tilt
  rw [he, mul_div_assoc (2*π*h) (v:ℝ)]
  cases e <;> simp only [q,s,sign,err,Form.r,Form.u] at ht h₁ h₂ ⊢
  · rw [inv_eq (p := p) h hm hc ⟨t,by linarith⟩,← osc_add,h₁]
    congr 1
    push_cast
    ring
  · rw [inv_eq (p := t) h hm hc ⟨p,by linarith⟩,← osc_add,h₂ hm.ne']
    congr 1
    push_cast
    ring
  · rw [inv_eq (p := -t) h hm hc ⟨p,by linarith⟩,← osc_add,h₂ (neg_ne_zero.mpr hm.ne')]
    congr 1
    push_cast
    ring

lemma tilt_bound (F : Form) (e : Axis) {m x : ℤ} {N h : ℕ}
    (hm : 0 < m) (hx : x ∈ e.win m) (hN : 0 < N)
    (hg : region F N (e.q m x) (e.s m x)) :
    let d := F.d (e.q m x) (e.s m x)
    0 < (d:ℝ) ∧ |tilt F e h m x / d| ≤ (4*π*F.size)*(h/(N:ℝ)) := by
  intro d
  have hd : (N:ℝ) < 2*d := by exact_mod_cast hg.2.2.1
  have hd' : 0 < (d:ℝ) := by linarith [(Nat.cast_pos.mpr hN : (0:ℝ) < N)]
  have he : |(e.err F m x:ℝ)| ≤ (F.size:ℝ)*m := by exact_mod_cast e.err_bound F hx
  have hs : 0 < (F.size:ℝ) := by exact_mod_cast (show 0 < F.size from F.big)
  refine ⟨hd',?_⟩
  rw [tilt,abs_div,abs_mul,abs_of_pos hd',abs_of_nonneg (by positivity : 0 ≤ 2*π*h/(m:ℝ))]
  calc
    _ ≤ 2*π*h/(m:ℝ)*(F.size*m)/d := by gcongr
    _ = (4*π*F.size)*(h/(2*d:ℝ)) := by field_simp; ring
    _ ≤ _ := by gcongr

end Discr
end

noncomputable section
namespace Discr
open Finset Real OMA.S_mo_370941
open scoped Classical

def forms (Δ : ℤ) :=
  let B := 1+|Δ|
  let A := B^2+|Δ|
  ((Icc (-A) A ×ˢ Icc 0 B ×ˢ Icc (-B) B).image
    (fun w => Form.mk w.1 w.2.1 w.2.2)).filter fun F => F.OK Δ

def width (Δ : ℤ) := (1+|Δ|+1).toNat

def shellPts (Δ : ℤ) (N : ℕ) :=
  (Ioc (N/2) N).sigma fun d => roots (quad Δ) d

abbrev Index4 := Σ _ : Form, Σ _ : Axis, Σ _ : ℕ, ℤ

def strip (F : Form) (e : Axis) (N m : ℕ) :=
  ((e.win m).filter fun x => region F N (e.q m x) (e.s m x)).filter
    fun x => IsCoprime x (m:ℤ)

def grid (Δ : ℤ) (N : ℕ) : Finset Index4 :=
  (forms Δ).sigma fun F => axes.sigma fun e =>
    (Icc 1 (width Δ*N.sqrt)).sigma fun m => strip F e N m

def link (Δ : ℤ) (i : Index4) (j : Σ _ : ℕ, ℕ) :=
  let F := i.1
  let e := i.2.1
  let m : ℤ := i.2.2.1
  let x := i.2.2.2
  ∃ p t : ℤ, Rep Δ j.1 j.2 F.a F.b F.c p (e.q m x) (e.s m x) t

lemma forward {Δ : ℤ} {N : ℕ} (i : Index4) (hi : i ∈ grid Δ N) :
    ∃ j ∈ shellPts Δ N, link Δ i j := by
  rcases i with ⟨F,e,m,x⟩
  simp only [grid,strip,mem_sigma,mem_filter] at hi
  obtain ⟨hf,_,_,⟨_,hg⟩,hc⟩ := hi
  obtain ⟨d,v,p,t,_,h₁,h₂,h₃,h₄,hdiv,hr⟩ :=
    realize (mem_filter.mp hf).2 hg ((e.coprime m x).mpr hc)
  exact ⟨⟨d,v⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨h₃,h₄⟩,by simpa [quad] using hdiv⟩⟩,p,t,hr⟩

lemma reverse_link {Δ : ℤ} (hΔ : ∀ z : ℤ, z^2 ≠ Δ) {N : ℕ} (hN : 8 ≤ N)
    (j : Σ _ : ℕ, ℕ) (hj : j ∈ shellPts Δ N) : ∃ i ∈ grid Δ N, link Δ i j := by
  rcases j with ⟨d,v⟩
  obtain ⟨hd,hv⟩ := mem_sigma.mp hj
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
  dsimp only at hl hu
  obtain ⟨_,hr⟩ := mem_filter.mp hv
  have hdiv : (d:ℤ) ∣ (v:ℤ)^2-Δ := by simpa [quad] using hr
  obtain ⟨a,b,c,p,q,s,t,h,ha,hc,hq,hs⟩ := rep_exists hΔ (by omega) hdiv
  let F : Form := ⟨a,b,c⟩
  have hf : F ∈ forms Δ := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,b,c),?_,rfl⟩,h.cne,h.bpos,h.bred,h.disc⟩
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha),mem_product.mpr
      ⟨mem_Icc.mpr ⟨h.bpos,h.bred.le.trans hc⟩,mem_Icc.mpr (abs_le.mp hc)⟩⟩
  have hn : (d.sqrt:ℤ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_le_sqrt hu
  have hw : ((width Δ:ℕ):ℤ) = 1+|Δ|+1 := by
    unfold width
    rw [Int.toNat_of_nonneg (by positivity)]
  have hq' : q ≤ ((width Δ*N.sqrt:ℕ):ℤ) := by
    rw [Nat.cast_mul,hw]
    exact (hq.trans hn).trans (le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg Δ]))
  have hs' : |s| ≤ ((width Δ*N.sqrt:ℕ):ℤ) := by
    rw [Nat.cast_mul,hw]
    exact hs.trans (by gcongr)
  obtain ⟨e,m,x,hm,hx,he,he'⟩ := Axis.cover h.qpos hq' hs'
  have ht : s*(v:ℤ)-t*d = -F.u q s := by
    apply mul_left_cancel₀ h.qpos.ne'
    dsimp only [F,Form.u]
    linear_combination s*h.root - (d:ℤ)*h.det - h.value
  have hqd : q^2 ≤ (d:ℤ) := (pow_le_pow_left₀ h.qpos.le hq 2).trans
    (by exact_mod_cast Nat.sqrt_le' d)
  have hr' : (F.r q s)^2 ≤ d := by
    change (b*q+c*s)^2 ≤ d
    rw [← h.root,← sq_abs]
    exact h.small
  have hg := (region_iff (F := F) (N := N) h.cne ((F.expand q s).trans h.value.symm)
    h.qpos hqd hr' h.root ht).mpr ⟨by omega,hl,hu,h.minimal⟩
  refine ⟨⟨F,e,m,x⟩,mem_sigma.mpr ⟨hf,mem_sigma.mpr ⟨in_axes e,mem_sigma.mpr
    ⟨hm,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rwa [he,he']⟩,?_⟩⟩⟩⟩,p,t,?_⟩
  · apply (e.coprime m x).mp
    rw [he,he']
    exact ⟨t,-p,by linarith [h.det]⟩
  · dsimp only
    rw [he,he']
    exact h

lemma unique_point {Δ : ℤ} {N : ℕ} {i : Index4} {j k : Σ _ : ℕ, ℕ}
    (hj : j ∈ shellPts Δ N) (hk : k ∈ shellPts Δ N)
    (h : link Δ i j) (h' : link Δ i k) : j = k := by
  rcases i with ⟨F,e,m,x⟩
  rcases j with ⟨d,v⟩
  rcases k with ⟨d',w⟩
  simp only [link] at h h'
  obtain ⟨p,t,h⟩ := h
  obtain ⟨p',t',h'⟩ := h'
  have hd : d = d' := by exact_mod_cast h.value.trans h'.value.symm
  subst d'
  obtain ⟨hv,hv'⟩ := mem_Icc.mp (mem_filter.mp (mem_sigma.mp hj).2).1
  obtain ⟨hw,hw'⟩ := mem_Icc.mp (mem_filter.mp (mem_sigma.mp hk).2).1
  dsimp only at hv hv' hw hw'
  have he : (v:ℤ)-1 ≡ (w:ℤ)-1 [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    use p'*t-p*t'
    apply mul_left_cancel₀ h.qpos.ne'
    linear_combination h'.root - h.root - (d:ℤ)*p'*h.det + (d:ℤ)*p*h'.det
  change ((v:ℤ)-1)%d = ((w:ℤ)-1)%d at he
  rw [Int.emod_eq_of_lt (show 0 ≤ (v:ℤ)-1 by omega) (by omega),
    Int.emod_eq_of_lt (show 0 ≤ (w:ℤ)-1 by omega) (by omega)] at he
  have : v = w := by omega
  subst w
  rfl

lemma unique_index {Δ : ℤ} {N : ℕ} (hN : 8 ≤ N) {i i' : Index4} {j : Σ _ : ℕ, ℕ}
    (hi : i ∈ grid Δ N) (hi' : i' ∈ grid Δ N) (hj : j ∈ shellPts Δ N)
    (h : link Δ i j) (h' : link Δ i' j) : i = i' := by
  rcases i with ⟨⟨a,b,c⟩,e,m,x⟩
  rcases i' with ⟨⟨a',b',c'⟩,e',m',x'⟩
  simp only [grid,strip,mem_sigma,mem_filter] at hi hi'
  simp only [link] at h h'
  obtain ⟨p,t,h⟩ := h
  obtain ⟨p',t',h'⟩ := h'
  have hd := (mem_Ioc.mp (mem_sigma.mp hj).1).1
  obtain ⟨rfl,rfl,rfl,_,hq,hs,_⟩ := unique_rep (by omega) h h'
  obtain ⟨rfl,hm,rfl⟩ := Axis.unique hi.2.2.2.1.1 hi'.2.2.2.1.1 hq hs
  have : m = m' := by omega
  subst m'
  rfl

end Discr
end

noncomputable section
namespace Discr
open Finset Real OMA.S_mo_370941
open scoped Classical

def cell (N h : ℕ) (F : Form) (e : Axis) (m : ℕ) :=
  ∑ x ∈ strip F e N m, summand F e h m x

lemma grid_sum {Δ : ℤ} (hΔ : ∀ z : ℤ, z^2 ≠ Δ) {N : ℕ} (hN : 8 ≤ N) (h : ℕ) :
    exponentialSum (quad Δ) N h - exponentialSum (quad Δ) (N/2) h =
    ∑ F ∈ forms Δ, ∑ e ∈ axes, ∑ m ∈ Icc 1 (width Δ*N.sqrt), cell N h F e m := by
  let f (d v : ℕ) := osc (2*π*h*v/(d:ℝ))
  let g (i : Index4) := summand i.1 i.2.1 h i.2.2.1 i.2.2.2
  have he (n : ℕ) : exponentialSum (quad Δ) n h =
      ∑ d ∈ Ioc 0 n, ∑ v ∈ roots (quad Δ) d, f d v := by
    rw [show Ioc 0 n = Icc 1 n by ext; simp [Nat.succ_le_iff]]
    rfl
  have hs := sum_Ioc_consecutive (fun d => ∑ v ∈ roots (quad Δ) d, f d v)
    (Nat.zero_le (N/2)) (Nat.div_le_self N 2)
  have h₁ : exponentialSum (quad Δ) N h - exponentialSum (quad Δ) (N/2) h =
      ∑ j ∈ shellPts Δ N, f j.1 j.2 := by
    rw [he,he,← hs,add_sub_cancel_left,shellPts,sum_sigma]
  have h₂ : ∑ i ∈ grid Δ N, g i =
      ∑ F ∈ forms Δ, ∑ e ∈ axes, ∑ m ∈ Icc 1 (width Δ*N.sqrt), cell N h F e m := by
    simp only [grid,sum_sigma,cell,g]
  rw [h₁,← h₂]
  symm
  choose J hJ hL using (forward (Δ := Δ) (N := N))
  apply sum_bij J hJ
  · intro i hi k hk heq
    exact unique_index hN hi hk (hJ k hk) (heq ▸ hL i hi) (hL k hk)
  · intro j hj
    obtain ⟨i,hi,hl⟩ := reverse_link hΔ hN j hj
    exact ⟨i,hi,unique_point (hJ i hi) hj (hL i hi) hl⟩
  · rintro ⟨F,e,m,x⟩ hi
    obtain ⟨p,t,hr⟩ := hL _ hi
    have hm := (mem_Icc.mp (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp hi).2).2).1).1
    have hd := (mem_Ioc.mp (mem_sigma.mp (hJ _ hi)).1).1
    exact e.angle F h (by exact_mod_cast (show 0 < m from hm))
      (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hd)) hr

def colWt (h m : ℕ) := √((h.gcd m:ℕ):ℝ) * m.divisors.card

lemma colWt_nonneg (h m : ℕ) : 0 ≤ colWt h m := by unfold colWt; positivity

def Incomplete : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (N h m : ℕ) (j : ℤ) (u : Finset ℤ),
      2 ≤ N → 0 < h → 0 < m → (m:ℝ) ≤ B * (N:ℝ)^(1/2:ℝ) →
      (j = 1 ∨ j = -1) → (∀ x ∈ u, |x| ≤ (m:ℤ)) → Segment u →
      ‖∑ x ∈ u, invTerm h j m x‖ ≤ C * (N:ℝ)^(1/4:ℝ) * log N * colWt h m

lemma cell_eq (F : Form) (e : Axis) (N h m : ℕ) :
    cell N h F e m =
      ∑ x ∈ (e.win m).filter (fun x => region F N (e.q m x) (e.s m x)),
        summand F e h m x := by
  unfold cell strip
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  have hnc : ¬IsCoprime x (m:ℤ) := fun hc => hn (mem_filter.mpr ⟨hx,hc⟩)
  simp [summand,invTerm,hnc]

def Form.factor (F : Form) := F.cost*3*(1+8*π*F.size)

lemma Form.factor_pos (F : Form) : 0 < F.factor := by
  have := F.cost_pos
  have : 0 < (F.size:ℝ) := by exact_mod_cast (show 0 < F.size from F.big)
  unfold factor
  positivity

lemma cell_bound (F : Form) (e : Axis) {N h m : ℕ} {B : ℝ} (hN : 0 < N)
    (hm : 0 < m) (hb : 0 ≤ B) (hw : ∀ u ⊆ e.win m, Segment u →
      ‖∑ x ∈ u, invTerm h e.sign m x‖ ≤ B) :
    ‖cell N h F e m‖ ≤ F.factor * B * (1+h/(N:ℝ)) := by
  obtain ⟨hq,hs⟩ := e.affine m
  have hsize : 0 < (F.size:ℝ) := by exact_mod_cast (show 0 < F.size from F.big)
  have ht : Quadr (tilt F e h m) :=
    (Aff.scale (e.err_aff F m) (2*π*h/(m:ℝ))).quad
  have hcost := F.cost_pos
  rw [cell_eq]
  apply (rational_abel (e.segment m) (cut_region F N hq hs) hcost.le hb
    (by positivity : 0 ≤ 4*π*F.size*(h/(N:ℝ))) ht (F.d_quad hq hs) hw
    (fun _ hx hg => tilt_bound F e (by exact_mod_cast hm) hx hN hg)).trans
  unfold Form.factor
  have he : 0 ≤ F.cost*3*B*(8*π*F.size+h/(N:ℝ)) := by positivity
  linarith only [he]

lemma width_pos (Δ : ℤ) : 0 < width Δ := by
  have := abs_nonneg Δ
  unfold width
  omega

lemma width_bound (Δ : ℤ) (N : ℕ) :
    ((width Δ * N.sqrt:ℕ):ℝ) ≤ width Δ * (N:ℝ)^(1/2:ℝ) := by
  rw [Nat.cast_mul,← sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_sqrt (by positivity) (by positivity)]
  exact_mod_cast Nat.sqrt_le' N

end Discr
end

noncomputable section
namespace Discr
open Finset Real OMA.S_mo_370941
open scoped Classical

def colCost (Δ : ℤ) (C : ℝ) :=
  ∑ F ∈ forms Δ, ∑ _e ∈ axes, F.factor * C

lemma colCost_nn (Δ : ℤ) {C : ℝ} (hC : 0 < C) : 0 ≤ colCost Δ C :=
  sum_nonneg fun F _ => sum_nonneg fun _ _ => (mul_pos F.factor_pos hC).le

lemma grid_bound {Δ : ℤ} (hΔ : ∀ z : ℤ, z^2 ≠ Δ) {N h : ℕ} (hN : 8 ≤ N)
    {C : ℝ} (hC : 0 < C)
    (hw : ∀ (m : ℕ) (e : Axis), m ∈ Icc 1 (width Δ*N.sqrt) →
      ∀ u ⊆ e.win m, Segment u → ‖∑ x ∈ u, invTerm h e.sign m x‖ ≤
        C * (N:ℝ)^(1/4:ℝ) * log N * colWt h m) :
    ‖exponentialSum (quad Δ) N h - exponentialSum (quad Δ) (N/2) h‖ ≤
      colCost Δ C * (N:ℝ)^(1/4:ℝ) * (1+h/(N:ℝ)) * log N *
        ∑ m ∈ Icc 1 (width Δ*N.sqrt), colWt h m := by
  have hl : 0 ≤ log N := by linarith [log_lower (show 2 ≤ N by omega)]
  rw [grid_sum hΔ hN,colCost]
  simp only [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro F _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro e _
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m hm
  have := colWt_nonneg h m
  exact (cell_bound F e (by omega) (mem_Icc.mp hm).1 (by positivity) (hw m e hm)).trans_eq
    (by ring)

lemma tiny_bound (f : Polynomial ℤ) {N h : ℕ} (hN : N < 8) :
    ‖exponentialSum f N h - exponentialSum f (N/2) h‖ ≤ 128 := by
  have aux (n : ℕ) (hn : n ≤ 8) : ‖exponentialSum f n h‖ ≤ 64 := by
    apply (norm_le_count _ _ _).trans
    have h' : rootCount f n ≤ 64 := by
      calc
        _ ≤ ∑ _d ∈ Icc 1 n, 8 := by
          apply sum_le_sum
          intro d hd
          apply (card_filter_le _ _).trans
          rw [Nat.card_Icc,Nat.add_sub_cancel]
          exact (mem_Icc.mp hd).2.trans hn
        _ = n*8 := by simp
        _ ≤ _ := by omega
    exact_mod_cast h'
  exact (norm_sub_le _ _).trans (by linarith [aux N (by omega),aux (N/2) (by omega)])

lemma columns_of_incomplete (hw : Incomplete) (Δ : ℤ) (hΔ : ∀ z : ℤ, z^2 ≠ Δ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ columns (quad Δ) B C := by
  have hw' : 0 < (width Δ:ℝ) := by exact_mod_cast width_pos Δ
  obtain ⟨C,hC,h⟩ := hw _ hw'
  have hc := colCost_nn Δ hC
  refine ⟨width Δ,256 + colCost Δ C,hw',by positivity,?_⟩
  intro N k hN hk _
  have hl := log_lower hN
  have hl' : 0 ≤ log N := by linarith
  have hn : 0 < width Δ * N.sqrt := Nat.mul_pos (width_pos Δ)
    (Nat.le_sqrt.mpr (by omega))
  have hm := width_bound Δ N
  by_cases h8 : 8 ≤ N
  · refine ⟨_,hn,hm,?_⟩
    have he : ∀ (m : ℕ) (e : Axis), m ∈ Icc 1 (width Δ*N.sqrt) →
        ∀ u ⊆ e.win m, Segment u → ‖∑ x ∈ u, invTerm k e.sign m x‖ ≤
          C * (N:ℝ)^(1/4:ℝ) * log N * colWt k m := by
      intro m e hmem u hu hs
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem
      exact h N k m _ _ hN hk h₁ ((Nat.cast_le.mpr h₂).trans hm)
        (by cases e <;> simp [Axis.sign]) (fun _ hx => (e.bounds (hu hx)).1) hs
    apply (grid_bound hΔ h8 hC he).trans
    unfold colWt
    gcongr
    linarith
  · refine ⟨1,by decide, (show ((1:ℕ):ℝ) ≤ ((width Δ * N.sqrt:ℕ):ℝ) by
      exact_mod_cast hn).trans hm,?_⟩
    apply (tiny_bound _ (by omega)).trans
    have hp : 1 ≤ (N:ℝ)^(1/4:ℝ) := one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num)
    have hx : 1 ≤ 1+k/(N:ℝ) := le_add_of_nonneg_right (by positivity)
    have he : ∑ l ∈ Icc 1 1, √((k.gcd l:ℕ):ℝ)*l.divisors.card = 1 := by simp
    rw [he,mul_one]
    calc
      (128:ℝ) = 256 * 1 * 1 * (1/2) := by norm_num
      _ ≤ _ := by gcongr; linarith

theorem reduce_incomplete (hw : Incomplete) : type_of% @OMA.S_mo_370941.main :=
  reduce_columns (columns_of_incomplete hw)

end Discr
end

noncomputable section
namespace Discr
open Finset Real ZMod

lemma telescope_int (u : Finset ℤ) (hs : Segment u) (hu : u.Nonempty) (f : ℤ → ℂ) :
    ∑ x ∈ u, (f (x+1) - f x) = f (u.max' hu + 1) - f (u.min' hu) := by
  let a := u.min' hu
  let b := u.max' hu
  have ha := u.min'_mem hu
  have hb := u.max'_mem hu
  have hm : a ≤ b := u.min'_le _ hb
  have he : insert a (u.image (fun i => i+1)) = insert (b+1) u := by
    ext x
    simp only [mem_insert,mem_image]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact .inr ha
      · have h₁ : a ≤ i := u.min'_le _ hi
        have h₂ : i ≤ b := u.le_max' _ hi
        by_cases h : i = b
        · exact .inl (by omega)
        · exact .inr (hs a ha b hb _ (by omega) (by omega))
    · rintro (rfl|hx)
      · exact .inr ⟨b,hb,rfl⟩
      · have h₁ : a ≤ x := u.min'_le _ hx
        have h₂ : x ≤ b := u.le_max' _ hx
        by_cases h : x = a
        · exact .inl h
        · exact .inr ⟨x-1,hs a ha b hb _ (by omega) (by omega),by omega⟩
  have h₁ : a ∉ u.image (fun i => i+1) := by
    intro h
    obtain ⟨i,hi,hh⟩ := mem_image.mp h
    have : a ≤ i := u.min'_le _ hi
    omega
  have h₂ : b+1 ∉ u := fun h => (lt_add_one b).not_ge (u.le_max' _ h)
  have h := congrArg (fun s => ∑ i ∈ s, f i) he
  rw [sum_insert h₁,sum_insert h₂,sum_image (by intro i _ j _ hij; simpa using hij)] at h
  rw [sum_sub_distrib]
  change _ = f (b+1)-f a
  linear_combination h

variable {m : ℕ} [NeZero m]

def dirSum (u : Finset ℤ) (k : ZMod m) := ∑ x ∈ u, stdAddChar (k*(x:ZMod m))

lemma char_norm (k : ZMod m) : ‖stdAddChar k‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

lemma dir_bound (u : Finset ℤ) (hu : Segment u) (k : ZMod m) :
    ‖dirSum u k‖ * ‖stdAddChar k - 1‖ ≤ 2 := by
  rcases u.eq_empty_or_nonempty with rfl|hs
  · simp [dirSum]
  have he : dirSum u k * (stdAddChar k - 1) =
      ∑ x ∈ u, (stdAddChar (k*((↑(x+1:ℤ)):ZMod m)) - stdAddChar (k*(x:ZMod m))) := by
    rw [dirSum,sum_mul]
    simp [mul_sub,mul_add,AddChar.map_add_eq_mul]
  rw [← norm_mul,he,telescope_int u hu hs (fun x => stdAddChar (k*(x:ZMod m)))]
  exact (norm_sub_le _ _).trans (by rw [char_norm,char_norm]; norm_num)

lemma char_lower (k : ZMod m) (hk : 2*k.val ≤ m) :
    4*(k.val:ℝ)/m ≤ ‖stdAddChar k - 1‖ := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have he : stdAddChar k = Complex.exp (Complex.I * (↑(2*π*k.val/m:ℝ):ℂ)) := by
    have h := stdAddChar_coe (N := m) (k.val:ℤ)
    push_cast at h ⊢
    rw [natCast_zmod_val] at h
    rw [h]
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*k.val/m/2 = π/2*(2*k.val/m) by ring]
  have h : 2*(k.val:ℝ)/m ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hk)
  exact (show 4*(k.val:ℝ)/m ≤ 2*sin (π/2*(2*k.val/m)) by
    rw [show 4*(k.val:ℝ)/m = 2*(2*k.val/m) by ring]
    exact mul_le_mul_of_nonneg_left (Real.le_sin_mul (by positivity) h) (by norm_num)).trans (le_abs_self _)

lemma char_neg_norm (k : ZMod m) :
    ‖stdAddChar (-k) - 1‖ = ‖stdAddChar k - 1‖ := by
  rw [← one_mul ‖stdAddChar (-k) - 1‖,← char_norm k,← norm_mul,mul_sub,
    ← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,mul_one,norm_sub_rev]

def recipVal (k : ZMod m) := (k.val:ℝ)⁻¹

lemma dir_nonzero (u : Finset ℤ) (hu : Segment u) (k : ZMod m) (hk : k ≠ 0) :
    ‖dirSum u k‖ ≤ (m:ℝ)*(recipVal k + recipVal (-k)) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have aux (a : ZMod m) (ha : a ≠ 0) (h : 2*a.val ≤ m)
      (he : ‖stdAddChar a - 1‖ = ‖stdAddChar k - 1‖) :
      ‖dirSum u k‖ ≤ (m:ℝ)*recipVal a := by
    have hp : 0 < (a.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (a.val_ne_zero.mpr ha)
    have ht := char_lower a h
    rw [he] at ht
    have hw := (mul_le_mul_of_nonneg_left ht (norm_nonneg (dirSum u k))).trans
      (dir_bound u hu k)
    rw [← mul_div_assoc,div_le_iff₀ hm] at hw
    rw [recipVal,← div_eq_mul_inv,le_div_iff₀ hp]
    linarith
  by_cases h : 2*k.val ≤ m
  · exact (aux k hk h rfl).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold recipVal; positivity)) hm.le)
  · have : NeZero k := ⟨hk⟩
    have ht : 2*(-k).val ≤ m := by rw [val_neg_of_ne_zero]; omega
    exact (aux (-k) (neg_ne_zero.mpr hk) ht (char_neg_norm k)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold recipVal; positivity)) hm.le)

lemma recip_sum (m : ℕ) [NeZero m] :
    ∑ k : ZMod m, recipVal k ≤ ∑ i ∈ Icc 1 m, (i:ℝ)⁻¹ := by
  let v := (univ : Finset (ZMod m)).image ZMod.val
  have h : v ⊆ insert 0 (Icc 1 m) := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    have := k.val_lt
    simp only [mem_insert,mem_Icc]
    omega
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i:ℝ)⁻¹) h
    (fun _ _ _ => by positivity)
  rw [sum_insert (by simp),Nat.cast_zero,_root_.inv_zero,zero_add] at he
  unfold v at he
  rw [sum_image (val_injective m).injOn] at he
  exact he

end Discr
end

noncomputable section
namespace Discr
open Finset Real ZMod
open scoped Classical

variable {m : ℕ} [NeZero m]

lemma dir_mass (u : Finset ℤ) (hu : Segment u) (hx : ∀ x ∈ u, |x| ≤ (m:ℤ)) :
    ∑ k : ZMod m, ‖dirSum u k‖ ≤
      (m:ℝ)*(3+2*∑ i ∈ Icc 1 m, (i:ℝ)⁻¹) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hcard : u.card ≤ 3*m := by
    have hs : u ⊆ Icc (-(m:ℤ)) m := fun x h => mem_Icc.mpr (abs_le.mp (hx x h))
    apply (card_le_card hs).trans
    rw [Int.card_Icc]
    omega
  have he : ∑ k : ZMod m, recipVal (-k) = ∑ k : ZMod m, recipVal k :=
    Equiv.sum_comp (Equiv.neg _) recipVal
  calc
    _ ≤ ∑ k : ZMod m, ((if k = 0 then 3*(m:ℝ) else 0) +
        m*(recipVal k+recipVal (-k))) := by
      apply sum_le_sum
      intro k _
      by_cases h : k = 0
      · subst k
        simp [dirSum,recipVal]
        exact_mod_cast hcard
      · rw [if_neg h,zero_add]
        exact dir_nonzero u hu k h
    _ = (m:ℝ)*(3+2*∑ k : ZMod m, recipVal k) := by
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,he]
      simp
      ring
    _ ≤ _ := by gcongr; exact recip_sum m

lemma completion (f : ZMod m → ℂ) (u : Finset ℤ) :
    (∑ x ∈ u, f (x:ZMod m)) = (m:ℂ)⁻¹ * ∑ k : ZMod m, dirSum u k * dft f k := by
  have he (x : ℤ) : f (x:ZMod m) =
      (m:ℂ)⁻¹ * ∑ k : ZMod m, stdAddChar (k*(x:ZMod m)) * dft f k := by
    simpa only [smul_eq_mul,LinearEquiv.symm_apply_apply] using invDFT_apply (dft f) (x:ZMod m)
  simp_rw [he]
  rw [← mul_sum,sum_comm]
  simp only [dirSum,sum_mul]

lemma complete_bound (u : Finset ℤ) (hu : Segment u) (hx : ∀ x ∈ u, |x| ≤ (m:ℤ))
    (f : ZMod m → ℂ) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ k, ‖dft f k‖ ≤ L) :
    ‖∑ x ∈ u, f (x:ZMod m)‖ ≤ (3+2*∑ i ∈ Icc 1 m, (i:ℝ)⁻¹)*L := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [completion f u,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hm]
  apply (norm_sum_le _ _).trans
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (dir_mass u hu hx) hL)
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

def kl (a b : ZMod m) :=
  ∑ x : ZMod m, if IsUnit x then stdAddChar (a*x + b*x⁻¹) else 0

def invFunMod (b x : ZMod m) :=
  if IsUnit x then stdAddChar (b*x⁻¹) else 0

lemma dft_invFun (b k : ZMod m) : dft (invFunMod b) k = kl (-k) b := by
  rw [dft_apply,kl]
  apply sum_congr rfl
  intro x _
  by_cases h : IsUnit x
  · simp [invFunMod,h,AddChar.map_add_eq_mul,mul_comm x k]
  · simp [invFunMod,h]

omit [NeZero m] in
lemma isUnit_int (x : ℤ) : IsUnit (x:ZMod m) ↔ IsCoprime x (m:ℤ) := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg x
  · rw [Int.cast_natCast,ZMod.isUnit_iff_coprime,Nat.isCoprime_iff_coprime]
  · rw [Int.cast_neg,IsUnit.neg_iff,IsCoprime.neg_left_iff,Int.cast_natCast,
      ZMod.isUnit_iff_coprime,Nat.isCoprime_iff_coprime]

lemma invTerm_eq (h : ℕ) (j x : ℤ) :
    invTerm h j m x = invFunMod ((h:ZMod m)*(j:ZMod m):ZMod m) x := by
  simp only [invTerm,invFunMod,isUnit_int]
  split
  next hc =>
    have he := Int.gcd_eq_gcd_ab x m
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc,Nat.cast_one] at he
    have hinv : (x:ZMod m)⁻¹ = (Int.gcdA x m:ZMod m) := by
      apply ZMod.inv_eq_of_mul_eq_one
      simpa using (congrArg (fun y : ℤ => (y:ZMod m)) he.symm)
    rw [hinv,← show (((h:ℤ)*j*Int.gcdA x m:ℤ):ZMod m) = (h:ZMod m)*(j:ZMod m)*(Int.gcdA x m:ZMod m) by simp,
      stdAddChar_coe,osc]
    push_cast
    congr 1
    ring
  next => rfl

end Discr
end

noncomputable section
namespace Discr
open Finset Real ZMod

def CompleteKl : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) [NeZero m] (h : ℕ) (j : ℤ) (a : ZMod m),
    0 < h → (j = 1 ∨ j = -1) →
    ‖kl a ((h:ZMod m)*(j:ZMod m))‖ ≤ D * √(m:ℝ) * colWt h m

lemma root_scale {N m : ℕ} {B : ℝ} (hb : 0 < B)
    (hm : (m:ℝ) ≤ B * (N:ℝ)^(1/2:ℝ)) :
    √(m:ℝ) ≤ √B * (N:ℝ)^(1/4:ℝ) := by
  apply (sqrt_le_sqrt hm).trans_eq
  rw [sqrt_mul hb.le,sqrt_eq_rpow ((N:ℝ)^(1/2:ℝ)),← rpow_mul (by positivity : 0 ≤ (N:ℝ))]
  norm_num

lemma incomplete_of_complete (hw : CompleteKl) : Incomplete := by
  obtain ⟨D,hD,h⟩ := hw
  intro B hb
  refine ⟨(12+4*B)*D*√B,by positivity,?_⟩
  intro N k m j u hN hk hm hl hj hx hu
  have : NeZero m := ⟨hm.ne'⟩
  have hg := colWt_nonneg k m
  have ht : 3+2*∑ i ∈ Icc 1 m, (i:ℝ)⁻¹ ≤ (12+4*B)*log N := by
    linarith [harmonic_scaled hb hN hm hl,log_lower hN]
  have hn : 0 ≤ log N := by linarith [log_lower hN]
  have hf : ∀ a, ‖dft (invFunMod ((k:ZMod m)*(j:ZMod m))) a‖ ≤ D*√(m:ℝ)*colWt k m :=
    fun a => by rw [dft_invFun]; exact h m k j (-a) hk hj
  simp_rw [invTerm_eq (m := m)]
  apply (complete_bound u hu hx _ (by positivity) hf).trans
  calc
    _ ≤ (12+4*B)*log N * (D * (√B * (N:ℝ)^(1/4:ℝ)) * colWt k m) := by
      gcongr
      exact root_scale hb hl
    _ = _ := by ring

theorem reduce_complete (hw : CompleteKl) : type_of% @OMA.S_mo_370941.main :=
  reduce_incomplete (incomplete_of_complete hw)

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

def twisted {m : ℕ} [NeZero m] (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) :=
  ∑ x : ZMod m, if IsUnit x then ψ (a*x+b*x⁻¹) else 0

variable {m n : ℕ} [NeZero m] [NeZero n]

def leftChar (e : ZMod (m*n) ≃+* ZMod m × ZMod n) (ψ : AddChar (ZMod (m*n)) ℂ) :
    AddChar (ZMod m) ℂ where
  toFun x := ψ (e.symm (x,0))
  map_zero_eq_one' := by
    change ψ (e.symm 0) = 1
    rw [map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [show (x+y,(0:ZMod n)) = (x,0)+(y,0) by simp,map_add,AddChar.map_add_eq_mul]

def rightChar (e : ZMod (m*n) ≃+* ZMod m × ZMod n) (ψ : AddChar (ZMod (m*n)) ℂ) :
    AddChar (ZMod n) ℂ where
  toFun x := ψ (e.symm (0,x))
  map_zero_eq_one' := by
    change ψ (e.symm 0) = 1
    rw [map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [show ((0:ZMod m),x+y) = (0,x)+(0,y) by simp,map_add,AddChar.map_add_eq_mul]

omit [NeZero m] [NeZero n] in
lemma split_char (e : ZMod (m*n) ≃+* ZMod m × ZMod n) (ψ : AddChar (ZMod (m*n)) ℂ)
    (z : ZMod (m*n)) : ψ z = leftChar e ψ (e z).1 * rightChar e ψ (e z).2 := by
  change ψ z = ψ (e.symm ((e z).1,0)) * ψ (e.symm (0,(e z).2))
  rw [← AddChar.map_add_eq_mul,← map_add]
  simp

lemma split_kl (e : ZMod (m*n) ≃+* ZMod m × ZMod n) (ψ : AddChar (ZMod (m*n)) ℂ)
    (a b : ZMod (m*n)) :
    twisted ψ a b = twisted (leftChar e ψ) (e a).1 (e b).1 *
      twisted (rightChar e ψ) (e a).2 (e b).2 := by
  unfold twisted
  rw [sum_mul_sum,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e.toEquiv
  intro x
  change (if IsUnit x then ψ (a*x+b*x⁻¹) else 0) =
    (if IsUnit (e x).1 then leftChar e ψ ((e a).1*(e x).1+(e b).1*(e x).1⁻¹) else 0) *
    (if IsUnit (e x).2 then rightChar e ψ ((e a).2*(e x).2+(e b).2*(e x).2⁻¹) else 0)
  have hu : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [← Prod.isUnit_iff]
    exact ⟨fun h => h.map e,fun h => by simpa using h.map e.symm⟩
  by_cases h : IsUnit x
  · obtain ⟨h₁,h₂⟩ := hu.mp h
    have hinv := congrArg e (ZMod.mul_inv_of_unit x h)
    rw [map_mul,map_one] at hinv
    have hi := ZMod.inv_eq_of_mul_eq_one m (e x).1 (e x⁻¹).1 (congrArg Prod.fst hinv)
    have hj := ZMod.inv_eq_of_mul_eq_one n (e x).2 (e x⁻¹).2 (congrArg Prod.snd hinv)
    rw [if_pos h,if_pos h₁,if_pos h₂,hi,hj,split_char e ψ]
    simp only [map_add,map_mul,Prod.fst_add,Prod.fst_mul,Prod.snd_add,Prod.snd_mul]
  · rw [if_neg h]
    by_cases h' : IsUnit (e x).1
    · rw [if_neg (show ¬ IsUnit (e x).2 from fun h₂ => h (hu.mpr ⟨h',h₂⟩)),mul_zero]
    · rw [if_neg h',zero_mul]

def evenCost (m : ℕ) : ℝ := if 2 ∣ m then 4 else 1

omit [NeZero m] [NeZero n] in
lemma evenCost_mul (hc : m.Coprime n) : evenCost (m*n) = evenCost m * evenCost n := by
  unfold evenCost
  simp only [Nat.prime_two.dvd_mul]
  by_cases hm : 2 ∣ m
  · have hn : ¬ 2 ∣ n := fun h => (by decide : ¬2 ∣ 1)
      (hc.gcd_eq_one ▸ Nat.dvd_gcd hm h)
    simp [hm,hn]
  · simp [hm]

omit [NeZero m] [NeZero n] in
lemma colWt_mul (hc : m.Coprime n) (h : ℕ) : colWt h (m*n) = colWt h m * colWt h n := by
  unfold colWt
  rw [hc.card_divisors_mul,hc.gcd_mul]
  push_cast
  rw [sqrt_mul (by positivity)]
  ring

def LocalKl (m : ℕ) : Prop :=
  ∀ [NeZero m] (ψ : AddChar (ZMod m) ℂ), Function.Injective ψ →
    ∀ (h : ℕ) (j : ℤ) (a : ZMod m), 0 < h → (j = 1 ∨ j = -1) →
      ‖twisted ψ a ((h:ZMod m)*(j:ZMod m))‖ ≤ evenCost m * √(m:ℝ) * colWt h m

lemma local_mul (hc : m.Coprime n) (hl : LocalKl m) (hr : LocalKl n) :
    LocalKl (m*n) := by
  intro _ ψ hinj h j a hh hj
  let e := ZMod.chineseRemainder hc
  have h₁ : Function.Injective (leftChar e ψ) :=
    fun _ _ he => congrArg Prod.fst (e.symm.injective (hinj he))
  have h₂ : Function.Injective (rightChar e ψ) :=
    fun _ _ he => congrArg Prod.snd (e.symm.injective (hinj he))
  rw [split_kl e,norm_mul,evenCost_mul hc,colWt_mul hc,Nat.cast_mul,sqrt_mul (by positivity)]
  simp only [map_mul,map_natCast,map_intCast,Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,
    Prod.snd_natCast,Prod.fst_intCast,Prod.snd_intCast]
  have hb := hl _ h₁ h j (e a).1 hh hj
  exact (mul_le_mul hb (hr _ h₂ h j (e a).2 hh hj) (norm_nonneg _)
    ((norm_nonneg _).trans hb)).trans_eq (by ring)

lemma local_one : LocalKl 1 := by
  intro _ ψ _ h j a _ _
  have he (x : ZMod 1) : ψ x = 1 := by rw [Subsingleton.elim x 0,AddChar.map_zero_eq_one]
  simp [twisted,he,evenCost,colWt,Subsingleton.elim (1:ZMod 1) default]
  split <;> simp

def PrimePowers : Prop := ∀ p k : ℕ, p.Prime → 0 < k → LocalKl (p^k)

lemma complete_of_powers (hp : PrimePowers) : CompleteKl := by
  have aux : ∀ m, LocalKl m := by
    apply Nat.recOnPosPrimePosCoprime
    · exact hp
    · intro hz
      exact (hz.out rfl).elim
    · exact local_one
    · intro a b ha hb hc h₁ h₂
      have : NeZero a := ⟨by omega⟩
      have : NeZero b := ⟨by omega⟩
      exact @local_mul a b _ _ hc h₁ h₂
  refine ⟨4,by norm_num,?_⟩
  intro m _ h j a hh hj
  apply (aux m ZMod.stdAddChar ZMod.injective_stdAddChar h j a hh hj).trans
  have := colWt_nonneg h m
  gcongr
  unfold evenCost
  split <;> norm_num

theorem reduce_powers (hp : PrimePowers) : type_of% @OMA.S_mo_370941.main :=
  reduce_complete (complete_of_powers hp)

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

variable {m n p : ℕ} [NeZero m] [NeZero n]

omit [NeZero n] in
lemma proj_kernel (e : ZMod m →+* ZMod n) (hm : m = p*n) (x : ZMod m) :
    e x = 0 ↔ (p:ZMod m)*x = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => NeZero.ne m (by simp [hm,h])
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a:ZMod m) = x := ⟨_,x.natCast_zmod_val⟩
  rw [map_natCast,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  exact (show n ∣ a ↔ m ∣ p*a by rw [hm,Nat.mul_dvd_mul_iff_left hp])

omit [NeZero n] in
lemma proj_eq (e : ZMod m →+* ZMod n) (hm : m = p*n) (x y : ZMod m) :
    e x = e y ↔ (p:ZMod m)*x = p*y := by
  rw [← sub_eq_zero,← map_sub,proj_kernel e hm,mul_sub,sub_eq_zero]

omit [NeZero m] in
lemma proj_surj (e : ZMod m →+* ZMod n) : Function.Surjective e :=
  fun y => ⟨y.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

lemma descend_char (e : ZMod m →+* ZMod n) (hm : m = p*n) (ψ : AddChar (ZMod m) ℂ)
    (hi : Function.Injective ψ) :
    ∃ φ : AddChar (ZMod n) ℂ, Function.Injective φ ∧ ∀ x, φ (e x) = ψ (p*x) := by
  choose f hf using proj_surj e
  let g (x : ZMod n) := ψ (p*f x)
  have hg (x : ZMod m) : g (e x) = ψ (p*x) :=
    congrArg ψ ((proj_eq e hm _ _).mp (hf _))
  have h₀ : g 0 = 1 := by simpa using hg 0
  have h₁ (x y : ZMod n) : g (x+y) = g x*g y := by
    obtain ⟨a,rfl⟩ := proj_surj e x
    obtain ⟨b,rfl⟩ := proj_surj e y
    rw [← map_add,hg,hg,hg,mul_add,AddChar.map_add_eq_mul]
  refine ⟨⟨g,h₀,h₁⟩,?_,hg⟩
  intro x y h
  exact (hf x).symm.trans (((proj_eq e hm _ _).mpr (hi h)).trans (hf y))

lemma sum_projection (e : ZMod m →+* ZMod n) (hm : m = p*n) (f : ZMod n → ℂ) :
    ∑ x, f (e x) = (p:ℂ)*∑ y, f y := by
  have h₁ (y : ZMod n) : ∑ x, f (e x+y) = ∑ x, f (e x) := by
    obtain ⟨b,rfl⟩ := proj_surj e y
    simp_rw [← map_add]
    exact Equiv.sum_comp (Equiv.addRight b) (fun x => f (e x))
  have h₂ (x : ZMod m) : ∑ y, f (e x+y) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addLeft (e x)) f
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ y : ZMod n, ∑ x, f (e x+y) := by simp [h₁,ZMod.card]
    _ = (m:ℂ) * ∑ y, f y := by rw [sum_comm]; simp [h₂,ZMod.card]
    _ = _ := by rw [hm]; push_cast; ring

lemma descend_kl (e : ZMod m →+* ZMod n) (hm : m = p*n)
    (hu : ∀ x, IsUnit (e x) ↔ IsUnit x)
    (ψ : AddChar (ZMod m) ℂ) (hi : Function.Injective ψ) (a b : ZMod m) :
    ∃ φ : AddChar (ZMod n) ℂ, Function.Injective φ ∧
      twisted ψ (p*a) (p*b) = p * twisted φ (e a) (e b) := by
  obtain ⟨φ,hφ,h⟩ := descend_char e hm ψ hi
  refine ⟨φ,hφ,?_⟩
  unfold twisted
  rw [← sum_projection e hm]
  apply sum_congr rfl
  intro x _
  by_cases hx : IsUnit x
  · have he : (e x)⁻¹ = e x⁻¹ := ZMod.inv_eq_of_mul_eq_one _ _ _
      (by rw [← map_mul,ZMod.mul_inv_of_unit _ hx,map_one])
    rw [if_pos hx,if_pos ((hu _).mpr hx),he,← map_mul,← map_mul,← map_add,h]
    congr 1
    ring
  · rw [if_neg hx,if_neg (mt (hu _).mp hx)]

lemma fiber_size (e : ZMod m →+* ZMod n) (hm : m = p*n) (a : ZMod n) :
    (univ.filter fun x => e x = a).card = p := by
  have h := sum_projection e hm (fun x => if x = a then 1 else 0)
  rw [← sum_filter] at h
  simpa using h

lemma proj_unit {k : ℕ} (hp : p.Prime) (hk : 0 < k) (h : m = p^(k+1)) (h' : n = p^k)
    (e : ZMod m →+* ZMod n) (x : ZMod m) : IsUnit (e x) ↔ IsUnit x := by
  subst m n
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a:ZMod (p^(k+1))) = x := ⟨_,x.natCast_zmod_val⟩
  rw [map_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow hp hk,
    ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]

lemma twist_trivial (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) :
    ‖twisted ψ a b‖ ≤ m := by
  unfold twisted
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x : ZMod m, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      split <;> simp
    _ = _ := by simp [ZMod.card]

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

variable {m : ℕ} [NeZero m]

lemma twisted_swap (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) :
    twisted ψ a b = twisted ψ b a := by
  have hi (x : ZMod m) (hx : IsUnit x) : IsUnit x⁻¹ ∧ (x⁻¹)⁻¹ = x :=
    ⟨isUnit_iff_exists_inv.mpr ⟨x,ZMod.inv_mul_of_unit _ hx⟩,
      ZMod.inv_eq_of_mul_eq_one _ _ _ (ZMod.inv_mul_of_unit _ hx)⟩
  rw [twisted,twisted,← sum_filter,← sum_filter]
  have h (x : ZMod m) (hx : x ∈ univ.filter IsUnit) : x⁻¹ ∈ univ.filter IsUnit :=
    mem_filter.mpr ⟨mem_univ _,(hi x (mem_filter.mp hx).2).1⟩
  apply sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹) h h
    (fun x hx => (hi x (mem_filter.mp hx).2).2)
    (fun x hx => (hi x (mem_filter.mp hx).2).2)
  intro x hx
  rw [(hi x (mem_filter.mp hx).2).2,add_comm]

def PrimitiveKl (m : ℕ) : Prop :=
  ∀ [NeZero m] (ψ : AddChar (ZMod m) ℂ), Function.Injective ψ →
    ∀ a b : ZMod m, IsUnit b →
    ‖twisted ψ a b‖ ≤ evenCost m * √(m:ℝ) * 2

lemma evenCost_ge (n : ℕ) : 1 ≤ evenCost n := by unfold evenCost; split <;> norm_num

lemma primitive_apply (hw : PrimitiveKl m) (ψ : AddChar (ZMod m) ℂ) (hi : Function.Injective ψ)
    (a b : ZMod m) (h : ℕ) (hm : 1 < m) (hu : IsUnit a ∨ IsUnit b) :
    ‖twisted ψ a b‖ ≤ evenCost m * √(m:ℝ) * colWt h m := by
  have ht : ‖twisted ψ a b‖ ≤ evenCost m * √(m:ℝ) * 2 := by
    rcases hu with ha|hb
    · rw [twisted_swap]; exact hw _ hi _ _ ha
    · exact hw _ hi _ _ hb
  apply ht.trans
  have hd : 2 ≤ m.divisors.card := by
    apply (show 2 = ({1,m} : Finset ℕ).card by simp [hm.ne]).le.trans
    apply card_le_card
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.one_mem_divisors.mpr (NeZero.ne _)
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,NeZero.ne _⟩
  have hg : (1:ℝ) ≤ √((h.gcd m:ℕ):ℝ) := by
    rw [one_le_sqrt]
    exact_mod_cast Nat.gcd_pos_of_pos_right h (by omega : 0 < m)
  have hc := evenCost_ge m
  unfold colWt
  exact mul_le_mul_of_nonneg_left ((show (2:ℝ) ≤ m.divisors.card by exact_mod_cast hd).trans
    (le_mul_of_one_le_left (by positivity) hg)) (by positivity)

lemma scale_local {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (h : ℕ) :
    (p:ℝ)*(evenCost (p^k) * √((p^k:ℕ):ℝ) * colWt h (p^k)) ≤
      evenCost (p^(k+1)) * √((p^(k+1):ℕ):ℝ) * colWt (p*h) (p^(k+1)) := by
  have he : evenCost (p^(k+1)) = evenCost (p^k) := by
    have he : 2 ∣ p^(k+1) ↔ 2 ∣ p^k :=
      ⟨fun h => dvd_pow (Nat.prime_two.dvd_of_dvd_pow h) hk.ne',
        fun h => dvd_trans h (pow_dvd_pow p (by omega))⟩
    simp only [evenCost,he]
  have hg : (p*h).gcd (p^(k+1)) = p*h.gcd (p^k) := by
    rw [pow_succ',Nat.gcd_mul_left]
  rw [he,colWt,colWt,hg,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hp,
    card_map,card_map,card_range,card_range,pow_succ']
  rw [Nat.cast_mul,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg p),sqrt_mul (Nat.cast_nonneg p)]
  have hc := evenCost_ge (p^k)
  have hs := sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  calc
    _ = evenCost (p^k) * (√(p:ℝ)*√((p^k:ℕ):ℝ)) *
        (√(p:ℝ)*√((h.gcd (p^k):ℕ):ℝ)*((k+1:ℕ):ℝ)) := by
          linear_combination -evenCost (p^k)*√((p^k:ℕ):ℝ)*√((h.gcd (p^k):ℕ):ℝ)*((k+1:ℕ):ℝ)*hs
    _ ≤ _ := by gcongr; omega

lemma degenerate (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) {h : ℕ} (hd : m ∣ h) :
    ‖twisted ψ a b‖ ≤ evenCost m * √(m:ℝ) * colWt h m := by
  have hs := evenCost_ge m
  apply (twist_trivial _ _ _).trans
  rw [colWt,Nat.gcd_eq_right hd]
  have hcard : (1:ℝ) ≤ m.divisors.card := by
    exact_mod_cast card_pos.mpr (show m.divisors.Nonempty from
      ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne _)⟩)
  calc
    _ = 1*√(m:ℝ)*(√(m:ℝ)*1) := by rw [one_mul,mul_one,Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := by gcongr

lemma both_dvd {p k n : ℕ} [NeZero n] (hp : p.Prime) (hk : 0 < k)
    (hm : m = p^(k+1)) (hn : n = p^k) (ih : LocalKl n)
    (ψ : AddChar (ZMod m) ℂ) (hi : Function.Injective ψ)
    (a : ZMod m) (ha : ¬ IsUnit a) {r : ℕ} (hr : 0 < r) {j : ℤ} (hj : j = 1 ∨ j = -1) :
    ‖twisted ψ a (((p*r:ℕ):ZMod m)*(j:ZMod m))‖ ≤
      evenCost m * √(m:ℝ) * colWt (p*r) m := by
  have he : m = p*n := by rw [hm,hn,pow_succ']
  let e := ZMod.castHom (show n ∣ m by rw [he]; exact dvd_mul_left _ _) (ZMod n)
  have hdiv : p ∣ a.val := by
    by_contra h
    apply ha
    have hu (z : ℕ) (hz : ¬ p ∣ z) : IsUnit (z:ZMod m) := by
      rw [hm]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k)).mpr hz
    simpa using hu _ h
  obtain ⟨s,hs⟩ := hdiv
  have ha' : a = (p:ZMod m)*(s:ZMod m) := by
    rw [← Nat.cast_mul,← hs,ZMod.natCast_zmod_val]
  obtain ⟨φ,hφ,h₁⟩ := descend_kl e he (proj_unit hp hk hm hn e)
    ψ hi s ((r:ZMod m)*(j:ZMod m))
  rw [ha',Nat.cast_mul,mul_assoc,h₁,norm_mul,Complex.norm_natCast,map_mul,map_natCast,map_natCast,map_intCast]
  apply (mul_le_mul_of_nonneg_left (ih _ hφ r j s hr hj) (Nat.cast_nonneg p)).trans
  rw [hm,hn]
  exact scale_local hp hk r

lemma power_aux {p k : ℕ} (hp : p.Prime) (hm : m = p^(k+1)) (hw : PrimitiveKl m)
    (ih : 0 < k → LocalKl (p^k)) (ψ : AddChar (ZMod m) ℂ) (hi : Function.Injective ψ)
    (h : ℕ) (j : ℤ) (a : ZMod m) (hh : 0 < h) (hj : j = 1 ∨ j = -1) :
    ‖twisted ψ a ((h:ZMod m)*(j:ZMod m))‖ ≤ evenCost m * √(m:ℝ) * colWt h m := by
  have hgt : 1 < m := by rw [hm]; exact one_lt_pow₀ hp.one_lt (by omega)
  by_cases hu : IsUnit a ∨ IsUnit ((h:ZMod m)*(j:ZMod m))
  · exact primitive_apply hw ψ hi a _ h hgt hu
  obtain ⟨ha,hb⟩ := not_or.mp hu
  have hd : p ∣ h := by
    by_contra hn
    have hh' : IsUnit (h:ZMod m) := by
      rw [hm]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k)).mpr hn
    apply hb
    apply hh'.mul
    rcases hj with rfl|rfl <;> simp
  by_cases hk : k = 0
  · apply degenerate
    simpa [hm,hk] using hd
  obtain ⟨r,rfl⟩ := hd
  have : NeZero p := ⟨hp.ne_zero⟩
  have hk' := Nat.pos_of_ne_zero hk
  exact both_dvd (n := p^k) hp hk' hm rfl (ih hk') ψ hi a ha
    (Nat.pos_of_ne_zero (by intro hr; simp [hr] at hh)) hj

def PrimitivePowers : Prop := ∀ p k : ℕ, p.Prime → 0 < k → PrimitiveKl (p^k)

lemma powers_of_primitive (hw : PrimitivePowers) : PrimePowers := by
  intro p k hp hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ ψ hi h j a hh hj
    exact power_aux (k := k) hp rfl (hw p _ hp hk) ih ψ hi h j a hh hj

theorem reduce_primitive (hw : PrimitivePowers) : type_of% @OMA.S_mo_370941.main :=
  reduce_powers (powers_of_primitive hw)

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical ComplexConjugate

variable {m : ℕ} [NeZero m]

def quadSum (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) :=
  ∑ x, ψ (a*x+b*x^2)

lemma linear_zero {ψ : AddChar (ZMod m) ℂ} (hi : Function.Injective ψ)
    {a : ZMod m} (ha : a ≠ 0) : ∑ x, ψ (a*x) = 0 := by
  have h : ψ.mulShift a ≠ 1 := by
    intro he
    have hh := DFunLike.congr_fun he 1
    change ψ (a*1) = 1 at hh
    rw [mul_one,← ψ.map_zero_eq_one] at hh
    exact ha (hi hh)
  exact AddChar.sum_eq_zero_of_ne_one h

lemma quad_zero {ψ : AddChar (ZMod m) ℂ} (hi : Function.Injective ψ)
    {a b t : ZMod m} (ha : a*t ≠ 0) (hb : b*t = 0) : quadSum ψ a b = 0 := by
  have he : quadSum ψ a b = ψ (a*t)*quadSum ψ a b := by
    unfold quadSum
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => ψ (a*x+b*x^2))]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← AddChar.map_add_eq_mul]
    change ψ (a*(x+t)+b*(x+t)^2) = _
    congr 1
    linear_combination (2*x+t)*hb
  have hn : 1-ψ (a*t) ≠ 0 := sub_ne_zero.mpr fun h => ha (hi (h.symm.trans ψ.map_zero_eq_one.symm))
  exact (mul_eq_zero.mp (show (1-ψ (a*t))*quadSum ψ a b = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact he)).resolve_left hn

lemma quad_trivial (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) :
    ‖quadSum ψ a b‖ ≤ m := by
  apply (norm_sum_le _ _).trans
  simp [ZMod.card]

lemma quad_second {ψ : AddChar (ZMod m) ℂ} (hi : Function.Injective ψ) (a b : ZMod m) :
    ‖quadSum ψ a b‖^2 ≤ ((univ.filter fun t => 2*b*t = 0).card:ℝ) * m := by
  have he : quadSum ψ a b * conj (quadSum ψ a b) =
      ∑ t, ψ (a*t+b*t^2) * ∑ x, ψ ((2*b*t)*x) := by
    unfold quadSum
    rw [map_sum,Fintype.sum_mul_sum,sum_comm]
    simp_rw [mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun t x =>
      ψ (a*t+b*t^2)*ψ (2*b*t*x))]
    apply sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => ψ (a*y+b*y^2)*conj (ψ (a*x+b*x^2)))]
    apply sum_congr rfl
    intro t _
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    change ψ (a*(t+x)+b*(t+x)^2+_) = _
    congr 1
    ring
  have hf : ∀ t, ψ (a*t+b*t^2)*(∑ x, ψ (2*b*t*x)) =
      if 2*b*t = 0 then ψ (a*t+b*t^2)*(m:ℂ) else 0 := by
    intro t
    split
    next h => simp [h,ZMod.card]
    next h => rw [linear_zero hi h,mul_zero]
  rw [sq]
  have hh := congrArg norm he
  simp only [norm_mul,RCLike.norm_conj] at hh
  rw [hh]
  simp_rw [hf]
  rw [← sum_filter]
  exact (norm_sum_le _ _).trans (by simp)

lemma quad_saving {ψ : AddChar (ZMod m) ℂ} (hi : Function.Injective ψ)
    {d q : ℕ} [NeZero d] (hm : m = q^2*d) (a b : ZMod m) (hb : IsUnit (2*b)) :
    ‖quadSum ψ a ((q:ZMod m)^2*b)‖ ≤ (q:ℝ)*√(m:ℝ) := by
  let e := ZMod.castHom (show d ∣ m by rw [hm]; exact dvd_mul_left _ _) (ZMod d)
  have he : (univ.filter fun t : ZMod m => 2*((q:ZMod m)^2*b)*t = 0) =
      univ.filter fun t => e t = 0 := by
    ext t
    simp only [mem_filter,mem_univ,true_and,proj_kernel e hm,Nat.cast_pow]
    rw [show 2*((q:ZMod m)^2*b)*t = (2*b)*(q^2*t) by ring]
    exact hb.mul_right_eq_zero
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  apply (quad_second hi a _).trans
  rw [he,fiber_size e hm,Nat.cast_pow,mul_pow,sq_sqrt (by positivity)]

end Discr
end

noncomputable section
namespace Discr
open Finset
open scoped Classical

def loss (p : ℕ) : ℕ := if p = 2 then 2 else 1

lemma unit_two {p r q : ℕ} (hp : p.Prime) (hr : 0 < r) (hq : q = p^r)
    (hne : p ≠ 2) : IsUnit (2:ZMod q) := by
  subst q
  have hn : ¬p ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hn

lemma unit_mod {p r q : ℕ} [NeZero q] (hp : p.Prime) (hr : 0 < r) (hq : q = p^r)
    (e : ZMod q →+* ZMod p) (x : ZMod q) : IsUnit x ↔ e x ≠ 0 := by
  subst q
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, (i:ZMod (p^r)) = x := ⟨_,x.natCast_zmod_val⟩
  rw [map_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow hp hr,ne_eq,ZMod.natCast_eq_zero_iff]

lemma root_split {p r q : ℕ} [NeZero q] (hp : p.Prime) (hr : 0 < r) (hq : q = p^r)
    {x y : ZMod q} (hx : IsUnit x) (he : x^2 = y^2) :
    (loss p:ZMod q)*x = loss p*y ∨ (loss p:ZMod q)*x = loss p*(-y) := by
  have hd : p ∣ q := hq.symm ▸ dvd_pow_self p hr.ne'
  let e := ZMod.castHom hd (ZMod p)
  have hu := unit_mod hp hr hq e
  have hz : (x-y)*(x+y) = 0 := by linear_combination he
  by_cases h₁ : IsUnit (x-y)
  · have : x = -y := eq_neg_of_add_eq_zero_left (h₁.mul_right_eq_zero.mp hz)
    exact .inr (by rw [this])
  by_cases h₂ : IsUnit (x+y)
  · have : x = y := sub_eq_zero.mp (h₂.mul_left_eq_zero.mp hz)
    exact .inl (by rw [this])
  have hn₁ := not_not.mp (mt (hu _).mpr h₁)
  have hn₂ := not_not.mp (mt (hu _).mpr h₂)
  have hx' := (hu _).mp hx
  have hpx : e (2*x) = 0 := by
    rw [show 2*x = x-y+(x+y) by ring,map_add,hn₁,hn₂,add_zero]
  have hp2 : p = 2 := by
    by_contra h
    have : IsUnit (2*x) := (unit_two hp hr hq h).mul hx
    exact (hu _).mp this hpx
  subst p
  have aux (a : ZMod q) (ha : e a = 0) : ∃ s, a = 2*s := by
    have hv : e a = (a.val:ZMod 2) := by rw [← map_natCast e,ZMod.natCast_zmod_val]
    obtain ⟨s,hs⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hv.symm.trans ha)
    exact ⟨(s:ZMod q),by rw [← Nat.cast_ofNat,← Nat.cast_mul,← hs,ZMod.natCast_zmod_val]⟩
  obtain ⟨s,hs⟩ := aux _ hn₁
  obtain ⟨t,ht⟩ := aux _ hn₂
  simp only [loss,if_true,Nat.cast_ofNat]
  by_cases h : (2:ZMod q) = 0
  · simp [h]
  have hst : IsUnit s ∨ IsUnit t := by
    by_contra! hn
    have hs₀ := not_not.mp (mt (hu _).mpr hn.1)
    have ht₀ := not_not.mp (mt (hu _).mpr hn.2)
    have hu' : IsUnit (x-(s+t)) := (hu _).mpr (by simp [hs₀,ht₀,hx'])
    exact h (hu'.mul_left_eq_zero.mp (by linear_combination hs + ht))
  rcases hst with h|h
  · have h' : 2*(x+y) = 0 := h.mul_right_eq_zero.mp (by rw [hs] at hz; linear_combination hz)
    right
    linear_combination h'
  · have h' : 2*(x-y) = 0 := h.mul_right_eq_zero.mp (by rw [ht] at hz; linear_combination hz)
    left
    linear_combination h'

def critical {m q : ℕ} [NeZero m] (e : ZMod m →+* ZMod q) (a b : ZMod m) :=
  univ.filter fun x => IsUnit x ∧ e (a*x^2-b) = 0

lemma critical_count {p r q m l : ℕ} [NeZero m] [NeZero q]
    (hp : p.Prime) (hr : 0 < r) (hq : q = p^r) (hm : m = l*q)
    (e : ZMod m →+* ZMod q) (a b : ZMod m) (hb : IsUnit b) :
    (critical e a b).card ≤ 2*(l*loss p) := by
  have hd : loss p ∣ q := by
    unfold loss
    split
    next h => rw [hq,← h]; exact dvd_pow_self _ hr.ne'
    next => exact one_dvd _
  obtain ⟨n,hn⟩ := hd
  have : NeZero n := ⟨fun h => NeZero.ne q (by simp [hn,h])⟩
  let f := ZMod.castHom (show n ∣ q by rw [hn]; exact dvd_mul_left _ _) (ZMod n)
  let g := f.comp e
  have hv : m = l*loss p*n := by rw [hm,hn,mul_assoc]
  rcases (critical e a b).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨y,hy⟩ := h
  have htest (x : ZMod m) (hx : x ∈ critical e a b) : e a*(e x)^2 = e b := by
    have he := (mem_filter.mp hx).2.2
    rwa [map_sub,map_mul,map_pow,sub_eq_zero] at he
  have hu : IsUnit (e a) := isUnit_of_mul_isUnit_left ((htest y hy).symm ▸ hb.map e :
    IsUnit (e a*(e y)^2))
  let S (z : ZMod m) := univ.filter fun x => g x = g z
  have hs : critical e a b ⊆ S y ∪ S (-y) := by
    intro x hx
    have he := hu.mul_right_inj.mp ((htest x hx).trans (htest y hy).symm)
    have ht := root_split hp hr hq ((mem_filter.mp hx).2.1.map e) he
    simp only [S,mem_union,mem_filter,mem_univ,true_and,g,RingHom.comp_apply,
      proj_eq f hn,map_neg]
    exact ht
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  unfold S
  rw [fiber_size g hv,fiber_size g hv,two_mul]

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

variable {m q d : ℕ} [NeZero m]

def twistTerm (ψ : AddChar (ZMod m) ℂ) (a b x : ZMod m) :=
  if IsUnit x then ψ (a*x+b*x⁻¹) else 0

def orbitSum (ψ : AddChar (ZMod m) ℂ) (a b t x : ZMod m) :=
  ∑ z, twistTerm ψ a b (x+t*z)

lemma average_shift (ψ : AddChar (ZMod m) ℂ) (a b t : ZMod m) :
    (m:ℂ)*twisted ψ a b = ∑ x, orbitSum ψ a b t x := by
  unfold orbitSum
  rw [sum_comm]
  have h (z : ZMod m) : ∑ x, twistTerm ψ a b (x+t*z) = twisted ψ a b :=
    Equiv.sum_comp (Equiv.addRight (t*z)) (twistTerm ψ a b)
  simp [h,ZMod.card]

omit [NeZero m] in
lemma shift_unit {x t : ZMod m} (ht : t^3 = 0) (z : ZMod m) :
    IsUnit (x+t*z) ↔ IsUnit x := by
  have h : IsNilpotent (t*z) := ⟨3,by rw [mul_pow,ht,zero_mul]⟩
  exact ⟨fun hx => by simpa using h.neg.isUnit_add_left_of_commute hx (Commute.all _ _),
    fun hx => h.isUnit_add_left_of_commute hx (Commute.all _ _)⟩

omit [NeZero m] in
lemma inv_shift {x t : ZMod m} (hx : IsUnit x) (ht : t^3 = 0) (z : ZMod m) :
    (x+t*z)⁻¹ = x⁻¹ - t*z*x⁻¹^2 + (t*z)^2*x⁻¹^3 := by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination (1 - t*z*x⁻¹ + (t*z)^2*x⁻¹^2)*(ZMod.mul_inv_of_unit x hx) +
    z^3*x⁻¹^3*ht

lemma orbit_eval (ψ : AddChar (ZMod m) ℂ) (a b : ZMod m) {t x : ZMod m}
    (hx : IsUnit x) (ht : t^3 = 0) :
    orbitSum ψ a b t x = ψ (a*x+b*x⁻¹) *
      quadSum ψ (t*(a-b*x⁻¹^2)) (t^2*(b*x⁻¹^3)) := by
  rw [orbitSum,quadSum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [twistTerm,if_pos ((shift_unit ht z).mpr hx),inv_shift hx ht,← AddChar.map_add_eq_mul]
  congr 1
  ring

omit [NeZero m] in
lemma cube_zero (hm : m = q^2*d) (hd : d ∣ q) : (q:ZMod m)^3 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,hm,pow_succ]
  exact Nat.mul_dvd_mul_left _ hd

lemma orbit_off {ψ : AddChar (ZMod m) ℂ} (hi : Function.Injective ψ)
    (hm : m = q^2*d) (hd : d ∣ q) (e : ZMod m →+* ZMod q) (a b x : ZMod m)
    (hx : x ∉ critical e a b) : orbitSum ψ a b q x = 0 := by
  have ht := cube_zero hm hd
  by_cases h : IsUnit x
  · have hn : e (a*x^2-b) ≠ 0 := fun h' => hx (mem_filter.mpr ⟨mem_univ _,h,h'⟩)
    have hz : (q:ZMod m)^2*d = 0 := by
      rw [← Nat.cast_pow,← Nat.cast_mul,← hm,ZMod.natCast_self]
    have h₁ : (q:ZMod m)*(a-b*x⁻¹^2)*d ≠ 0 := by
      intro he
      apply hn
      rw [proj_kernel e (show m = q*d*q by rw [hm]; ring),Nat.cast_mul]
      have he' : (q:ZMod m)*d*(a-b*x⁻¹^2) = 0 := by linear_combination he
      linear_combination x^2*he' + (q:ZMod m)*d*b*(x*x⁻¹+1)*(ZMod.mul_inv_of_unit x h)
    have h₂ : (q:ZMod m)^2*(b*x⁻¹^3)*d = 0 := by linear_combination b*x⁻¹^3*hz
    rw [orbit_eval ψ a b h ht,quad_zero hi h₁ h₂,mul_zero]
  · unfold orbitSum
    apply sum_eq_zero
    intro z _
    unfold twistTerm
    exact if_neg (mt (shift_unit ht z).mp h)

lemma shift_bound {ψ : AddChar (ZMod m) ℂ} (hi : Function.Injective ψ)
    (hm : m = q^2*d) (hd : d ∣ q) (e : ZMod m →+* ZMod q) (a b : ZMod m)
    {B : ℝ} (hB : ∀ x : ZMod m, IsUnit x →
      ‖quadSum ψ ((q:ZMod m)*(a-b*x⁻¹^2)) ((q:ZMod m)^2*(b*x⁻¹^3))‖ ≤ B) :
    (m:ℝ)*‖twisted ψ a b‖ ≤ (critical e a b).card*B := by
  have he : ∑ x ∈ critical e a b, orbitSum ψ a b q x = ∑ x, orbitSum ψ a b q x :=
    sum_subset (subset_univ _) (fun x _ => orbit_off hi hm hd e a b x)
  rw [← Complex.norm_natCast,← norm_mul,average_shift ψ a b q,← he]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  · intro x hx
    have hu := (mem_filter.mp hx).2.1
    rw [orbit_eval ψ a b hu (cube_zero hm hd),norm_mul,AddChar.norm_apply,one_mul]
    exact hB x hu

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

lemma larger_power {p k m q d r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hm : m = p^k) (hr : 0 < r) (hq : q = p^r) (hd : d = 1 ∨ d = p)
    (he : m = q^2*d) : PrimitiveKl m := by
  intro _ ψ hi a b hb
  have hm' : (0:ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hq' : 0 < q := hq.symm ▸ pow_pos hp.pos _
  have hd' : d ∣ q := by
    rcases hd with h|h
    · rw [h]; exact one_dvd _
    · rw [h,hq]; exact dvd_pow_self _ hr.ne'
  have : NeZero q := ⟨hq'.ne'⟩
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd' hq').ne'⟩
  have he' : m = q*d*q := by rw [he]; ring
  let e := ZMod.castHom (show q ∣ m by rw [he']; exact dvd_mul_left _ _) (ZMod q)
  have hc := critical_count hp hr hq he' e a b hb
  by_cases h2 : p = 2
  · have hv : evenCost m = 4 := by
      apply if_pos
      rw [hm,← h2]
      exact dvd_pow_self _ hk.ne'
    have hqle : (q:ℝ) ≤ √(m:ℝ) := by
      rw [le_sqrt (by positivity) hm'.le]
      exact_mod_cast (show q^2 ≤ m by rw [he]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))
    have hdle : d ≤ 2 := by omega
    have hcc : ((critical e a b).card:ℝ) ≤ 8*(q:ℝ) := by
      simp only [loss,h2,if_true] at hc
      exact_mod_cast (show (critical e a b).card ≤ 8*q by
        nlinarith [Nat.mul_le_mul_left q hdle])
    rw [hv]
    apply le_of_mul_le_mul_left _ hm'
    apply (shift_bound hi he hd' e a b (B := m) (fun _ _ => quad_trivial _ _ _)).trans
    rw [mul_comm (m:ℝ) (4*_ * 2)]
    apply mul_le_mul_of_nonneg_right _ hm'.le
    linarith
  · have ht := unit_two hp hk hm h2
    have hcc : ((critical e a b).card:ℝ) ≤ 2*((q:ℝ)*d) := by
      simp only [loss,if_neg h2,mul_one] at hc
      exact_mod_cast hc
    have hw (x : ZMod m) (hx : IsUnit x) :
        ‖quadSum ψ ((q:ZMod m)*(a-b*x⁻¹^2)) ((q:ZMod m)^2*(b*x⁻¹^3))‖ ≤
          (q:ℝ)*√(m:ℝ) := by
      have hu : IsUnit x⁻¹ := isUnit_iff_exists_inv.mpr ⟨x,ZMod.inv_mul_of_unit _ hx⟩
      exact quad_saving hi he _ _ (ht.mul (hb.mul (hu.pow 3)))
    apply le_of_mul_le_mul_left _ hm'
    apply (shift_bound hi he hd' e a b hw).trans
    apply (mul_le_mul_of_nonneg_right hcc (by positivity : 0 ≤ (q:ℝ)*√(m:ℝ))).trans
    calc
      _ = m*(1*√(m:ℝ)*2) := by
        have : (m:ℝ) = (q:ℝ)^2*d := by exact_mod_cast he
        rw [this]
        ring
      _ ≤ _ := by gcongr; exact evenCost_ge _

lemma higher_primitive (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) : PrimitiveKl (p^k) := by
  have hr : 0 < k/2 := by omega
  rcases (show k = k/2*2 ∨ k = k/2*2+1 by omega) with he|he
  · apply larger_power hp (by omega : 0 < k) rfl hr rfl (Or.inl rfl)
    rw [mul_one,← pow_mul,← he]
  · apply larger_power hp (by omega : 0 < k) rfl hr rfl (Or.inr rfl)
    rw [← pow_mul,← pow_succ,← he]

def PrimeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ), Function.Injective ψ →
    ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → ‖twisted ψ a b‖ ≤ 2*√(p:ℝ)

lemma prime_linear {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (hi : Function.Injective ψ) {a : ZMod p} (ha : a ≠ 0) :
    twisted ψ a 0 = -1 := by
  have h (x : ZMod p) : (if IsUnit x then ψ (a*x+0*x⁻¹) else 0) =
      ψ (a*x) - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0 <;> simp [hx,isUnit_iff_ne_zero]
  unfold twisted
  simp_rw [h]
  rw [sum_sub_distrib,linear_zero hi ha]
  simp

lemma prime_primitive (hw : PrimeWeil) {p : ℕ} (hp : p.Prime) : PrimitiveKl p := by
  intro _ ψ hi a b hb
  have : Fact p.Prime := ⟨hp⟩
  have h₁ : 1 ≤ √(p:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hp.pos)
  by_cases ha : a = 0
  · rw [ha,twisted_swap,prime_linear ψ hi hb.ne_zero,norm_neg,norm_one]
    nlinarith [evenCost_ge p]
  · apply (hw p ψ hi a b ha hb.ne_zero).trans
    nlinarith [evenCost_ge p]

lemma primitive_of_prime (hw : PrimeWeil) : PrimitivePowers := by
  intro p k hp hk
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with he|he
  · rw [← he,pow_one]
    exact prime_primitive hw hp
  · exact higher_primitive p k hp he

theorem reduce_prime (hw : PrimeWeil) : type_of% @OMA.S_mo_370941.main :=
  reduce_primitive (primitive_of_prime hw)

end Discr
end

noncomputable section
namespace Discr
open Finset Real
open scoped Classical

lemma fiber_cancel {ι : Type} {p : ℕ} [NeZero p] (ψ : AddChar (ZMod p) ℂ)
    (hψ : ∑ y, ψ y = 0) (s : Finset ι) (g : ι → ZMod p) (B : ℝ)
    (hf : ∀ y, ((s.filter fun x => g x = y).card:ℝ) ≤ B) :
    ‖∑ x ∈ s, ψ (g x)‖ ≤ p*B-s.card := by
  let n (y : ZMod p) := (s.filter fun x => g x = y).card
  have he : ∑ x ∈ s, ψ (g x) = ∑ y, (n y:ℂ)*ψ y := by
    rw [← sum_fiberwise s g (fun x => ψ (g x))]
    apply sum_congr rfl
    intro y _
    have h : ∑ x ∈ s.filter (fun x => g x = y), ψ (g x) =
        ∑ _x ∈ s.filter (fun x => g x = y), ψ y :=
      sum_congr rfl (fun x hx => congrArg ψ (mem_filter.mp hx).2)
    rw [h,sum_const,nsmul_eq_mul]
  have hn : ∑ y, n y = s.card := by
    simpa [n] using sum_fiberwise s g (fun _ => (1:ℕ))
  have hsub : ∑ y, (n y:ℂ)*ψ y = ∑ y, ((n y:ℂ)-B)*ψ y := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hψ,mul_zero,sub_zero]
  rw [he,hsub]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ y, (B-(n y:ℝ)) := by
      apply sum_congr rfl
      intro y _
      rw [norm_mul,AddChar.norm_apply,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hf y)),neg_sub]
    _ = _ := by rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← Nat.cast_sum,hn]
  exact le_rfl

lemma power_bound {a b : ℂ} {p C : ℝ} (hp : 0 < p) (hab : a*b = p)
    (h : ∀ N : ℕ, ∃ n ≥ N, ‖a^(2*n)+b^(2*n)‖ ≤ C*p^n) : ‖a‖ ≤ √p := by
  by_contra! ha
  have he : ‖a‖*‖b‖ = p := by rw [← norm_mul,hab,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have h₁ : p < ‖a‖^2 := by nlinarith [sq_sqrt hp.le,sqrt_nonneg p]
  have h₂ : ‖b‖^2 ≤ p := by
    have : ‖b‖ ≤ ‖a‖ := le_of_mul_le_mul_left (by nlinarith) ((sqrt_nonneg _).trans_lt ha)
    nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg b)]
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C+1) ((one_lt_div hp).mpr h₁)
  obtain ⟨n,hn,hb⟩ := h N
  have hh := hN.trans_le (pow_le_pow_right₀ ((one_lt_div hp).mpr h₁).le hn)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hh
  have hle := norm_sub_norm_le (a^(2*n)) (-(b^(2*n)))
  rw [sub_neg_eq_add,norm_neg,norm_pow,norm_pow,pow_mul,pow_mul] at hle
  linarith [pow_le_pow_left₀ (sq_nonneg _) h₂ n]

def trPhase {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    (a b : ZMod p) (x : K) :=
  Algebra.trace (ZMod p) K (algebraMap (ZMod p) K a*x + algebraMap (ZMod p) K b*x⁻¹)

def TraceUpper : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p), a ≠ 0 → b ≠ 0 →
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N, ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
      Fintype.card K = p^(2*n) → ∀ y,
      (((univ.erase (0:K)).filter fun x => trPhase a b x = y).card:ℝ) ≤
        ((Fintype.card K:ℝ)-1)/p+C*(p:ℝ)^n

def LiftIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ), Function.Injective ψ →
    ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
    ∃ α β : ℂ, α*β = p ∧ twisted ψ a b = -(α+β) ∧
      ∀ n : ℕ, 0 < n → ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
        Fintype.card K = p^(2*n) →
        ∑ x ∈ univ.erase (0:K), ψ (trPhase a b x) = -(α^(2*n)+β^(2*n))

lemma prime_of_lifts (hl : LiftIdentity) (ht : TraceUpper) : PrimeWeil := by
  intro p hp ψ hi a b ha hb
  obtain ⟨α,β,hprod,hs,h⟩ := hl p ψ hi a b ha hb
  obtain ⟨C,N,hC⟩ := ht p a b ha hb
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have he : α*β = ((p:ℝ):ℂ) := by simpa using hprod
  have hψ : ∑ y, ψ y = 0 := by
    simpa using linear_zero hi (one_ne_zero : (1:ZMod p) ≠ 0)
  have aux (M : ℕ) : ∃ n ≥ M, ‖α^(2*n)+β^(2*n)‖ ≤ ((p:ℝ)*C)*(p:ℝ)^n := by
    let n := M+N+1
    have hn : 0 < n := by unfold n; omega
    let K := GaloisField p (2*n)
    let : Fintype K := Fintype.ofFinite K
    have hk : Fintype.card K = p^(2*n) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p _ (by omega)
    refine ⟨n,by unfold n; omega,?_⟩
    rw [← norm_neg,← h n hn K hk]
    apply (fiber_cancel ψ hψ _ _ _ (hC n (by unfold n; omega) K hk)).trans_eq
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
    field_simp
    ring
  have h₁ := power_bound hp' he aux
  have h₂ := power_bound hp' ((mul_comm β α).trans he) (C := (p:ℝ)*C) (by
    intro M
    obtain ⟨n,hn,h⟩ := aux M
    exact ⟨n,hn,by rwa [add_comm]⟩)
  rw [hs,norm_neg,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem reduce_lifts (hl : LiftIdentity) (ht : TraceUpper) : type_of% @OMA.S_mo_370941.main :=
  reduce_prime (prime_of_lifts hl ht)

end Discr
end

noncomputable section
namespace StepAux
open Finset Polynomial
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι]

lemma constraints (H : ι → K[X][X]) (M L : ℕ) (hL : ∀ i, (H i).natDegree < L)
    (h : L*M < Fintype.card ι) :
    ∃ c : ι → K, (∃ i, c i ≠ 0) ∧ ∀ x : K,
      X^M ∣ ∑ i, C (c i) * (H i).eval (C x) := by
  let f (i : ι) (w : Fin L × Fin M) := ((H i).coeff w.1).coeff w.2
  have hli : ¬LinearIndependent K f := by
    intro hi
    have ht := hi.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin] at ht
    omega
  obtain ⟨c,hc,hne⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨c,hne,fun x => ?_⟩
  have he (i : ι) : C (c i) * (H i).eval (C x) =
      ∑ n ∈ range L, (C (c i)*(H i).coeff n)*(C x)^n := by
    rw [eval_eq_sum_range' (hL i),mul_sum]
    simp only [mul_assoc]
  simp_rw [he]
  rw [sum_comm]
  apply Finset.dvd_sum
  intro n hn
  rw [← sum_mul]
  apply dvd_mul_of_dvd_left
  rw [X_pow_dvd_iff]
  intro t ht
  have hh := congrFun hc (⟨n,mem_range.mp hn⟩,⟨t,ht⟩)
  simp only [Finset.sum_apply,f,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
  rw [finsetSum_coeff]
  simpa only [coeff_C_mul] using hh

abbrev Idx (I p D : ℕ) := Fin I × Fin p × Fin D

variable {I p D M q : ℕ}

def term (q D p : ℕ) (G : K[X]) (i j u : ℕ) :=
  X^(q*i+u+D*(p-1-j)) * G^j

def jet (M p : ℕ) (A : K[X]) (i j u : ℕ) : K[X][X] :=
  let Y : K[X][X] := X
  let T : K[X][X] := C X
  Y^(i+M*(p-1-j)) * (Y+T)^u *
    (((A.map C).comp (Y+T)) - (A.map C))^j

lemma jet_deg {A : K[X]} (ha : A.natDegree ≤ 2*M) {i j u : ℕ}
    (hi : i < I) (hj : j < p) (hu : u < D) :
    (jet M p A i j u).natDegree < I+D+3*M*p := by
  let T : K[X][X] := C X
  have h₁ : (X+T).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp [T])
  have h₂ : (A.map (C : K →+* K[X])).natDegree ≤ 2*M := natDegree_map_le.trans ha
  have h₃ : ((A.map C).comp (X+T)-A.map C).natDegree ≤ 2*M := by
    apply (natDegree_sub_le_iff_left h₂).mpr
    rw [natDegree_comp]
    exact (Nat.mul_le_mul h₂ h₁).trans (by simp)
  have h₄ : (jet M p A i j u).natDegree ≤ i+M*(p-1-j)+u*1+j*(2*M) := by
    unfold jet
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le j h₃))
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow _).le
      (natDegree_pow_le_of_le u h₁))
  apply h₄.trans_lt
  nlinarith [Nat.mul_le_mul_left M (show p-1-j ≤ p by omega),Nat.mul_le_mul_left M hj.le]

lemma term_deg {G : K[X]} (hG : G.natDegree = 2*D) (hd : 0 < D) (hq : q = p*D)
    (i j u : ℕ) (hj : j < p) {c : K} (hc : c ≠ 0) :
    (C c * term q D p G i j u).natDegree = D*(p-1) + ((i*p+j)*D+u) := by
  have hg : G ≠ 0 := fun h => by simp [h] at hG; omega
  rw [natDegree_C_mul hc,term,natDegree_mul (by simp) (pow_ne_zero _ hg),natDegree_X_pow,
    natDegree_pow,hG,hq]
  have h : p-1-j+j = p-1 := by omega
  nlinarith [congrArg (fun n => D*n) h]

lemma pack_inj {a b c d N : ℕ} (hb : b < N) (hd : d < N)
    (h : a*N+b = c*N+d) : a = c ∧ b = d := by
  have he : a = c := by
    rcases lt_trichotomy a c with hl|hl|hl
    · nlinarith [Nat.mul_le_mul_right N (show a+1 ≤ c from hl)]
    · exact hl
    · nlinarith [Nat.mul_le_mul_right N (show c+1 ≤ a from hl)]
  exact ⟨he,by rw [he] at h; omega⟩

lemma aux_deg {G : K[X]} (hG : G.natDegree = 2*D) (hd : 0 < D) (hq : q = p*D)
    (c : Idx I p D → K) (hc : ∃ i, c i ≠ 0) :
    let P := ∑ w, C (c w)*term q D p G w.1 w.2.1 w.2.2
    P ≠ 0 ∧ P.natDegree ≤ (I+2)*q := by
  let f (w : Idx I p D) := C (c w)*term q D p G w.1 w.2.1 w.2.2
  change (∑ w, f w) ≠ 0 ∧ (∑ w, f w).natDegree ≤ _
  have he (w : Idx I p D) (h : c w ≠ 0) :
      (f w).natDegree = D*(p-1) + ((w.1.val*p+w.2.1.val)*D+w.2.2.val) :=
    term_deg hG hd hq _ _ _ w.2.1.isLt h
  constructor
  · obtain ⟨w,hw⟩ := hc
    have hg : G ≠ 0 := fun h => by simp [h] at hG; omega
    have hf : f w ≠ 0 := by simp [f,term,hg,hw]
    intro h
    have hz := congrArg degree h
    rw [degree_sum_eq_of_disjoint,degree_zero] at hz
    · exact hf (degree_eq_bot.mp (le_bot_iff.mp (hz ▸
        (le_sup (f := fun i => (f i).degree) (mem_univ w)))))
    intro x hx y hy hxy hdeg
    have hn (z : Idx I p D) (hh : f z ≠ 0) : c z ≠ 0 := fun h => hh (by simp [f,h])
    have heq := natDegree_eq_of_degree_eq (show (f x).degree = (f y).degree from hdeg)
    rw [he x (hn x hx.2),he y (hn y hy.2)] at heq
    obtain ⟨h₁,h₂⟩ := pack_inj x.2.2.isLt y.2.2.isLt (Nat.add_left_cancel heq)
    obtain ⟨h₃,h₄⟩ := pack_inj x.2.1.isLt y.2.1.isLt h₁
    exact hxy (Prod.ext (Fin.ext h₃) (Prod.ext (Fin.ext h₄) (Fin.ext h₂)))
  · apply natDegree_sum_le_of_forall_le
    intro w _
    by_cases h : c w = 0
    · simp [f,h]
    rw [he w h,hq]
    have h₁ : w.1.val*p+w.2.1.val+1 ≤ I*p := by
      nlinarith [Nat.mul_le_mul_right p (show w.1.val+1 ≤ I from w.1.isLt),w.2.1.isLt]
    nlinarith [Nat.mul_le_mul_right D h₁,w.2.2.isLt,Nat.mul_le_mul_left D (Nat.sub_le p 1)]

end StepAux
end

noncomputable section
namespace StepAux
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {a b x : K} {D M p n r : ℕ}

def piece (a b : K) (D k : ℕ) := C (a^k)*X^(D+k)+C (b^k)*X^(D-k)

def parts (a b : K) (D p n : ℕ) := ∑ i ∈ range n, piece a b D (p^i)

def tracePol (a b y : K) (D p n : ℕ) := parts a b D p n - C y*X^D

lemma piece_deg (a b : K) (D k : ℕ) : (piece a b D k).natDegree ≤ D+k := by
  unfold piece
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))

lemma parts_deg (a b : K) (D p n : ℕ) (h : ∀ i < n, p^i < D) (hd : 0 < D) :
    (parts a b D p n).natDegree < 2*D := by
  apply lt_of_le_of_lt (b := 2*D-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (piece_deg _ _ _ _).trans (by have := h i (mem_range.mp hi); omega)

lemma trace_deg (hp : 1 < p) (ha : a ≠ 0) (b y : K) (hD : D = p^r) :
    (tracePol a b y D p (r+1)).natDegree = 2*D := by
  have hd : 0 < D := hD.symm ▸ pow_pos (by omega) _
  have hl := parts_deg a b D p r (fun _ hi => hD.symm ▸ pow_lt_pow_right₀ hp hi) hd
  have he : (piece a b D D).natDegree = 2*D := by
    unfold piece
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul (pow_ne_zero _ ha),
      natDegree_X_pow,two_mul]
    rw [natDegree_C_mul (pow_ne_zero _ ha),natDegree_X_pow]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le) (by omega)
  have ht : (parts a b D p (r+1)).natDegree = 2*D := by
    rw [parts,sum_range_succ,← hD,add_comm,natDegree_add_eq_left_of_natDegree_lt,he]
    rwa [he]
  rw [tracePol,natDegree_sub_eq_left_of_natDegree_lt,ht]
  rw [ht]
  exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le) (by omega)

lemma piece_eval [Fact p.Prime] [CharP K p] (hx : x ≠ 0) (a b : K) {i : ℕ} (hi : p^i ≤ D) :
    (piece a b D (p^i)).eval x = x^D*(a*x+b*x⁻¹)^(p^i) := by
  rw [piece,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X,
    add_pow_char_pow,mul_pow,mul_pow,inv_pow,pow_add,pow_sub₀ _ hx hi]
  ring

lemma trace_zero [Fact p.Prime] [CharP K p] (hx : x ≠ 0) (hp : 1 < p)
    (hD : D = p^r) (a b y : K)
    (h : ∑ i ∈ range (r+1), (a*x+b*x⁻¹)^(p^i) = y) :
    (tracePol a b y D p (r+1)).eval x = 0 := by
  rw [tracePol,eval_sub,eval_mul,eval_C,eval_pow,eval_X,parts,eval_finsetSum,sub_eq_zero,
    mul_comm y,← h,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply piece_eval hx
  rw [hD]
  exact pow_le_pow_right₀ hp.le (Nat.le_of_lt_succ (mem_range.mp hi))

lemma piece_scale (hD : M ≤ D) {k : ℕ} (hk : k ≤ M) (a b : K) :
    piece a b D k = X^(D-M)*piece a b M k := by
  unfold piece
  rw [show D+k = D-M+(M+k) by omega,show D-k = D-M+(M-k) by omega,
    pow_add X (D-M),pow_add X (D-M)]
  ring

lemma trace_local {R : Type} [CommRing R] (f : K[X] →+* R)
    (hM : f X ^ M = f (C x) ^ M) (hD : M ≤ D) (hd : M ∣ D)
    (hn : n ≤ r) (hN : M = p^n) (hp : 1 < p) (a b y : K)
    (hz : (tracePol a b y D p r).eval x = 0) :
    f (tracePol a b y D p r) = f X^(D-M) *
      (f (parts a b M p n)-f (C ((parts a b M p n).eval x))) := by
  let H := (∑ i ∈ Ico n r, piece a b D (p^i)) - C y*X^D
  have he : tracePol a b y D p r = X^(D-M)*parts a b M p n + H := by
    unfold tracePol parts H
    rw [← sum_range_add_sum_Ico _ hn,add_sub_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact piece_scale hD (hN.symm ▸ pow_le_pow_right₀ hp.le (mem_range.mp hi).le) _ _
  have ht (k : ℕ) (hk : M ∣ k) : f X^k = f (C x)^k := by
    obtain ⟨i,rfl⟩ := hk
    rw [pow_mul,pow_mul,hM]
  have h₁ : f H = f (C (H.eval x)) := by
    simp only [H,map_sub,eval_sub,map_mul,map_pow,eval_mul,eval_C,eval_pow,eval_X,
      eval_finsetSum,map_sum,ht D hd]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h : M ∣ p^i := hN.symm ▸ pow_dvd_pow p (mem_Ico.mp hi).1
    simp only [piece,map_add,map_mul,map_pow,eval_add,eval_mul,eval_C,eval_pow,eval_X,
      ht _ (dvd_add hd h),ht _ (Nat.dvd_sub hd h)]
  have h₂ := congrArg f (congrArg (C : K →+* K[X]) hz)
  rw [he,eval_add,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow,map_zero,map_add,
    map_mul,map_pow,map_zero] at h₂
  rw [he,map_add,map_mul,map_pow,h₁,ht _ (Nat.dvd_sub hd (dvd_refl M))]
  linear_combination h₂

end StepAux
end

noncomputable section
namespace StepAux
open Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] {M p q D I : ℕ}

lemma jet_eval (A : K[X]) (x : K) (i j u : ℕ) :
    ((jet M p A i j u).eval (C x)).comp (X-C x) =
    C x ^ (i+M*(p-1-j)) * X^u * (A-C (A.eval x))^j := by
  simp only [jet,eval_mul,eval_pow,eval_X,eval_add,eval_C,eval_sub,eval_comp,
    eval_map_apply]
  rw [eval_map]
  change ((C x ^ _ * (C x+X)^u * ((A.comp (C x+X))-C (A.eval x))^j)).comp (X-C x) = _
  rw [mul_comp,mul_comp,pow_comp,pow_comp,pow_comp,sub_comp,comp_assoc,add_comp,
    X_comp,C_comp,C_comp,show C x+(X-C x) = X by ring,comp_X]

lemma transfer_term {R : Type} [CommRing R] (f : K[X] →+* R) (x : K)
    (hM : f X ^ M = f (C x) ^ M) (hq : f X ^ q = f (C x))
    (hD : M ≤ D)
    (A G : K[X]) (hg : f G = f X ^ (D-M) * (f A - f (C (A.eval x))))
    (i j u : ℕ) (hj : j < p) :
    f (term q D p G i j u) =
    f X ^ ((D-M)*(p-1)) * f (((jet M p A i j u).eval (C x)).comp (X-C x)) := by
  rw [jet_eval,term]
  simp only [map_mul,map_pow,map_sub,hg]
  have he : D*(p-1-j) + (D-M)*j = (D-M)*(p-1)+M*(p-1-j) := by
    have he₁ : p-1-j+j = p-1 := by omega
    have he₂ : D-M+M = D := by omega
    nlinarith [congrArg (fun n => (D-M)*n) he₁,congrArg (fun n => n*(p-1-j)) he₂]
  rw [mul_pow,pow_add,pow_add,← pow_mul]
  rw [show f X^(q*i) = f (C x)^i by rw [pow_mul,hq]]
  rw [pow_add (f (C x)),pow_mul (f (C x)),← hM,← pow_mul]
  calc
    _ = (f (C x)^i * f X^u) *
        f X ^ (D*(p-1-j)+(D-M)*j) * (f A-f (C (A.eval x)))^j := by rw [pow_add]; ring
    _ = _ := by rw [he,pow_add]; ring

lemma high_order {A G : K[X]} {x : K} (hD : M ≤ D)
    (f : K[X] →+* (K[X] ⧸ Ideal.span ({(X-C x)^M} : Set K[X])))
    (hf : f = Ideal.Quotient.mk _) (hM : f X ^ M = f (C x) ^ M)
    (hq : f X ^ q = f (C x))
    (hg : f G = f X ^ (D-M) * (f A - f (C (A.eval x))))
    (c : Idx I p D → K)
    (hc : X^M ∣ ∑ w, C (c w) * (jet M p A w.1 w.2.1 w.2.2).eval (C x)) :
    (X-C x)^M ∣ ∑ w, C (c w)*term q D p G w.1 w.2.1 w.2.2 := by
  have hk (P : K[X]) : f P = 0 ↔ (X-C x)^M ∣ P := by
    rw [hf,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have he := map_dvd (compRingHom (X-C x)) hc
  simp only [coe_compRingHom_apply,X_pow_comp,Polynomial.sum_comp,mul_comp,C_comp] at he
  apply (hk _).mp
  have hh := (hk _).mpr he
  rw [map_sum] at hh ⊢
  rw [← mul_zero (f X ^ ((D-M)*(p-1))),← hh,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [map_mul,map_mul,transfer_term f x hM hq hD A G hg _ _ _ w.2.1.isLt]
  ring

lemma count_zeros [Fintype K] (s : Finset K) (P : K[X]) (hp : P ≠ 0)
    (h : ∀ x ∈ s, (X-C x)^M ∣ P) : s.card*M ≤ P.natDegree := by
  calc
    _ = ∑ _x ∈ s, M := by simp
    _ ≤ ∑ x ∈ s, P.roots.count x := by
      apply sum_le_sum
      intro x hx
      rw [count_roots,le_rootMultiplicity_iff hp]
      exact h x hx
    _ ≤ ∑ x : K, P.roots.count x := sum_le_sum_of_subset (subset_univ _)
    _ = P.roots.card := Multiset.sum_count_eq_card (fun _ _ => mem_univ _)
    _ ≤ _ := card_roots' _

end StepAux
end

noncomputable section
namespace StepAux
open Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {p q M D n I : ℕ} [Fact p.Prime]

lemma jet_count [CharP K p] (s : Finset K) (a b y : K) (ha : a ≠ 0)
    (hM : M = p^n) (hn : 0 < n) (hD : D = p^(2*n-1)) (hq : q = M^2)
    (hc : Fintype.card K = q)
    (hdim : (I+D+3*M*p)*M < I*(p*D))
    (hs : ∀ x ∈ s, x ≠ 0 ∧ ∑ i ∈ range (2*n), (a*x+b*x⁻¹)^(p^i) = y) :
    s.card*M ≤ (I+2)*q := by
  have hp := (Fact.out : p.Prime).one_lt
  have hm : 0 < M := hM.symm ▸ pow_pos (by omega) _
  have hd : M ∣ D := by rw [hM,hD]; exact pow_dvd_pow _ (by omega)
  have hd' : 0 < D := hD.symm ▸ pow_pos (by omega) _
  have hle := Nat.le_of_dvd hd' hd
  have he : q = p*D := by
    rw [hq,hM,hD,← pow_mul,← pow_succ',show 2*n-1+1 = n*2 by omega]
  let A := parts a b M p n
  let G := tracePol a b y D p (2*n)
  have hA : A.natDegree ≤ 2*M := (parts_deg a b M p n
    (fun i hi => by rw [hM]; exact pow_lt_pow_right₀ hp hi) hm).le
  have hG : G.natDegree = 2*D := by
    have h := trace_deg hp ha b y hD
    rwa [show 2*n-1+1 = 2*n by omega] at h
  let H (w : Idx I p D) := jet M p A w.1 w.2.1 w.2.2
  obtain ⟨c,hc',hjet⟩ := constraints H M (I+D+3*M*p)
    (fun w => jet_deg hA w.1.isLt w.2.1.isLt w.2.2.isLt)
    (by simpa [Idx] using hdim)
  let P := ∑ w, C (c w)*term q D p G w.1 w.2.1 w.2.2
  obtain ⟨hne,hle'⟩ := aux_deg hG hd' he c hc'
  apply le_trans _ hle'
  apply count_zeros s P hne
  intro x hx
  obtain ⟨hx,ht⟩ := hs x hx
  have hz : G.eval x = 0 := by
    have ht' := trace_zero hx hp hD a b y
    rw [show 2*n-1+1 = 2*n by omega] at ht'
    exact ht' ht
  let f := Ideal.Quotient.mk (Ideal.span ({(X-C x)^M} : Set K[X]))
  have h₁ : f X ^ M = f (C x) ^ M := by
    have hpow : (X:K[X])^M - C x ^ M = (X-C x)^M := by rw [hM,sub_pow_char_pow]
    rw [← sub_eq_zero,← map_pow,← map_pow,← map_sub,hpow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h₂ : f X ^ q = f (C x) := by
    rw [hq,sq,pow_mul,h₁,← pow_mul,← sq,← hq,← map_pow,← map_pow,← hc,FiniteField.pow_card]
  have hg := trace_local f h₁ hle hd (by omega : n ≤ 2*n) hM hp a b y hz
  exact high_order hle f rfl h₁ h₂ hg c (hjet x)

omit [Fact p.Prime] in
lemma dimensions (hp : 2 ≤ p) (hm : 5 ≤ M) (hd : M^2 = p*D)
    (ht : I*p = M+5*p^2) : (I+D+3*M*p)*M < I*(p*D) := by
  have hl : I < 2*p*M := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
    nlinarith [Nat.mul_le_mul_right M (show 4 ≤ p^2 by nlinarith),
      Nat.mul_le_mul_right (p^2) hm]
  have hEq : I*(p*D) = M*D+5*p*M^2 := by
    rw [← mul_assoc,ht,hd]
    ring
  rw [hEq]
  nlinarith [Nat.mul_lt_mul_of_pos_right hl (show 0 < M by omega)]

omit [Fact p.Prime] in
lemma final_est {s : ℕ} (hp : 2 ≤ p) (hm : 5 ≤ M)
    (ht : I*p = M+5*p^2) (hs : s*M ≤ (I+2)*M^2) :
    (s:ℝ) ≤ ((M:ℝ)^2-1)/p+(5*p+3)*(M:ℝ) := by
  have hl : s ≤ (I+2)*M := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M by omega)
    rwa [mul_assoc,← sq]
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ht' : (I:ℝ)*p = M+5*(p:ℝ)^2 := by exact_mod_cast ht
  have hm' : (5:ℝ) ≤ M := by exact_mod_cast hm
  apply le_trans (show (s:ℝ) ≤ (I+2:ℝ)*M by exact_mod_cast hl)
  rw [← sub_le_iff_le_add,le_div_iff₀ hp']
  have hp'' : (2:ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [congrArg (fun z => z*(M:ℝ)) ht']

theorem trace_upper : Discr.TraceUpper := by
  intro p hp a b ha _
  refine ⟨5*p+3,3,?_⟩
  intro n hn K _ _ _ hc y
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let M := p^n
  let D := p^(2*n-1)
  let I := p^(n-1)+5*p
  have hq : Fintype.card K = M^2 := by rw [hc,show 2*n = n*2 by omega,pow_mul]
  have hd : M^2 = p*D := by
    unfold M D
    rw [← pow_mul,← pow_succ',show 2*n-1+1 = n*2 by omega]
  have hm : 5 ≤ M := le_trans (by decide : 5 ≤ 2^3) ((Nat.pow_le_pow_left hp.out.two_le 3).trans
    (pow_le_pow_right₀ hp.out.one_lt.le hn))
  have ht : I*p = M+5*p^2 := by
    unfold I M
    rw [add_mul,← pow_succ,show n-1+1 = n by omega]
    ring
  have hf : Module.finrank (ZMod p) K = 2*n := by
    apply Nat.pow_right_injective hp.out.two_le
    dsimp only
    rw [← hc,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  rw [hq,Nat.cast_pow,← Nat.cast_pow p n]
  apply final_est hp.out.two_le hm ht
  apply jet_count (n := n) (p := p) (D := D) _ (algebraMap (ZMod p) K a)
    (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K y)
    ((map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr ha)
    (show M = p^n from rfl) (by omega) rfl rfl hq (dimensions hp.out.two_le hm hd ht)
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  refine ⟨(mem_erase.mp hx).1,?_⟩
  have h := congrArg (algebraMap (ZMod p) K) hy
  rwa [Discr.trPhase,FiniteField.algebraMap_trace_eq_sum_pow,hf,Nat.card_eq_fintype_card,
    ZMod.card] at h

end StepAux
end

theorem Discr.reduce_identity (hl : Discr.LiftIdentity) : type_of% @OMA.S_mo_370941.main :=
  Discr.reduce_lifts hl StepAux.trace_upper

noncomputable section
namespace LiftSum
open Finset Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p)

def wt (F : (ZMod p)[X]) : ℂ :=
  if F.coeff 0 = 0 then 0 else ψ (-a * F.nextCoeff - b * F.coeff 1 / F.coeff 0)

lemma wt_one : wt ψ a b 1 = 1 := by
  simp [wt, nextCoeff, coeff_one, AddChar.map_zero_eq_one]

lemma wt_mul {F G : (ZMod p)[X]} (hf : F.Monic) (hg : G.Monic) :
    wt ψ a b (F*G) = wt ψ a b F * wt ψ a b G := by
  have h : (F*G).coeff 1 = F.coeff 0*G.coeff 1 + F.coeff 1*G.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [add_comm]
  unfold wt
  rw [mul_coeff_zero, h, hf.nextCoeff_mul hg]
  by_cases hF : F.coeff 0 = 0
  · simp [hF]
  by_cases hG : G.coeff 0 = 0
  · simp [hG]
  rw [if_neg (mul_ne_zero hF hG), if_neg hF, if_neg hG, ← ψ.map_add_eq_mul]
  congr 1
  field_simp
  ring

lemma wt_pow {F : (ZMod p)[X]} (hf : F.Monic) (n : ℕ) :
    wt ψ a b (F^n) = wt ψ a b F ^ n := by
  induction n with
  | zero => simp [wt_one]
  | succ n ih => rw [pow_succ, wt_mul _ _ _ (hf.pow n) hf, ih, pow_succ]

variable (p) in
def mons (n : ℕ) : Finset (ZMod p)[X] :=
  Set.Finite.toFinset (s := {F : (ZMod p)[X] | F.Monic ∧ F.natDegree = n}) (by
    apply Set.Finite.of_injOn (f := fun F : (ZMod p)[X] => fun i : Fin (n+1) => F.coeff i)
      (Set.mapsTo_univ _ _) _ (Set.finite_univ)
    intro F hF G hG h
    ext i
    by_cases hi : i < n+1
    · exact congrFun h ⟨i,hi⟩
    rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by rw [hF.2]; omega),
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by rw [hG.2]; omega)])

lemma mem_mons {n : ℕ} {F : (ZMod p)[X]} :
    F ∈ mons p n ↔ F.Monic ∧ F.natDegree = n := Set.Finite.mem_toFinset _

def S (n : ℕ) := ∑ F ∈ mons p n, wt ψ a b F

lemma S_zero : S ψ a b 0 = 1 := by
  have h : mons p 0 = {1} := by
    ext F
    rw [mem_mons, mem_singleton]
    exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, by rintro rfl; exact ⟨monic_one,natDegree_one⟩⟩
  rw [S,h,sum_singleton,wt_one]

lemma S_one : S ψ a b 1 = Discr.twisted ψ a b := by
  symm
  unfold S Discr.twisted
  refine sum_bij' (fun x _ => X - C x) (fun F _ => -F.coeff 0) ?_ ?_ ?_ ?_ ?_
  · intro x _
    rw [mem_mons]
    exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  · exact fun _ _ => mem_univ _
  · intro x _
    simp
  · intro F h
    obtain ⟨hm,hd⟩ := mem_mons.mp h
    simpa using (hm.eq_X_add_C hd).symm
  · intro x _
    by_cases hx : x = 0
    · simp [hx,wt]
    simp [wt,isUnit_iff_ne_zero,hx,nextCoeff,div_eq_mul_inv]

def quad (z : ZMod p × ZMod p) : (ZMod p)[X] := C 1 * X^2 + C z.2 * X + C z.1

lemma quad_deg (z : ZMod p × ZMod p) : (quad z).natDegree = 2 :=
  natDegree_quadratic one_ne_zero

lemma S_two (hi : Function.Injective ψ) (ha : a ≠ 0) (hb : b ≠ 0) :
    S ψ a b 2 = p := by
  have he : S ψ a b 2 = ∑ z : ZMod p × ZMod p,
      if z.1 = 0 then (0:ℂ) else ψ ((-a-b/z.1)*z.2) := by
    symm
    apply sum_bij' (fun z _ => quad z) (fun F _ => (F.coeff 0,F.coeff 1))
    · intro z _
      rw [mem_mons]
      exact ⟨leadingCoeff_quadratic one_ne_zero, quad_deg z⟩
    · exact fun _ _ => mem_univ _
    · intro z _
      simp [quad,coeff_X_pow]
    · intro F h
      obtain ⟨hm,hd⟩ := mem_mons.mp h
      ext i
      have hf := hm.coeff_natDegree
      rw [hd] at hf
      by_cases hl : i ≤ 2
      · interval_cases i <;> simp [quad,coeff_X_pow,hf]
      have hq := quad_deg (F.coeff 0,F.coeff 1)
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    · intro z _
      rw [wt,nextCoeff_of_natDegree_pos (by rw [quad_deg]; decide),quad_deg]
      simp [quad,coeff_X_pow]
      split
      · rfl
      congr 1
      ring
  rw [he,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem (-b/a) (mem_univ _)]
  · have hn := div_ne_zero (neg_ne_zero.mpr hb) ha
    have hz : -a-b/(-b/a) = 0 := by field_simp; ring
    simp [hn,hz,AddChar.map_zero_eq_one,ZMod.card]
  intro x _ hx
  by_cases hz : x = 0
  · simp [hz]
  simp only [if_neg hz]
  apply Discr.linear_zero hi
  intro h
  apply hx
  field_simp at h ⊢
  linear_combination -h

lemma S_large (hi : Function.Injective ψ) (ha : a ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    S ψ a b n = 0 := by
  let Q : (ZMod p)[X] := X^(n-1)
  have hq : Q.natDegree = n-1 := natDegree_X_pow _
  have aux (F R : (ZMod p)[X]) (hf : F ∈ mons p n) (hr : R.natDegree = n-1) :
      F+R ∈ mons p n := by
    obtain ⟨hm,hd⟩ := mem_mons.mp hf
    have hl : R.natDegree < F.natDegree := by omega
    exact mem_mons.mpr ⟨hm.add_of_left (degree_lt_degree hl),
      (natDegree_add_eq_left_of_natDegree_lt hl).trans hd⟩
  have he : ψ (-a)*S ψ a b n = S ψ a b n := by
    unfold S
    rw [mul_sum]
    apply sum_bij' (fun F _ => F+Q) (fun F _ => F+ -Q)
    · exact fun F hf => aux F Q hf hq
    · exact fun F hf => aux F (-Q) hf (by rw [natDegree_neg,hq])
    · intros; simp
    · intros; simp
    intro F hf
    have hd := (mem_mons.mp (aux F Q hf hq)).2
    have hf' := (mem_mons.mp hf).2
    simp only [wt,nextCoeff,hd,hf',show n ≠ 0 by omega,if_false,coeff_add,Q,coeff_X_pow,
      show 0 ≠ n-1 by omega,show 1 ≠ n-1 by omega,if_true,add_zero]
    split
    · simp
    rw [← ψ.map_add_eq_mul]
    congr 1
    ring
  by_contra h
  have hv := mul_right_cancel₀ h (he.trans (one_mul _).symm)
  rw [← ψ.map_zero_eq_one] at hv
  exact neg_ne_zero.mpr ha (hi hv)

end LiftSum
end

noncomputable section
namespace LiftSum
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {n N : ℕ} {F P : (ZMod p)[X]}

variable (p) in
def primes (N : ℕ) := ((range (N+1)).biUnion (mons p)).filter Irreducible

lemma mem_primes : P ∈ primes p N ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N := by
  simp only [primes,mem_filter,mem_biUnion,mem_range,mem_mons]
  constructor
  · rintro ⟨⟨i,hi,hm,rfl⟩,hp⟩
    exact ⟨hm,hp,by omega⟩
  · rintro ⟨hm,hp,hl⟩
    exact ⟨⟨_,Nat.lt_succ_of_le hl,hm,rfl⟩,hp⟩

lemma power_count (hf : F ∈ mons p n) (hm : P.Monic) (hp : Irreducible P) :
    ((normalizedFactors F).count P : ℂ) * (P.natDegree : ℂ) =
      ∑ r ∈ Icc 1 n, if P.natDegree ∣ r then
        (if P^(r/P.natDegree) ∣ F then (P.natDegree : ℂ) else 0) else 0 := by
  obtain ⟨hF,hd⟩ := mem_mons.mp hf
  have hpos := hp.natDegree_pos
  have hdvd (j : ℕ) : P^j ∣ F ↔ j ≤ (normalizedFactors F).count P := by
    rw [pow_dvd_iff_le_emultiplicity,le_emultiplicity_iff_replicate_le_normalizedFactors hp hF.ne_zero,
      (normalize_eq_self_iff_monic hm.ne_zero).mpr hm,Multiset.le_count_iff_replicate_le]
  have he : ((normalizedFactors F).count P : ℂ) * (P.natDegree : ℂ) =
      ∑ _j ∈ Icc 1 ((normalizedFactors F).count P), (P.natDegree : ℂ) := by
    rw [sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
  rw [he,← sum_filter,← sum_filter]
  refine sum_bij' (fun j _ => j * P.natDegree) (fun r _ => r/P.natDegree) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    have hl := natDegree_le_of_dvd ((hdvd j).mpr hj') hF.ne_zero
    rw [natDegree_pow,hd] at hl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj hpos,hl⟩,
      dvd_mul_left _ _⟩,by rw [Nat.mul_div_cancel _ hpos]; exact (hdvd j).mpr hj'⟩
  · intro r hr
    obtain ⟨hr,hd'⟩ := mem_filter.mp hr
    obtain ⟨hr,hdr⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hr).1 hdr) hpos,(hdvd _).mp hd'⟩
  · exact fun j _ => Nat.mul_div_cancel j hpos
  · exact fun r hr => Nat.div_mul_cancel (mem_filter.mp (mem_filter.mp hr).1).2
  · intros; rfl

lemma count_deg (hf : F ∈ mons p n) (hn : n ≤ N) :
    (n : ℂ) = ∑ P ∈ primes p N, ∑ r ∈ Icc 1 n, if P.natDegree ∣ r then
        (if P^(r/P.natDegree) ∣ F then (P.natDegree : ℂ) else 0) else 0 := by
  obtain ⟨hF,hd⟩ := mem_mons.mp hf
  have hm (P) (h : P ∈ normalizedFactors F) : P ∈ primes p N := by
    obtain ⟨hi,he,hp⟩ := (mem_normalizedFactors_iff' hF.ne_zero).mp h
    exact mem_primes.mpr ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp he,hi,
      (natDegree_le_of_dvd hp hF.ne_zero).trans (hd.le.trans hn)⟩
  have he := natDegree_multiset_prod_of_monic (normalizedFactors F)
    (fun P h => (mem_primes.mp (hm P h)).1)
  rw [prod_normalizedFactors_eq hF.ne_zero,(normalize_eq_self_iff_monic hF.ne_zero).mpr hF,
    hd,sum_multiset_map_count] at he
  calc
    (n : ℂ) = ∑ P ∈ (normalizedFactors F).toFinset,
        ((normalizedFactors F).count P : ℂ) * P.natDegree := by
      exact_mod_cast (by simpa only [smul_eq_mul] using he :
        n = ∑ P ∈ (normalizedFactors F).toFinset, (normalizedFactors F).count P * P.natDegree)
    _ = ∑ P ∈ primes p N, ((normalizedFactors F).count P : ℂ) * P.natDegree := by
      apply sum_subset (fun P h => hm P (Multiset.mem_toFinset.mp h))
      intro P _ h
      rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h)]
      simp
    _ = _ := sum_congr rfl fun P h =>
      power_count hf (mem_primes.mp h).1 (mem_primes.mp h).2.1

variable (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p)

lemma multiples (hm : P.Monic) {r : ℕ} (hr : r ≤ n) (hd : P.natDegree ∣ r) :
    (∑ F ∈ mons p n, (if P^(r/P.natDegree) ∣ F then (P.natDegree : ℂ) else 0)*wt ψ a b F) =
      (P.natDegree : ℂ) * wt ψ a b P ^ (r/P.natDegree) * S ψ a b (n-r) := by
  let Q := P^(r/P.natDegree)
  have hQ : Q.Monic := hm.pow _
  have hdeg : Q.natDegree = r := (natDegree_pow _ _).trans (Nat.div_mul_cancel hd)
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,S,mul_sum]
  symm
  refine sum_bij (fun G _ => Q*G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hm',hd'⟩ := mem_mons.mp hg
    exact mem_filter.mpr ⟨mem_mons.mpr ⟨hQ.mul hm',by
      rw [natDegree_mul hQ.ne_zero hm'.ne_zero,hdeg,hd']; omega⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hQ.ne_zero h
  · intro F hf
    obtain ⟨hf,G,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm',hd'⟩ := mem_mons.mp hf
    have hg := hQ.of_mul_monic_left hm'
    change (Q*G).natDegree = n at hd'
    rw [natDegree_mul hQ.ne_zero hg.ne_zero,hdeg] at hd'
    exact ⟨G,mem_mons.mpr ⟨hg,by omega⟩,rfl⟩
  · intro G hg
    rw [wt_mul _ _ _ hQ (mem_mons.mp hg).1,show wt ψ a b Q = _ from wt_pow ψ a b hm (r/P.natDegree),
      mul_assoc]

def L (N r : ℕ) := ∑ P ∈ primes p N, if P.natDegree ∣ r then
    (P.natDegree : ℂ) * wt ψ a b P ^ (r/P.natDegree) else 0

lemma convolution (hn : n ≤ N) : (n:ℂ)*S ψ a b n =
    ∑ r ∈ Icc 1 n, L ψ a b N r * S ψ a b (n-r) := by
  rw [S,mul_sum]
  calc
    _ = ∑ F ∈ mons p n, ∑ P ∈ primes p N, ∑ r ∈ Icc 1 n,
        (if P.natDegree ∣ r then (if P^(r/P.natDegree) ∣ F then (P.natDegree : ℂ)
          else 0) else 0) * wt ψ a b F := by
      apply sum_congr rfl
      intro F hf
      rw [count_deg hf hn,sum_mul]
      simp only [sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_comm (s := mons p n) (t := Icc 1 n)]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [L,sum_mul]
      apply sum_congr rfl
      intro P hp
      by_cases hd : P.natDegree ∣ r
      · simp only [if_pos hd]
        exact multiples ψ a b (mem_primes.mp hp).1 (mem_Icc.mp hr).2 hd
      simp [hd]

end LiftSum
end

noncomputable section
namespace LiftSum
open Polynomial Finset Module IntermediateField
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Fintype K] [Algebra k K]

omit [Fintype K] in
lemma reverse_dvd (k : Type) [Field k] [Algebra k K] {x : K} (hx : x ≠ 0) :
    minpoly k x⁻¹ ∣ (minpoly k x).reverse := by
  let := invertibleOfNonzero hx
  apply minpoly.dvd
  rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff]
  exact minpoly.aeval k x

lemma inv_next (k : Type) [Field k] [Algebra k K] {x : K} (hx : x ≠ 0) :
    (minpoly k x⁻¹).natDegree = (minpoly k x).natDegree ∧
    (minpoly k x⁻¹).nextCoeff = (minpoly k x).coeff 1 / (minpoly k x).coeff 0 := by
  let P := minpoly k x
  let Q := minpoly k x⁻¹
  have hn : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (.of_finite k x) hx
  have hq : Q.Monic := minpoly.monic (.of_finite k x⁻¹)
  have hp : 0 < P.natDegree := minpoly.natDegree_pos (.of_finite k x)
  have hd : P ∣ Q.reverse := by simpa [P,Q] using reverse_dvd k (inv_ne_zero hx)
  have h₁ := natDegree_le_of_dvd hd (mt reverse_eq_zero.mp hq.ne_zero)
  have h₂ := natDegree_le_of_dvd (reverse_dvd k hx)
    (mt reverse_eq_zero.mp (minpoly.ne_zero (.of_finite k x)))
  have he : P.reverse.natDegree = P.natDegree :=
    le_antisymm P.reverse_natDegree_le ((h₁.trans Q.reverse_natDegree_le).trans h₂)
  have he' : Q.natDegree = P.natDegree :=
    le_antisymm (h₂.trans P.reverse_natDegree_le) (h₁.trans Q.reverse_natDegree_le)
  have hm : (C (P.coeff 0)⁻¹ * P.reverse).Monic := by
    rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,leadingCoeff,he,coeff_reverse,
      revAt_le le_rfl,tsub_self,inv_mul_cancel₀ hn]
  have h : C (P.coeff 0)⁻¹ * P.reverse = Q :=
    eq_of_monic_of_dvd_of_natDegree_le hq hm (dvd_mul_of_dvd_right (reverse_dvd k hx) _)
      ((natDegree_C_mul_le _ _).trans (he.le.trans he'.ge))
  refine ⟨he',?_⟩
  change Q.nextCoeff = P.coeff 1 / P.coeff 0
  rw [nextCoeff_of_natDegree_pos (he'.symm ▸ hp),he',← h,coeff_C_mul,coeff_reverse,
    revAt_le (Nat.sub_le _ _),Nat.sub_sub_self hp,div_eq_mul_inv,mul_comm]

lemma tower_degree (k : Type) [Field k] [Algebra k K] (x : K) :
    (minpoly k x).natDegree * finrank k⟮x⟯ K = finrank k K := by
  rw [← IntermediateField.adjoin.finrank (.of_finite k x),finrank_mul_finrank]

lemma trace_formula (k : Type) [Field k] [Algebra k K] (x : K) :
    Algebra.trace k K x =
      ((finrank k K / (minpoly k x).natDegree : ℕ) : k) * -(minpoly k x).nextCoeff := by
  have hd : finrank k K / (minpoly k x).natDegree = finrank k⟮x⟯ K := by
    rw [← tower_degree k x,Nat.mul_div_cancel_left _ (minpoly.natDegree_pos (.of_finite k x))]
  rw [hd,trace_eq_finrank_mul_minpoly_nextCoeff]

lemma min_fiber [DecidableEq k[X]] (K : Type) [Field K] [Fintype K] [Algebra k K] {P : k[X]}
    (hm : P.Monic) (hp : Irreducible P) (hd : P.natDegree ∣ finrank k K) :
    (univ.filter fun x : K => minpoly k x = P).card = P.natDegree := by
  let : Fact (Irreducible P) := ⟨hp⟩
  have hdeg : finrank k (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hp.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim _)
  let s := univ.filter fun x : K => minpoly k x = P
  let f : (AdjoinRoot P →ₐ[k] K) → ↥s := fun g =>
    ⟨g (AdjoinRoot.root P),mem_filter.mpr ⟨mem_univ _,
      (minpoly.eq_of_irreducible_of_monic hp (AdjoinRoot.aeval_algHom_eq_zero P g) hm).symm⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g h he
      exact AdjoinRoot.algHom_ext (congrArg Subtype.val he)
    · rintro ⟨x,hx⟩
      have hz : aeval x P = 0 := by rw [← (mem_filter.mp hx).2,minpoly.aeval]
      exact ⟨AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hz,
        Subtype.ext (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  have he := Nat.card_congr (Equiv.ofBijective f hf)
  rw [FiniteField.natCard_algHom_of_finrank_dvd (hdeg ▸ hd : finrank k (AdjoinRoot P) ∣ finrank k K),
    hdeg,Nat.card_eq_fintype_card,Fintype.card_coe] at he
  exact he.symm

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p)

lemma phase_wt [Algebra (ZMod p) K] {x : K} (hx : x ≠ 0) :
    ψ (Discr.trPhase a b x) = wt ψ a b (minpoly (ZMod p) x) ^
      (finrank (ZMod p) K / (minpoly (ZMod p) x).natDegree) := by
  obtain ⟨hd,hc⟩ := inv_next (ZMod p) hx
  rw [wt,if_neg (minpoly.coeff_zero_ne_zero (.of_finite _ _) hx),← ψ.map_nsmul_eq_pow,
    nsmul_eq_mul,Discr.trPhase,map_add,← Algebra.smul_def,← Algebra.smul_def,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,trace_formula,trace_formula,hd,hc]
  congr 1
  ring

lemma extension_sum (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K] :
    ∑ x ∈ univ.erase (0:K), ψ (Discr.trPhase a b x) =
      L ψ a b (finrank (ZMod p) K) (finrank (ZMod p) K) := by
  let r := finrank (ZMod p) K
  have ht (x : K) : (minpoly (ZMod p) x).natDegree ∣ r :=
    ⟨_,(tower_degree (ZMod p) x).symm⟩
  have hr : 0 < r := Module.finrank_pos
  have hmap (x : K) (_ : x ∈ univ) : minpoly (ZMod p) x ∈ primes p r :=
    mem_primes.mpr ⟨minpoly.monic (.of_finite _ x),minpoly.irreducible (.of_finite _ x),
      Nat.le_of_dvd hr (ht x)⟩
  let g (P : (ZMod p)[X]) := wt ψ a b P ^ (r/P.natDegree)
  calc
    _ = ∑ x : K, g (minpoly (ZMod p) x) := by
      conv_rhs => rw [← sum_erase_add _ _ (mem_univ (0:K))]
      have hz : g (minpoly (ZMod p) (0:K)) = 0 := by
        simp [g,minpoly.zero,wt,zero_pow hr.ne']
      rw [hz,add_zero]
      exact sum_congr rfl fun x hx => phase_wt ψ a b (mem_erase.mp hx).1
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' hmap g,L]
      apply sum_congr rfl
      intro P hp
      obtain ⟨hm,hi,_⟩ := mem_primes.mp hp
      by_cases hd : P.natDegree ∣ finrank (ZMod p) K
      · rw [if_pos hd,sum_const,nsmul_eq_mul]
        apply congrArg (fun m : ℕ => (m : ℂ) * g P)
        refine Eq.trans ?_ (min_fiber K hm hi hd)
        apply congrArg Finset.card
        ext x
        simp only [mem_filter]
      rw [if_neg hd]
      apply sum_eq_zero
      intro x hx
      exact (hd ((mem_filter.mp hx).2 ▸ ht x)).elim

variable {ψ a b}

lemma powers (hi : Function.Injective ψ) (ha : a ≠ 0) (hb : b ≠ 0)
    {α β : ℂ} (hab : α*β = p) (hs : S ψ a b 1 = -(α+β))
    (N n : ℕ) (hn : n+1 ≤ N) :
    L ψ a b N (n+1) = -(α^(n+1)+β^(n+1)) := by
  have first (h : 1 ≤ N) : L ψ a b N 1 = -(α+β) := by
    have e := convolution ψ a b h
    simpa [S_zero,hs] using e.symm
  induction n using Nat.twoStepInduction with
  | zero => simpa using first hn
  | one =>
    have e := convolution ψ a b (show 2 ≤ N by omega)
    rw [show Icc 1 (2:ℕ) = {1,2} by decide,sum_insert (by decide),sum_singleton,
      show 2-1 = (1:ℕ) by rfl,Nat.sub_self,S_zero,mul_one,S_two ψ a b hi ha hb,hs,
      first (by omega),← hab] at e
    push_cast at e
    change L ψ a b N 2 = -(α^2+β^2)
    linear_combination -e
  | more n ih₁ ih₂ =>
    have e := convolution ψ a b hn
    have ht : Icc 1 (n+3) = insert (n+3) (insert (n+2) (insert (n+1) (Icc 1 n))) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have hz : ∑ r ∈ Icc 1 n, L ψ a b N r * S ψ a b (n+3-r) = 0 := by
      apply sum_eq_zero
      intro r hr
      have hl := (mem_Icc.mp hr).2
      rw [S_large ψ a b hi ha _ (by omega),mul_zero]
    rw [ht,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),hz,add_zero,
      Nat.sub_self,show n+3-(n+2) = 1 by omega,show n+3-(n+1) = 2 by omega,
      S_large ψ a b hi ha _ (by omega),mul_zero,S_zero,mul_one,
      S_two ψ a b hi ha hb,hs,ih₁ (by omega),ih₂ (by omega),← hab] at e
    rw [pow_succ α (n+2),pow_succ β (n+2)]
    rw [pow_succ α (n+1),pow_succ β (n+1)] at e ⊢
    linear_combination -e

theorem identity : Discr.LiftIdentity := by
  intro p hp ψ hi a b ha hb
  let s := S ψ a b 1
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4*(p:ℂ)) zero_lt_two
  let α := (-s+z)/2
  let β := (-s-z)/2
  have hprod : α * β = p := by
    unfold α β
    linear_combination -hz/4
  have hs : S ψ a b 1 = -(α+β) := by
    change s = _
    unfold α β
    ring
  refine ⟨α,β,hprod,(S_one ψ a b).symm.trans hs,?_⟩
  intro n hn K _ _ _ hc
  have hf : finrank (ZMod p) K = 2*n := by
    apply Nat.pow_right_injective hp.out.two_le
    dsimp only
    rw [← hc,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  rw [extension_sum,hf]
  have h := powers hi ha hb hprod hs (2*n) (2*n-1) (by omega)
  rwa [show 2*n-1+1 = 2*n by omega] at h

end LiftSum
end

theorem OMA.solution : type_of% @OMA.S_mo_370941.main :=
  Discr.reduce_identity LiftSum.identity
