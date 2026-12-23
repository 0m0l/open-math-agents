import OMAReductions.R_oeis_a351509_R1_H2_R1

-- Step oeis-a351509.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a351509.R1.H2.R1
-- Credit: @minimumnz
-- H1 := ∃ f : UnitAddCircle → ℂ, Integrable f ∧ ∀ n : ℕ, 0 < n →   fourierCoeff f (n : ℤ) = (Nat.choose (2*n) n : ℂ) / 4^n
open Filter Finset MeasureTheory AddCircle
open scoped Topology ComplexConjugate
noncomputable section
namespace OMA.CentralTrace

-- Convexity and decay give an exact positive mixture of triangular sequences.
def a (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n
def d (n : ℕ) : ℝ := a n - a (n+1)
def w (n : ℕ) : ℝ := d n - d (n+1)

lemma a0 : a 0 = 1 := by norm_num [a]
lemma apos (n : ℕ) : 0 ≤ a n := by unfold a; positivity
lemma ratio (n : ℕ) : a (n+1) = a n * ((2*n+1)/(2*((n:ℝ)+1))) := by
  have e : ((n:ℝ)+1) * (Nat.centralBinom (n+1) : ℝ) =
      2 * (2*n+1) * (n.centralBinom : ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold a
  rw [pow_succ]
  field_simp
  linarith
lemma formula (n : ℕ) : d n = a n / (2*((n:ℝ)+1)) := by
  rw [d,ratio]
  field_simp
  ring
lemma dpos (n : ℕ) : 0 ≤ d n := by
  rw [formula]
  have := apos n
  positivity
lemma wpos (n : ℕ) : 0 ≤ w n := by
  have le := sub_nonneg.mp (show 0 ≤ a n - a (n+1) from dpos n)
  rw [w,sub_nonneg,formula,formula]
  have := apos (n+1)
  gcongr
  · exact apos n
  · omega

lemma size (n : ℕ) : a n ^ 2 * ((n:ℝ)+1) ≤ 1 := by
  induction n with
  | zero => simp [a0]
  | succ n ih =>
    rw [ratio, Nat.cast_succ]
    apply le_trans _ ih
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    field_simp
    nlinarith

lemma decay : Tendsto a atTop (𝓝 0) := by
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  rw [Real.sqrt_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t apos ?_
  intro n
  exact (Real.le_sqrt (apos n) (by positivity)).mpr ((le_div_iff₀ (by positivity)).mpr (size n))

lemma telescope (n N : ℕ) (h : n ≤ N) :
    ∑ k ∈ range N, w k * ((k+1-n : ℕ) : ℝ) =
      a n - (a N + d N * ((N-n : ℕ) : ℝ)) := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [sum_eq_zero]
    · simp
    intro k hk
    have := mem_range.mp hk
    simp [Nat.sub_eq_zero_of_le (show k+1 ≤ n by omega)]
  | succ m hm ih =>
    rw [sum_range_succ,ih,w, Nat.cast_sub hm, Nat.cast_sub (by omega : n ≤ m+1),
      Nat.cast_succ]
    rw [show d m = a m - a (m+1) from rfl]
    ring

lemma mixture (n : ℕ) :
    HasSum (fun k : ℕ => w k * ((k+1-n : ℕ) : ℝ)) (a n) := by
  have lim : Tendsto (fun k => d k * ((k-n : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds decay ?_ ?_
    · intro k
      exact mul_nonneg (dpos k) (by positivity)
    intro k
    change d k * _ ≤ a k
    rw [formula,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (apos k)
    have u : ((k-n : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k n
    linarith
  have t := tendsto_const_nhds (x := a n) |>.sub (decay.add lim)
  rw [zero_add,sub_zero] at t
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (wpos k) (by positivity))]
  exact t.congr' (eventually_atTop.2 ⟨n, fun N h => (telescope n N h).symm⟩)

-- The unnormalized Fejér kernel. The coefficient at n counts pairs i - j = n.
def K (k : ℕ) : UnitAddCircle → ℂ :=
  ∑ j ∈ range k, ∑ i ∈ range k, ⇑(@fourier 1 ((i:ℤ)-j))

lemma Kint (k : ℕ) : Integrable (K k) haarAddCircle := by
  unfold K
  refine integrable_finsetSum' _ fun j _ => integrable_finsetSum' _ fun i _ => ?_
  exact (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Kre (k : ℕ) (x : UnitAddCircle) : ‖K k x‖ = (K k x).re := by
  let z : ℂ := ∑ i ∈ range k, fourier (i : ℤ) x
  have e : K k x = z * conj z := by
    unfold K z
    rw [map_sum,mul_sum]
    simp only [Finset.sum_apply,sum_mul,sub_eq_add_neg,fourier_add,fourier_neg]
  rw [e,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

lemma coeff (k n : ℕ) : fourierCoeff (K k) n = ((k-n : ℕ) : ℂ) := by
  unfold K
  rw [fourierCoeff.sum]
  · rw [Finset.sum_apply]
    have row (j : ℕ) :
        fourierCoeff (∑ i ∈ range k, ⇑(@fourier 1 ((i:ℤ)-j))) n =
          if j < k-n then (1 : ℂ) else 0 := by
      rw [fourierCoeff.sum]
      · rw [Finset.sum_apply]
        simp_rw [fourierCoeff_fourier,Pi.single_apply]
        simp_rw [show ∀ i : ℕ, ((n:ℤ) = i - (j:ℤ)) ↔ i = n+j from fun i => by omega]
        simp only [sum_ite_eq',mem_range]
        split_ifs <;> first | rfl | omega
      intro i _
      exact (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [row]
    rw [← sum_filter,show (range k).filter (fun j => j < k-n) = range (k-n) by
      ext j; simp;omega]
    simp
  intro j _
  refine integrable_finsetSum' _ fun i _ => ?_
  exact (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma zero_coeff (f : UnitAddCircle → ℂ) :
    fourierCoeff f 0 = ∫ x, f x ∂haarAddCircle := by
  simp [fourierCoeff]

lemma mass (k : ℕ) : (∫ x, ‖K k x‖ ∂haarAddCircle) = k := by
  simp_rw [Kre]
  have e : (∫ x, K k x ∂haarAddCircle) = (k : ℂ) := by
    rw [← zero_coeff]
    simpa using coeff k 0
  change (∫ x, RCLike.re (K k x) ∂haarAddCircle) = _
  rw [integral_re (Kint k),e]
  simp

def piece (k : ℕ) (x : UnitAddCircle) := (w k : ℂ) * K (k+1) x

lemma pieceInt (k : ℕ) : Integrable (piece k) haarAddCircle :=
  (Kint _).const_mul _

lemma tens (k : ℕ) (n : ℤ) :
    (∫ x, ‖fourier n x • piece k x‖ ∂haarAddCircle) = w k * ((k+1 : ℕ) : ℝ) := by
  simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul,piece,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wpos k)]
  rw [integral_const_mul,mass]

lemma trace (n : ℕ) : fourierCoeff (fun x => ∑' k, piece k x) n = (a n : ℂ) := by
  have hu : Summable fun k => ∫ x, ‖fourier (-(n:ℤ)) x • piece k x‖ ∂haarAddCircle := by
    simp_rw [tens]
    simpa only [Nat.sub_zero] using (mixture 0).summable
  have e := (hasSum_integral_of_summable_integral_norm
    (fun k => (pieceInt k).fourier_smul (-(n:ℤ))) hu).tsum_eq
  have f (k : ℕ) :
      (∫ x, fourier (-(n:ℤ)) x • piece k x ∂haarAddCircle) =
        ((w k * ((k+1-n : ℕ) : ℝ) : ℝ) : ℂ) := by
    change fourierCoeff (piece k) n = _
    unfold piece
    rw [fourierCoeff.const_mul,coeff]
    push_cast
    rfl
  simp_rw [f] at e
  rw [← Complex.ofReal_tsum, (mixture n).tsum_eq] at e
  simpa only [fourierCoeff,smul_eq_mul,tsum_mul_left] using e.symm

lemma build : ∃ f : UnitAddCircle → ℂ, Integrable f ∧ ∀ n : ℕ, 0 < n →
    fourierCoeff f (n : ℤ) = (Nat.choose (2*n) n : ℂ) / 4^n := by
  refine ⟨fun x => ∑' k, piece k x, ?_, ?_⟩
  · have hv : (volume : Measure UnitAddCircle) = haarAddCircle := by
      simpa using (volume_eq_smul_haarAddCircle (T := 1))
    rw [hv]
    by_contra bad
    have z := trace 0
    rw [Nat.cast_zero,zero_coeff, integral_undef bad,a0] at z
    norm_num at z
  · intro n _
    rw [trace]
    simp [a,Nat.centralBinom]
end OMA.CentralTrace
end

theorem OMA.solution : OMA.R_oeis_a351509_R1_H2_R1.H1 := by
  exact OMA.CentralTrace.build
