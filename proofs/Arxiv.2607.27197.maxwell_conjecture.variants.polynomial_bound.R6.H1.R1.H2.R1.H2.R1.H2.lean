import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1

/-!
# Interpolation for the line restriction of a signed Coulomb potential

Lean formalization for @gbxn-111 of R6.H1.R1.H2.R1.H2.R1.H2.

For the line theorem and the paired function space see Xiuqing Duan,
arXiv:2608.28376. We use the transposition idea of Goncalo Oliveira,
arXiv:2609.00336. It suffices to bound the number of zeros in a meridian
plane for a field of charges on the real axis.

The proof of this bound below uses binomial expansions and logarithms.
We clear denominators, extend over every source, and give each zero a
local model w^k P(conj w / w) with k positive and P nonvanishing on the
closed unit disk. The same analysis at infinity gives exterior degree
n - 1 - k for some k < n. Removing the local factors and comparing lifts
under the complex exponential on a large circle gives the count. This
allows zeros of arbitrary multiplicity and neutral configurations.
-/

/- ## Binomial coefficients and their monotonicity -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
/-- Absolute binomial coefficients at a negative real exponent. -/
def bc (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => bc a k * (a + k) / (k+1)

theorem bc_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < bc a k := by
  induction k with
  | zero => simp [bc]
  | succ k ih => rw [bc]; positivity

theorem bc_big (k : ℕ) : bc (3 / 2) k < bc (3 / 2) (k+1) := by
  rw [bc, lt_div_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) (bc_pos (by norm_num) k)

theorem bc_small (k : ℕ) : bc (1 / 2) (k+1) < bc (1 / 2) k := by
  rw [bc, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) (bc_pos (by norm_num) k)

theorem choose_step (x : ℂ) (k : ℕ) :
    Ring.choose x (k+1) = Ring.choose x k * (x - k) / (k+1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, nsmul_eq_mul, pow_zero, pow_one, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, mul_one, mul_inv, div_eq_mul_inv]
  ring

theorem bc_choose (a : ℝ) (k : ℕ) :
    Ring.choose (-(a:ℂ)) k * (-1 : ℂ)^k = (bc a k : ℂ) := by
  induction k with
  | zero => simp [bc]
  | succ k ih =>
    rw [choose_step, bc, pow_succ]
    push_cast
    rw [← ih]
    ring

def angC (k s : ℕ) : ℝ := bc (3/2) (k-s) * bc (1/2) s

theorem angC_pos (k s : ℕ) : 0 < angC k s :=
  mul_pos (bc_pos (by norm_num) _) (bc_pos (by norm_num) _)

theorem angC_dec (k s : ℕ) (hs : s < k) : angC k (s+1) < angC k s := by
  unfold angC
  have h : bc (3/2) (k - (s+1)) < bc (3/2) (k - s) := by
    convert bc_big (k - (s+1)) using 2
    omega
  exact mul_lt_mul h (bc_small s).le (bc_pos (by norm_num) _) (bc_pos (by norm_num) _).le

end MaxwellMeridian
end

/- ## The first nonvanishing moment and a recurrence for mixed moments -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
variable {n : ℕ}

def mom (B u : Fin n → ℂ) (r s : ℕ) : ℂ :=
  ∑ j, B j * u j ^ r * conj (u j) ^ s

/-- The first nonzero pure moment always occurs before the number of sources. -/
theorem pure_first {B u : Fin n → ℂ} (hu : Function.Injective u) (hB : B ≠ 0) :
    ∃ k < n, mom B u k 0 ≠ 0 ∧ ∀ r < k, mom B u r 0 = 0 := by
  classical
  have he : ∃ r, r < n ∧ mom B u r 0 ≠ 0 := by
    by_contra! h
    apply hB
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simpa [mom] using h i.val i.isLt
  obtain ⟨hk, hn⟩ := Nat.find_spec he
  exact ⟨Nat.find he, hk, hn, fun r hr => by
    by_contra h
    exact Nat.find_min he hr ⟨hr.trans hk, h⟩⟩

theorem mom_real {B u : Fin n → ℂ} (hu : ∀ i, conj (u i) = u i) (r s : ℕ) :
    mom B u r s = mom B u (r+s) 0 := by
  simp [mom, hu, pow_add, mul_assoc]

/-- In a nonreal chart all mixed moments reduce to lower order moments. -/
theorem mom_step {B u : Fin n → ℂ} {d : ℂ}
    (hd : ∀ i, d * B i * conj (u i) = B i - conj (B i)) (r s : ℕ) :
    d * mom B u r (s+1) = mom B u r s - conj (mom B u s r) := by
  unfold mom
  rw [mul_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [pow_succ, map_mul, map_pow, starRingEnd_self_apply]
  linear_combination (u i ^ r * conj (u i) ^ s) * hd i

theorem mom_mixed {B u : Fin n → ℂ} {d : ℂ}
    (hd0 : d ≠ 0) (hd : ∀ i, d * B i * conj (u i) = B i - conj (B i))
    {k : ℕ} (hk : ∀ r < k, mom B u r 0 = 0)
    (r s : ℕ) (hrs : r + s ≤ k) (hs : 0 < s) : mom B u r s = 0 := by
  suffices aux : ∀ l : ℕ, ∀ a b : ℕ, a + b = l → l ≤ k →
      (l < k ∨ 0 < b) → mom B u a b = 0 from
    aux (r+s) r s rfl hrs (Or.inr hs)
  intro l
  induction l with
  | zero =>
    intro a b hab hle h
    obtain rfl : b = 0 := by omega
    exact hk a (by omega)
  | succ l ih =>
    intro a b hab hle h
    cases b with
    | zero => exact hk a (by omega)
    | succ b =>
      apply (mul_eq_zero.mp (show d * mom B u a (b+1) = 0 from ?_)).resolve_left hd0
      rw [mom_step hd, ih a b (by omega) (by omega) (Or.inl (by omega)),
        ih b a (by omega) (by omega) (Or.inl (by omega)), map_zero, sub_zero]

/-- Either the chart uses real ratios, or it satisfies a common conjugation identity. -/
def admissible (B u : Fin n → ℂ) : Prop :=
  (∀ i, conj (u i) = u i) ∨
  ∃ d : ℂ, d ≠ 0 ∧ ∀ i, d * B i * conj (u i) = B i - conj (B i)

theorem mom_first {B u : Fin n → ℂ} (hu : Function.Injective u) (hB : B ≠ 0)
    (ha : admissible B u) :
    ∃ k < n, mom B u k 0 ≠ 0 ∧
      (∀ r s, r+s < k → mom B u r s = 0) ∧
      ((∀ r s, r+s = k → mom B u r s = mom B u k 0) ∨
       (∀ r s, r+s = k → 0 < s → mom B u r s = 0)) := by
  obtain ⟨k, hkn, hk, hprev⟩ := pure_first hu hB
  refine ⟨k, hkn, hk, ?_⟩
  rcases ha with ha | ⟨d, hd, ha⟩
  · exact ⟨fun r s h => (mom_real ha r s).trans (hprev _ h),
      Or.inl fun r s h => by rw [mom_real ha, h]⟩
  · refine ⟨?_, Or.inr fun r s h hs => mom_mixed hd ha hprev r s h.le hs⟩
    intro r s h
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact hprev r (by omega)
    · exact mom_mixed hd ha hprev r s h.le hs

end MaxwellMeridian
end

/- ## A zero-free polynomial on the closed disk -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
def angular (k : ℕ) (z : ℂ) := ∑ i ∈ range (k+1), (angC k i : ℂ) * z ^ i

theorem angular_cont (k : ℕ) : Continuous (angular k) := by
  unfold angular
  fun_prop

theorem decreasing_id (k : ℕ) (c : ℕ → ℝ) (z : ℂ) :
    (1-z) * (∑ i ∈ range (k+1), (c i : ℂ) * z ^ i) =
      (c k : ℂ) * (1-z^(k+1)) +
      ∑ i ∈ range k, ((c i - c (i+1) : ℝ) : ℂ) * (1-z^(i+1)) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ (fun i =>
      ((c i - c (i+1) : ℝ) : ℂ) * (1-z^(i+1)))]
    push_cast
    ring

theorem one_sub_pow_re {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) : 0 ≤ (1-z^n).re := by
  rw [Complex.sub_re, Complex.one_re]
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz))

theorem one_sub_re_pos {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ 1) : 0 < (1-z).re := by
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  by_contra! h'
  have hr := le_antisymm ((Complex.re_le_norm z).trans hz) h'
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg z) hz
  rw [hr] at hsq
  exact h (Complex.ext hr (by rw [Complex.one_im]; nlinarith [sq_nonneg z.im]))

/-- Direct closed-disk Eneström argument for the angular polynomial. -/
theorem angular_ne (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : angular k z ≠ 0 := by
  by_cases h : z = 1
  · subst z
    have hpos : 0 < ∑ i ∈ range (k+1), angC k i :=
      sum_pos (fun i _ => angC_pos k i) (nonempty_range_iff.mpr (by omega))
    simpa [angular] using (Complex.ofReal_ne_zero.mpr hpos.ne')
  by_cases hk : k = 0
  · subst k
    simp [angular, angC, bc]
  have hsum : 0 < (∑ i ∈ range k, ((angC k i - angC k (i+1) : ℝ) : ℂ) *
      (1-z^(i+1))).re := by
    rw [Complex.re_sum]
    refine sum_pos' ?_ ⟨0, mem_range.mpr (by omega), ?_⟩
    · intro i hi
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (angC_dec k i (mem_range.mp hi)).le)
        (one_sub_pow_re hz _)
    · rw [pow_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (sub_pos.mpr (angC_dec k 0 (by omega))) (one_sub_re_pos hz h)
  have hpos : 0 < ((1-z) * angular k z).re := by
    unfold angular
    rw [decreasing_id, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (angC_pos k k).le (one_sub_pow_re hz _)) hsum
  intro he
  simp [he] at hpos

end MaxwellMeridian
end

/- ## Expanding one Coulomb kernel -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Asymptotics

/-- Complex encoding of the inverse-square meridian field. -/
def pole (z : ℂ) : ℂ := (z * (‖z‖ : ℂ))⁻¹

theorem pole_mul (z w : ℂ) : pole (z*w) = pole z * pole w := by
  simp only [pole, norm_mul, Complex.ofReal_mul, mul_inv]
  ring

@[simp] theorem pole_one : pole 1 = 1 := by simp [pole]

@[simp] theorem pole_zero : pole 0 = 0 := by simp [pole]

theorem pole_ne {z : ℂ} (hz : z ≠ 0) : pole z ≠ 0 := by simp [pole, hz]

theorem pole_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt pole z := by
  unfold pole
  exact (continuousAt_id.mul (continuousAt_id.norm.ofReal)).inv₀ (by simp [hz])

def binF (a : ℝ) (w : ℂ) := (1 - w) ^ (-(a:ℂ))
def binP (a : ℝ) (k : ℕ) (w : ℂ) :=
  ∑ j ∈ range (k+1), (bc a j : ℂ) * w ^ j

theorem binF_cont (a : ℝ) : ContinuousAt (binF a) 0 := by
  have h : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 0) (𝓝 0)).neg
  unfold binF
  simpa [ContinuousAt, sub_eq_add_neg, Function.comp_def] using
    (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := -(a:ℂ))).continuousAt.tendsto.comp h

theorem pole_eq_binF {w : ℂ} (hw : 1-w ∈ Complex.slitPlane) :
    pole (1-w) = binF (3/2) w * binF (1/2) (conj w) := by
  let z := 1-w
  have hz : z ≠ 0 := Complex.slitPlane_ne_zero hw
  have hz' : (1 - conj w) = conj z := by simp [z]
  have e : -(↑(3/2 : ℝ) : ℂ) = -1 + -(↑(1/2 : ℝ) : ℂ) := by norm_num
  have he : ‖z ^ (-(↑(1/2 : ℝ) : ℂ))‖ ^ 2 = ‖z‖⁻¹ := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  unfold binF
  rw [hz', e, Complex.cpow_add _ _ hz, Complex.cpow_neg_one,
    Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hw)]
  simp only [map_neg, Complex.conj_ofReal]
  change pole z = z⁻¹ * _ * _
  rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, he, Complex.ofReal_inv, pole, mul_inv]

theorem binP_eq (a : ℝ) (k : ℕ) (w : ℂ) :
    (binomialSeries ℂ (-(a:ℂ))).partialSum (k+1) (-w) = binP a k w := by
  unfold FormalMultilinearSeries.partialSum binP
  apply sum_congr rfl
  intro j _
  rw [binomialSeries_apply]
  simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [show -w = (-1 : ℂ) * w by ring, mul_pow, ← mul_assoc, bc_choose]

theorem binF_error (a : ℝ) (k : ℕ) :
    (fun w => binF a w - binP a k w) =o[𝓝 0] fun w : ℂ => w^k := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := -(a:ℂ))).isBigO_sub_partialSum_pow (k+1)
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 0) (𝓝 0)).neg
  have e : (fun w => binF a w - binP a k w) =O[𝓝 0] fun w : ℂ => ‖w^(k+1)‖ := by
    simpa only [Function.comp_def, zero_add, binP_eq, norm_neg, norm_pow, binF,
      sub_eq_add_neg] using h.comp_tendsto ht
  exact e.trans_isLittleO (isLittleO_pow_pow (by omega : k < k+1)).norm_left

end MaxwellMeridian
end

/- ## Finite jets of the sum -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Asymptotics
variable {n : ℕ}

theorem conj_to_zero : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
  simpa using (show ContinuousAt (conj : ℂ → ℂ) 0 by fun_prop).tendsto

theorem pole_error (k : ℕ) :
    (fun w => pole (1-w) - binP (3/2) k w * binP (1/2) k (conj w))
      =o[𝓝 0] fun w : ℂ => w^k := by
  have h₁ := (binF_error (3/2) k).mul_isBigO
    (((binF_cont (1/2)).tendsto.comp conj_to_zero).isBigO_one ℂ)
  have h₂ : (fun w : ℂ => binF (1/2) (conj w) - binP (1/2) k (conj w))
      =o[𝓝 0] fun w : ℂ => w^k := by
    apply ((binF_error (1/2) k).comp_tendsto conj_to_zero).trans_isBigO
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun z => by simp [norm_pow]
  have h₃ := ((show ContinuousAt (binP (3/2) k) 0 by unfold binP; fun_prop).tendsto.isBigO_one ℂ).mul_isLittleO h₂
  simp only [mul_one, one_mul, Function.comp_def] at h₁ h₃
  refine (h₁.add h₃).congr' ?_ EventuallyEq.rfl
  have ht : Tendsto (fun w : ℂ => 1-w) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun w : ℂ => 1-w) 0 by fun_prop).tendsto
  filter_upwards [ht (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)] with w hw
  rw [pole_eq_binF hw]
  ring

def lump (B u : Fin n → ℂ) (w : ℂ) := ∑ j, B j * pole (1-u j*w)
def lumpP (B u : Fin n → ℂ) (k : ℕ) (w : ℂ) :=
  ∑ j, B j * (binP (3/2) k (u j*w) * binP (1/2) k (conj (u j*w)))

theorem lumpP_error (B u : Fin n → ℂ) (k : ℕ) :
    (fun w => lump B u w - lumpP B u k w) =o[𝓝 0] fun w : ℂ => w^k := by
  let R := fun (j : Fin n) (w : ℂ) => B j * (pole (1-u j*w) -
    binP (3/2) k (u j*w) * binP (1/2) k (conj (u j*w)))
  have he : ∀ j ∈ univ, R j =o[𝓝 0] fun w : ℂ => w^k := by
    intro j _
    have ht : Tendsto (fun w : ℂ => u j*w) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun w : ℂ => u j*w) 0 by fun_prop).tendsto
    apply IsLittleO.const_mul_left
    apply ((pole_error k).comp_tendsto ht).trans_isBigO
    apply IsBigO.of_bound (‖u j‖ ^ k)
    exact Eventually.of_forall fun w => by simp [norm_pow, mul_pow]
  have he' := IsLittleO.sum he
  refine he'.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  simp only [R, lump, lumpP, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]

end MaxwellMeridian
end

/- ## The first nonzero term -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Asymptotics
variable {n : ℕ}

def monoTerm (B u : Fin n → ℂ) (r s : ℕ) (w : ℂ) :=
  ((bc (3/2) r : ℂ) * (bc (1/2) s : ℂ) * mom B u r s) * (w ^ r * conj w ^ s)

theorem lumpP_eq (B u : Fin n → ℂ) (k : ℕ) (w : ℂ) :
    lumpP B u k w = ∑ s ∈ range (k+1), ∑ r ∈ range (k+1), monoTerm B u r s w := by
  unfold lumpP binP
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  unfold monoTerm mom
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul, mul_pow]
  ring

theorem mono_higher (B u : Fin n → ℂ) {k r s : ℕ} (h : k < r+s) :
    monoTerm B u r s =o[𝓝 0] fun w : ℂ => w^k := by
  unfold monoTerm
  apply IsLittleO.const_mul_left
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_pow h)
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun w => by simp [norm_pow, pow_add]

theorem row_error (B u : Fin n → ℂ) {k : ℕ}
    (hp : ∀ r s, r+s < k → mom B u r s = 0) {s : ℕ} (hs : s ≤ k) :
    (fun w => (∑ r ∈ range (k+1), monoTerm B u r s w) - monoTerm B u (k-s) s w)
      =o[𝓝 0] fun w : ℂ => w^k := by
  have hm : k-s ∈ range (k+1) := mem_range.mpr (by omega)
  have ha : ∀ r ∈ (range (k+1)).erase (k-s),
      monoTerm B u r s =o[𝓝 0] fun w : ℂ => w^k := by
    intro r hr
    have hn := (mem_erase.mp hr).1
    by_cases h : k < r+s
    · exact mono_higher B u h
    · have he : monoTerm B u r s = 0 := by
        funext w
        simp [monoTerm, hp r s (by omega)]
      rw [he]
      exact isLittleO_zero _ _
  refine (IsLittleO.sum ha).congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  rw [Finset.sum_apply, eq_sub_iff_add_eq, sum_erase_add _ _ hm]

def mainTerm (B u : Fin n → ℂ) (k : ℕ) (w : ℂ) :=
  ∑ s ∈ range (k+1), monoTerm B u (k-s) s w

theorem lump_error (B u : Fin n → ℂ) {k : ℕ}
    (hp : ∀ r s, r+s < k → mom B u r s = 0) :
    (fun w => lump B u w - mainTerm B u k w) =o[𝓝 0] fun w : ℂ => w^k := by
  have h := IsLittleO.sum (s := range (k+1)) (fun s hs =>
    row_error B u hp (Nat.le_of_lt_succ (mem_range.mp hs)))
  refine ((lumpP_error B u k).add h).congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply, lumpP_eq, Finset.sum_sub_distrib, mainTerm]
  ring

def leadP (B u : Fin n → ℂ) (k : ℕ) (t : ℂ) :=
  ∑ s ∈ range (k+1), (angC k s : ℂ) * mom B u (k-s) s * t ^ s

theorem main_eq (B u : Fin n → ℂ) (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    mainTerm B u k w = w^k * leadP B u k (conj w / w) := by
  unfold mainTerm leadP
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hs)
  unfold monoTerm angC
  rw [Complex.ofReal_mul, div_pow, pow_sub₀ _ hw h]
  ring

theorem leadP_ne (B u : Fin n → ℂ) {k : ℕ} (hm : mom B u k 0 ≠ 0)
    (ha : (∀ r s, r+s = k → mom B u r s = mom B u k 0) ∨
       (∀ r s, r+s = k → 0 < s → mom B u r s = 0))
    (z : ℂ) (hz : ‖z‖ ≤ 1) : leadP B u k z ≠ 0 := by
  rcases ha with ha | ha
  · have he : leadP B u k z = angular k z * mom B u k 0 := by
      unfold leadP angular
      rw [sum_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [ha _ _ (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hs)))]
      ring
    rw [he]
    exact mul_ne_zero (angular_ne k z hz) hm
  · unfold leadP
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr (angC_pos k 0).ne') hm
    · intro s hs h
      simp [ha (k-s) s (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hs)))
        (Nat.pos_of_ne_zero h)]

end MaxwellMeridian
end

/- ## Relative asymptotics, uniform in the angle -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Asymptotics

/-- A nonvanishing factor on the closed disk. -/
structure DiskFactor where
  f : ℂ → ℂ
  cont : Continuous f
  nz : ∀ z, ‖z‖ ≤ 1 → f z ≠ 0

def wave (P : DiskFactor) (w : ℂ) := P.f (conj w / w)

theorem wave_ne (P : DiskFactor) (w : ℂ) : wave P w ≠ 0 := by
  apply P.nz
  by_cases hw : w = 0
  · simp [hw]
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hw)]

theorem wave_cont (P : DiskFactor) {w : ℂ} (hw : w ≠ 0) : ContinuousAt (wave P) w := by
  unfold wave
  exact P.cont.continuousAt.comp (show ContinuousAt (fun z : ℂ => conj z / z) w by fun_prop)

theorem wave_bound (P : DiskFactor) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, c ≤ ‖wave P w‖ := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ P.cont.norm.continuousOn
  refine ⟨‖P.f z‖, norm_pos_iff.mpr (P.nz _ (by simpa using hz)), fun w => ?_⟩
  apply hmin
  by_cases hw : w = 0
  · simp [hw]
  simp [div_self (norm_ne_zero_iff.mpr hw)]

def profile (k : ℕ) (P : DiskFactor) (w : ℂ) := w^k * wave P w

theorem profile_ne (k : ℕ) (P : DiskFactor) {w : ℂ} (hw : w ≠ 0) : profile k P w ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hw) (wave_ne P w)

theorem prof_dom (k : ℕ) (P : DiskFactor) :
    (fun w : ℂ => w^k) =O[𝓝 0] profile k P := by
  obtain ⟨c, hc, hb⟩ := wave_bound P
  refine IsBigO.of_bound c⁻¹ (Eventually.of_forall fun w => ?_)
  rw [profile, norm_mul, ← div_eq_inv_mul, le_div_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _)

variable {n : ℕ}

/-- After division by its first homogeneous term the field tends to one. -/
theorem lump_model {B u : Fin n → ℂ} (hu : Function.Injective u) (hB : B ≠ 0)
    (ha : admissible B u) :
    ∃ k < n, ∃ P : DiskFactor, mom B u k 0 ≠ 0 ∧
      Tendsto (fun w => lump B u w / profile k P w) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨k, hkn, hk, hp, halt⟩ := mom_first hu hB ha
  let P : DiskFactor := ⟨leadP B u k, by unfold leadP; fun_prop, leadP_ne B u hk halt⟩
  refine ⟨k, hkn, P, hk, ?_⟩
  have he := ((lump_error B u hp).trans_isBigO (prof_dom k P)).tendsto_div_nhds_zero
  have ht := (he.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := hw
  change (lump B u w - mainTerm B u k w) / profile k P w + 1 = _
  have heq : mainTerm B u k w = profile k P w := main_eq B u k hw'
  rw [heq, sub_div, div_self (profile_ne _ _ hw'), sub_add_cancel]

end MaxwellMeridian
end

/- ## The field of collinear charges and its continuous numerator -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
variable {n : ℕ}

/-- A list of distinct charges on the real axis. -/
structure Row (n : ℕ) where
  a : Fin n → ℝ
  q : Fin n → ℝ
  inj : Function.Injective a
  nz : ∀ i, q i ≠ 0
  pos : 0 < n

namespace Row
variable (R : Row n)
def atC (i : Fin n) : ℂ := R.a i
def weight (i : Fin n) : ℂ := R.q i
def away (z : ℂ) := ∀ i, z ≠ R.atC i
def field (z : ℂ) := ∑ i, R.weight i * pole (z-R.atC i)
def den (z : ℂ) := z * (‖z‖ : ℂ)
def full (z : ℂ) := ∏ i, den (z-R.atC i)
def clear (z : ℂ) := ∑ i, R.weight i * ∏ j ∈ univ.erase i, den (z-R.atC j)

theorem atC_inj : Function.Injective R.atC := fun _ _ h => R.inj (Complex.ofReal_injective h)

theorem weight_ne (i : Fin n) : R.weight i ≠ 0 := Complex.ofReal_ne_zero.mpr (R.nz i)

theorem weight_not_zero : R.weight ≠ 0 := fun h =>
  R.weight_ne ⟨0, R.pos⟩ (congrFun h _)

theorem den_ne {z : ℂ} (hz : z ≠ 0) : den z ≠ 0 := by simp [den, hz]

theorem den_cont : Continuous den := by unfold den; fun_prop

theorem full_cont : Continuous R.full := by unfold full den; fun_prop

theorem clear_cont : Continuous R.clear := by unfold clear den; fun_prop

theorem full_ne {z : ℂ} (h : R.away z) : R.full z ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => den_ne (sub_ne_zero.mpr (h i))

theorem clear_eq {z : ℂ} (h : R.away z) : R.clear z = R.field z * R.full z := by
  unfold clear field full
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i), mul_assoc (R.weight i), ← mul_assoc (pole _)]
  change _ = R.weight i * ((den (z-R.atC i))⁻¹ * den _ * _)
  rw [inv_mul_cancel₀ (den_ne (sub_ne_zero.mpr (h i))), one_mul]

theorem clear_ne_at (i : Fin n) : R.clear (R.atC i) ≠ 0 := by
  unfold clear
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · refine mul_ne_zero (R.weight_ne i) (prod_ne_zero_iff.mpr fun j hj => ?_)
    exact den_ne (sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (R.atC_inj he.symm)))
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, mem_univ _⟩ : i ∈ univ.erase j)
      (by simp [den]), mul_zero]

theorem clear_away {z : ℂ} (hz : R.clear z = 0) : R.away z := by
  rintro i rfl
  exact R.clear_ne_at i hz

theorem away_nhds {z : ℂ} (hz : R.away z) : ∀ᶠ w in 𝓝 z, R.away w :=
  eventually_all.mpr fun i => eventually_ne_nhds (hz i)

theorem field_infty {z : ℂ} (hz : z ≠ 0) :
    R.field z = pole z * lump R.weight R.atC z⁻¹ := by
  unfold field lump
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show z - R.atC i = z * (1-R.atC i * z⁻¹) by field_simp, pole_mul]
  ring

def B (z : ℂ) (i : Fin n) := R.weight i * pole (z-R.atC i)
def u (z : ℂ) (i : Fin n) := -(z-R.atC i)⁻¹

theorem field_eq {z : ℂ} (h : R.away z) (w : ℂ) :
    R.field w = lump (R.B z) (R.u z) (w-z) := by
  unfold field lump B u
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pole_mul]
  congr 2
  have hi := sub_ne_zero.mpr (h i)
  field_simp
  ring

theorem u_inj (z : ℂ) : Function.Injective (R.u z) := by
  intro i j e
  simp only [u, neg_inj, inv_inj, sub_right_inj] at e
  exact R.atC_inj e

theorem B_ne {z : ℂ} (h : R.away z) : R.B z ≠ 0 := by
  intro e
  let i : Fin n := ⟨0, R.pos⟩
  exact mul_ne_zero (R.weight_ne i) (pole_ne (sub_ne_zero.mpr (h i))) (congrFun e i)

theorem admiss {z : ℂ} (h : R.away z) : admissible (R.B z) (R.u z) := by
  by_cases hz : conj z = z
  · exact Or.inl fun i => by simp [u, atC, hz]
  refine Or.inr ⟨z-conj z, sub_ne_zero.mpr (Ne.symm hz), fun i => ?_⟩
  have h₁ := sub_ne_zero.mpr (h i)
  have h₂ : conj z - R.atC i ≠ 0 := by
    simpa [atC] using (map_ne_zero_iff (conj : ℂ →+* ℂ) (starRingEnd ℂ).injective).mpr h₁
  have h₃ := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₁)
  have h₄ : conj (R.weight i) = R.weight i := Complex.conj_ofReal _
  have h₅ : conj (R.atC i) = R.atC i := Complex.conj_ofReal _
  simp only [B, u, pole, map_mul, map_inv₀, map_neg, map_sub, Complex.conj_ofReal, h₄, h₅]
  field_simp
  ring

end Row

end MaxwellMeridian
end

/- ## Isolated roots with a positive local exponent -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
def PositiveRoot (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ P : DiskFactor, ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun z => f z / profile k P (z-a)) (𝓝[≠] a) (𝓝 c)

theorem shift_limit (a : ℂ) :
    Tendsto (fun z : ℂ => z-a) (𝓝[≠] a) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (show ContinuousAt (fun z : ℂ => z-a) a by fun_prop).continuousWithinAt
      (s := {a}ᶜ) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_ne_zero.mpr hz

theorem profile_cont (k : ℕ) (P : DiskFactor) {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (profile k P) w :=
  (continuousAt_id.pow k).mul (wave_cont P hw)

theorem PositiveRoot.isolated {f : ℂ → ℂ} {a : ℂ} (ha : PositiveRoot f a) :
    ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  obtain ⟨k, _, P, c, hc, h⟩ := ha
  filter_upwards [h.eventually (eventually_ne_nhds hc)] with z hz
  intro he
  simp [he] at hz

theorem Row.clear_positive {n : ℕ} (R : Row n) {z : ℂ} (hz : R.clear z = 0) :
    PositiveRoot R.clear z := by
  have h := R.clear_away hz
  obtain ⟨k, _, P, hm, ht⟩ := lump_model (R.u_inj _) (R.B_ne h) (R.admiss h)
  have hk : k ≠ 0 := by
    intro e
    subst k
    apply hm
    have he := (mul_eq_zero.mp ((R.clear_eq h).symm.trans hz)).resolve_right (R.full_ne h)
    simpa [mom, Row.B, Row.field] using he
  refine ⟨k, Nat.pos_of_ne_zero hk, P, R.full z, R.full_ne h, ?_⟩
  have he := (ht.comp (shift_limit z)).mul
    (R.full_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [(R.away_nhds h).filter_mono nhdsWithin_le_nhds] with w hw
  rw [R.clear_eq hw, R.field_eq h]
  simp only [Function.comp_apply]
  ring

end MaxwellMeridian
end

/- ## Logarithms and uniqueness of the exterior exponent -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Bornology

/-- Encode winding outside a compact set by a logarithm after removing a power. -/
def Exterior (f : ℂ → ℂ) (d : ℤ) : Prop :=
  ∃ l : ℂ → ℂ, ∀ᶠ z in cobounded ℂ, ContinuousAt l z ∧ f z = z^d * Complex.exp (l z)

theorem far_ne (a : ℂ) : ∀ᶠ z in cobounded ℂ, z ≠ a := by
  rw [Metric.cobounded_eq_cocompact]
  exact isCompact_singleton.compl_mem_cocompact

theorem far_radius {p : ℂ → Prop} (h : ∀ᶠ z in cobounded ℂ, p z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ = r → p z := by
  have hb : IsBounded {z : ℂ | p z}ᶜ := by
    change ({z : ℂ | p z}ᶜ)ᶜ ∈ cobounded ℂ
    rw [compl_compl]
    exact h
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  refine ⟨|r|+1, by positivity, fun z hz => ?_⟩
  by_contra hn
  have hle := hr (show z ∈ {z : ℂ | p z}ᶜ from hn)
  rw [Metric.mem_closedBall, dist_zero_right, hz] at hle
  linarith [le_abs_self r]

theorem log_global {g : ℂ → ℂ} (hc : Continuous g) (hn : ∀ z, g z ≠ 0) :
    ∃ l : ℂ → ℂ, Continuous l ∧ ∀ z, Complex.exp (l z) = g z := by
  have hs : IsSimplyConnected (Set.univ : Set ℂ) := by
    let _ := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace Set.univ_nonempty
    change SimplyConnectedSpace _
    infer_instance
  obtain ⟨l, hl, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ
    hc.continuousOn (by rintro ⟨z, _, hz⟩; exact hn z hz)
  exact ⟨l, continuousOn_univ.mp hl, fun z => he (Set.mem_univ z)⟩

theorem disk_log (P : DiskFactor) : ∃ l : ℂ → ℂ, Continuous l ∧
    ∀ z, ‖z‖ ≤ 1 → Complex.exp (l z) = P.f z := by
  let c := fun z : ℂ => z / (↑(max 1 ‖z‖) : ℂ)
  have hp (z : ℂ) : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : Continuous c := by
    unfold c
    exact continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_id.norm))
      (fun z => Complex.ofReal_ne_zero.mpr (hp z).ne')
  have hb (z : ℂ) : ‖c z‖ ≤ 1 := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hp z), div_le_iff₀ (hp z), one_mul]
    exact le_max_right _ _
  obtain ⟨l, hl, he⟩ := log_global (P.cont.comp hc) fun z => P.nz _ (hb z)
  exact ⟨l, hl, fun z hz => by simpa [c, max_eq_left hz] using he z⟩

/-- A nonconstant power on a circle cannot have a continuous logarithm. -/
theorem log_power {d : ℤ} {l : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hl : ∀ z : ℂ, ‖z‖ = r → ContinuousAt l z ∧ Complex.exp (l z) = z ^ d) :
    d = 0 := by
  let z := fun t : ℝ => (r:ℂ) * Complex.exp ((t:ℂ) * Complex.I)
  have hz (t : ℝ) : ‖z t‖ = r := by simp [z, abs_of_pos hr]
  have h0 : z 0 = (r:ℂ) := by simp [z]
  have h2 : z (2*Real.pi) = (r:ℂ) := by simp [z, Complex.exp_two_pi_mul_I]
  let L := fun t : ℝ => l (z t) - l (z 0)
  let b := fun t : ℝ => (d:ℂ) * ((t:ℂ) * Complex.I)
  have hc : Continuous L := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ((hl _ (hz t)).1.comp (show ContinuousAt z t by unfold z; fun_prop)).sub
      continuousAt_const
  have he : L = b := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hc (by unfold b; fun_prop) _ 0
    · simp [L, b]
    funext t
    apply Subtype.ext
    change Complex.exp (l (z t) - l (z 0)) = Complex.exp ((d:ℂ) * ((t:ℂ) * Complex.I))
    rw [Complex.exp_sub, (hl _ (hz t)).2, (hl _ (hz 0)).2, h0, Complex.exp_int_mul]
    dsimp [z]
    rw [mul_zpow, mul_div_cancel_left₀ _ (zpow_ne_zero d (Complex.ofReal_ne_zero.mpr hr.ne'))]
  have ht := congrFun he (2*Real.pi)
  simp only [L, b, h0, h2, sub_self, Complex.ofReal_mul, Complex.ofReal_ofNat] at ht
  have hn : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right hn)

theorem ext_zero {f : ℂ → ℂ} (hc : Continuous f) (hn : ∀ z, f z ≠ 0)
    {d : ℤ} (he : Exterior f d) : d = 0 := by
  obtain ⟨l, hl, hel⟩ := log_global hc hn
  obtain ⟨g, hg⟩ := he
  obtain ⟨r, hr, hh⟩ := far_radius hg
  apply log_power (l := fun z => l z - g z) hr
  intro z hz
  obtain ⟨hgc, hge⟩ := hh z hz
  refine ⟨hl.continuousAt.sub hgc, ?_⟩
  rw [Complex.exp_sub, hel, hge, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

end MaxwellMeridian
end

/- ## Arithmetic of the exterior exponent -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Bornology

namespace Exterior
variable {f g : ℂ → ℂ} {a b : ℤ}

theorem nonzero (hf : Exterior f a) : ∀ᶠ z in cobounded ℂ, f z ≠ 0 := by
  obtain ⟨l, hl⟩ := hf
  filter_upwards [hl, far_ne 0] with z hz hz'
  rw [hz.2]
  exact mul_ne_zero (zpow_ne_zero _ hz') (Complex.exp_ne_zero _)

theorem congr (hf : Exterior f a) (h : f =ᶠ[cobounded ℂ] g) : Exterior g a := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  filter_upwards [hl, h] with z hz he
  exact ⟨hz.1, he.symm.trans hz.2⟩

theorem mul (hf : Exterior f a) (hg : Exterior g b) :
    Exterior (fun z => f z * g z) (a+b) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨fun z => l z + m z, ?_⟩
  filter_upwards [hl, hm, far_ne 0] with z hz hw h0
  refine ⟨hz.1.add hw.1, ?_⟩
  rw [hz.2, hw.2, Complex.exp_add, zpow_add₀ h0]
  ring

theorem div (hf : Exterior f a) (hg : Exterior g b) :
    Exterior (fun z => f z / g z) (a-b) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨fun z => l z - m z, ?_⟩
  filter_upwards [hl, hm, far_ne 0] with z hz hw h0
  refine ⟨hz.1.sub hw.1, ?_⟩
  rw [hz.2, hw.2, Complex.exp_sub, zpow_sub₀ h0]
  ring

theorem pow (hf : Exterior f a) (k : ℕ) :
    Exterior (fun z => f z ^ k) (a * (k:ℤ)) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨fun z => (k:ℂ) * l z, ?_⟩
  filter_upwards [hl] with z hz
  refine ⟨continuousAt_const.mul hz.1, ?_⟩
  rw [hz.2, Complex.exp_nat_mul, mul_pow, zpow_mul, zpow_natCast]

theorem one : Exterior (fun _ => 1) 0 := by
  exact ⟨fun _ => 0, Eventually.of_forall fun z => ⟨continuousAt_const, by simp⟩⟩

theorem prod {ι : Type} {F : ι → ℂ → ℂ} (s : Finset ι) (d : ι → ℤ)
    (h : ∀ i ∈ s, Exterior (F i) (d i)) :
    Exterior (fun z => ∏ i ∈ s, F i z) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem slit (h : ∀ᶠ z in cobounded ℂ, ContinuousAt f z ∧ f z ∈ Complex.slitPlane) :
    Exterior f 0 := by
  refine ⟨fun z => Complex.log (f z), ?_⟩
  filter_upwards [h] with z hz
  exact ⟨hz.1.clog hz.2,
    by rw [Complex.exp_log (Complex.slitPlane_ne_zero hz.2), zpow_zero, one_mul]⟩

theorem close_one (h : Tendsto f (cobounded ℂ) (𝓝 1))
    (hc : ∀ᶠ z in cobounded ℂ, ContinuousAt f z) : Exterior f 0 :=
  slit (hc.and (h (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)))

theorem shift (c : ℂ) : Exterior (fun z => z-c) 1 := by
  have h : Exterior (fun z : ℂ => 1-c*z⁻¹) 0 := by
    apply close_one
    · simpa using ((tendsto_inv₀_cobounded (α := ℂ)).const_mul c).const_sub 1
    filter_upwards [far_ne 0] with z hz
    fun_prop
  have hi : Exterior (fun z => z) 1 :=
    ⟨fun _ => 0, Eventually.of_forall fun z => ⟨continuousAt_const, by simp⟩⟩
  have h' := hi.mul h
  rw [add_zero] at h'
  apply h'.congr
  filter_upwards [far_ne 0] with z hz
  field_simp

theorem norm_shift (c : ℂ) : Exterior (fun z => (‖z-c‖ : ℂ)) 0 := by
  apply slit
  filter_upwards [far_ne c] with z hz
  exact ⟨by fun_prop, Complex.mem_slitPlane_iff.mpr
    (Or.inl (by simpa using (norm_pos_iff.mpr (sub_ne_zero.mpr hz))))⟩

theorem den_shift (c : ℂ) : Exterior (fun z => Row.den (z-c)) 1 := by
  simpa only [add_zero, Row.den] using (shift c).mul (norm_shift c)

theorem wave_aux (P : DiskFactor)
    (hg : ∀ᶠ z in cobounded ℂ, ContinuousAt g z ∧ g z ≠ 0) :
    Exterior (fun z => wave P (g z)) 0 := by
  obtain ⟨l, hl, he⟩ := disk_log P
  refine ⟨fun z => l (conj (g z) / g z), ?_⟩
  filter_upwards [hg] with z hz
  refine ⟨hl.continuousAt.comp ((by fun_prop : ContinuousAt (conj : ℂ → ℂ) (g z)).comp
    hz.1 |>.div hz.1 hz.2), ?_⟩
  rw [zpow_zero, one_mul, he _ (by simp [div_self (norm_ne_zero_iff.mpr hz.2)])]
  rfl

theorem prof_shift (k : ℕ) (P : DiskFactor) (c : ℂ) :
    Exterior (fun z => profile k P (z-c)) k := by
  have h : Exterior (fun z => wave P (z-c)) 0 :=
    wave_aux P (by filter_upwards [far_ne c] with z hz; exact ⟨by fun_prop, sub_ne_zero.mpr hz⟩)
  simpa only [profile, one_mul, add_zero] using ((shift c).pow k).mul h

theorem prof_inv (k : ℕ) (P : DiskFactor) :
    Exterior (fun z => profile k P z⁻¹) (-(k:ℤ)) := by
  have h : Exterior (fun z => wave P z⁻¹) 0 :=
    wave_aux P (by filter_upwards [far_ne 0] with z hz; exact ⟨by fun_prop, inv_ne_zero hz⟩)
  have hi : Exterior (fun z => z⁻¹) (-1) :=
    ⟨fun _ => 0, Eventually.of_forall fun z => ⟨continuousAt_const, by simp⟩⟩
  simpa only [profile, neg_one_mul, add_zero] using (hi.pow k).mul h

end Exterior

end MaxwellMeridian
end

/- ## Removing the local models and counting the roots -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Bornology

theorem roots_finite {f : ℂ → ℂ} (hc : Continuous f) {d : ℤ} (he : Exterior f d)
    (hp : ∀ a, f a = 0 → PositiveRoot f a) : {z | f z = 0}.Finite := by
  have hcm : IsCompact {z | f z = 0} :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_eq hc continuous_const, he.nonzero⟩
  exact hcm.finite (isDiscrete_iff_nhdsNE.mpr fun z hz =>
    inf_principal_eq_bot.mpr (hp z hz).isolated)

theorem pr_div {f g : ℂ → ℂ} {a : ℂ} (h : PositiveRoot f a)
    (hc : ContinuousAt g a) (hn : g a ≠ 0) :
    PositiveRoot (fun z => f z / g z) a := by
  obtain ⟨k, hk, P, c, hcn, ht⟩ := h
  refine ⟨k, hk, P, c / g a, div_ne_zero hcn hn, ?_⟩
  refine (ht.div (hc.tendsto.mono_left nhdsWithin_le_nhds) hn).congr' ?_
  exact Eventually.of_forall fun z => by
    change f z / profile k P (z-a) / g z = f z / g z / profile k P (z-a)
    ring

theorem pr_congr {f g : ℂ → ℂ} {a : ℂ}
    (h : PositiveRoot f a) (he : f =ᶠ[𝓝 a] g) : PositiveRoot g a := by
  obtain ⟨k, hk, P, c, hcn, ht⟩ := h
  exact ⟨k, hk, P, c, hcn, ht.congr' ((he.filter_mono nhdsWithin_le_nhds).div
    (EventuallyEq.rfl (f := fun z => profile k P (z-a))))⟩

theorem pr_remove {f : ℂ → ℂ} (hc : Continuous f) {d : ℤ} (he : Exterior f d)
    (hp : ∀ a, f a = 0 → PositiveRoot f a) {a : ℂ} (ha : f a = 0) :
    ∃ (k : ℕ) (g : ℂ → ℂ), 0 < k ∧ Continuous g ∧ Exterior g (d-k) ∧
      (∀ z, g z = 0 ↔ z ≠ a ∧ f z = 0) ∧ (∀ z, g z = 0 → PositiveRoot g z) := by
  classical
  obtain ⟨k, hk, P, c, hcn, ht⟩ := hp a ha
  let Q := fun z => profile k P (z-a)
  let g := Function.update (fun z => f z / Q z) a c
  have hn (z : ℂ) (hz : z ≠ a) : Q z ≠ 0 := profile_ne k P (sub_ne_zero.mpr hz)
  have hct (z : ℂ) (hz : z ≠ a) : ContinuousAt Q z :=
    (profile_cont k P (sub_ne_zero.mpr hz)).comp (f := fun w => w-a)
      (show ContinuousAt (fun w => w-a) z by fun_prop)
  have hgz (z : ℂ) : g z = 0 ↔ z ≠ a ∧ f z = 0 := by
    by_cases hz : z = a
    · simp [g, hz, hcn]
    simp [g, hz, hn z hz]
  refine ⟨k, g, hk, continuous_iff_continuousAt.mpr ?_, ?_, hgz, ?_⟩
  · intro z
    by_cases hz : z = a
    · subst z
      exact continuousAt_update_same.mpr ht
    exact (continuousAt_update_of_ne hz).mpr (hc.continuousAt.div (hct z hz) (hn z hz))
  · apply (he.div (Exterior.prof_shift k P a)).congr
    filter_upwards [far_ne a] with z hz
    exact (Function.update_of_ne hz c (fun z => f z / Q z)).symm
  · intro z hz
    obtain ⟨hne, hf⟩ := (hgz z).mp hz
    apply pr_congr (pr_div (hp z hf) (hct z hne) (hn z hne))
    filter_upwards [eventually_ne_nhds hne] with w hw
    exact (Function.update_of_ne hw c (fun z => f z / Q z)).symm

theorem count_positive (S : Finset ℂ) {f : ℂ → ℂ} {d : ℤ} (hc : Continuous f)
    (he : Exterior f d) (hp : ∀ a, f a = 0 → PositiveRoot f a)
    (hs : ∀ a, a ∈ S ↔ f a = 0) : (S.card : ℤ) ≤ d := by
  classical
  induction S using Finset.induction_on generalizing f d with
  | empty =>
    have h := ext_zero hc (fun z h => by simpa using (hs z).mpr h) he
    simp [h]
  | @insert a S ha ih =>
    obtain ⟨k, g, hk, hgc, hge, hgz, hgp⟩ :=
      pr_remove hc he hp ((hs a).mp (mem_insert_self _ _))
    have h := ih hgc hge hgp (fun z => by
      rw [hgz, ← hs, mem_insert]
      by_cases heq : z = a <;> simp [heq, ha])
    rw [card_insert_of_notMem ha]
    omega

theorem positive_bound {f : ℂ → ℂ} (hc : Continuous f) {d : ℤ} (he : Exterior f d)
    (hp : ∀ a, f a = 0 → PositiveRoot f a)
    {ι : Type} [Fintype ι] {x : ι → ℂ} (hx : Function.Injective x) (hh : ∀ i, f (x i) = 0) :
    (Fintype.card ι : ℤ) ≤ d := by
  classical
  let S := (roots_finite hc he hp).toFinset
  have hs : ∀ a, a ∈ S ↔ f a = 0 := by simp [S]
  have h : univ.image x ⊆ S := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (hs _).mpr (hh i)
  have hl := card_le_card h
  rw [card_image_of_injective _ hx, card_univ] at hl
  exact (Int.ofNat_le.mpr hl).trans (count_positive S hc he hp hs)

end MaxwellMeridian
end

/- ## Computing the exterior exponent at infinity -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
open Bornology

namespace Row
variable {n : ℕ} (R : Row n)

theorem far_away : ∀ᶠ z in cobounded ℂ, R.away z :=
  eventually_all.mpr fun i => far_ne (R.atC i)

theorem exterior_full : Exterior R.full n := by
  unfold full
  simpa using Exterior.prod (F := fun i z => den (z - R.atC i)) univ (fun _ => 1)
    (fun i _ => Exterior.den_shift (R.atC i))

theorem exterior_pole : Exterior pole (-1) := by
  unfold pole
  simpa [den] using Exterior.one.div (Exterior.den_shift 0)

theorem lump_cont_inv {z : ℂ} (hz : z ≠ 0) (ha : R.away z) :
    ContinuousAt (fun w : ℂ => lump R.weight R.atC w⁻¹) z := by
  unfold lump
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  have hn : 1 - R.atC i * z⁻¹ ≠ 0 := by
    intro h
    apply ha i
    apply sub_eq_zero.mp
    rw [show z - R.atC i = z * (1 - R.atC i * z⁻¹) by field_simp, h, mul_zero]
  exact (continuousAt_const.mul ((pole_cont hn).comp (f := fun w : ℂ => 1 - R.atC i * w⁻¹)
    (show ContinuousAt (fun w => 1 - R.atC i * w⁻¹) z by fun_prop))).tendsto

theorem exterior_inv_lump : ∃ k < n, Exterior (fun z : ℂ => lump R.weight R.atC z⁻¹) (-(k:ℤ)) := by
  obtain ⟨k, hk, P, _, ht⟩ := lump_model R.atC_inj R.weight_not_zero
    (Or.inl (fun _ => Complex.conj_ofReal _))
  let e := fun z : ℂ => lump R.weight R.atC z⁻¹ / profile k P z⁻¹
  have h : Exterior e 0 := by
    apply Exterior.close_one (ht.comp tendsto_inv₀_cobounded')
    filter_upwards [far_ne 0, R.far_away] with z hz ha
    exact (R.lump_cont_inv hz ha).div
      ((profile_cont k P (inv_ne_zero hz)).comp (continuousAt_id.inv₀ hz))
      (profile_ne _ _ (inv_ne_zero hz))
  have h' := h.mul (Exterior.prof_inv k P)
  rw [zero_add] at h'
  refine ⟨k, hk, h'.congr ?_⟩
  filter_upwards [far_ne 0] with z hz
  exact div_mul_cancel₀ _ (profile_ne _ _ (inv_ne_zero hz))

theorem exterior_clear : ∃ k < n, Exterior R.clear ((n:ℤ)-1-k) := by
  obtain ⟨k, hk, he⟩ := R.exterior_inv_lump
  refine ⟨k, hk, ?_⟩
  rw [show (n:ℤ)-1-k = -1 + -(k:ℤ) + n by ring]
  apply ((exterior_pole.mul he).mul R.exterior_full).congr
  filter_upwards [R.far_away, far_ne 0] with z ha hz
  rw [R.clear_eq ha, R.field_infty hz]

end Row

end MaxwellMeridian
end

/- ## A meridian bound, including signed weights -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
/-- Every finite list of distinct meridional equilibria has size at most n-1. -/
theorem Row.bound {n : ℕ} (R : Row n) {ι : Type} [Fintype ι] {x : ι → ℂ}
    (hx : Function.Injective x) (ha : ∀ i, R.away (x i))
    (hh : ∀ i, R.field (x i) = 0) : Fintype.card ι < n := by
  obtain ⟨k, _, he⟩ := R.exterior_clear
  have h := positive_bound R.clear_cont he (fun _ hz => R.clear_positive hz) hx
    (fun i => by rw [R.clear_eq (ha i), hh, zero_mul])
  omega

/-- Drop zero charges before applying the degree bound. -/
theorem field_bound {N : ℕ} {t q : Fin N → ℝ} (ht : Function.Injective t) (hq : q ≠ 0)
    {ι : Type} [Fintype ι] {x : ι → ℂ} (hx : Function.Injective x)
    (ha : ∀ i, (x i).im ≠ 0)
    (hh : ∀ i, ∑ j, (q j : ℂ) * pole (x i - t j) = 0) : Fintype.card ι < N := by
  classical
  let J := {j : Fin N // q j ≠ 0}
  have hj : Nonempty J := by
    by_contra h
    apply hq
    funext i
    by_contra hne
    exact h ⟨⟨i, hne⟩⟩
  let e := (Fintype.equivFin J).symm
  let u := fun j => (e j).val
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  let R : Row (Fintype.card J) :=
    ⟨t ∘ u, q ∘ u, ht.comp hu, fun i => (e i).property, Fintype.card_pos_iff.mpr hj⟩
  have hle := Fintype.card_le_of_injective u hu
  simp only [Fintype.card_fin] at hle
  refine lt_of_lt_of_le (R.bound hx ?_ ?_) hle
  · intro i j he
    apply ha i
    rw [he]
    exact Complex.ofReal_im _
  · intro i
    refine Eq.trans ?_ (hh i)
    exact Fintype.sum_of_injective u hu (fun j => R.weight j * pole (x i - R.atC j))
      (fun j => (q j : ℂ) * pole (x i - t j)) (by
        intro j hj'
        have hz : q j = 0 := by
          by_contra hn
          apply hj'
          exact ⟨e.symm ⟨j, hn⟩, by simp [u]⟩
        simp [hz]) (fun _ => rfl)

end MaxwellMeridian
end

/- ## The two points corresponding to each kernel -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
/-- Paired sample points in the two open half planes. -/
def twin {m : ℕ} (p b : Fin m → ℝ) : Fin m ⊕ Fin m → ℂ :=
  Sum.elim (fun i => ⟨p i, Real.sqrt (b i)⟩) (fun i => ⟨p i, -Real.sqrt (b i)⟩)

theorem twin_off {m : ℕ} {p b : Fin m → ℝ} (hb : ∀ i, 0 < b i)
    (i : Fin m ⊕ Fin m) : (twin p b i).im ≠ 0 := by
  cases i with
  | inl i => exact (Real.sqrt_pos.2 (hb i)).ne'
  | inr i => exact neg_ne_zero.mpr (Real.sqrt_pos.2 (hb i)).ne'

theorem twin_inj {m : ℕ} {p b : Fin m → ℝ} (hb : ∀ i, 0 < b i)
    (hp : Function.Injective (fun i => (p i, b i))) :
    Function.Injective (twin p b) := by
  have key (i j : Fin m) (he : p i = p j)
      (hs : Real.sqrt (b i) = Real.sqrt (b j)) : i = j := by
    have h := congrArg (fun x : ℝ => x ^ 2) hs
    change (Real.sqrt (b i)) ^ 2 = (Real.sqrt (b j)) ^ 2 at h
    rw [Real.sq_sqrt (hb i).le, Real.sq_sqrt (hb j).le] at h
    exact hp (Prod.ext he h)
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (key _ _ (congrArg Complex.re h) (congrArg Complex.im h))
  · have hc : Real.sqrt (b i) = -Real.sqrt (b j) := congrArg Complex.im h
    linarith [Real.sqrt_pos.mpr (hb i), Real.sqrt_pos.mpr (hb j)]
  · have hc : -Real.sqrt (b i) = Real.sqrt (b j) := congrArg Complex.im h
    linarith [Real.sqrt_pos.mpr (hb i), Real.sqrt_pos.mpr (hb j)]
  · exact congrArg Sum.inr (key _ _ (congrArg Complex.re h)
      (neg_injective (congrArg Complex.im h)))

theorem pole_eq (z : ℂ) : pole z = conj z / (‖z‖ : ℂ)^3 := by
  by_cases h : z = 0
  · simp [h, pole]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  unfold pole
  rw [inv_eq_one_div, div_eq_div_iff (mul_ne_zero h hn) (pow_ne_zero _ hn)]
  rw [← mul_assoc, mul_comm (conj z), Complex.mul_conj', one_mul, pow_succ]

theorem pole_sample (p r t b q : ℝ) (hr : r^2 = b) :
    (q:ℂ) * pole (⟨p,r⟩ - (t:ℂ)) =
      (↑((p-t) / (Real.sqrt ((t-p)^2+b))^3 * q) : ℂ) -
      ↑(r / (Real.sqrt ((t-p)^2+b))^3 * q) * Complex.I := by
  let z : ℂ := ⟨p,r⟩ - (t:ℂ)
  have hre : z.re = p-t := by simp [z]
  have him : z.im = r := by simp [z]
  have he : conj z = ((p:ℂ)-t) - (r:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [hre, him]
  have hn : ‖z‖ = Real.sqrt ((t-p)^2+b) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, hre, him, ← hr]
    congr 1
    ring
  change (q:ℂ) * pole z = _
  rw [pole_eq, hn, he]
  push_cast
  ring

end MaxwellMeridian
end

/- ## Transposing the square sampling matrix -/

noncomputable section
namespace MaxwellMeridian
open Finset Filter
open scoped Topology BigOperators ComplexConjugate
theorem left_kernel {α β : Type} [Fintype α] [Fintype β]
    (he : Fintype.card α = Fintype.card β) (A : Matrix α β ℝ)
    (hk : ∀ q, A.mulVec q = 0 → q = 0) {c : α → ℝ} (hc : Matrix.vecMul c A = 0) : c = 0 := by
  classical
  let e := Fintype.equivOfCardEq he
  let M : Matrix α α ℝ := Matrix.of fun i j => A i (e j)
  have hd : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hz' : A.mulVec (v ∘ e.symm) = 0 := by
      funext i
      change ∑ j, A i j * v (e.symm j) = 0
      refine Eq.trans ?_ (show ∑ j, A i (e j) * v j = 0 from congrFun hz i)
      exact (Fintype.sum_equiv e _ _ (fun _ => by simp)).symm
    have h' := hk _ hz'
    apply hv
    funext i
    simpa using congrFun h' (e i)
  exact Matrix.eq_zero_of_vecMul_eq_zero hd (funext fun i => congrFun hc (e i))

variable {m : ℕ} (p b : Fin m → ℝ) (t : Fin (2*m) → ℝ)

/-- Both coordinate rows of the auxiliary collinear field. -/
def sample : Matrix (Fin m ⊕ Fin m) (Fin (2*m)) ℝ :=
  Matrix.of (Sum.elim
    (fun i j => (p i-t j) / (Real.sqrt ((t j-p i)^2+b i))^3)
    (fun i j => Real.sqrt (b i) / (Real.sqrt ((t j-p i)^2+b i))^3))

theorem sample_zero (hb : ∀ i, 0 < b i) {q : Fin (2*m) → ℝ}
    (hq : (sample p b t).mulVec q = 0) (s : Fin m ⊕ Fin m) :
    ∑ j, (q j : ℂ) * pole (twin p b s - t j) = 0 := by
  have aux (i : Fin m) (r : ℝ) (hr : r^2 = b i)
      (h : ∑ j, r / (Real.sqrt ((t j-p i)^2+b i))^3 * q j = 0) :
      ∑ j, (q j : ℂ) * pole (⟨p i,r⟩ - (t j:ℂ)) = 0 := by
    have ha : ∑ j, (p i-t j) / (Real.sqrt ((t j-p i)^2+b i))^3 * q j = 0 :=
      congrFun hq (Sum.inl i)
    simp only [pole_sample _ _ _ _ _ hr, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, ha, h]
    simp
  have hu (i : Fin m) : ∑ j, Real.sqrt (b i) / (Real.sqrt ((t j-p i)^2+b i))^3 * q j = 0 :=
    congrFun hq (Sum.inr i)
  cases s with
  | inl i => exact aux i _ (Real.sq_sqrt (hb i).le) (hu i)
  | inr i =>
    apply aux i (-Real.sqrt (b i)) (by rw [neg_sq, Real.sq_sqrt (hb i).le])
    simp only [neg_div, neg_mul, sum_neg_distrib, hu, neg_zero]

theorem sample_independent (hb : ∀ i, 0 < b i) (hp : Function.Injective (fun i => (p i, b i)))
    (ht : Function.Injective t) {c : Fin m ⊕ Fin m → ℝ}
    (hc : Matrix.vecMul c (sample p b t) = 0) : c = 0 := by
  refine left_kernel (by simp [two_mul]) _ ?_ hc
  intro q hq
  by_contra hn
  have h := field_bound ht hn (twin_inj hb hp) (twin_off hb) (sample_zero p b t hb hq)
  simp [two_mul] at h

theorem interpolation : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1.H2 := by
  intro m _ p b hb hp t ht c hc j
  let d : Fin m ⊕ Fin m → ℝ := Sum.elim c (fun _ => 0)
  have hd : Matrix.vecMul d (sample p b t) = 0 := by
    funext k
    change ∑ i, d i * sample p b t i k = 0
    rw [Fintype.sum_sum_type]
    simp only [d, sample, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, zero_mul,
      sum_const_zero, add_zero]
    have h := congrArg Neg.neg (hc k)
    rw [← sum_neg_distrib, neg_zero] at h
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) h
    ring
  exact congrFun (sample_independent p b t hb hp ht hd) (Sum.inl j)

end MaxwellMeridian
end

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1.H2 := by
  exact MaxwellMeridian.interpolation
