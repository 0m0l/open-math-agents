import OMAReductions.R_Erdos263_erdos_263_parts_i_R1

/-!
# Rational remainders for the base-two case of Erdős problem 263

Credit goes to @i-qedaudit.

Write A(n) = 2^(2^n). If a rational stays in every sufficiently late
prefix interval, its positive remainders t(n) obey
t(n) = 1/b(n) + t(n+1) and t(n) ≤ 4/A(n). Since b(n)/A(n) tends to 1,
the discrepancy b(n) - 1 - 1/t(n) tends to zero. This specializes the
centered pseudo-greedy rule of J. Koizumi, Corollary 3 in the published
version of Irrationality of the reciprocal sum of doubly exponential
sequences, https://math.colgate.edu/~integers/aa28/aa28.pdf.

A bounded subsequence of reduced numerators would eventually make the
discrepancy exactly zero. The ensuing Sylvester recurrence cannot track
A(n). An integer b(n) is either at most A(n) or at least A(n)+1.
After the next step the ratio b(n)/A(n) stays strictly below 1 in the
first case or the ratio (b(n)-1)/A(n) stays strictly above 1 in the second.

The reduced numerators therefore tend to infinity. The least common
multiple of the first n denominators divided by A(n) tends to infinity
as well. A bounded subsequence of this quotient proves irrationality.
The signed sums of relative denominator errors must tend to infinity,
so a summable nonnegative majorant for those errors also proves
irrationality. Along the rational orbit the signed sums of centered
discrepancies must tend to infinity, even though each term tends to zero.

Both remaining questions concern the orbit of a single positive
rational under one explicit map. The first concerns eventually positive
discrepancies and the second infinitely many discrepancies of both signs.
Related reduced-numerator and error-sign arguments for the general
squaring-ratio problem are developed by W. Cook in Reciprocal sums and
the Sylvester recurrence, https://github.com/wcook04/plectis-erdos.
-/

open Filter
open scoped Topology

namespace Erdos263Remainders

lemma A_succ (n : ℕ) : (2^(2^(n+1)) : ℕ)=((2^(2^n) : ℕ))^2 := by
  rw [pow_succ 2 n,pow_mul]

lemma A_ge_two (n : ℕ) : 2≤(2^(2^n) : ℕ) := by
  change 2≤2^(2^n)
  simpa using Nat.pow_le_pow_right (by decide : 0<2) (Nat.one_le_two_pow (n:=n))

lemma A_tendsto : Tendsto (fun n : ℕ => ((2^(2^n) : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h₁ : n<2^n := Nat.lt_two_pow_self
  have h₂ : 2^n<2^(2^n) := Nat.lt_two_pow_self
  exact_mod_cast (show n≤(2^(2^n) : ℕ) from (h₁.trans h₂).le)

lemma sand_to_ratio (b : ℕ → ℕ) (sand : ∀ k : ℕ, 1≤k → ∃ N : ℕ, ∀ n≥N,
    k*(2^(2^n) : ℕ) ≤ (k+1)*b n ∧ k*b n ≤ (k+1)*(2^(2^n) : ℕ)) :
    Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro eps he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/eps)
  have pos : (0:ℝ)<k := lt_trans (by positivity) hk
  have kn : 1≤k := by exact_mod_cast (show 0<(k:ℝ) from pos)
  have epsk : 1<eps*(k:ℝ) := by simpa [mul_comm] using (div_lt_iff₀ he).mp hk
  obtain ⟨N,hN⟩ := sand k kn
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨low,high⟩ := hN n hn
  have ap : (0:ℝ)<(2^(2^n) : ℕ) := by exact_mod_cast (show 0<(2^(2^n) : ℕ) by have := A_ge_two n; omega)
  have lowR : (k:ℝ)*(2^(2^n) : ℕ) ≤ ((k:ℝ)+1)*b n := by exact_mod_cast low
  have highR : (k:ℝ)*b n ≤ ((k:ℝ)+1)*(2^(2^n) : ℕ) := by exact_mod_cast high
  have lo : (k:ℝ)/(k+1) ≤ (b n:ℝ)/(2^(2^n) : ℕ) := (div_le_div_iff₀ (by linarith) ap).mpr (by linarith)
  have hi : (b n:ℝ)/(2^(2^n) : ℕ) ≤ ((k:ℝ)+1)/k := (div_le_div_iff₀ ap pos).mpr (by linarith)
  rw [Real.dist_eq,abs_lt]
  have l : 1-eps < (k:ℝ)/(k+1) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
  have u : ((k:ℝ)+1)/k < 1+eps := (div_lt_iff₀ pos).mpr (by nlinarith)
  exact ⟨by linarith,by linarith⟩

lemma below_stays (u : ℕ → ℝ) (L : ℕ) (hu : ∀ n, 0≤u n)
    (h : ∀ n≥L, u (n+1) ≤ (u n)^2) (low : u L<1) :
    ¬Tendsto u atTop (𝓝 1) := by
  intro ht
  have le (n) (hn : L≤n) : u n≤u L := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have nn := mul_nonneg (hu n) (show 0≤1-u n by linarith)
      exact (h n hn).trans (by nlinarith)
  exact (not_lt_of_ge (le_of_tendsto ht (eventually_atTop.mpr ⟨L,le⟩))) low

lemma above_stays (u : ℕ → ℝ) (L : ℕ)
    (h : ∀ n≥L, (u n)^2 ≤ u (n+1)) (high : 1<u L) :
    ¬Tendsto u atTop (𝓝 1) := by
  intro ht
  have le (n) (hn : L≤n) : u L≤u n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have nn := mul_nonneg (show 0≤u n by linarith) (show 0≤u n-1 by linarith)
      exact (show u L≤(u n)^2 by nlinarith).trans (h n hn)
  exact (not_lt_of_ge (ge_of_tendsto ht (eventually_atTop.mpr ⟨L,le⟩))) high

theorem no_sylvester (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1)) (N : ℕ)
    (orbit : ∀ n≥N, b (n+1)+b n=(b n)^2+1) : False := by
  let v (n : ℕ) := (b n:ℝ)/((2^(2^n) : ℕ):ℝ)
  let w (n : ℕ) := ((b n:ℝ)-1)/((2^(2^n) : ℕ):ℝ)
  have ap (n) : (0:ℝ)<(2^(2^n) : ℕ) := by exact_mod_cast (show 0<(2^(2^n) : ℕ) by have := A_ge_two n; omega)
  have bp (n) : (1:ℝ)≤b n := by exact_mod_cast hb n
  have hA (n) : ((2^(2^(n+1)) : ℕ):ℝ)=((2^(2^n) : ℕ):ℝ)^2 := by exact_mod_cast A_succ n
  have hrec (n) (hn : N≤n) : (b (n+1):ℝ)+(b n:ℝ)=(b n:ℝ)^2+1 := by exact_mod_cast orbit n hn
  by_cases low : b N≤(2^(2^N) : ℕ)
  · have lowStep (n) (hn : N≤n) : v (n+1)≤(v n)^2 := by
      dsimp [v]; rw [hA,div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith [hrec n hn,bp n]
    have strict : v (N+1)<1 := by
      dsimp [v]; rw [div_lt_one (ap _),hA]
      have l : (b N:ℝ)≤(2^(2^N) : ℕ) := by exact_mod_cast low
      by_cases equ : b N=(2^(2^N) : ℕ)
      · have g : (2:ℝ)≤(2^(2^N) : ℕ) := by exact_mod_cast A_ge_two N
        have eqR : (b N:ℝ)=((2^(2^N) : ℕ):ℝ) := by exact_mod_cast equ
        nlinarith [hrec N le_rfl]
      · have g : (b N:ℝ)^2 < ((2^(2^N) : ℕ):ℝ)^2 := by
          exact sq_lt_sq' (by linarith [ap N,bp N]) (lt_of_le_of_ne l (by exact_mod_cast equ))
        linarith [hrec N le_rfl,bp N]
    exact below_stays v (N+1) (fun n => div_nonneg (by positivity) (ap n).le)
      (fun n hn => lowStep n (by omega)) strict ratio
  · have hInv : Tendsto (fun n => ((2^(2^n) : ℕ):ℝ)⁻¹) atTop (𝓝 0) := A_tendsto.inv_tendsto_atTop
    have hw : Tendsto w atTop (𝓝 1) := by
      simpa [w,sub_div,one_div] using ratio.sub hInv
    have wstep (n) (hn : N≤n) : (w n)^2 ≤ w (n+1) := by
      dsimp [w]; rw [hA,div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [hrec n hn,bp n]
    have start : 1<w (N+1) := by
      dsimp [w]; rw [one_lt_div (ap _),hA]
      have l : ((2^(2^N) : ℕ):ℝ)+1≤b N := by exact_mod_cast (show (2^(2^N) : ℕ)+1≤b N by omega)
      have pos := ap N
      have z := mul_le_mul l (show ((2^(2^N) : ℕ):ℝ)≤(b N:ℝ)-1 by linarith) pos.le (by linarith)
      nlinarith [hrec N le_rfl]
    exact above_stays w (N+1) (fun n hn => wstep n (by omega)) start hw

lemma inverse_remainder (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (T : ℕ → ℝ) (step : ∀ n, T n=1/(b n:ℝ)+T (n+1))
    (window : ∀ᶠ n in atTop, 0<T n ∧ T n≤4/((2^(2^n) : ℕ):ℝ)) :
    Tendsto (fun n => (T n)⁻¹+1-(b n:ℝ)) atTop (𝓝 0) := by
  have ap (n) : (0:ℝ)<(2^(2^n) : ℕ) := by exact_mod_cast (show 0<(2^(2^n) : ℕ) by have := A_ge_two n; omega)
  have bp (n) : (0:ℝ)<b n := by exact_mod_cast hb n
  have hA (n) : ((2^(2^(n+1)) : ℕ):ℝ)=((2^(2^n) : ℕ):ℝ)^2 := by exact_mod_cast A_succ n
  have succTop : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have window' := succTop.eventually window
  have invA := A_tendsto.inv_tendsto_atTop
  have tiny : Tendsto (fun n => ((2^(2^n) : ℕ):ℝ)*T (n+1)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (g := fun n => (4:ℝ)*((2^(2^n) : ℕ):ℝ)⁻¹) ?_
    · filter_upwards [window'] with n hn
      exact mul_nonneg (ap n).le hn.1.le
    · filter_upwards [window'] with n hn
      have hi : T (n+1)≤4/((2^(2^n) : ℕ):ℝ)^2 := by simpa only [hA] using hn.2
      calc ((2^(2^n) : ℕ):ℝ)*T (n+1) ≤ ((2^(2^n) : ℕ):ℝ)*(4/((2^(2^n) : ℕ):ℝ)^2) := mul_le_mul_of_nonneg_left hi (ap n).le
           _ = 4*((2^(2^n) : ℕ):ℝ)⁻¹ := by field_simp [(ap n).ne']
    · simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul invA
  have tail : Tendsto (fun n => ((2^(2^n) : ℕ):ℝ)*T n) atTop (𝓝 1) := by
    have flip : Tendsto (fun n => ((2^(2^n) : ℕ):ℝ)/(b n:ℝ)) atTop (𝓝 1) := by
      simpa only [inv_div,inv_one] using ratio.inv₀ (by norm_num)
    have h := flip.add tiny
    rw [add_zero] at h
    apply h.congr
    intro n
    rw [step n]; ring
  have bt : Tendsto (fun n => (b n:ℝ)*T n) atTop (𝓝 1) := by
    have h := ratio.mul tail
    rw [mul_one] at h
    apply h.congr
    intro n
    field_simp [(ap n).ne']
  have next : Tendsto (fun n => (b n:ℝ)^2*T (n+1)) atTop (𝓝 1) := by
    have h := (ratio.pow 2).mul (tail.comp succTop)
    simp only [one_pow, one_mul] at h
    apply h.congr
    intro n
    change ((b n:ℝ)/((2^(2^n) : ℕ):ℝ))^2*(((2^(2^(n+1)) : ℕ):ℝ)*T (n+1)) = _
    rw [hA]
    field_simp [(ap n).ne']
  have h := next.div bt (by norm_num)
  rw [div_one] at h
  have result := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_self] at result
  apply result.congr'
  filter_upwards [window] with n hn
  change 1 - (b n:ℝ)^2*T (n+1)/((b n:ℝ)*T n) = (T n)⁻¹+1-b n
  have eq : (b n:ℝ)*T n=1+(b n:ℝ)*T (n+1) := by
    rw [step n]; field_simp [(bp n).ne']
  field_simp [(bp n).ne',hn.1.ne']
  nlinarith [congrArg (fun u : ℝ => (b n:ℝ)*u) eq]

lemma discrete_gap (t : ℚ) (ht : 0<t) (b C : ℕ) (num : t.num.natAbs≤C)
    (small : |(t:ℝ)⁻¹+1-b| < 1/((C:ℝ)+1)) : t⁻¹+1=(b:ℚ) := by
  have pos : (0:ℝ)<t := by exact_mod_cast ht
  have ni := Rat.num_pos.mpr ht
  have np : (0:ℝ)<t.num := by exact_mod_cast ni
  have dp : (0:ℝ)<t.den := by exact_mod_cast t.den_pos
  have quot : (t.num:ℝ)/(t.den:ℝ)=(t:ℝ) := by exact_mod_cast t.num_div_den
  have ni' : (t.num.natAbs:ℤ)=t.num := Int.natAbs_of_nonneg ni.le
  have nle : t.num≤(C:ℤ) := by rw [←ni']; exact_mod_cast num
  have nleR : (t.num:ℝ)≤C := by exact_mod_cast nle
  have iden : (t.num:ℝ)*(t:ℝ)⁻¹=t.den := by
    rw [(div_eq_iff dp.ne').mp quot]
    field_simp [pos.ne']
  let z : ℤ := (t.den:ℤ)+(1-(b:ℤ))*t.num
  have value : (z:ℝ) = (t.num:ℝ)*((t:ℝ)⁻¹+1-b) := by
    dsimp [z]; push_cast; nlinarith
  have upper : |(z:ℝ)|<1 := calc
    _ = (t.num:ℝ)*|(t:ℝ)⁻¹+1-b| := by rw [value,abs_mul,abs_of_pos np]
    _ < (t.num:ℝ)*(1/((C:ℝ)+1)) := mul_lt_mul_of_pos_left small np
    _ ≤ 1 := by rw [mul_one_div,div_le_one (by positivity)]; linarith
  have pair := abs_lt.mp upper
  have lowerZ : (-1:ℤ)<z := by exact_mod_cast pair.1
  have upperZ : z<(1:ℤ) := by exact_mod_cast pair.2
  have zero : z=0 := by omega
  rw [zero,Int.cast_zero] at value
  have g := (mul_eq_zero.mp value.symm).resolve_left np.ne'
  exact_mod_cast (show (t:ℝ)⁻¹+1=(b:ℝ) by linarith)

lemma round_unit {t : ℚ} {d b : ℕ} (_hd : 0<d) (eq : t=1/(d:ℚ))
    (h : |(t:ℝ)⁻¹+1-b|<1) : b=d+1 := by
  have he : (t:ℝ)=1/(d:ℝ) := by simp [eq]
  rw [he,one_div,inv_inv] at h
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  have lt1 : (b:ℝ)<(d:ℝ)+2 := by linarith
  have lt2 : (d:ℝ)<(b:ℝ) := by linarith
  have ltN1 : b<d+2 := by exact_mod_cast lt1
  have ltN2 : d<b := by exact_mod_cast lt2
  omega

lemma unit_source (t : ℚ) (b : ℕ) (ht : 0<t) (eq : t⁻¹+1=(b:ℚ)) :
    ∃ d : ℕ, 0<d ∧ t=1/(d:ℚ) := by
  have pos : 0<t⁻¹ := inv_pos.mpr ht
  have bq : (1:ℚ)<b := by linarith
  have bn : 1<b := by exact_mod_cast bq
  refine ⟨b-1,by omega,?_⟩
  have e : t⁻¹ = ((b-1 : ℕ):ℚ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith
  simpa [one_div] using congrArg Inv.inv e

lemma unit_next {T : ℕ → ℚ} {b : ℕ → ℕ} (step : ∀ n, T n=1/(b n:ℚ)+T (n+1))
    (n d : ℕ) (hd : 0<d) (unit : T n=1/(d:ℚ)) (term : b n=d+1) :
    T (n+1) = 1/((d*(d+1):ℕ):ℚ) := by
  have h := step n
  rw [unit,term] at h
  have dp : (0:ℚ)<d := by exact_mod_cast hd
  push_cast at h ⊢
  field_simp [dp.ne',(by linarith : (d:ℚ)+1≠0)] at h ⊢
  linear_combination -h

theorem no_unit_tail (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (T : ℕ → ℚ) (step : ∀ n, T n=1/(b n:ℚ)+T (n+1)) (L : ℕ)
    (small : ∀ n≥L, |(T n:ℝ)⁻¹+1-b n|<1)
    (start : ∃ d : ℕ, 0<d ∧ T L=1/(d:ℚ)) : False := by
  have units (n) (hn : L≤n) : ∃ d : ℕ, 0<d ∧ T n=1/(d:ℚ) := by
    induction n, hn using Nat.le_induction with
    | base => exact start
    | succ n hn ih =>
      obtain ⟨d,hd,unit⟩ := ih
      have term := round_unit hd unit (small n hn)
      exact ⟨d*(d+1),Nat.mul_pos hd (by omega),unit_next step n d hd unit term⟩
  apply no_sylvester b hb ratio L
  intro n hn
  obtain ⟨d,hd,unit⟩ := units n hn
  have term := round_unit hd unit (small n hn)
  have after := unit_next step n d hd unit term
  have next := round_unit (Nat.mul_pos hd (by omega)) after (small (n+1) (by omega))
  rw [term,next]
  ring

theorem numerator_escapes (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (T : ℕ → ℚ) (step : ∀ n, T n=1/(b n:ℚ)+T (n+1))
    (window : ∀ᶠ n in atTop, 0<T n ∧ T n≤4/((2^(2^n) : ℕ):ℚ)) :
    Tendsto (fun n => (T n).num.natAbs) atTop atTop := by
  have st (n) : (T n:ℝ)=1/(b n:ℝ)+(T (n+1):ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (step n)
    simpa using h
  have wr : ∀ᶠ n in atTop, 0<(T n:ℝ) ∧ (T n:ℝ)≤4/((2^(2^n) : ℕ):ℝ) := by
    filter_upwards [window] with n hn
    constructor
    · exact_mod_cast hn.1
    · have v := (Rat.cast_le (K:=ℝ)).mpr hn.2
      simpa using v
  have lim := inverse_remainder b hb ratio (fun n => (T n:ℝ)) st wr
  apply tendsto_atTop.mpr
  intro C
  have eps : (0:ℝ)<1/((C:ℝ)+1) := by positivity
  obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp lim _ eps
  obtain ⟨P,hP⟩ := eventually_atTop.mp window
  filter_upwards [eventually_ge_atTop (max L P)] with n hn
  by_contra! h
  have near (m : ℕ) (hm : n ≤ m) : |(T m:ℝ)⁻¹+1-b m|<1/((C:ℝ)+1) := by
    simpa [Real.dist_eq] using hL m (by omega)
  have gap := discrete_gap (T n) (hP n (by omega)).1 (b n) C h.le (near n le_rfl)
  apply no_unit_tail b hb ratio T step n _ (unit_source _ _ (hP n (by omega)).1 gap)
  intro m hm
  exact (near m hm).trans_le ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) C]))

lemma prefix_step (b : ℕ → ℕ) (n : ℕ) : (∑ i ∈ Finset.range (n+1), (1:ℚ)/(b i:ℚ))=(∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ))+1/(b n:ℚ) := Finset.sum_range_succ ..

lemma denominator_divides {b : ℕ → ℕ} (hb : ∀ n, 0<b n) (n : ℕ) :
    ((∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ))).den ∣ ((Finset.range n).lcm b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u : (1/(b n:ℚ)).den=b n := by simp [one_div,(hb n).ne']
    rw [prefix_step]
    apply (Rat.add_den_dvd_lcm ..).trans
    rw [u]
    apply Nat.lcm_dvd
    · apply dvd_trans ih
      exact Finset.lcm_dvd fun _ hi => Finset.dvd_lcm (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi
        omega))
    · exact Finset.dvd_lcm (Finset.mem_range.mpr (by omega))

lemma common_pos {b : ℕ → ℕ} (hb : ∀ n, 0<b n) (n : ℕ) : 0<((Finset.range n).lcm b) :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (hb i).ne'))

lemma numerator_window {t : ℚ} {a : ℕ} (ht : 0<t) (ha : 0<a) (upper : t≤4/(a:ℚ)) :
    t.num.natAbs*a ≤ 4*t.den := by
  have dp : (0:ℚ)<t.den := by exact_mod_cast t.den_pos
  have ap : (0:ℚ)<a := by exact_mod_cast ha
  have rep := t.num_div_den
  rw [←rep] at upper
  have h := (div_le_div_iff₀ dp ap).mp upper
  have ni := Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le
  have nz : (t.num.natAbs:ℚ) = (t.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℚ)) ni
  rw [←nz] at h
  exact_mod_cast h

lemma common_den_orbit (b : ℕ → ℕ) (hb : ∀ n, 0<b n) (X : ℕ → ℕ) (hX : ∀ n, 0<X n)
    (T : ℕ → ℚ) (step : ∀ n, T n=1/(b n:ℚ)+T (n+1))
    (grow : Tendsto (fun n => (T n).num.natAbs) atTop atTop)
    (window : ∀ᶠ n in atTop, 0<T n ∧ T n≤4/(X n:ℚ)) :
    ∀ K : ℕ, ∀ᶠ n in atTop, K*X n ≤ ((Finset.range n).lcm b) := by
  have repr (n) : T n = T 0 - (∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [prefix_step]; linarith [step n]
  intro K
  have big := grow.eventually (eventually_ge_atTop ((4*(T 0).den)*K))
  filter_upwards [big,window] with n hn hw
  have hd : (T n).den ∣ (T 0).den*((Finset.range n).lcm b) := by
    conv_lhs => rw [repr n]
    exact (Rat.sub_den_dvd ..).trans (Nat.mul_dvd_mul_left _ (denominator_divides hb n))
  have den := Nat.le_of_dvd (Nat.mul_pos (T 0).den_pos (common_pos hb n)) hd
  have h := numerator_window hw.1 (hX n) hw.2
  change (4*(T 0).den)*K ≤ (T n).num.natAbs at hn
  have res := ((Nat.mul_le_mul_right (X n) hn).trans h).trans (Nat.mul_le_mul_left 4 den)
  rw [Nat.mul_assoc (4*(T 0).den) K,←Nat.mul_assoc 4 (T 0).den] at res
  exact Nat.le_of_mul_le_mul_left res (Nat.mul_pos (by decide) (T 0).den_pos)

theorem common_den_escapes (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (r : ℚ) (window : ∀ᶠ n in atTop, 0<r-(∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ)) ∧ r-(∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ))≤4/((2^(2^n) : ℕ):ℚ)) :
    ∀ K : ℕ, ∀ᶠ n in atTop, K*(2^(2^n) : ℕ) ≤ ((Finset.range n).lcm b) := by
  let T := fun n => r-(∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ))
  have step (n) : T n=1/(b n:ℚ)+T (n+1) := by simp only [T,prefix_step]; ring
  have grow := numerator_escapes b hb ratio T step window
  exact common_den_orbit b hb (fun k : ℕ => 2^(2^k)) (fun n => by have := A_ge_two n; omega) T step grow window

lemma prefix_le_product {b : ℕ → ℕ} (hb : ∀ n, 0<b n) (n : ℕ) :
    ((Finset.range n).lcm b) ≤ ∏ i ∈ Finset.range n, b i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ => hb i) (Finset.lcm_dvd fun _ hi => Finset.dvd_prod_of_mem b hi)

theorem often_above (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (growth : ∀ K : ℕ, ∀ᶠ n in atTop, K*(2^(2^n) : ℕ) ≤ ((Finset.range n).lcm b)) :
    ∀ L : ℕ, ∃ n≥L, (2^(2^n) : ℕ)<b n := by
  intro L
  by_contra! small
  let C := ∏ i ∈ Finset.range L, b i
  have prodBound (n) (hn : L≤n) : (∏ i ∈ Finset.range n, b i) ≤ C*(2^(2^n) : ℕ) := by
    induction n, hn using Nat.le_induction with
    | base => exact Nat.le_mul_of_pos_right C (by have := A_ge_two L; omega)
    | succ n hn ih =>
      rw [Finset.prod_range_succ,A_succ,pow_two]
      exact (Nat.mul_le_mul ih (small n hn)).trans_eq (Nat.mul_assoc ..)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (growth (C+1))
  let n := max N L
  have bad := ((hN n (le_max_left ..)).trans (prefix_le_product hb n)).trans (prodBound n (le_max_right ..))
  have pos := A_ge_two n
  rw [Nat.add_mul,one_mul] at bad
  omega

lemma choose_near (t : ℚ) (b : ℕ) (h : |(t:ℝ)⁻¹+1-b|<1/2) : ⌊t⁻¹+3/2⌋₊=b := by
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  have l : (b:ℝ) ≤ (t:ℝ)⁻¹+3/2 := by linarith
  have u : (t:ℝ)⁻¹+3/2 < (b:ℝ)+1 := by linarith
  apply Nat.floor_eq_on_Ico
  constructor
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact l
  · apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    exact u

lemma apply_iterate {b : ℕ → ℕ} {T : ℕ → ℚ} (step : ∀ n, T n=1/(b n:ℚ)+T (n+1))
    (N : ℕ) (choose : ∀ n≥N, ⌊(T n)⁻¹+3/2⌋₊=b n) (k : ℕ) :
    (fun t : ℚ => t - 1/(⌊t⁻¹+3/2⌋₊:ℚ))^[k] (T N)=T (N+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [choose _ (by omega : N≤N+k)]
    rw [←Nat.add_assoc N k 1]
    linarith [step (N+k)]

lemma numerator_ratio_step {t u : ℚ} (ht : 0<t) (hu : 0<u) {b : ℕ} (hb : 0<b)
    (step : t=1/(b:ℚ)+u) : (u.num.natAbs:ℚ) ≤ (t.num.natAbs:ℚ)*((b:ℚ)-t⁻¹) := by
  have bp : (0:ℚ)<b := by exact_mod_cast hb
  have dp : (0:ℚ)<t.den := by exact_mod_cast t.den_pos
  have np : (0:ℚ)<t.num := by exact_mod_cast Rat.num_pos.mpr ht
  have repr := t.num_div_den
  have mul : (t.num:ℚ)=t*(t.den:ℚ) := (div_eq_iff dp.ne').mp repr
  let a : ℤ := (b:ℤ)*t.num-t.den
  let v : ℤ := (b:ℤ)*t.den
  have vp : 0<v := Int.mul_pos (by exact_mod_cast hb) (by exact_mod_cast t.den_pos)
  have prod : u*(v:ℚ)=(a:ℚ) := by
    dsimp [v,a]; push_cast
    have st : t*(b:ℚ)=1+u*(b:ℚ) := by rw [step]; field_simp [bp.ne']
    nlinarith [congrArg (fun x : ℚ => x*(t.den:ℚ)) st,congrArg (fun x : ℚ => x*(b:ℚ)) mul]
  have form : u=Rat.divInt a v := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff (by exact_mod_cast vp.ne')).mpr prod
  have divides : u.num∣a := form ▸ Rat.num_dvd _ vp.ne'
  have av : (0:ℚ)<a := prod ▸ (mul_pos hu (by exact_mod_cast vp))
  have iz : (0:ℤ)<a := by exact_mod_cast av
  have bound₁ := Int.le_of_dvd iz divides
  have tn : (t.num:ℚ)*t⁻¹=t.den := by rw [mul]; field_simp [ht.ne']
  have absQ (v : ℚ) (hv : 0<v) : (v.num.natAbs:ℚ)=(v.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hv).le)
  rw [absQ u hu,absQ t ht]
  have le : (u.num:ℚ)≤a := by exact_mod_cast bound₁
  dsimp [a] at le
  push_cast at le
  nlinarith

/-- (2^(2^nonnegative) : ℕ) centered gap gives a step of the ordinary Egyptian-fraction greedy algorithm. -/
lemma smaller_numerator {t u : ℚ} (ht : 0<t) (hu : 0<u) {b : ℕ} (hb : 0<b)
    (step : t=1/(b:ℚ)+u) (sign : 0≤t⁻¹+1-b) : u.num.natAbs≤t.num.natAbs := by
  have s := numerator_ratio_step ht hu hb step
  have le := s.trans (mul_le_mul_of_nonneg_left (show (b:ℚ)-t⁻¹≤1 by linarith) (by positivity))
  rw [mul_one] at le
  exact_mod_cast le

lemma negative_often (b : ℕ → ℕ) (hb : ∀ n, 0<b n) (T : ℕ → ℚ)
    (step : ∀ n, T n=1/(b n:ℚ)+T (n+1)) (pos : ∀ n, 0<T n)
    (grow : Tendsto (fun n => (T n).num.natAbs) atTop atTop) :
    ∀ N : ℕ, ∃ n≥N, (T n)⁻¹+1-b n<0 := by
  intro N
  by_contra! h
  have decreasing (n) (hn : N≤n) : (T n).num.natAbs ≤ (T N).num.natAbs := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (smaller_numerator (pos n) (pos (n+1)) (hb n) (step n) (h n hn)).trans ih
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually (eventually_ge_atTop ((T N).num.natAbs+1)))
  have h₁ := hK (max K N) (le_max_left ..)
  have h₂ := decreasing (max K N) (le_max_right ..)
  omega

/-- Reduced numerators bound the exponential of the accumulated signed discrepancies from below. -/
lemma signed_drift (b : ℕ → ℕ) (hb : ∀ n, 0<b n) (T : ℕ → ℚ)
    (step : ∀ n, T n=1/(b n:ℚ)+T (n+1)) (pos : ∀ n, 0<T n)
    (grow : Tendsto (fun n => (T n).num.natAbs) atTop atTop) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ((b i:ℝ)-1-(T i:ℝ)⁻¹)) atTop atTop := by
  let U (n) := ((T n).num.natAbs:ℝ)
  let G (n) := (b n:ℝ)-1-(T n:ℝ)⁻¹
  have up (n) : 0<U n := by
    have z : (T n).num ≠ 0 := (Rat.num_pos.mpr (pos n)).ne'
    dsimp [U]
    exact_mod_cast (Int.natAbs_pos.mpr z)
  have stepBound (n) : U (n+1)≤U n*Real.exp (G n) := by
    have q := numerator_ratio_step (pos n) (pos (n+1)) (hb n) (step n)
    have realB := (Rat.cast_le (K:=ℝ)).mpr q
    push_cast at realB
    have ld : (b n:ℝ)-(T n:ℝ)⁻¹ ≤ Real.exp (G n) := by
      have e := Real.add_one_le_exp (G n)
      dsimp [G] at *
      linarith
    exact realB.trans (mul_le_mul_of_nonneg_left ld (up n).le)
  have accum (n) : U n ≤ U 0*Real.exp (∑ i ∈ Finset.range n, G i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc U (n+1) ≤ U n*Real.exp (G n) := stepBound n
           _ ≤ (U 0*Real.exp (∑ i ∈ Finset.range n,G i))*Real.exp (G n) :=
             mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
           _ = _ := by rw [Finset.sum_range_succ,Real.exp_add,mul_assoc]
  have growR : Tendsto U atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  apply tendsto_atTop.mpr
  intro z
  filter_upwards [growR.eventually (eventually_ge_atTop (U 0*Real.exp z))] with n hn
  exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (up 0)).mp (hn.trans (accum n)))

lemma positive_everywhere {b : ℕ → ℕ} (_hb : ∀ n, 0<b n) {T : ℕ → ℚ}
    (step : ∀ n, T n=1/(b n:ℚ)+T (n+1)) (pos : ∀ᶠ n in atTop, 0<T n) : ∀ n, 0<T n := by
  have mono : Antitone T := antitone_nat_of_succ_le (fun n => by
    have h := step n
    have p : (0:ℚ)≤1/(b n:ℚ) := by positivity
    linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp pos
  exact fun n => lt_of_lt_of_le (hM (max n M) (le_max_right ..)) (mono (le_max_left ..))

lemma geo_growth (M k : ℕ) : (2^(2^M) : ℕ)*2^k ≤ (2^(2^(M+k)) : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,A_succ,pow_succ,←Nat.mul_assoc ((2^(2^M) : ℕ)),pow_two]
    exact Nat.mul_le_mul ih (A_ge_two _)

lemma tail_series (b : ℕ → ℕ) (hb : ∀ n, 0<b n) (M : ℕ)
    (bound : ∀ n≥M, (2^(2^n) : ℕ)≤2*b n) :
    Summable (fun i : ℕ => 1/(b (i+M):ℝ)) ∧ (∑' i : ℕ, 1/(b (i+M):ℝ)) ≤ 4/((2^(2^M) : ℕ):ℝ) := by
  have each (i) : 1/(b (i+M):ℝ) ≤ (2/((2^(2^M) : ℕ):ℝ))*(1/2)^i := by
    have a : 0<((2^(2^M) : ℕ):ℝ) := by exact_mod_cast (show 0<(2^(2^M) : ℕ) by have := A_ge_two M; omega)
    have bp : 0<(b (i+M):ℝ) := by exact_mod_cast hb _
    have g : (2^(2^M) : ℕ)*2^i ≤ 2*b (i+M) :=
      (geo_growth M i).trans (Nat.add_comm M i ▸ bound (i+M) (by omega))
    have gR : ((2^(2^M) : ℕ):ℝ)*2^i ≤ 2*(b (i+M):ℝ) := by exact_mod_cast g
    rw [one_div_pow,div_mul_div_comm,mul_one,div_le_div_iff₀ bp (by positivity)]
    simpa using gR
  have geo := summable_geometric_two.mul_left (2/((2^(2^M) : ℕ):ℝ))
  have sum := Summable.of_nonneg_of_le (fun i => by positivity) each geo
  refine ⟨sum,?_⟩
  calc _ ≤ ∑' i : ℕ, (2/((2^(2^M) : ℕ):ℝ))*(1/2)^i := sum.tsum_le_tsum each geo
       _ = _ := by rw [tsum_mul_left,tsum_geometric_two]; ring

theorem rational_forces_lcm (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    {r : ℚ} (rational : (r:ℝ)=∑' i : ℕ, 1/(b i:ℝ)) :
    ∀ C : ℕ, ∀ᶠ n in atTop, C*(2^(2^n) : ℕ)≤((Finset.range n).lcm b) := by
  have half := ratio.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  obtain ⟨L,hL⟩ := eventually_atTop.mp half
  have lower (n) (hn : L≤n) : (2^(2^n) : ℕ)≤2*b n := by
    have pos : (0:ℝ)<(2^(2^n) : ℕ) := by exact_mod_cast (show 0<(2^(2^n) : ℕ) by have := A_ge_two n; omega)
    have ratio' : (1/2:ℝ)<(b n:ℝ)/(2^(2^n) : ℕ) := hL n hn
    have h := (lt_div_iff₀ pos).mp ratio'
    exact_mod_cast (show ((2^(2^n) : ℕ):ℝ)≤2*(b n:ℝ) by linarith)
  have sum : Summable (fun i : ℕ => 1/(b i:ℝ)) := (summable_nat_add_iff L).mp (tail_series b hb L lower).1
  apply common_den_escapes b hb ratio r
  filter_upwards [eventually_ge_atTop L] with n hn
  obtain ⟨hs,upper⟩ := tail_series b hb n (fun i hi => lower i (by omega))
  have sp : (0:ℝ)<∑' i : ℕ, 1/(b (i+n):ℝ) := by
    apply hs.tsum_pos (fun _ => by positivity) 0
    have h := hb (0+n)
    positivity
  have eq := sum.sum_add_tsum_nat_add n
  rw [←rational] at eq
  have castP : ((∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ)):ℝ)=∑ i ∈ Finset.range n, 1/(b i:ℝ) := by simp
  constructor
  · apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    linarith
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast at upper ⊢
    linarith

theorem irrational_of_lcm_bound (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (small : ∃ C : ℕ, ∀ L : ℕ, ∃ n≥L, ((Finset.range n).lcm b)≤C*(2^(2^n) : ℕ)) :
    Irrational (∑' i : ℕ, 1/(b i:ℝ)) := by
  rintro ⟨r,hr⟩
  obtain ⟨C,hC⟩ := small
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rational_forces_lcm b hb ratio hr (C+1))
  obtain ⟨n,hn,small⟩ := hC N
  have h := (hN n hn).trans small
  have pos := A_ge_two n
  rw [Nat.add_mul,one_mul] at h
  omega

theorem irrational_if_eventually_below (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (below : ∀ᶠ n in atTop, b n≤(2^(2^n) : ℕ)) : Irrational (∑' i : ℕ, 1/(b i:ℝ)) := by
  rintro ⟨r,hr⟩
  obtain ⟨N,h⟩ := eventually_atTop.mp below
  obtain ⟨n,hn,high⟩ := often_above b hb (rational_forces_lcm b hb ratio hr) N
  exact high.not_ge (h n hn)

lemma signed_denominator_drift (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (growth : ∀ C : ℕ, ∀ᶠ n in atTop, C*(2^(2^n) : ℕ)≤((Finset.range n).lcm b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ((b i:ℝ)/((2^(2^i) : ℕ):ℝ)-1)) atTop atTop := by
  let d (i : ℕ) := (b i:ℝ)/((2^(2^i) : ℕ):ℝ)-1
  let P (n : ℕ) := ∏ i ∈ Finset.range n, (b i:ℝ)
  have ap (n) : 0<((2^(2^n) : ℕ):ℝ) := by exact_mod_cast (show 0<(2^(2^n) : ℕ) by have := A_ge_two n; omega)
  have bound (n) : P n≤((2^(2^n) : ℕ):ℝ)*Real.exp (∑ i∈Finset.range n,d i) := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have mulC : (b n:ℝ)=((2^(2^n) : ℕ):ℝ)*((b n:ℝ)/(2^(2^n) : ℕ)) := by field_simp [(ap n).ne']
      have rate : (b n:ℝ)/((2^(2^n) : ℕ):ℝ)≤Real.exp (d n) := by
        have h := Real.add_one_le_exp (d n)
        dsimp [d] at *
        linarith
      have Aeq : ((2^(2^(n+1)) : ℕ):ℝ)=((2^(2^n) : ℕ):ℝ)^2 := by exact_mod_cast A_succ n
      change (∏ i∈Finset.range (n+1),(b i:ℝ))≤_
      rw [Finset.prod_range_succ]
      calc P n*(b n:ℝ) ≤ (((2^(2^n) : ℕ):ℝ)*Real.exp (∑ i∈Finset.range n,d i))*(b n:ℝ) :=
             mul_le_mul_of_nonneg_right ih (by positivity)
           _ = (((2^(2^n) : ℕ):ℝ)^2*Real.exp (∑ i∈Finset.range n,d i))*((b n:ℝ)/(2^(2^n) : ℕ)) := by
             conv_lhs => rw [mulC]
             ring
           _ ≤ (((2^(2^n) : ℕ):ℝ)^2*Real.exp (∑ i∈Finset.range n,d i))*Real.exp (d n) :=
             mul_le_mul_of_nonneg_left rate (by positivity)
           _ = _ := by rw [Finset.sum_range_succ,Real.exp_add,Aeq,mul_assoc]
  apply tendsto_atTop.mpr
  intro z
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp z)
  filter_upwards [growth C] with n hn
  have l : (C:ℝ)*((2^(2^n) : ℕ):ℝ)≤P n := by
    dsimp [P]
    exact_mod_cast hn.trans (prefix_le_product hb n)
  have right := l.trans (bound n)
  rw [mul_comm (C:ℝ)] at right
  exact Real.exp_le_exp.mp (hC.le.trans ((mul_le_mul_iff_right₀ (ap n)).mp right))

theorem irrational_if_excess_fails (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (slow : ¬Tendsto (fun n => ∑ i ∈ Finset.range n, ((b i:ℝ)/((2^(2^i) : ℕ):ℝ)-1)) atTop atTop) :
    Irrational (∑' i : ℕ, 1/(b i:ℝ)) := by
  rintro ⟨r,hr⟩
  exact slow (signed_denominator_drift b hb (rational_forces_lcm b hb ratio hr))

theorem irrational_with_summable_majorant (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (e : ℕ → ℝ) (he : Summable e) (pos : ∀ i, 0≤e i)
    (upper : ∀ i, (b i:ℝ)/((2^(2^i) : ℕ):ℝ)-1≤e i) : Irrational (∑' i : ℕ, 1/(b i:ℝ)) := by
  apply irrational_if_excess_fails b hb ratio
  intro drift
  obtain ⟨N,hN⟩ := eventually_atTop.mp (drift.eventually (eventually_ge_atTop ((∑' i, e i)+1)))
  have bound : (∑ i∈Finset.range N, ((b i:ℝ)/((2^(2^i) : ℕ):ℝ)-1)) ≤ ∑' i, e i :=
    (Finset.sum_le_sum fun i _ => upper i).trans (he.sum_le_tsum _ (fun i _ => pos i))
  linarith [hN N le_rfl]

theorem irrational_if_bounded_above_error (b : ℕ → ℕ) (hb : ∀ n, 0<b n)
    (ratio : Tendsto (fun n => (b n:ℝ)/((2^(2^n) : ℕ):ℝ)) atTop (𝓝 1))
    (C : ℕ) (up : ∀ n, b n ≤ (2^(2^n) : ℕ)+C) : Irrational (∑' i : ℕ, 1/(b i:ℝ)) := by
  have ap (n) : 0<(2^(2^n) : ℕ) := by have := A_ge_two n; omega
  have sum : Summable (fun i => 1/((2^(2^i) : ℕ):ℝ)) := by
    simpa using (tail_series (fun k : ℕ => 2^(2^k)) ap 0 (fun n _ => by omega)).1
  apply irrational_with_summable_majorant b hb ratio (fun i => (C:ℝ)*(1/((2^(2^i) : ℕ):ℝ)))
    (sum.mul_left _) (fun _ => by positivity)
  intro i
  have ar : 0<((2^(2^i) : ℕ):ℝ) := by exact_mod_cast ap i
  have lu : (b i:ℝ)≤((2^(2^i) : ℕ):ℝ)+(C:ℝ) := by exact_mod_cast up i
  field_simp [ar.ne']
  linarith

end Erdos263Remainders

namespace OMA.R_Erdos263_erdos_263_parts_i_R1_H2_R1
open Erdos263Remainders

/-- (2^(2^rational) : ℕ) orbit whose chosen denominators eventually exceed the inverse remainder plus one. -/
def H1 : Prop := ∀ r : ℚ, 0<r → ∀ s : ℕ,
  let D (t : ℚ) : ℕ := ⌊t⁻¹+3/2⌋₊
  let F (t : ℚ) : ℚ := t-1/(D t:ℚ)
  let x (k : ℕ) := F^[k] r
  let a (k : ℕ) := D (x k)
  let g (k : ℕ) := (a k:ℝ)-1-(x k:ℝ)⁻¹
  (∀ k, 0<x k) → Tendsto (fun k => (x k).num.natAbs) atTop atTop →
  Tendsto g atTop (𝓝 0) → Tendsto (fun k => ∑ i ∈ Finset.range k, g i) atTop atTop →
  (∀ C : ℕ, ∀ᶠ k in atTop, C*(2^(2^(s+k)) : ℕ) ≤ ((Finset.range k).lcm a)) →
  (∀ᶠ k in atTop, 0<g k) → ¬Tendsto (fun k => (a k:ℝ)/((2^(2^(s+k)) : ℕ):ℝ)) atTop (𝓝 1)

/-- (2^(2^rational) : ℕ) orbit whose choices lie on each side of the inverse remainder plus one infinitely often. -/
def H2 : Prop := ∀ r : ℚ, 0<r → ∀ s : ℕ,
  let D (t : ℚ) : ℕ := ⌊t⁻¹+3/2⌋₊
  let F (t : ℚ) : ℚ := t-1/(D t:ℚ)
  let x (k : ℕ) := F^[k] r
  let a (k : ℕ) := D (x k)
  let g (k : ℕ) := (a k:ℝ)-1-(x k:ℝ)⁻¹
  (∀ k, 0<x k) → Tendsto (fun k => (x k).num.natAbs) atTop atTop →
  Tendsto g atTop (𝓝 0) → Tendsto (fun k => ∑ i ∈ Finset.range k, g i) atTop atTop →
  (∀ C : ℕ, ∀ᶠ k in atTop, C*(2^(2^(s+k)) : ℕ) ≤ ((Finset.range k).lcm a)) →
  (∀ K : ℕ, ∃ k≥K, 0<g k) → (∀ K : ℕ, ∃ k≥K, g k<0) →
  ¬Tendsto (fun k => (a k:ℝ)/((2^(2^(s+k)) : ℕ):ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R1.H2 := by
  intro oneSide oscillating b hb sand p q hq
  let r := (p:ℚ)/(q:ℚ)
  let T (n : ℕ) := r-(∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ))
  have step (n) : T n=1/(b n:ℚ)+T (n+1) := by simp only [T,prefix_step]; ring
  have ratio := sand_to_ratio b sand
  by_contra fail
  have window : ∀ᶠ n in atTop, 0<T n ∧ T n≤4/((2^(2^n) : ℕ):ℚ) := by
    obtain ⟨L,hL⟩ := sand 1 (by decide)
    filter_upwards [eventually_ge_atTop L] with n hn
    have lower (m) (hm : n ≤ m) : (2^(2^m) : ℕ) ≤ 2*b m := by simpa using (hL m (by omega)).1
    have nd : ¬(r≤(∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ)) ∨ (∑ i ∈ Finset.range n, (1:ℚ)/(b i:ℚ))+4/((2^(2^n) : ℕ):ℚ)<r) :=
      fun h => fail ⟨n,lower,h⟩
    push Not at nd
    dsimp [T]
    exact ⟨by linarith [nd.1],by linarith [nd.2]⟩
  have pos := positive_everywhere hb step (window.mono fun _ h => h.1)
  have st (n) : (T n:ℝ)=1/(b n:ℝ)+(T (n+1):ℝ) := by
    simpa using congrArg (fun t : ℚ => (t:ℝ)) (step n)
  have wr : ∀ᶠ n in atTop, 0<(T n:ℝ) ∧ (T n:ℝ)≤4/((2^(2^n) : ℕ):ℝ) := by
    filter_upwards [window] with n hw
    exact ⟨by exact_mod_cast hw.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr hw.2⟩
  have lim := inverse_remainder b hb ratio (fun n => (T n:ℝ)) st wr
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (1/2) (by norm_num)
  have near (n) (hn : N≤n) : |(T n:ℝ)⁻¹+1-b n|<1/2 := by simpa [Real.dist_eq] using hN n hn
  have choose (n) (hn : N≤n) := choose_near _ _ (near n hn)
  let D (t : ℚ) : ℕ := ⌊t⁻¹+3/2⌋₊
  let F (t : ℚ) : ℚ := t-1/(D t:ℚ)
  let x (k : ℕ) := F^[k] (T N)
  let a (k : ℕ) := D (x k)
  let g (k : ℕ) := (a k:ℝ)-1-(x k:ℝ)⁻¹
  have xeq (k) : x k=T (N+k) := apply_iterate step N choose k
  have aeq (k) : a k=b (N+k) := by change D (x k)=_; rw [xeq]; exact choose _ (by omega)
  have xPos (k) : 0<x k := xeq k ▸ pos _
  have aPos (k) : 0<a k := aeq k ▸ hb _
  have shifted : Tendsto (fun k : ℕ => N+k) atTop atTop := by
    simpa only [Nat.add_comm N] using (tendsto_add_atTop_nat N)
  have ratioX : Tendsto (fun k => (a k:ℝ)/((2^(2^(N+k)) : ℕ):ℝ)) atTop (𝓝 1) := by
    simpa only [aeq,Function.comp_def] using ratio.comp shifted
  have grow := numerator_escapes b hb ratio T step window
  have growX : Tendsto (fun k => (x k).num.natAbs) atTop atTop := by
    simpa only [xeq,Function.comp_def] using grow.comp shifted
  have stepX (k) : x k=1/(a k:ℚ)+x (k+1) := by
    simpa only [xeq,aeq,Nat.add_assoc] using step (N+k)
  have gapX : Tendsto g atTop (𝓝 0) := by
    have h := lim.neg.comp shifted
    rw [neg_zero] at h
    apply h.congr
    intro k
    change -((T (N+k):ℝ)⁻¹+1-b (N+k)) = g k
    simp only [g,aeq,xeq]
    ring
  have drift := signed_drift a aPos x stepX xPos growX
  have windowX : ∀ᶠ k in atTop, 0<x k ∧ x k≤4/((2^(2^(N+k)) : ℕ):ℚ) := by
    filter_upwards [shifted.eventually window] with k hk
    simpa only [xeq] using hk
  have size := common_den_orbit a aPos (fun k => (2^(2^(N+k)) : ℕ))
    (fun k => by have := A_ge_two (N+k); omega) x stepX growX windowX
  have noZero (k) : g k≠0 := by
    intro zero
    have gr : (T (N+k):ℝ)⁻¹+1=(b (N+k):ℝ) := by
      simp only [g,aeq,xeq] at zero
      linarith
    have eq : (T (N+k))⁻¹+1=(b (N+k):ℚ) := by
      apply Rat.cast_injective (α:=ℝ)
      simpa using gr
    exact no_unit_tail b hb ratio T step (N+k)
      (fun m hm => (near m (by omega)).trans (by norm_num)) (unit_source _ _ (pos _) eq)
  by_cases eventual : ∀ᶠ k in atTop, 0<g k
  · exact oneSide (T N) (pos N) N xPos growX gapX drift size eventual ratioX
  · have positive (K : ℕ) : ∃ k≥K, 0<g k := by
      obtain ⟨k,hk,h⟩ := negative_often a aPos x stepX xPos growX K
      have rr := (Rat.cast_lt (K:=ℝ)).mpr h
      push_cast at rr
      exact ⟨k,hk,by dsimp [g]; linarith⟩
    have negative (K : ℕ) : ∃ k≥K, g k<0 := by
      by_contra! h
      exact eventual (eventually_atTop.mpr ⟨K,fun k hk => lt_of_le_of_ne (h k hk) (noZero k).symm⟩)
    exact oscillating (T N) (pos N) N xPos growX gapX drift size positive negative ratioX

end OMA.R_Erdos263_erdos_263_parts_i_R1_H2_R1
