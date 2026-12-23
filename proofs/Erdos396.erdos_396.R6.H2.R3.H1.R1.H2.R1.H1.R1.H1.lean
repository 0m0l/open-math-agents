import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1
import Mathlib

/-! The limiting density for one large prime divisor.

Use factorial moments of the number of primes above the cutoff.
Removing a prime recursively gives the ordered-product count up to a
uniform error from repeated primes. Partition the primes into power
intervals. Each interval has limiting reciprocal mass. The grid error
comes only from floor rounding and a bounded number of boundary cells.
A Cauchy argument and finite inclusion-exclusion finish the proof. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L458-L787 (via LTS Wiki)
namespace FirstMomentMertens396
open Finset Real ArithmeticFunction

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, vonMangoldt d/(d:ℝ)

private theorem log_sum (n : ℕ) :
    (∑ i ∈ range n, Real.log (i+1:ℕ))= Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul]
    · exact add_comm ..
    · positivity
    · positivity

theorem sum_floor_mangoldt (n : ℕ) :
    (∑ d ∈ Ioc 0 n, vonMangoldt d * (n/d:ℕ))=Real.log n.factorial := by
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ i ∈ range n, if d∣i+1 then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [Nat.card_multiples,nsmul_eq_mul,mul_comm]
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 n, if d∣i+1 then vonMangoldt d else 0 := sum_comm
    _ = ∑ i ∈ range n, Real.log (i+1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter,←vonMangoldt_sum]
      congr 1
      apply Finset.ext
      intro d
      constructor
      · intro hit
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hit).2,by omega⟩
      · intro hit
        have div := (Nat.mem_divisors.mp hit).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos div (by omega),
          (Nat.le_of_dvd (by omega) div).trans (mem_range.mp hi)⟩,div⟩
    _ = _ := log_sum n

private theorem floor_bounds (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  · apply (div_le_iff₀ pos).mpr
    have bound : n≤(n/d+1)*d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]
      omega
    exact_mod_cast bound

private theorem scaled_between (n : ℕ) :
    Real.log n.factorial ≤ n*mangoldtHarmonic n ∧
      n*mangoldtHarmonic n ≤ Real.log n.factorial + Chebyshev.psi n := by
  have rewrite_sum : (n:ℝ)*mangoldtHarmonic n =
      ∑ d ∈ Ioc 0 n, vonMangoldt d*((n:ℝ)/d) := by
    rw [mangoldtHarmonic,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [rewrite_sum,←sum_floor_mangoldt,Chebyshev.psi,Nat.floor_natCast,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).1 vonMangoldt_nonneg
  · apply sum_le_sum
    intro d hd
    have b := mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).2
      (vonMangoldt_nonneg (n:=d))
    simpa [mul_add] using b

/-- The harmonic von Mangoldt sum differs from log n by an absolute constant.
This is the weighted form needed for moving-window Mertens estimates. -/
theorem harmonic_log_bounds (n : ℕ) (hn : 0<n) :
    Real.log n-1 ≤ mangoldtHarmonic n ∧
      mangoldtHarmonic n ≤ Real.log n+(Real.log 4+4) := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have lp : 0≤Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have stir := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have lower : (n:ℝ)*Real.log n-n≤Real.log n.factorial := by linarith
  have upper : Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
    rw [←log_sum]
    calc
      _ ≤ ∑ _i ∈ range n, Real.log n := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hi))
      _ = _ := by simp
  obtain ⟨lo,hi⟩ := scaled_between n
  have psi := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤n by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      (n:ℝ)*(Real.log n-1) = n*Real.log n-n := by ring
      _ ≤ _ := lower.trans lo
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      _ ≤ _ := hi
      _ ≤ (n:ℝ)*Real.log n + (Real.log 4+4)*n := add_le_add upper psi
      _ = (n:ℝ)*(Real.log n+(Real.log 4+4)) := by ring

noncomputable def primeLogWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)

private theorem weighted_split (a b : ℕ) (hab : a≤b) :
    mangoldtHarmonic b - mangoldtHarmonic a =
      primeLogWindow a b + ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime), vonMangoldt n/(n:ℝ) := by
  have split : mangoldtHarmonic a + (∑ d ∈ Ioc a b, vonMangoldt d/(d:ℝ)) =
      mangoldtHarmonic b := by
    rw [mangoldtHarmonic,mangoldtHarmonic,←sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]
  rw [←split,add_sub_cancel_left]
  unfold primeLogWindow
  have prime : (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, vonMangoldt p/(p:ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [prime,sum_filter_add_sum_filter_not]

/-- Weighted Mertens interval estimate using only Chebyshev's elementary
square-root bound for the prime-power remainder. The constant is uniform in
both endpoints while the upper endpoint stays below the square of the lower. -/
theorem prime_log_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 0<a → a≤b → b≤a^2 →
      |primeLogWindow a b-(Real.log b-Real.log a)|≤C := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max 0 c
  have Kpos : 0≤K := le_max_left _ _
  have logpos : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K+Real.log 4+5,by linarith,?_⟩
  intro a b ha hab hsq
  let F := (Ioc a b).filter (fun n => ¬n.Prime)
  let G := (Ioc 0 b).filter (fun n => ¬n.Prime)
  have pos : 0<(a:ℝ) := by exact_mod_cast ha
  have sub : F⊆G := by
    intro n hn
    have h := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioc_subset_Ioc_left (Nat.zero_le _) h.1,h.2⟩
  have hb : Real.sqrt (b:ℝ) ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨pos.le,by exact_mod_cast hsq⟩
  have bound : ∑ n ∈ F, vonMangoldt n/(n:ℝ) ≤ K := by
    calc
      _ ≤ ∑ n ∈ F, vonMangoldt n/(a:ℝ) := by
        apply sum_le_sum
        intro n hn
        have more := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg pos (by exact_mod_cast more.le)
      _ ≤ ∑ n ∈ G, vonMangoldt n/(a:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg vonMangoldt_nonneg pos.le)
      _ = (Chebyshev.psi b-Chebyshev.theta b)/(a:ℝ) := by
        rw [←Finset.sum_div,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ (K*a)/(a:ℝ) := by
        apply (div_le_div_iff_of_pos_right pos).mpr
        calc
          _ ≤ c*Real.sqrt b := hc b
          _ ≤ K*Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hb Kpos
      _ = _ := mul_div_cancel_right₀ _ pos.ne'
  have nonneg : 0≤∑ n ∈ F, vonMangoldt n/(n:ℝ) :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have eq := weighted_split a b hab
  change mangoldtHarmonic b - mangoldtHarmonic a =
    primeLogWindow a b + ∑ n ∈ F, vonMangoldt n/(n:ℝ) at eq
  obtain ⟨loa,hia⟩ := harmonic_log_bounds a ha
  obtain ⟨lob,hib⟩ := harmonic_log_bounds b (ha.trans_le hab)
  rw [abs_le]
  constructor <;> linarith

end FirstMomentMertens396

namespace FirstMomentMertens396
open Finset Real

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem abel_identity (E w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (E (i+1)-E i)*w (i+1)) =
      E n*w n-E 0*w 0+∑ i ∈ range n, E i*(w i-w (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring

private theorem abel_bound (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (e0 : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (positive : ∀ i, 0≤w i)
    (decreases : ∀ i, w (i+1)≤w i) :
    |∑ i ∈ range n, (E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  rw [abel_identity,e0,zero_mul,sub_zero]
  have second : |∑ i ∈ range n, E i*(w i-w (i+1))|≤C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (decreases i))]
        exact mul_le_mul_of_nonneg_right (bounded i (mem_range.mp hi).le) (sub_nonneg.mpr (decreases i))
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n| + |∑ i ∈ range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n + C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg (positive n)]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded n le_rfl) (positive n)) second
    _ = _ := by ring

noncomputable def primeRecipWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, (p:ℝ)⁻¹

private theorem window_step {a x : ℕ} (h : a≤x) (f : ℕ → ℝ) :
    (∑ p ∈ (Ioc a (x+1)).filter Nat.Prime, f p) =
      (∑ p ∈ (Ioc a x).filter Nat.Prime, f p) + if (x+1).Prime then f (x+1) else 0 := by
  have split := Ioc_union_Ioc_eq_Ioc h (Nat.le_succ x)
  rw [←split,filter_union,sum_union, Nat.Ioc_succ_singleton]
  · by_cases prime : (x+1).Prime <;> simp [sum_filter,prime]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem log_step {y z : ℝ} (hy : 0<y) (hz : 0<z) :
    (z-y)*z⁻¹ ≤ Real.log z-Real.log y ∧
      Real.log z-Real.log y ≤ (z-y)*y⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hy)
  have l := Real.one_sub_inv_le_log_of_pos (div_pos hz hy)
  rw [Real.log_div hz.ne' hy.ne'] at h l
  constructor
  · calc
      _ = 1-(z/y)⁻¹ := by field_simp
      _ ≤ _ := l
  · calc
      _ ≤ _ := h
      _ = _ := by field_simp

/-- A discrete Abel estimate on the integer log grid. It converts the
uniformly bounded weighted Mertens error into a reciprocal-prime estimate
with an explicit vanishing factor 1/log a. -/
theorem reciprocal_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
      |primeRecipWindow a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨C,hC,uniform⟩ := prime_log_window_bound
  refine ⟨C+Real.log 2,by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)],?_⟩
  intro a b ha hab hsq
  let n := b-a
  let y (i : ℕ) := Real.log (a+i:ℕ)
  let w (i : ℕ) := (y i)⁻¹
  let E (i : ℕ) := primeLogWindow a (a+i)-(y i-y 0)
  let A (i : ℕ) := primeRecipWindow a (a+i)
  let L (i : ℕ) := Real.log (y i)
  have endpt : a+n=b := by dsimp [n]; omega
  have ypos (i : ℕ) : 0<y i := Real.log_pos (by exact_mod_cast (show 1<a+i by omega))
  have increasing (i : ℕ) : y i≤y (i+1) :=
    Real.log_le_log (by exact_mod_cast (show 0<a+i by omega)) (by exact_mod_cast (show a+i≤a+(i+1) by omega))
  have decreasing (i : ℕ) : w (i+1)≤w i := inv_anti₀ (ypos i) (increasing i)
  have ydiff (i : ℕ) : y (i+1)-y i≤Real.log 2 := by
    have lower : (0:ℝ)<(a+i:ℕ) := by exact_mod_cast (show 0<a+i by omega)
    have cmp : (a+(i+1):ℕ)≤2*(a+i) := by omega
    have bound : ((a+(i+1):ℕ):ℝ)≤2*(a+i:ℕ) := by exact_mod_cast cmp
    have logbound := Real.log_le_log (by positivity) bound
    rw [Real.log_mul (by norm_num) lower.ne'] at logbound
    change Real.log (a+(i+1):ℕ)-Real.log (a+i:ℕ)≤Real.log 2
    linarith
  have Ezero : E 0 = 0 := by simp [E,primeLogWindow]
  have Ebound (i : ℕ) (hi : i≤n) : |E i|≤C := by
    simpa [E,y] using uniform a (a+i) (by omega) (by omega) (by omega)
  have abel := abel_bound E w n C Ezero Ebound (fun i => (inv_pos.mpr (ypos i)).le) decreasing
  have relation (i : ℕ) : A (i+1)-A i =
      (E (i+1)-E i)*w (i+1)+(y (i+1)-y i)*w (i+1) := by
    have w1 := window_step (a:=a) (x:=a+i) (by omega) (fun d => Real.log d/(d:ℝ))
    have w2 := window_step (a:=a) (x:=a+i) (by omega) (fun d => (d:ℝ)⁻¹)
    change primeLogWindow a (a+i+1) = primeLogWindow a (a+i) + _ at w1
    change primeRecipWindow a (a+i+1) = primeRecipWindow a (a+i) + _ at w2
    change primeRecipWindow a (a+i+1)-primeRecipWindow a (a+i) = _
    rw [w2]
    dsimp only [E]
    rw [show a+(i+1)=a+i+1 by omega,w1]
    by_cases prime : (a+i+1).Prime
    · rw [if_pos prime,if_pos prime]
      have nz := (ypos (i+1)).ne'
      change _ = (_+y (i+1)/(_ : ℝ)-_-_)* (y (i+1))⁻¹+_* (y (i+1))⁻¹
      field_simp
      ring
    · rw [if_neg prime,if_neg prime]
      ring
  let W := ∑ i ∈ range n, (y (i+1)-y i)*w (i+1)
  have actual : A n-A 0 = (∑ i ∈ range n, (E (i+1)-E i)*w (i+1))+W := by
    rw [←telescope A n,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => relation i)
  have gap (i : ℕ) : 0≤L (i+1)-L i-(y (i+1)-y i)*w (i+1) ∧
      L (i+1)-L i-(y (i+1)-y i)*w (i+1) ≤ Real.log 2*(w i-w (i+1)) := by
    obtain ⟨lo,hi⟩ := log_step (ypos i) (ypos (i+1))
    change (y (i+1)-y i)*w (i+1) ≤ L (i+1)-L i at lo
    change L (i+1)-L i≤(y (i+1)-y i)*w i at hi
    refine ⟨sub_nonneg.mpr lo,?_⟩
    calc
      _ ≤ (y (i+1)-y i)*(w i-w (i+1)) := by linarith only [hi]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ydiff i) (sub_nonneg.mpr (decreasing i))
  have err0 : 0≤L n-L 0-W := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    exact sum_nonneg (fun i _ => (gap i).1)
  have err1 : L n-L 0-W≤Real.log 2*w 0 := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range n, Real.log 2*(w i-w (i+1)) :=
        sum_le_sum (fun i _ => (gap i).2)
      _ = Real.log 2*(w 0-w n) := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(inv_pos.mpr (ypos n)).le] :
        w 0-w n≤w 0) (Real.log_nonneg (by norm_num))
  have A0 : A 0=0 := by simp [A,primeRecipWindow]
  have wanted : |A n-(L n-L 0)| ≤ (C+Real.log 2)*w 0 := by
    rw [abs_le] at abel ⊢
    rw [A0,sub_zero] at actual
    constructor <;> linarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (inv_pos.mpr (ypos 0)).le]
  simpa only [A,L,w,y,endpt,Nat.add_zero,div_eq_mul_inv] using wanted

end FirstMomentMertens396

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1136-L1195 (via LTS Wiki)
namespace FirstMomentMedium396
open Filter Real FirstMomentMertens396
open scoped Topology

private theorem log_poly_ratio (c j : ℕ) (hc : 0<c) :
    Tendsto (fun r : ℕ => Real.log (c*r^j:ℕ)/Real.log r) atTop (𝓝 (j:ℝ)) := by
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun r : ℕ => Real.log c/Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop loggrow
  apply (show Tendsto (fun r : ℕ => Real.log c/Real.log r+j) atTop (𝓝 (j:ℝ))
    by simpa using small.add (tendsto_const_nhds (x:=(j:ℝ)))).congr'
  filter_upwards [eventually_ge_atTop 2] with r hr
  have rpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have cpos : 0<(c:ℝ) := by exact_mod_cast hc
  have lr : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul cpos.ne' (pow_pos rpos _).ne',Real.log_pow,add_div]
  field_simp

theorem poly_window (c d u v : ℕ) (hc : 0<c) (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (bounds : ∀ᶠ r : ℕ in atTop, c*r^u≤d*r^v ∧ d*r^v≤(c*r^u)^2) :
    Tendsto (fun r : ℕ => primeRecipWindow (c*r^u) (d*r^v)) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
  let A (r : ℕ) := c*r^u
  let B (r : ℕ) := d*r^v
  have a_grow : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (max t 1)] with r hr
    have rr : 0<r := by omega
    calc
      _ ≤ r := by omega
      _ ≤ r^u := by simpa using Nat.pow_le_pow_right rr (show 1≤u by omega)
      _ ≤ A r := Nat.le_mul_of_pos_left _ hc
  have lga := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp a_grow)
  have ratio0 := (log_poly_ratio d v hd).div (log_poly_ratio c u hc)
    (show (u:ℝ)≠0 by exact_mod_cast hu.ne')
  have ratio : Tendsto (fun r : ℕ => Real.log (B r)/Real.log (A r)) atTop (𝓝 ((v:ℝ)/u)) := by
    apply ratio0.congr'
    filter_upwards [eventually_ge_atTop 2] with r hr
    have nz : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
    change (_ / Real.log r)/(_/Real.log r)=_
    field_simp
    rfl
  have val : (v:ℝ)/u≠0 := div_ne_zero (by exact_mod_cast hv.ne') (by exact_mod_cast hu.ne')
  have main : Tendsto (fun r : ℕ => Real.log (Real.log (B r))-Real.log (Real.log (A r))) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
    apply (ratio.log val).congr'
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    change A r≤B r ∧ _ at h
    exact Real.log_div (Real.log_pos (by exact_mod_cast (show 1<B r by omega))).ne'
      (Real.log_pos (by exact_mod_cast (show 1<A r by omega))).ne'
  obtain ⟨C,_,hC⟩ := reciprocal_window_bound
  have small : Tendsto (fun r : ℕ => C/Real.log (A r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lga
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using main.sub small) (by simpa only [add_zero] using main.add small)
  all_goals
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    obtain ⟨lo,hi⟩ := abs_le.mp (hC (A r) (B r) (by omega) h.1 h.2)
    linarith
end FirstMomentMedium396

open Finset Nat Filter
open scoped Classical Topology
noncomputable section
namespace SmoothLimit
def primes (u T : ℕ) : Finset ℕ := (Ioc (nthRoot u T) T).filter Nat.Prime
def hits (u T x : ℕ) : ℕ := ((primes u T).filter (· ∣ x)).card
def moment (u T k X : ℕ) : ℝ := ∑ x ∈ Ioc 0 X, ((hits u T x).descFactorial k : ℝ)
def iter (P : Finset ℕ) : ℕ → ℕ → ℝ
  | 0, X => (X : ℝ)
  | k+1, X => ∑ p ∈ P, iter P k (X / p)
def A (u T k d : ℕ) : ℝ := (d:ℝ) * iter (primes u T) k (T / d) / T
def band (n T i : ℕ) : Finset ℕ :=
  (Ioc (nthRoot n (T^i)) (nthRoot n (T^(i+1)))).filter Nat.Prime
def mass (n T i : ℕ) : ℝ := ∑ p ∈ band n T i, (p:ℝ)⁻¹
def approx (u r T : ℕ) : ℕ → ℕ → ℝ
  | 0,i => if i < u*r then 1 else 0
  | k+1,i => ∑ j ∈ Ico r (u*r), mass (u*r) T j * approx u r T k (i+j)

theorem band_spec {n T i p : ℕ} (hn : 0 < n) (h : p ∈ band n T i) :
    T^i < p^n ∧ p^n ≤ T^(i+1) ∧ 0 < p := by
  obtain ⟨hl, hp⟩ := Finset.mem_filter.mp h
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hl
  exact ⟨(Nat.nthRoot_lt_iff hn.ne').mp h₁, (Nat.le_nthRoot_iff hn.ne').mp h₂, hp.pos⟩

theorem band_sum (u r T : ℕ) (hu : 0 < u) (hr : 0 < r) (ht : 1 ≤ T) (f : ℕ → ℝ) :
    ∑ p ∈ primes u T, f p = ∑ j ∈ Ico r (u*r), ∑ p ∈ band (u*r) T j, f p := by
  let b := fun i : ℕ => nthRoot (u*r) (T^i)
  let H := fun i : ℕ => ∑ p ∈ (Icc 0 (b i)).filter Nat.Prime, f p
  have hn := (Nat.mul_pos hu hr).ne'
  have hb : Monotone b := by
    intro i j hij
    exact (Nat.le_nthRoot_iff hn).mpr
      (le_trans ((Nat.le_nthRoot_iff hn).mp (le_refl (b i)))
        (Nat.pow_le_pow_right ht hij))
  have hs : ∀ i j : ℕ, i ≤ j →
      ∑ p ∈ (Ioc (b i) (b j)).filter Nat.Prime, f p = H j - H i := by
    intro i j hij
    have hdis : Disjoint ((Ioc (b i) (b j)).filter Nat.Prime)
        ((Icc 0 (b i)).filter Nat.Prime) := by
      refine Finset.disjoint_left.mpr fun p hp hq => ?_
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.not_ge
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have heq : ((Ioc (b i) (b j)).filter Nat.Prime ∪
        (Icc 0 (b i)).filter Nat.Prime) = (Icc 0 (b j)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨_, h⟩, hp⟩ | ⟨⟨_, h⟩, hp⟩)
        · exact ⟨⟨Nat.zero_le _, h⟩, hp⟩
        · exact ⟨⟨Nat.zero_le _, le_trans h (hb hij)⟩, hp⟩
      · rintro ⟨⟨_, h⟩, hp⟩
        rcases lt_or_ge (b i) p with hl | hl
        · exact Or.inl ⟨⟨hl, h⟩, hp⟩
        · exact Or.inr ⟨⟨Nat.zero_le _, hl⟩, hp⟩
    apply eq_sub_iff_add_eq.mpr
    dsimp only [H]
    rw [← Finset.sum_union hdis, heq]
  have hleft : b r = nthRoot u T := by
    apply eq_of_forall_le_iff
    intro a
    dsimp only [b]
    rw [Nat.le_nthRoot_iff hn, Nat.le_nthRoot_iff hu.ne', pow_mul]
    exact (Nat.pow_left_strictMono hr.ne').le_iff_le
  have hright : b (u*r) = T := Nat.nthRoot_pow hn T
  have hur : r ≤ u*r := Nat.le_mul_of_pos_left _ hu
  have htot := hs r (u*r) hur
  rw [hleft, hright] at htot
  calc
    ∑ p ∈ primes u T, f p = H (u*r) - H r := htot
    _ = ∑ j ∈ Ico r (u*r), (H (j+1) - H j) := (Finset.sum_Ico_sub H hur).symm
    _ = _ := Finset.sum_congr rfl fun j _ => (hs j (j+1) (Nat.le_succ j)).symm

theorem approx_step (u k r T d i : ℕ) (hu : 0 < u) (hr : 0 < r) (ht : 0 < T)
    (e : ℕ → ℝ) (he : ∀ j ∈ Ico r (u*r), ∀ p ∈ band (u*r) T j,
      |A u T k (d*p) - approx u r T k (i+j)| ≤ e j) :
    |A u T (k+1) d - approx u r T (k+1) i| ≤
      ∑ j ∈ Ico r (u*r), mass (u*r) T j * e j := by
  rw [A, iter, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
    band_sum u r T hu hr ht, approx, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro j hj
  unfold mass
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro p hp
  have hp0 := (band_spec (Nat.mul_pos hu hr) hp).2.2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hterm : (d:ℝ) * iter (primes u T) k (T / d / p) * (T:ℝ)⁻¹ =
      (p:ℝ)⁻¹ * A u T k (d*p) := by
    rw [A, Nat.div_div_eq_div_mul, Nat.cast_mul]
    field_simp
  rw [hterm, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp')]
  exact mul_le_mul_of_nonneg_left (he j hj p hp) (inv_pos.mpr hp').le

open FirstMomentMertens396 FirstMomentMedium396

private theorem density_root_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (nthRoot n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b^n)] with T ht
  exact (le_nthRoot_iff hn.ne').mpr ht

private theorem root_comparison {n T : ℕ} (hn : 0 < n) (hr : 0 < nthRoot n T) (j : ℕ) :
    (nthRoot n T)^j ≤ nthRoot n (T^j) ∧
    nthRoot n (T^j) ≤ 2^j*(nthRoot n T)^j := by
  let r := nthRoot n T
  have high : T ≤ (2*r)^n := by
    exact (lt_pow_nthRoot_add_one hn.ne' T).le.trans
      (Nat.pow_le_pow_left (by dsimp [r]; omega) _)
  have low : r^n ≤ T := (le_nthRoot_iff hn.ne').mp le_rfl
  constructor
  · rw [le_nthRoot_iff hn.ne', ←pow_mul, Nat.mul_comm j n, pow_mul]
    exact Nat.pow_le_pow_left low _
  · apply (Nat.pow_le_pow_iff_left hn.ne').mp
    calc
      _ ≤ T^j := (le_nthRoot_iff hn.ne').mp le_rfl
      _ ≤ ((2*r)^n)^j := Nat.pow_le_pow_left high _
      _ = (2^j*r^j)^n := by rw [←pow_mul, Nat.mul_comm n j, pow_mul, mul_pow]

private theorem window_cover {a b l c d h : ℕ} (ha : l ≤ a) (hb : b ≤ h) (hc : c ≤ d) :
    primeRecipWindow a b ≤ primeRecipWindow l d + primeRecipWindow c h := by
  let U := (Ioc l d).filter Nat.Prime
  let V := (Ioc c h).filter Nat.Prime
  have sub : (Ioc a b).filter Nat.Prime ⊆ U ∪ V := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have pr := (mem_filter.mp hp).2
    by_cases small : p ≤ d
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,small⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pr⟩)
  have incl := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) sub
    (by intros; positivity)
  have eq : (∑ p ∈ U ∪ V, (p:ℝ)⁻¹) + (∑ p ∈ U ∩ V, (p:ℝ)⁻¹) =
      (∑ p ∈ U, (p:ℝ)⁻¹) + (∑ p ∈ V, (p:ℝ)⁻¹) := sum_union_inter
  have nonneg : 0 ≤ ∑ p ∈ U ∩ V, (p:ℝ)⁻¹ := sum_nonneg (by intros; positivity)
  exact incl.trans ((le_add_of_nonneg_right nonneg).trans_eq eq)

private theorem edge_limit (i : ℕ) (hi : 0 < i) :
    Tendsto (fun r : ℕ => primeRecipWindow (r^i) (2^i*r^i)) atTop (𝓝 0) := by
  have lim := poly_window 1 (2^i) i i (by decide) (by positivity) hi hi (by
    filter_upwards [eventually_ge_atTop 2] with r hr
    simp only [one_mul, sq]
    exact ⟨Nat.le_mul_of_pos_left _ (by positivity), Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left hr i)⟩)
  simpa only [one_mul, div_self (by exact_mod_cast hi.ne' : (i:ℝ) ≠ 0), Real.log_one] using lim

/-- The two rounding errors are contained in fixed-ratio intervals.
Their reciprocal prime masses tend to zero. -/
theorem mass_limit (n i : ℕ) (hn : 0 < n) (hi : 0 < i) :
    Tendsto (fun T => mass n T i) atTop (𝓝 (Real.log (((i:ℝ)+1)/i))) := by
  have main := poly_window 1 1 i (i+1) (by decide) (by decide) hi (by omega) (by
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp only [one_mul,←pow_mul]
    exact ⟨Nat.pow_le_pow_right hr (by omega), Nat.pow_le_pow_right hr (by omega)⟩)
  simp only [one_mul, Nat.cast_add, Nat.cast_one] at main
  have growth := density_root_limit n hn
  have lower := (main.sub (edge_limit i hi)).comp growth
  have upper := (main.add (edge_limit (i+1) (by omega))).comp growth
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [growth.eventually (eventually_ge_atTop 1)] with T hr
    rw [Function.comp_apply, sub_le_iff_le_add, add_comm (mass n T i)]
    exact window_cover le_rfl (root_comparison hn hr (i+1)).1 (root_comparison hn hr i).2
  · filter_upwards [growth.eventually (eventually_ge_atTop 1)] with T hr
    exact window_cover (root_comparison hn hr i).1 (root_comparison hn hr (i+1)).2 le_rfl

theorem mass_bound (n i : ℕ) (hn : 0 < n) (hi : 0 < i) :
    ∀ᶠ T in atTop, mass n T i ≤ 2/(i:ℝ) := by
  have pos : (0:ℝ) < i := by exact_mod_cast hi
  have h : Real.log (((i:ℝ)+1)/i) < 2/(i:ℝ) := by
    refine lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by positivity)) ?_
    field_simp
    linarith
  exact ((mass_limit n i hn hi).eventually (gt_mem_nhds h)).mono fun _ h' => le_of_lt h'

theorem primeBound (u : ℕ) (hu : 0 < u) :
    ∀ᶠ T in atTop, (∑ p ∈ primes u T, (p:ℝ)⁻¹) ≤ 2*u := by
  have every : ∀ᶠ T in atTop, ∀ i ∈ Ico 1 u, mass u T i ≤ 2/(i:ℝ) := by
    exact (eventually_all_finset _).mpr fun i hi => mass_bound u i hu (mem_Ico.mp hi).1
  filter_upwards [every,eventually_ge_atTop 1] with T ht hT
  rw [band_sum u 1 T hu (by decide) hT, Nat.mul_one]
  calc
    _ ≤ ∑ _i ∈ Ico 1 u, (2:ℝ) := by
      apply sum_le_sum
      intro i hi
      have h : (1:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      exact (ht i hi).trans (div_le_self (by norm_num) h)
    _ = 2*((u-1:ℕ):ℝ) := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]
    _ ≤ 2*u := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le u 1) (by norm_num)

-- Far from the last band the floor error is at most 1/r. A bounded
-- band of indices at the edge uses the trivial bound instead.
theorem edge (n r T i L d j p : ℕ) (hn : 0<n) (hr : 0<r) (ht : 0<T)
    (hT : r^n ≤ T) (hd : 0<d) (lo : T^i ≤ d^n) (hi : d^n ≤ T^(i+L))
    (hp : p ∈ band n T j) :
    |((d*p:ℕ):ℝ)*((T/(d*p):ℕ):ℝ)/T - (if i+j < n then 1 else 0)| ≤
      1/(r:ℝ) + (if j ∈ Ico (n-(i+L+2)) (n-i) then 1 else 0) := by
  obtain ⟨hl, hh, hp0⟩ := band_spec hn hp
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hd' : 0 < d*p := Nat.mul_pos hd hp0
  by_cases hlt : i+j < n
  · have hb : ((d*p:ℕ):ℝ) * ((T/(d*p):ℕ):ℝ) / T ≤ 1 := by
      rw [div_le_iff₀ ht', one_mul]
      exact_mod_cast Nat.mul_div_le T (d*p)
    rw [if_pos hlt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb)]
    by_cases hmem : j ∈ Ico (n-(i+L+2)) (n-i)
    · rw [if_pos hmem]
      exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg hmem, add_zero]
    have hidx : (i+L)+(j+1)+1 ≤ n := by
      rw [mem_Ico] at hmem
      omega
    have hsize : d*p*r ≤ T := by
      apply (Nat.pow_left_strictMono hn.ne').le_iff_le.mp
      rw [mul_pow, mul_pow]
      calc d^n * p^n * r^n ≤ T^(i+L) * T^(j+1) * T :=
              Nat.mul_le_mul (Nat.mul_le_mul hi hh) hT
        _ = T^((i+L)+(j+1)+1) := by rw [pow_succ T ((i+L)+(j+1)), pow_add T (i+L) (j+1)]
        _ ≤ T^n := Nat.pow_le_pow_right ht hidx
    have hrem : (T : ℝ) - ((d*p:ℕ):ℝ) * ((T/(d*p):ℕ):ℝ) ≤ ((d*p:ℕ):ℝ) := by
      rw [sub_le_iff_le_add']
      have h := Nat.div_add_mod T (d*p)
      have hm := Nat.mod_lt T hd'
      exact_mod_cast (show T ≤ d*p * (T/(d*p)) + d*p by omega)
    nth_rw 1 [← div_self ht'.ne']
    rw [← sub_div]
    apply (div_le_div_of_nonneg_right hrem ht'.le).trans
    rw [div_le_div_iff₀ ht' hr', one_mul]
    exact_mod_cast hsize
  · have hsize : T < d*p := by
      apply (Nat.pow_lt_pow_iff_left hn.ne').mp
      rw [mul_pow]
      calc T^n ≤ T^(i+j) := Nat.pow_le_pow_right ht (le_of_not_gt hlt)
        _ = T^i * T^j := pow_add _ _ _
        _ < T^i * p^n := (Nat.mul_lt_mul_left (pow_pos ht _)).mpr hl
        _ ≤ d^n * p^n := Nat.mul_le_mul_right _ lo
    rw [if_neg hlt, Nat.div_eq_of_lt hsize, Nat.cast_zero, mul_zero,
      zero_div, sub_zero, abs_zero]
    split <;> positivity

/-- The extra boundary contribution meets at most L + 2 bands. -/
theorem edge_sum (u r T i L : ℕ) (hu : 0 < u) (hr : 0 < r)
    (hb : ∀ j ∈ Ico r (u*r), mass (u*r) T j ≤ 2/(r:ℝ)) :
    (∑ j ∈ Ico r (u*r), mass (u*r) T j *
      (1/(r:ℝ) + (if j ∈ Ico (u*r-(i+L+2)) (u*r-i) then 1 else 0))) ≤
      (2*(u:ℝ)+2*(L+2))/r := by
  let S := Ico r (u*r)
  let B := Ico (u*r-(i+L+2)) (u*r-i)
  have hS : (S.card : ℝ) ≤ (u:ℝ) * r := by
    dsimp [S]
    rw [Nat.card_Ico, Nat.cast_sub (Nat.le_mul_of_pos_left _ hu), Nat.cast_mul]
    exact sub_le_self _ (by positivity)
  have hB : ((S.filter (· ∈ B)).card : ℝ) ≤ (L:ℝ) + 2 := by
    have hsub : S.filter (· ∈ B) ⊆ B := fun j hj => (mem_filter.mp hj).2
    have hcard : B.card ≤ L + 2 := by
      dsimp [B]
      rw [Nat.card_Ico]
      omega
    exact_mod_cast (card_le_card hsub).trans hcard
  calc
    _ ≤ ∑ j ∈ S, 2/(r:ℝ) * (1/(r:ℝ) + (if j ∈ B then 1 else 0)) := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hb j hj) ?_
      split_ifs <;> positivity
    _ = 2/(r:ℝ) * ((S.card:ℝ) * (1/r) + ((S.filter (· ∈ B)).card : ℝ)) := by
      rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
    _ ≤ 2/(r:ℝ) * ((u:ℝ) * r * (1/r) + (L+2)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hS (by positivity)) hB) (by positivity)
    _ = _ := by
      field_simp

-- The error is uniform over all product positions i in the logarithmic grid.
-- L is the number of grid cells by which the partial product can have drifted.
private theorem grid_bound (u k L : ℕ) (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 0 < r → ∀ᶠ T in atTop,
      ∀ i d : ℕ, 0 < d → T^i ≤ d^(u*r) → d^(u*r) ≤ T^(i+L) →
      |A u T (k+1) d - approx u r T (k+1) i| ≤ C / r := by
  induction k generalizing L with
  | zero =>
    refine ⟨2*(u:ℝ)+2*(L+2), by positivity, ?_⟩
    intro r hr
    have hn := Nat.mul_pos hu hr
    have hh : ∀ᶠ T in atTop, ∀ j ∈ Ico r (u*r), mass (u*r) T j ≤ 2/(j:ℝ) :=
      (eventually_all_finset _).mpr fun j hj => mass_bound _ _ hn (hr.trans_le (mem_Ico.mp hj).1)
    filter_upwards [hh,eventually_ge_atTop (r^(u*r)),eventually_ge_atTop 1] with T hm hT ht
    intro i d hd lo hi
    have hb : ∀ j ∈ Ico r (u*r), mass (u*r) T j ≤ 2/(r:ℝ) := by
      intro j hj
      exact (hm j hj).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast (mem_Ico.mp hj).1))
    refine le_trans (approx_step u 0 r T d i hu hr ht _ ?_) (edge_sum u r T i L hu hr hb)
    intro j hj p hp
    simpa only [A,iter,approx] using edge (u*r) r T i L d j p hn hr ht hT hd lo hi hp
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih (L+1)
    refine ⟨2*(u:ℝ)*C, by positivity, ?_⟩
    intro r hr
    filter_upwards [h r hr,primeBound u hu,eventually_ge_atTop 1] with T hs hb ht
    intro i d hd lo hi
    have hh : ∑ j ∈ Ico r (u*r), mass (u*r) T j ≤ 2*u := by
      rw [band_sum u r T hu hr ht] at hb
      exact hb
    refine le_trans (approx_step u (k+1) r T d i hu hr ht (fun _ => C/r) ?_) ?_
    · intro j hj p hp
      obtain ⟨hl,hh',hp'⟩ := band_spec (Nat.mul_pos hu hr) hp
      apply hs (i+j) (d*p) (by positivity)
      · rw [mul_pow, pow_add]
        exact Nat.mul_le_mul lo hl.le
      · rw [mul_pow, show i+j+(L+1)=i+L+(j+1) by omega, pow_add]
        exact Nat.mul_le_mul hi hh'
    · rw [← sum_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem approx_close (u k : ℕ) (hu : 0<u) :
    ∃ C : ℝ, ∀ r : ℕ, 0<r → ∀ᶠ T in atTop, |A u T k 1 - approx u r T k 0| ≤ C / r := by
  cases k with
  | zero =>
    refine ⟨0,fun r hr => ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T ht
    have t : (T:ℝ) ≠ 0 := by positivity
    simp [A,iter,approx,Nat.mul_pos hu hr,t]
  | succ k =>
    obtain ⟨C,_,h⟩ := grid_bound u k 0 hu
    exact ⟨C,fun r hr => (h r hr).mono fun T ht => ht 0 1 one_pos (by simp) (by simp)⟩

/-- Each fixed grid has a limit, by finite sums and products of the band masses. -/
private theorem fixed_grid_limit (u r k i : ℕ) (hu : 0 < u) (hr : 0 < r) :
    ∃ b : ℝ, Tendsto (fun T => approx u r T k i) atTop (𝓝 b) := by
  induction k generalizing i with
  | zero =>
    simp only [approx]
    exact ⟨_, tendsto_const_nhds⟩
  | succ k ih =>
    choose b hb using ih
    refine ⟨∑ j ∈ Ico r (u*r), Real.log (((j : ℝ) + 1) / j) * b (i+j), ?_⟩
    simp only [approx]
    refine tendsto_finsetSum _ fun j hj => ?_
    exact (mass_limit _ _ (Nat.mul_pos hu hr) (hr.trans_le (mem_Ico.mp hj).1)).mul (hb (i+j))

/-- A sufficiently fine fixed grid confines a whole tail to a ball of radius ε/2. -/
theorem iter_limit (u k : ℕ) (hu : 0 < u) :
    ∃ b : ℝ, Tendsto (fun T => A u T k 1) atTop (𝓝 b) := by
  obtain ⟨C, hC⟩ := approx_close u k hu
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨r, hr, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hδ))).exists
  obtain ⟨b, hb⟩ := fixed_grid_limit u r k 0 hu hr
  have htail : ∀ᶠ T in atTop, dist (A u T k 1) b < ε / 2 := by
    filter_upwards [hC r hr, Metric.tendsto_nhds.mp hb _ hδ] with T hT hB
    refine (dist_triangle _ (approx u r T k 0) _).trans_lt ?_
    rw [Real.dist_eq]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  refine ⟨N, fun m hm n hn => (dist_triangle _ b _).trans_lt ?_⟩
  rw [dist_comm b]
  linarith [hN m hm, hN n hn]

-- Even u distinct primes above the u-th root have product greater than T.
theorem hits_le (u T x : ℕ) (hu : 0 < u) (h : x ∈ Ioc 0 T) : hits u T x ≤ u := by
  obtain ⟨hx, hxT⟩ := mem_Ioc.mp h
  let S := (primes u T).filter (· ∣ x)
  have hsub : S ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨hp', hpx⟩ := mem_filter.mp hp
    exact mem_primeFactors.mpr ⟨(mem_filter.mp hp').2, hpx, hx.ne'⟩
  have hdvd : (∏ p ∈ S, p) ∣ x :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (prod_primeFactors_dvd x)
  have hbound : (nthRoot u T + 1)^S.card ≤ T := by
    calc (nthRoot u T + 1)^S.card = ∏ _ ∈ S, (nthRoot u T + 1) := (prod_const _).symm
      _ ≤ ∏ p ∈ S, p := by
        apply prod_le_prod (by intros; omega)
        intro p hp
        exact (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      _ ≤ x := Nat.le_of_dvd hx hdvd
      _ ≤ T := hxT
  by_contra! hgt
  have hpow : (nthRoot u T + 1)^u ≤ (nthRoot u T + 1)^S.card :=
    Nat.pow_le_pow_right (by omega) hgt.le
  exact (Nat.lt_pow_nthRoot_add_one hu.ne' T).not_ge (hpow.trans hbound)

private def signWeight (k : ℕ) : ℝ := (-1 : ℝ)^k / ((k+1).factorial : ℝ)

private theorem chooseIndicator {u n : ℕ} (hn : n ≤ u) :
    (if 0 < n then (1:ℝ) else 0) =
      ∑ k ∈ range u, signWeight k * (n.descFactorial (k+1) : ℝ) := by
  have hsum : (∑ k ∈ range (u+1), (-1:ℝ)^k * (n.choose k : ℝ)) = (0:ℝ)^n := by
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hn)]
    have hz : (∑ k ∈ Ico (n+1) (u+1), (-1:ℝ)^k * (n.choose k : ℝ)) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [choose_eq_zero_of_lt (mem_Ico.mp hk).1, cast_zero, mul_zero]
    rw [hz, add_zero]
    simpa only [one_pow, mul_one, neg_add_cancel] using (add_pow (-1:ℝ) 1 n).symm
  have hconvert : (∑ k ∈ range u, signWeight k * (n.descFactorial (k+1) : ℝ)) =
      -∑ k ∈ range u, (-1:ℝ)^(k+1) * (n.choose (k+1) : ℝ) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    have hf : ((k+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [signWeight, descFactorial_eq_factorial_mul_choose, cast_mul, pow_succ]
    field_simp
  rw [hconvert]
  rw [sum_range_succ'] at hsum
  simp only [pow_zero, choose_zero_right, cast_one, one_mul] at hsum
  by_cases hn' : 0 < n
  · rw [if_pos hn']
    rw [zero_pow hn'.ne'] at hsum
    linarith only [hsum]
  · have hn0 : n = 0 := by omega
    simp [hn0] at hsum ⊢

private theorem hit_pos {u T x : ℕ} (hu : 0 < u) (h : x ∈ Ioc 0 T) :
    (∃ p : ℕ, p.Prime ∧ p ∣ x ∧ T < p^u) ↔ 0 < hits u T x := by
  rw [hits, card_pos]
  constructor
  · rintro ⟨p, hp, hd, hgt⟩
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp h
    exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(nthRoot_lt_iff hu.ne').mpr hgt, (Nat.le_of_dvd hpos hd).trans hle⟩, hp⟩, hd⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hd, hpx⟩ := mem_filter.mp hp
    obtain ⟨hh, hpp⟩ := mem_filter.mp hd
    exact ⟨p, hpp, hpx, (nthRoot_lt_iff hu.ne').mp (mem_Ioc.mp hh).1⟩

private theorem badMomentSum (u T : ℕ) (hu : 0 < u) :
    (((range T).filter fun t => ∃ p : ℕ, p.Prime ∧ p ∣ t+1 ∧ T < p^u).card : ℝ) =
    ∑ k ∈ range u, signWeight k * moment u T (k+1) T := by
  rw [card_filter, Nat.cast_sum]
  simp only [moment, mul_sum]
  rw [sum_comm (s := range u)]
  refine sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_Ioc.mpr ⟨Nat.succ_pos _, mem_range.mp ht⟩
  · intro t _ s _ he
    exact Nat.add_right_cancel he
  · intro x hx
    obtain ⟨hx0, hxT⟩ := mem_Ioc.mp hx
    exact ⟨x-1, mem_range.mpr (by omega), by omega⟩
  · intro t ht
    have h : t+1 ∈ Ioc 0 T := mem_Ioc.mpr ⟨Nat.succ_pos _, mem_range.mp ht⟩
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← chooseIndicator (hits_le u T (t+1) hu h)]
    simp only [hit_pos hu h]

theorem finish (hlim : ∀ u k : ℕ, 0 < u →
    ∃ b : ℝ, Tendsto (fun T => moment u T k T / T) atTop (𝓝 b)) :
    ∀ u : ℕ, 0 < u → ∃ b : ℝ,
      Tendsto (fun T : ℕ => (((range T).filter fun t =>
        ∃ p : ℕ, p.Prime ∧ p ∣ t+1 ∧ T < p^u).card : ℝ) / T) atTop (𝓝 b) := by
  intro u hu
  choose b hb using fun k => hlim u k hu
  refine ⟨∑ k ∈ range u, signWeight k * b (k+1), ?_⟩
  have hl := tendsto_finsetSum (range u) (fun k _ => (hb (k+1)).const_mul (signWeight k))
  apply hl.congr'
  filter_upwards with T
  rw [badMomentSum u T hu, sum_div]
  simp only [mul_div_assoc]

/-- Reindex positive multiples by their cofactors. -/
private lemma multiple_sum (X p : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ x ∈ Ioc 0 X, if p ∣ x then f x else 0) = ∑ y ∈ Ioc 0 (X/p), f (p*y) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun y _ => p*y)
  · intro y hy
    obtain ⟨hy0,hyx⟩ := mem_Ioc.mp hy
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hy0,
      (Nat.mul_comm p y).trans_le ((Nat.le_div_iff_mul_le hp).mp hyx)⟩,dvd_mul_right _ _⟩
  · intro a ha b hb he
    exact Nat.mul_left_cancel hp he
  · intro x hx
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    obtain ⟨hx0,hxX⟩ := mem_Ioc.mp h
    obtain ⟨y,rfl⟩ := hd
    refine ⟨y,mem_Ioc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp).mpr ?_⟩,rfl⟩
    · exact Nat.pos_of_mul_pos_left hx0
    · rwa [Nat.mul_comm]
  · intro y hy
    rfl

private lemma moment_expand (u T k X : ℕ) :
    moment u T (k+1) X =
      ∑ p ∈ primes u T, ∑ y ∈ Ioc 0 (X/p), ((hits u T (p*y)-1).descFactorial k : ℝ) := by
  let F (x : ℕ) : ℝ := ((hits u T x - 1).descFactorial k : ℝ)
  have he (x : ℕ) : ((hits u T x).descFactorial (k+1) : ℝ) =
      ∑ p ∈ primes u T, if p ∣ x then F x else 0 := by
    have hr (m : ℕ) : m.descFactorial (k+1) = m * (m-1).descFactorial k := by
      cases m with
      | zero => simp [Nat.descFactorial_succ]
      | succ m => exact Nat.succ_descFactorial_succ m k
    rw [← sum_filter, sum_const, nsmul_eq_mul, hr, Nat.cast_mul]
    rfl
  unfold moment
  rw [sum_congr rfl (fun x _ => he x), sum_comm]
  apply sum_congr rfl
  intro p hp
  exact multiple_sum X p (mem_filter.mp hp).2.pos F

private lemma hits_new {u T p y : ℕ} (hp : p ∈ primes u T) (hy : ¬ p ∣ y) :
    hits u T (p*y) = hits u T y + 1 := by
  have he : ((primes u T).filter (· ∣ p*y)) = insert p ((primes u T).filter (· ∣ y)) := by
    ext q
    simp only [mem_filter, mem_insert]
    by_cases hq : q ∈ primes u T
    · have hq' := (mem_filter.mp hq).2
      rw [hq'.dvd_mul, Nat.prime_dvd_prime_iff_eq hq' (mem_filter.mp hp).2]
      simp only [hq, true_and]
    · have hne : q ≠ p := fun h => hq (h.symm ▸ hp)
      simp [hq,hne]
  unfold hits
  rw [he,card_insert_of_notMem (by simp [hy])]

private lemma moment_error {u T p X : ℕ} (k : ℕ) (hu : 0 < u) (hx : X ≤ T)
    (hp : p ∈ primes u T) :
    |(∑ y ∈ Ioc 0 (X/p), ((hits u T (p*y)-1).descFactorial k : ℝ)) -
      moment u T k (X/p)| ≤ (u:ℝ)^k * ((X / (p*p) : ℕ):ℝ) := by
  have hp0 := (mem_filter.mp hp).2.pos
  unfold moment
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ Ioc 0 (X/p), if p ∣ y then (u:ℝ)^k else 0 := by
      apply sum_le_sum
      intro y hy
      by_cases hd : p ∣ y
      · rw [if_pos hd, abs_sub_le_iff]
        obtain ⟨hy0,hyx⟩ := mem_Ioc.mp hy
        have h1 := hits_le u T y hu (mem_Ioc.mpr
          ⟨hy0,hyx.trans ((Nat.div_le_self _ _).trans hx)⟩)
        have h2 := hits_le u T (p*y) hu (mem_Ioc.mpr ⟨Nat.mul_pos hp0 hy0,
          (Nat.mul_comm p y).trans_le (((Nat.le_div_iff_mul_le hp0).mp hyx).trans hx)⟩)
        have bound (m : ℕ) (hm : m ≤ u) : (m.descFactorial k : ℝ) ≤ (u:ℝ)^k := by
          exact_mod_cast (Nat.descFactorial_le_pow m k).trans (Nat.pow_le_pow_left hm k)
        exact ⟨(sub_le_self _ (by positivity)).trans (bound _ (by omega)),
          (sub_le_self _ (by positivity)).trans (bound _ h1)⟩
      · rw [if_neg hd, hits_new hp hd, Nat.add_sub_cancel, sub_self, abs_zero]
    _ = _ := by
      rw [multiple_sum (X/p) p hp0 (fun _ => (u:ℝ)^k),sum_const,nsmul_eq_mul,
        Nat.card_Ioc,Nat.sub_zero,Nat.div_div_eq_div_mul,mul_comm]

/-- Distinguish one of the selected primes. The cofactor has one fewer hit
unless the distinguished prime divides the original integer twice. -/
theorem moment_step (u T k X : ℕ) (hu : 0 < u) (hx : X ≤ T) :
    |moment u T (k+1) X - ∑ p ∈ primes u T, moment u T k (X / p)| ≤
      (u:ℝ)^k * ∑ p ∈ primes u T, ((X / (p*p) : ℕ):ℝ) := by
  rw [moment_expand, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ hp => moment_error k hu hx hp))

/-- The extra factor from a repeated prime is at most the reciprocal of the cutoff. -/
private theorem repeated_bound {X p R : ℕ} (hR : 0 < R) (hp : R < p) :
    ((X / (p*p) : ℕ):ℝ) ≤ (R:ℝ)⁻¹ * X * (p:ℝ)⁻¹ := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hR.trans hp
  have hr0 : 0 < (R:ℝ) := by exact_mod_cast hR
  rw [← div_eq_mul_inv, mul_comm (R:ℝ)⁻¹, ← div_eq_mul_inv]
  apply (le_div_iff₀ hp0).mpr
  apply (le_div_iff₀ hr0).mpr
  norm_cast
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p hp.le)).trans
    (Nat.div_mul_le_self X (p*p))

/-- Uniform in the length X of the count. Replacing the distinct-prime
moments with iterated floor sums costs O(X / floor(T^(1/u))). -/
private theorem iteration_error (u k : ℕ) (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 0 < nthRoot u T →
      (∑ p ∈ primes u T, (p:ℝ)⁻¹) ≤ 2*u →
      ∀ X ≤ T, |moment u T k X - iter (primes u T) k X| ≤ C * (nthRoot u T : ℝ)⁻¹ * X := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro T _ _ X _
    simp [moment,iter]
  | succ k ih =>
    obtain ⟨C,hC,ih⟩ := ih
    refine ⟨((u:ℝ)^k + C) * (2*u), by positivity, ?_⟩
    intro T hR hmass X hx
    let P := primes u T
    let L : ℝ := (nthRoot u T : ℝ)⁻¹
    have hl : 0 ≤ L := by dsimp [L]; positivity
    have repeated : (∑ p ∈ P, ((X / (p*p) : ℕ):ℝ)) ≤ L * X * (2*u) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hmass (show 0 ≤ L * X by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      exact repeated_bound hR (mem_Ioc.mp (mem_filter.mp hp).1).1
    have err : |(∑ p ∈ P, moment u T k (X/p)) - ∑ p ∈ P, iter P k (X/p)| ≤
        C * L * X * (2*u) := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left hmass (show 0 ≤ C * L * X by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      apply (ih T hR hmass (X/p) ((Nat.div_le_self _ _).trans hx)).trans
      rw [mul_assoc (C*L), ← div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (le_div_iff₀ (by exact_mod_cast (mem_filter.mp hp).2.pos : 0 < (p:ℝ))).mpr
      exact_mod_cast Nat.div_mul_le_self X p
    rw [iter]
    apply (abs_sub_le _ (∑ p ∈ P, moment u T k (X/p)) _).trans
    have e := (moment_step u T k X hu hx).trans
      (mul_le_mul_of_nonneg_left repeated (by positivity))
    apply (add_le_add e err).trans
    change (u:ℝ)^k * (L * X * (2*u)) + C * L * X * (2*u) ≤
      ((u:ℝ)^k + C) * (2*u) * L * X
    exact le_of_eq (by ring)

theorem transfer (u k : ℕ) (hu : 0 < u)
    (hlim : ∃ b : ℝ, Tendsto (fun T => A u T k 1) atTop (𝓝 b)) :
    ∃ b : ℝ, Tendsto (fun T => moment u T k T / T) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := hlim
  obtain ⟨C,_,hC⟩ := iteration_error u k hu
  have grow : Tendsto (fun T => nthRoot u T) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (N^u)] with T ht
    exact (Nat.le_nthRoot_iff hu.ne').mpr ht
  have small : Tendsto (fun T => C * (nthRoot u T : ℝ)⁻¹) atTop (𝓝 0) := by
    have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).comp grow
    simpa only [mul_zero, Pi.inv_apply, Function.comp_apply] using hg.inv_tendsto_atTop.const_mul C
  have close : ∀ᶠ T : ℕ in atTop,
      |moment u T k T / T - A u T k 1| ≤ C * (nthRoot u T : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, grow.eventually (eventually_ge_atTop 1),
      primeBound u hu] with T ht hr hp
    have ht' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T from ht)
    simp only [A, Nat.cast_one, one_mul, Nat.div_one, ← sub_div, abs_div, abs_of_pos ht']
    exact (div_le_iff₀ ht').mpr (hC T hr hp T le_rfl)
  refine ⟨b, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hb.sub small)
    (by simpa only [add_zero] using hb.add small) ?_ ?_⟩
  all_goals
    filter_upwards [close] with T h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    linarith

end SmoothLimit
end

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1.H1 :=
  SmoothLimit.finish (fun u k hu =>
    SmoothLimit.transfer u k hu (SmoothLimit.iter_limit u k hu))
