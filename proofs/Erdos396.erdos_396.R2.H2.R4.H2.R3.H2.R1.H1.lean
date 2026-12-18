import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1
import Mathlib

/-! A uniform one-shift density bound by two large prime factors.

Choose distinct primes p and r from disjoint power intervals just below
the square root of T. In n = p*r*c, the cofactor c can be moved by
multiples of the progression modulus M. The phase p*c mod r moves
slowly while r*c mod p moves faster, except for a negligible set of
pairs. Boundedly many choices of translation force both units digits
into the upper half, so both primes divide the required binomials.

The chosen pair is unique for each n, and by reciprocal prime estimates
these pairs supply a positive proportion of the progression. All other
prime divisors of n divide c. Since c^1024 ≤ T, elementary digit counts
suffice to remove failures among the remaining primes. -/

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

open Finset
namespace PairSieve
open Filter FirstMomentMertens396 FirstMomentMedium396
open scoped Topology Classical

private theorem scale_aux (d Z : ℕ) (hd : 0 < d) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ z ≥ Z, z^d ≤ T ∧ T ≤ z^(d+1) := by
  let L := max (max Z 1) (2^d)
  refine ⟨L^d, fun T hT => ?_⟩
  have ex : ∃ n : ℕ, T < n^d :=
    ⟨T+1, lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.le_self_pow hd.ne' _)⟩
  let n := Nat.find ex
  have high : T < n^d := Nat.find_spec ex
  have lt : L < n := (Nat.pow_lt_pow_iff_left hd.ne').mp (hT.trans_lt high)
  have lz : L ≤ n-1 := by omega
  let z := n-1
  have hpos : 1 ≤ z := (le_max_right Z 1).trans ((le_max_left _ _).trans lz)
  have hz : Z ≤ z := (le_max_left Z 1).trans ((le_max_left _ _).trans lz)
  have hc : 2^d ≤ z := (le_max_right _ _).trans lz
  have hn : n ≤ 2*z := by dsimp [z]; omega
  have low : z^d ≤ T := le_of_not_gt (Nat.find_min ex (show z < n by dsimp [z]; omega))
  refine ⟨z,hz,low,?_⟩
  calc
    T ≤ n^d := high.le
    _ ≤ (2*z)^d := Nat.pow_le_pow_left hn _
    _ = z^d*2^d := by rw [mul_pow,mul_comm]
    _ ≤ z^d*z := Nat.mul_le_mul_left _ hc
    _ = z^(d+1) := by rw [pow_succ]

theorem scale (Z : ℕ) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ z ≥ Z, z^16384 ≤ T ∧ T ≤ z^16385 :=
  scale_aux 16384 Z (by decide)

private theorem band_limit (a : ℕ) (ha : 0 < a) (ha' : a < 9000) :
    ∀ᶠ z : ℕ in atTop,
      (1:ℝ)/10000 ≤ ∑ p ∈ (Ioc (z^a) (z^(a+1))).filter Nat.Prime, (1:ℝ)/p := by
  have lg : (1:ℝ)/10000 < Real.log (((a+1:ℕ):ℝ)/a) := by
    have pos : (0:ℝ) < a := by exact_mod_cast ha
    push_cast
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((a:ℝ)+1)/a)
    apply lt_of_lt_of_le _ h
    rw [inv_div]
    field_simp
    have : (a:ℝ) < 9000 := by exact_mod_cast ha'
    linarith
  have lim := poly_window 1 1 a (a+1) (by decide) (by decide) ha (by omega) (by
    filter_upwards [eventually_ge_atTop 1] with z hz
    simp only [one_mul,←pow_mul]
    exact ⟨Nat.pow_le_pow_right hz (by omega), Nat.pow_le_pow_right hz (by omega)⟩)
  simp only [one_mul,primeRecipWindow,one_div] at lim lg ⊢
  exact (lim.eventually (lt_mem_nhds lg)).mono fun _ h => le_of_lt h

private theorem unique_divisor {L A p q : ℕ} (hA : 0 < A) (hl : A < L*L)
    (hp : p.Prime) (hq : q.Prime) (hp' : L < p) (hq' : L < q)
    (dp : p ∣ A) (dq : q ∣ A) : p = q := by
  by_contra ne
  have div := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd dp dq
  exact (not_le_of_gt (hl.trans (Nat.mul_lt_mul_of_lt_of_lt hp' hq'))) (Nat.le_of_dvd hA div)

private theorem add_complement {p : ℕ} (A : ℕ) (hp : 0 < p) :
    p ∣ A + (p-A%p) := by
  have hl := Nat.mod_lt A hp
  have hl' := Nat.mod_le A p
  rw [show A + (p-A%p) = A-A%p+p by omega]
  exact dvd_add (Nat.dvd_sub_mod A) (dvd_refl _)

private theorem excluded_card (P : Finset ℕ) {L A d : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ L < p)
    (hd : d < A) (hl : A+d < L*L) :
    (P \ P.filter (fun p => d < A%p ∧ A%p+d < p)).card ≤ 2*(d+1) := by
  let B := P.filter (fun p => A%p ≤ d)
  let C := P.filter (fun p => p-A%p ≤ d)
  have incl : P \ P.filter (fun p => d < A%p ∧ A%p+d < p) ⊆ B ∪ C := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_sdiff.mp hp
    by_cases h₁ : A%p ≤ d
    · exact mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩)
    · have h₂ : ¬ A%p+d < p := fun h₂ => hh (mem_filter.mpr ⟨h, by omega,h₂⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨h, by omega⟩)
  have b : B.card ≤ d+1 := by
    rw [← card_range (d+1)]
    apply card_le_card_of_injOn (fun p => A%p)
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    · intro p hp q hq eq
      obtain ⟨pp,lp⟩ := hP p (mem_filter.mp hp).1
      obtain ⟨pq,lq⟩ := hP q (mem_filter.mp hq).1
      have low := (mem_filter.mp hp).2
      change A%p = A%q at eq
      apply unique_divisor (A := A-A%p) (by omega) (by omega) pp pq lp lq (Nat.dvd_sub_mod A)
      rw [eq]
      exact Nat.dvd_sub_mod A
  have c : C.card ≤ d+1 := by
    rw [← card_range (d+1)]
    apply card_le_card_of_injOn (fun p => p-A%p)
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    · intro p hp q hq eq
      obtain ⟨pp,lp⟩ := hP p (mem_filter.mp hp).1
      obtain ⟨pq,lq⟩ := hP q (mem_filter.mp hq).1
      have low := (mem_filter.mp hp).2
      change p-A%p = q-A%q at eq
      apply unique_divisor (A := A+(p-A%p)) (by omega) (by omega) pp pq lp lq
        (add_complement A pp.pos)
      rw [eq]
      exact add_complement A pq.pos
  exact (card_le_card incl).trans ((card_union_le _ _).trans (by omega))

private theorem surviving_mass (P : Finset ℕ) {L A d : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ L < p)
    (hd : d < A) (hl : A+d < L*L) (hlarge : 25000*(2*(d+1)) ≤ L)
    (mass : (1:ℝ)/10000 ≤ ∑ p ∈ P, (1:ℝ)/p) :
    (1:ℝ)/50000 ≤ ∑ p ∈ P.filter (fun p => d < A%p ∧ A%p+d < p), (1:ℝ)/p := by
  let G := P.filter (fun p => d < A%p ∧ A%p+d < p)
  let E := P \ G
  have hc : 25000*E.card ≤ L :=
    (Nat.mul_le_mul_left 25000 (excluded_card P hP hd hl)).trans hlarge
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he : (∑ p ∈ E, (1:ℝ)/p) ≤ 1/25000 := by
    calc
      _ ≤ ∑ _p ∈ E, (1:ℝ)/L := by
        apply sum_le_sum
        intro p h
        have h' := (hP p (mem_sdiff.mp h).1).2
        exact one_div_le_one_div_of_le hL (by exact_mod_cast h'.le)
      _ = (E.card:ℝ)/L := by rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
      _ ≤ _ := by
        rw [div_le_div_iff₀ hL (by norm_num),one_mul,mul_comm]
        exact_mod_cast hc
  have split : (∑ p ∈ E, (1:ℝ)/p) + (∑ p ∈ G, (1:ℝ)/p) = ∑ p ∈ P, (1:ℝ)/p :=
    sum_sdiff (filter_subset _ _)
  change (1:ℝ)/50000 ≤ ∑ p ∈ G, (1:ℝ)/p
  linarith

private theorem scale_bounds {M r z : ℕ} (hm : 0 < M) (hz : 100000 ≤ z)
    (hmz : M ≤ z) (hr : z^8188 < r) (hr' : r ≤ z^8189) :
    z^8182 < M*r ∧ M*r + z^8182 < z^8183*z^8183 ∧
      25000*(2*(z^8182+1)) ≤ z^8183 := by
  have hpos : 0 < z := by omega
  have h₁ : z^8182 ≤ z^8188 := Nat.pow_le_pow_right hpos (by decide)
  have h₂ : M*r ≤ z^8190 := by
    calc
      _ ≤ z*z^8189 := Nat.mul_le_mul hmz hr'
      _ = z^8190 := (pow_succ' z 8189).symm
  have h₃ : z^8182 ≤ z^8190 := Nat.pow_le_pow_right hpos (by decide)
  refine ⟨(h₁.trans_lt hr).trans_le (Nat.le_mul_of_pos_left _ hm), ?_, ?_⟩
  · calc
      _ ≤ 2*z^8190 := by omega
      _ ≤ z*z^8190 := Nat.mul_le_mul_right _ (by omega)
      _ = z^8191 := (pow_succ' z 8190).symm
      _ < z^(8183+8183) := Nat.pow_lt_pow_right (by omega) (by decide)
      _ = _ := pow_add z 8183 8183
  · have hh : 0 < z^8182 := pow_pos hpos _
    calc
      _ ≤ 100000*z^8182 := by omega
      _ ≤ z*z^8182 := Nat.mul_le_mul_right _ hz
      _ = z^8183 := (pow_succ' z 8182).symm

theorem harmonic {M : ℕ} (hm : 0 < M) :
    ∃ Z : ℕ, ∀ z ≥ Z,
      let Q := (Ioc (z^8188) (z^8189)).filter Nat.Prime
      let P := (Ioc (z^8183) (z^8184)).filter Nat.Prime
      ((1:ℝ)/50000 ≤ ∑ r ∈ Q, (1:ℝ)/r) ∧
        ∀ r ∈ Q, (1:ℝ)/50000 ≤ ∑ p ∈ P.filter
          (fun p => z^8182 < M*r%p ∧ M*r%p+z^8182 < p), (1:ℝ)/p := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (band_limit 8188 (by decide) (by decide))
  obtain ⟨S, hS⟩ := eventually_atTop.1 (band_limit 8183 (by decide) (by decide))
  refine ⟨max (max R S) (max M 100000), fun z hz => ?_⟩
  intro Q P
  have large : 100000 ≤ z := by omega
  constructor
  · exact le_trans (by norm_num : (1:ℝ)/50000 ≤ 1/10000) (hR z (by omega))
  · intro r hr
    obtain ⟨lo,up⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    obtain ⟨hd,hl,hlarge⟩ := scale_bounds hm large (by omega) lo up
    exact surviving_mass P (fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).1⟩)
      hd hl hlarge (hS z (by omega))

end PairSieve

open Finset
namespace PairSieve

private lemma hitTarget {N D x B : ℕ} (hN : x ≤ N)
    (hc : N ≤ x+D*B) (hd : 0 < D) :
    ∃ a ≤ B, N ≤ x+D*a ∧ x+D*a < N+D := by
  have hex : ∃ a : ℕ, N ≤ x + D*a := ⟨B,hc⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hc, Nat.find_spec hex, ?_⟩
  by_cases h : Nat.find hex = 0
  · rw [h, mul_zero]
    omega
  · have hl := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have hmul : D * (Nat.find hex - 1) + D = D * Nat.find hex := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega

private lemma slowTarget {r t : ℕ} (hr : 0 < r) (ht : r ≤ 16*t)
    (ht' : 8*t ≤ r) (X : ℕ) :
    ∃ a ≤ 20, 5*r ≤ 8*((X+t*a)%r) ∧ 8*((X+t*a)%r) ≤ 6*r := by
  let x := X%r
  have hx : x < r := Nat.mod_lt _ hr
  have hd : 0 < 8*t := by omega
  by_cases h : 8*x ≤ 5*r
  · obtain ⟨a,ha,h₁,h₂⟩ := hitTarget h (B:=20) (by omega) hd
    rw [mul_assoc] at h₁ h₂
    have hu : x+t*a < r := by omega
    refine ⟨a,ha,?_⟩
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hu]
    omega
  · obtain ⟨a,ha,h₁,h₂⟩ :=
      hitTarget (show 8*x ≤ 13*r by omega) (B:=20) (by omega) hd
    rw [mul_assoc] at h₁ h₂
    have hu : r ≤ x+t*a := by omega
    have hv : x+t*a-r < r := by omega
    refine ⟨a,ha,?_⟩
    rw [← Nat.mod_add_mod, Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt hv]
    omega

private lemma fastTarget {p t u : ℕ} (hp : 0 < p) (hu : p ≤ 4*u)
    (hu' : 2*u ≤ p) (ht : t%p = u ∨ t%p = p-u) (X : ℕ) :
    ∃ b ≤ 2, p ≤ 2*((X+b*t)%p) := by
  let x := X%p
  have hx : x < p := Nat.mod_lt _ hp
  suffices ∃ b ≤ 2, p ≤ 2*((x+b*(t%p))%p) by
    obtain ⟨b,hb,hb'⟩ := this
    refine ⟨b,hb,?_⟩
    dsimp [x] at hb'
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod] at hb'
    exact hb'
  by_cases h : p ≤ 2*x
  · exact ⟨0, by decide, by rw [zero_mul,add_zero,Nat.mod_eq_of_lt hx]; exact h⟩
  rcases ht with ht | ht
  · rw [ht]
    by_cases h₁ : p ≤ 2*(x+u)
    · refine ⟨1,by decide,?_⟩
      rw [one_mul, Nat.mod_eq_of_lt (show x+u < p by omega)]
      exact h₁
    · refine ⟨2,by decide,?_⟩
      rw [Nat.mod_eq_of_lt (show x+2*u < p by omega)]
      omega
  · rw [ht]
    by_cases h₁ : x < u
    · refine ⟨1,by decide,?_⟩
      rw [one_mul, Nat.mod_eq_of_lt (show x+(p-u) < p by omega)]
      omega
    · refine ⟨2,by decide,?_⟩
      rw [Nat.mod_eq_sub_mod (show p ≤ x+2*(p-u) by omega),
        Nat.mod_eq_of_lt (show x+2*(p-u)-p < p by omega)]
      omega

private lemma fastStep {p y K B : ℕ} (hB : 0 < B) (hcap : p ≤ K*B)
    (ha : K < y%p) (hb : y%p + K < p) :
    ∃ F ≤ B, ∀ X : ℕ, ∃ b ≤ 2, p ≤ 2*((X+b*(F*y))%p) := by
  let w := y%p
  let d := min w (p-w)
  have hw : w+K < p := hb
  have hw' : K < w := ha
  have hd : K < d := by dsimp [d]; omega
  have hd' : 2*d ≤ p := by dsimp [d]; omega
  obtain ⟨F,hF,hl,hr⟩ : ∃ F ≤ B, p ≤ 4*(F*d) ∧ 2*(F*d) ≤ p := by
    by_cases h : p ≤ 4*d
    · exact ⟨1,hB,by rw [one_mul]; exact h,by rw [one_mul]; exact hd'⟩
    · have hdb := Nat.mul_le_mul_right B (show K ≤ 4*d by omega)
      obtain ⟨F,hF,h₁,h₂⟩ :=
        hitTarget (Nat.zero_le p) (D:=4*d) (B:=B) (by omega) (by omega)
      rw [mul_assoc, mul_comm d F] at h₁ h₂
      exact ⟨F,hF,by omega,by omega⟩
  refine ⟨F,hF,fastTarget (by omega) hl hr ?_⟩
  rw [← Nat.mul_mod_mod]
  change F*w%p = F*d ∨ F*w%p = p-F*d
  have hu : F*d < p := by omega
  by_cases h : w ≤ p-w
  · have he : w=d := (min_eq_left h).symm
    left
    rw [he,Nat.mod_eq_of_lt hu]
  · have ht : w+d=p := by dsimp [d]; omega
    have hc : F*w+F*d = F*p := by rw [← mul_add, ht]
    have hF' : 1 ≤ F := by
      by_contra! h
      rw [show F = 0 by omega, zero_mul] at hl
      omega
    have hi : p+ (F-1)*p = F*p := by
      rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hF']
    have hwF : F*w = p-F*d+(F-1)*p := by omega
    right
    rw [hwF, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma slowStep {r y B : ℕ} (hr : 0 < r) (hy : 0 < y)
    (hcap : r ≤ y*B) (hsmall : 16*y ≤ r) :
    ∃ S ≤ B, ∀ X : ℕ, ∃ a ≤ 20,
      5*r ≤ 8*((X+y*S*a)%r) ∧ 8*((X+y*S*a)%r) ≤ 6*r := by
  obtain ⟨S,hS,h₁,h₂⟩ :=
    hitTarget (Nat.zero_le r) (D:=16*y) (B:=B) (by rw [mul_assoc]; omega) (by omega)
  rw [mul_assoc] at h₁ h₂
  exact ⟨S,hS,slowTarget hr (by omega) (by omega)⟩

private lemma translatedSet {r p M K B C : ℕ} (hm : 0 < M) (hp : 0 < p) (hr : 0 < r)
    (hB : 0 < B) (hcap : p ≤ K*B) (ha : K < M*r%p) (hb : M*r%p+K < p)
    (hcap' : r ≤ p*M*C) (hsmall : 16*(p*M*B) ≤ r) :
    ∃ J : Finset ℕ, J.card ≤ 1000 ∧ ∀ c : ℕ, ∃ j ∈ J,
      j ≤ 20*C + 2*B ∧ p ≤ 2*((r*(c+M*j))%p) ∧ r ≤ 2*((p*(c+M*j))%r) := by
  obtain ⟨F,hF,hfast⟩ := fastStep hB hcap ha hb
  have hsmall' : 16*(p*M) ≤ r :=
    le_trans (Nat.mul_le_mul_left 16 (Nat.le_mul_of_pos_right _ hB)) hsmall
  obtain ⟨S,hS,hslow⟩ := slowStep hr (Nat.mul_pos hp hm) hcap' hsmall'
  let J := image₂ (fun a b : ℕ => a*S + b*F) (range 21) (range 3)
  refine ⟨J,?_,?_⟩
  · have hc : J.card ≤ (range 21).card * (range 3).card := card_image₂_le _ _ _
    rw [card_range, card_range] at hc
    omega
  intro c
  obtain ⟨a,ha',hl,hu⟩ := hslow (p*c)
  obtain ⟨b,hb',h⟩ := hfast (r*(c+M*(a*S)))
  refine ⟨a*S+b*F,mem_image₂.mpr ⟨a,mem_range.mpr (by omega),b,
    mem_range.mpr (by omega),rfl⟩, Nat.add_le_add (Nat.mul_le_mul ha' hS)
      (Nat.mul_le_mul hb' hF),?_,?_⟩
  · rw [show r*(c+M*(a*S+b*F)) = r*(c+M*(a*S)) + b*(F*(M*r)) by ring]
    exact h
  · have hδ : p*M*F*b ≤ p*M*B*2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hF) hb'
    have hlt : (p*c+p*M*S*a)%r + p*M*F*b < r := by omega
    rw [show p*(c+M*(a*S+b*F)) = p*c+p*M*S*a+p*M*F*b by ring,
      ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
    omega

theorem translate {M z p r : ℕ} (hm : 0 < M) (hz : M+1000 ≤ z)
    (hp : z^8183 < p) (hp' : p ≤ z^8184) (hr : z^8188 < r) (hr' : r ≤ z^8189)
    (ha : z^8182 < M*r%p) (hb : M*r%p+z^8182 < p) :
    ∃ J : Finset ℕ, J.card ≤ 1000 ∧ ∀ c : ℕ, ∃ j ∈ J,
      j ≤ z^7 ∧ p ≤ 2*((r*(c+M*j))%p) ∧ r ≤ 2*((p*(c+M*j))%r) := by
  have hz' : 0 < z := by omega
  have hcap : p ≤ z^8182*z^2 := by
    rw [← pow_add, show (8182:ℕ)+2=8184 by decide]
    exact hp'
  have hcap' : r ≤ p*M*z^6 := by
    calc
      r ≤ z^8189 := hr'
      _ = z^8183*z^6 := by rw [← pow_add, show (8183:ℕ)+6=8189 by decide]
      _ ≤ p*M*z^6 := Nat.mul_le_mul_right _ (le_trans hp.le (Nat.le_mul_of_pos_right _ hm))
  have hsmall : 16*(p*M*z^2) ≤ r := by
    calc
      16*(p*M*z^2) ≤ z*(z^8184*z*z^2) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp' (by omega)))
      _ = z^8188 := by
        rw [← pow_succ, ← pow_add, mul_comm, ← pow_succ,
          show ((8184:ℕ)+1)+2+1=8188 by decide]
      _ ≤ r := hr.le
  obtain ⟨J,hJ,h⟩ :=
    translatedSet hm (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hr) (pow_pos hz' 2)
      hcap ha hb hcap' hsmall
  have hj : 20*z^6+2*z^2 ≤ z^7 := by
    have h₁ : z^2 ≤ z^6 := Nat.pow_le_pow_right hz' (by decide)
    have h₂ : 22*z^6 ≤ z*z^6 := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm z, ← pow_succ, show (6:ℕ)+1=7 by decide] at h₂
    omega
  refine ⟨J,hJ,fun c => ?_⟩
  obtain ⟨j,h₁,h₂,h₃⟩ := h c
  exact ⟨j,h₁,le_trans h₂ hj,h₃⟩

end PairSieve

open Finset
namespace PairSieve
open scoped Classical

-- Solve D*a + i + 1 = M*b with a in the range from 0 through M-1.
private theorem residue_pair {M D i : ℕ} (hm : i + 1 < M) (him : i+1 ≤ D)
    (hc : Nat.Coprime D M) :
    ∃ a b : ℕ, D*a + (i+1) = M*b ∧ 0 < b ∧ b ≤ D := by
  have hm0 : 0 < M := by omega
  have hφ : 0 < M.totient := Nat.totient_pos.mpr hm0
  let A := D^(M.totient-1) * (M-(i+1))
  let a := A % M
  have hmod : D*a ≡ M-(i+1) [MOD M] := by
    refine ((Nat.mod_modEq A M).mul_left D).trans ?_
    dsimp only [A]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hφ]
    simpa only [one_mul] using (Nat.ModEq.pow_totient hc).mul_right (M-(i+1))
  have hdvd : M ∣ D*a + (i+1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (hmod.add_right (i+1)).trans
    rw [Nat.sub_add_cancel hm.le]
    exact (dvd_refl M).modEq_zero_nat
  obtain ⟨b, hb⟩ := hdvd
  refine ⟨a, b, hb, ?_, ?_⟩
  · by_contra! h
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  · apply Nat.le_of_mul_le_mul_left _ hm0
    rw [← hb, mul_comm M]
    have ha : a < M := Nat.mod_lt A hm0
    have h : D*a + (i+1) ≤ D*(a+1) := by
      rw [mul_add, mul_one]
      omega
    exact h.trans (Nat.mul_le_mul_left _ ha)

private theorem combine_power {z a b c p r : ℕ} (hp : p ≤ z^a) (hr : r ≤ z^b)
    (he : a+b=c) : p*r ≤ z^c := by
  rw [← he, pow_add]
  exact Nat.mul_le_mul hp hr

private theorem past_power {z M p a : ℕ} (hm : M < z) (hp : z^a < p) (ha : a ≠ 0) :
    M < p := hm.trans ((Nat.le_self_pow ha z).trans_lt hp)

private theorem pair_shift_bound {z p r T : ℕ} (hz : 1000 ≤ z)
    (hp' : p ≤ z^8184) (hr' : r ≤ z^8189) (hT : z^16384 ≤ T) :
    4*(p*r)*(z^7+2) ≤ T := by
  have hpr : p*r ≤ z^16373 := combine_power hp' hr' (by decide)
  have hz4 : 12 ≤ z^4 := (show 12 ≤ z by omega).trans (Nat.le_self_pow (by decide) _)
  have hz7 : 0 < z^7 := pow_pos (by omega) _
  have hz11 : 4*(z^7+2) ≤ z^11 := by
    calc 4*(z^7+2) ≤ 12*z^7 := by omega
      _ ≤ z^4*z^7 := Nat.mul_le_mul_right _ hz4
      _ = z^11 := (pow_add z 4 7).symm
  calc 4*(p*r)*(z^7+2) = p*r*(4*(z^7+2)) := by ac_rfl
    _ ≤ z^16384 := combine_power hpr hz11 (by decide)
    _ ≤ T := hT

private theorem pair_tally {M p r T i w : ℕ} (hm : i + 1 < M) (hD : M < p*r)
    (hc : Nat.Coprime (p*r) M) (hroom : 4*(p*r)*(w+2) ≤ T)
    (J : Finset ℕ) (hJ : J.card ≤ 1000)
    (htr : ∀ c : ℕ, ∃ j ∈ J, j ≤ w ∧ p ≤ 2*((r*(c+M*j))%p) ∧ r ≤ 2*((p*(c+M*j))%r)) :
    T ≤ 10000*p*r*((range T).filter (fun t => ∃ c : ℕ, M*(t+1)-1-i = p*r*c ∧
      p ≤ 2*((r*c)%p) ∧ r ≤ 2*((p*c)%r))).card := by
  classical
  let D := p*r
  have hd : 0 < D := by dsimp [D]; omega
  have hd4 : 0 < 4*D := by positivity
  obtain ⟨a, b, hab, hb0, hb⟩ := residue_pair hm (hm.trans hD).le hc
  let K := T/(4*D)
  have hk : w+2 ≤ K := (Nat.le_div_iff_mul_le hd4).mpr (by rw [mul_comm]; exact hroom)
  have hbound : 4*D*K ≤ T := Nat.mul_div_le T (4*D)
  let c (ℓ : ℕ) := M*(ℓ+1)+a
  choose j hj using fun ℓ => htr (c ℓ)
  -- A translated cofactor determines a start. The pair (start, shift)
  -- determines the original index, so at most J.card indices coalesce.
  let t (ℓ : ℕ) := D*(ℓ+j ℓ+1)+(b-1)
  let S := (range T).filter (fun t => ∃ c : ℕ, M*(t+1)-1-i = p*r*c ∧
    p ≤ 2*((r*c)%p) ∧ r ≤ 2*((p*c)%r))
  have hcard : (range K).card ≤ (S ×ˢ J).card := by
    apply Finset.card_le_card_of_injOn (fun ℓ => (t ℓ, j ℓ))
    · intro ℓ hℓ
      have hl : ℓ < K := mem_range.mp hℓ
      obtain ⟨hmem, hjw, hpc, hrc⟩ := hj ℓ
      change (t ℓ, j ℓ) ∈ S ×ˢ J
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, c ℓ + M*j ℓ, ?_, hpc, hrc⟩, hmem⟩
      · have hb' : b ≤ D := hb
        have hshort : ℓ + j ℓ + 1 + 1 ≤ 4*K := by omega
        have hh : D*(ℓ+j ℓ+1)+D ≤ T := by
          calc D*(ℓ+j ℓ+1)+D = D*(ℓ+j ℓ+1+1) := by rw [mul_add D (ℓ+j ℓ+1) 1, mul_one]
            _ ≤ D*(4*K) := Nat.mul_le_mul_left _ hshort
            _ = 4*D*K := by ac_rfl
            _ ≤ T := hbound
        dsimp only [t]
        omega
      · have hmain : M*(t ℓ+1) = p*r*(c ℓ+M*j ℓ) + (i+1) := by
          calc M*(t ℓ+1) = M*(D*(ℓ+j ℓ+1)+b) := by
                dsimp only [t]
                rw [add_assoc, Nat.sub_add_cancel hb0]
            _ = M*(D*(ℓ+j ℓ+1))+M*b := mul_add _ _ _
            _ = p*r*(c ℓ+M*j ℓ) + (i+1) := by
              rw [← hab]
              dsimp only [D, c]
              ring
        change M*(t ℓ+1)-1-i = p*r*(c ℓ+M*j ℓ)
        rw [hmain]
        omega
    · intro ℓ _ ℓ' _ he
      obtain ⟨ht, hj'⟩ := Prod.mk.inj he
      dsimp only [t] at ht
      have h := Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel ht)
      omega
  rw [card_range, card_product] at hcard
  have hcap : K ≤ S.card*1000 := hcard.trans (Nat.mul_le_mul_left _ hJ)
  calc T ≤ 4*D*(K+1) := (Nat.lt_mul_div_succ T hd4).le
    _ ≤ 4*D*(2*K) := Nat.mul_le_mul_left _ (by omega)
    _ = 8*D*K := by ring
    _ ≤ 8*D*(S.card*1000) := Nat.mul_le_mul_left _ hcap
    _ = 8000*D*S.card := by ring
    _ ≤ 10000*D*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = 10000*p*r*S.card := by dsimp only [D]; rw [mul_assoc 10000 p r]

theorem count_pair {M z p r T i : ℕ} (hm : i+1 < M) (hz : M+1000 ≤ z) (hp : z^8183 < p)
    (hp' : p ≤ z^8184) (hr : z^8188 < r) (hr' : r ≤ z^8189)
    (ha : z^8182 < M*r%p) (hb : M*r%p+z^8182 < p)
    (hT : z^16384 ≤ T) (hpp : p.Prime) (hrp : r.Prime) :
    T ≤ 10000*p*r*((range T).filter (fun t => ∃ c : ℕ, M*(t+1)-1-i = p*r*c ∧
      p ≤ 2*((r*c)%p) ∧ r ≤ 2*((p*c)%r))).card := by
  have hm0 : 0 < M := by omega
  have hmz : M < z := by omega
  have hmp : M < p := past_power hmz hp (by decide)
  have hmr : M < r := past_power hmz hr (by decide)
  have hcp : p.Coprime M := hpp.coprime_iff_not_dvd.mpr fun h => hmp.not_ge (Nat.le_of_dvd hm0 h)
  have hcr : r.Coprime M := hrp.coprime_iff_not_dvd.mpr fun h => hmr.not_ge (Nat.le_of_dvd hm0 h)
  obtain ⟨J, hJ, htr⟩ := translate hm0 hz hp hp' hr hr' ha hb
  exact pair_tally hm (hmp.trans_le (Nat.le_mul_of_pos_right _ hrp.pos))
    (hcp.mul_left hcr) (pair_shift_bound (by omega) hp' hr' hT) J hJ htr

end PairSieve

/-! Estimate the loss from deep prime divisors in a progression.
For lack of a carry we first
fix the units digit, then count the residues of the next d digits.
The factor (2/3)^d allows weighting by log p / log T, so that a single
factorial bounds the entire prime sum. All logarithms are integer ones. -/

open Finset
open scoped Classical

namespace PairSieve

-- Adapted from the progression count in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R2.lean
/-- One congruence can hit at most once in each full block of length q. -/
private theorem congruence_count (M T q i a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+a) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' a he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R1.H1.lean
/-- Start with a quotient below L and append d small base-p digits. -/
private def cover (p L : ℕ) : ℕ → Finset ℕ
  | 0 => range L
  | d + 1 => image₂ (fun a b => p * a + b) (cover p L d) (range (p / 2 + 1))

private lemma cover_card (p L d : ℕ) : (cover p L d).card ≤ L * (p / 2 + 1) ^ d := by
  induction d with
  | zero => simp [cover]
  | succ d ih =>
    calc
      _ ≤ (cover p L d).card * (range (p / 2 + 1)).card := card_image₂_le _ _ _
      _ ≤ (L * (p / 2 + 1) ^ d) * (p / 2 + 1) := by
        rw [card_range]
        exact Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

private lemma mem_cover {p L n d : ℕ} (hL : n / p ^ d < L)
    (hs : ∀ r < d, 2 * ((n / p ^ r) % p) ≤ p) : n ∈ cover p L d := by
  induction d generalizing n with
  | zero => simpa [cover] using hL
  | succ d ih =>
    have hq : n / p ∈ cover p L d := by
      apply ih
      · rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · intro r hr
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hs (r + 1) (by omega)
    have hb := hs 0 (Nat.zero_lt_succ d)
    simp only [pow_zero, Nat.div_one] at hb
    exact mem_image₂.mpr ⟨n / p, hq, n % p, mem_range.mpr (by omega), Nat.div_add_mod n p⟩

private lemma pow_upper (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 ^ (2 * Nat.log 2 n) := by
  have := Nat.log_pos (by decide : 1 < 2) hn
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- Charge one log p for each multiple of p up to T. All charges fit into log(T!). -/
private lemma prime_sum (T : ℕ) (hT : 2 ≤ T) (P : Finset ℕ)
    (hP : P ⊆ T.factorial.primeFactors) :
    ∑ p ∈ P, T / p * Nat.log 2 p ≤ 2 * Nat.log 2 T * T := by
  have prime (p : ℕ) (hp : p ∈ T.factorial.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hp).1
  have val (p : ℕ) (hp : p.Prime) : T / p ≤ T.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p T < Nat.log p T + 2 by omega)]
    have h := single_le_sum (f := fun i => T / p^i) (fun i _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p T + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simpa using h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ p ∈ P, 2 ^ (T / p * Nat.log 2 p) := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ P, p ^ T.factorial.factorization p := by
      apply prod_le_prod'
      intro p hp
      have h := prime p (hP hp)
      rw [mul_comm (T/p), pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ h.ne_zero) _).trans
        (Nat.pow_le_pow_right h.pos (val p h))
    _ ≤ ∏ p ∈ T.factorial.primeFactors, p ^ T.factorial.factorization p := by
      apply prod_le_prod_of_subset_of_one_le' hP
      intro p hp _
      exact Nat.pow_pos (prime p hp).pos
    _ = T.factorial := (Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos T).ne').symm
    _ ≤ T^T := Nat.factorial_le_pow T
    _ ≤ 2^(2 * Nat.log 2 T * T) := by
      rw [pow_mul 2 (2 * Nat.log 2 T)]
      exact Nat.pow_le_pow_left (pow_upper T hT) _

private lemma ratio (p d : ℕ) (hp : 6 ≤ p) (hd : 250 ≤ d) :
    16*10000000000000000 * (d+2) * (p/2+1)^d ≤ p^d := by
  have expo : 16*10000000000000000 * (d+2) * 2^d ≤ 3^d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      have h : (d+1+2)*2 ≤ (d+2)*3 := by omega
      rw [pow_succ 2, pow_succ 3]
      calc
        _ = 16*10000000000000000 * ((d+1+2)*2) * 2^d := by ring
        _ ≤ 16*10000000000000000 * ((d+2)*3) * 2^d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ = 16*10000000000000000 * (d+2) * 2^d * 3 := by ring
        _ ≤ 3^d * 3 := Nat.mul_le_mul_right _ ih
  have he := Nat.pow_le_pow_left (show 3 * (p/2+1) ≤ 2*p by omega) d
  rw [mul_pow, mul_pow] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  calc
    _ = (16*10000000000000000*(d+2)*2^d) * (p/2+1)^d := by ring
    _ ≤ 3^d * (p/2+1)^d := Nat.mul_le_mul_right _ expo
    _ ≤ _ := he

private lemma digit_carry {p n r : ℕ} (hp : p.Prime) (h : p ≤ 2*(n/p^r % p)) :
    p ∣ n.centralBinom := by
  let b := Nat.log p (2*n) + r + 2
  have hb : Nat.log p (2*n) < b := by unfold b; omega
  have hfac : n.centralBinom.factorization p =
      ((Ico 1 b).filter (fun j => p^j ≤ n % p^j + n % p^j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa only [show 2*n-n=n by omega] using
      (Nat.factorization_choose hp (show n ≤ 2*n by omega) hb)
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr
  rw [hfac]
  apply card_pos.mpr
  refine ⟨r+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by unfold b; omega⟩,?_⟩⟩
  rw [pow_succ]
  rw [← Nat.mod_mul_right_div_self] at h
  have ht := Nat.mul_le_mul_left (p^r) h
  rw [mul_left_comm _ 2] at ht
  have := Nat.mul_div_le (n%(p^r*p)) (p^r)
  omega

theorem carry {p n : ℕ} (hp : p.Prime) (h : p ≤ 2*(n%p)) : p ∣ n.centralBinom := by
  exact digit_carry (r := 0) hp (by simpa using h)

/-- The units digit is fixed, leaving only d digits to count modulo p^(d+1). -/
private def classes (M a T p i d : ℕ) : Finset ℕ :=
  (cover p 1 d).biUnion fun y =>
    (range T).filter fun t => M*(t+a) ≡ p*y+i+1 [MOD p^(d+1)]

private lemma mem_classes {M T p i d t : ℕ} (ht : t < T) (hM : i+1 < M)
    (hp : p.Prime) (hd : p ∣ M*(t+1)-1-i)
    (hs : ¬ p ∣ ((M*(t+1)-1-i)/p).centralBinom) :
    t ∈ classes M 1 T p i d := by
  let s := M*(t+1)-1-i
  let y := (s/p) % p^d
  have hy : y ∈ cover p 1 d := by
    apply mem_cover
    · rw [Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos _))]
      decide
    · intro r hr
      have hpow : p^r*p ∣ p^d := by rw [← pow_succ]; exact pow_dvd_pow p hr
      dsimp [y]
      rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hpow, Nat.mod_mul_right_div_self]
      exact (lt_of_not_ge (fun h => hs (digit_carry (r := r) hp h))).le
  refine mem_biUnion.mpr ⟨_, hy, mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩⟩
  have hlo : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
  have he : s+i+1=M*(t+1) := by unfold s; omega
  have hm : s/p ≡ y [MOD p^d] := (Nat.mod_mod _ _).symm
  have hx := hm.mul_left' p
  rw [Nat.mul_div_cancel' hd, ← pow_succ'] at hx
  exact he ▸ ((hx.add_right i).add_right 1)

private lemma classes_card (M a T p i d : ℕ) (hco : p.Coprime M) :
    (classes M a T p i d).card ≤ (p/2+1)^d * (T / p^(d+1)+1) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun y _ => congruence_count M T _ (p*y+i+1) a (hco.pow_left (d+1)))).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by simpa using cover_card p 1 d)

private lemma weighted_count {M T a p i : ℕ} (hT : 2 ≤ T)
    (hp6 : 6 ≤ p) (hpow : p^1024 ≤ T) (hco : p.Coprime M) :
    2 * Nat.log 2 T * 10000000000000000 *
      (classes M a T p i (Nat.log p T / 2 - 1)).card ≤ T/p * Nat.log 2 p := by
  let D : ℕ := 10000000000000000
  have hl := Nat.le_log_of_pow_le (by omega : 1 < p) hpow
  let d := Nat.log p T / 2 - 1
  let L := Nat.log 2 p
  let q := p^(d+1)
  have hp : 1 < p := by omega
  have ht := Nat.lt_pow_succ_log_self hp T
  have hd : 250 ≤ d := by dsimp [d]; omega
  have hq : q ≤ T := (Nat.pow_le_pow_right (by omega : 0 < p)
    (show d+1 ≤ Nat.log p T by dsimp [d]; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have hW : Nat.log 2 T ≤ 4 * (d+2) * L := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ T := Nat.pow_log_le_self _ (by omega)
      _ ≤ p^(Nat.log p T+1) := ht.le
      _ ≤ (2^(2*L))^(Nat.log p T+1) := Nat.pow_le_pow_left (pow_upper p hp) _
      _ = 2^(2*(Nat.log p T+1)*L) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by dsimp [d]; omega))
  have hblocks : T/q+1 ≤ 2*(T/q) := by
    have := (Nat.le_div_iff_mul_le (show 0 < q by dsimp [q]; positivity)).mpr
      (show 1*q ≤ T by simpa using hq)
    omega
  have hdiv : p^d*(T/q) ≤ T/p := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
    rw [show p^d*(T/q)*p = q*(T/q) by dsimp [q]; rw [pow_succ]; ring]
    exact Nat.mul_div_le _ _
  apply (Nat.mul_le_mul_left _ (classes_card M a T p i d hco)).trans
  calc
    _ ≤ 2*(4*(d+2)*L)*D*((p/2+1)^d*(2*(T/q))) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hW))
        (Nat.mul_le_mul_left _ hblocks)
    _ = (16*D*(d+2)*(p/2+1)^d)*(T/q)*L := by ring
    _ ≤ p^d*(T/q)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (ratio p d (by omega) hd))
    _ ≤ _ := Nat.mul_le_mul_right L hdiv

private lemma power_le {p d T : ℕ} (hp : 0 < p) (hd : 1 ≤ d) (h : p^d ≤ T) : p ≤ T :=
  (Nat.pow_one p).symm.le.trans ((Nat.pow_le_pow_right hp hd).trans h)

theorem tiny {M T i Y : ℕ} (hM : i+1 < M) (hY : M+5 ≤ Y) (hT : M+2 ≤ T) :
    ∃ E : Finset ℕ, 10000000000000000 * E.card ≤ T ∧
    ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → Y < p → p^1024 ≤ T →
      let s := M*(t+1)-1-i
      p ∣ s → p ∣ (s/p).centralBinom := by
  let P := T.factorial.primeFactors.filter (fun p => Y < p ∧ p^1024 ≤ T)
  let U (p : ℕ) := classes M 1 T p i (Nat.log p T/2-1)
  have ht2 : 2 ≤ T := by omega
  have bound (p : ℕ) (hp : p ∈ P) :
      2 * Nat.log 2 T * 10000000000000000 * (U p).card ≤ T/p * Nat.log 2 p := by
    obtain ⟨hp', hpY, hpT⟩ := mem_filter.mp hp
    have hprime := (Nat.mem_primeFactors.mp hp').1
    have hco := hprime.coprime_iff_not_dvd.mpr (fun h =>
      (show M < p by omega).not_ge (Nat.le_of_dvd (by omega) h))
    exact weighted_count ht2 (by omega) hpT hco
  refine ⟨P.biUnion U, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _
      (show 0 < 2 * Nat.log 2 T from Nat.mul_pos (by decide) (Nat.log_pos (by decide) ht2))
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_left _ (card_biUnion_le (s := P) (t := U))).trans
    rw [mul_sum]
    exact (sum_le_sum bound).trans (prime_sum T ht2 P (filter_subset _ _))
  · intro t ht hgood p hp hpY hpow s hd
    by_contra hb
    have hpt := power_le hp.pos (by decide : 1 ≤ 1024) hpow
    have hpP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_factorial hp.pos hpt, (Nat.factorial_pos T).ne'⟩, hpY, hpow⟩
    exact hgood (mem_biUnion.mpr ⟨p,hpP,mem_classes ht hM hp hd hb⟩)

end PairSieve


open Finset
open scoped Classical

namespace PairSieve

/-- Turn reciprocal mass into the size of a disjoint union. -/
private theorem combine (A : Finset ℕ) (G : ℕ → Finset ℕ) (D T : ℕ)
    (hmass : (1:ℝ)/50000 ≤ ∑ a ∈ A, (1:ℝ)/a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, ∀ t ∈ G a, t ∈ G b → a=b)
    (hcount : ∀ a ∈ A, T ≤ D*a*(G a).card) :
    T ≤ (50000*D)*(A.biUnion G).card := by
  have eq : (A.biUnion G).card = ∑ a ∈ A, (G a).card := by
    apply card_biUnion
    intro a ha b hb hab
    exact disjoint_left.mpr (fun _ h1 h2 => hab (hsep a ha b hb _ h1 h2))
  rw [eq]
  have est : (T:ℝ)*(1/50000) ≤ D*(∑ a ∈ A, ((G a).card:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)).trans
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro a ha
    by_cases h : a = 0
    · simp [h]; positivity
    have ha' : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ ha').mpr
    rw [mul_right_comm]
    exact_mod_cast hcount a ha
  have h : (T:ℝ) ≤ (50000*D)*(∑ a ∈ A, ((G a).card:ℝ)) := by
    rw [mul_assoc]
    linarith
  exact_mod_cast h

private noncomputable def candidates (M i T p r : ℕ) : Finset ℕ :=
  (range T).filter (fun t => ∃ c : ℕ, M*(t+1)-1-i = p*r*c ∧
    p ≤ 2*((r*c)%p) ∧ r ≤ 2*((p*c)%r))

/-- The selected factors leave only a very small cofactor. -/
private theorem remainder_bound {M i T p r c t z : ℕ} (hM : M ≤ z) (hz : 1 ≤ z)
    (hT : T ≤ z^16385) (hp : z^8183 < p) (hr : z^8188 < r)
    (ht : t < T) (hs : M*(t+1)-1-i = p*r*c) : c ≤ z^15 := by
  have hh : z^16371 ≤ p*r := by
    rw [show 16371 = 8183+8188 by decide, pow_add]
    exact Nat.mul_le_mul hp.le hr.le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z^16371 from Nat.pow_pos (n := 16371) hz)
  calc
    _ ≤ p*r*c := Nat.mul_le_mul_right _ hh
    _ ≤ M*(t+1) := by omega
    _ ≤ z*z^16385 := Nat.mul_le_mul hM ((show t+1 ≤ T from ht).trans hT)
    _ = _ := by
      rw [← pow_succ', ← pow_add]

private theorem distinguish {M i T z p r p' r' t : ℕ} (hM : M ≤ z) (hz : 1 ≤ z)
    (hT : T ≤ z^16385)
    (hp : z^8183 < p) (_hpU : p ≤ z^8184) (hr : z^8188 < r)
    (hp' : z^8183 < p') (hpU' : p' ≤ z^8184) (hr' : z^8188 < r')
    (hpp : p'.Prime) (hrr : r'.Prime) (hprimep : p.Prime) (hprimer : r.Prime) (hmi : i+1 < M)
    (h1 : t ∈ candidates M i T p r) (h2 : t ∈ candidates M i T p' r') :
    p=p' ∧ r=r' := by
  obtain ⟨ht,c,he,_⟩ := mem_filter.mp h1
  obtain ⟨_,c',he',_⟩ := mem_filter.mp h2
  have hc := remainder_bound hM hz hT hp hr (mem_range.mp ht) he
  have hcp : 0 < c := by
    by_contra! h
    have := Nat.le_mul_of_pos_right M (show 0 < t+1 by omega)
    rw [show c=0 by omega, mul_zero] at he
    omega
  have hbig := Nat.pow_le_pow_right hz (show 8184 ≤ 8188 by decide)
  have hc' := hc.trans (Nat.pow_le_pow_right hz (show 15 ≤ 8183 by decide))
  have factors (q : ℕ) (hq : q.Prime) (hql : z^8183 < q) (hqd : q ∣ p'*r'*c') :
      q ∣ p ∨ q ∣ r := by
    rw [← he', he] at hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · exact hq.dvd_mul.mp h
    · exact (hql.not_ge ((Nat.le_of_dvd hcp h).trans hc')).elim
  have h1' := factors p' hpp hp' (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h2' := factors r' hrr ((Nat.pow_le_pow_right hz (by decide : 8183 ≤ 8188)).trans_lt hr')
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rcases h1' with h | h
  · have eq : p'=p := (Nat.prime_dvd_prime_iff_eq hpp hprimep).mp h
    rcases h2' with h' | h'
    · have eq' := (Nat.prime_dvd_prime_iff_eq hrr hprimep).mp h'
      omega
    · exact ⟨eq.symm, ((Nat.prime_dvd_prime_iff_eq hrr hprimer).mp h').symm⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hpp hprimer).mp h
    omega

private def bandQ (z : ℕ) := (Ioc (z^8188) (z^8189)).filter Nat.Prime

private def bandP (z M r : ℕ) :=
  ((Ioc (z^8183) (z^8184)).filter Nat.Prime).filter
    (fun p => z^8182 < M*r%p ∧ M*r%p+z^8182 < p)

private noncomputable def allPairs (M i z T : ℕ) :=
  (bandQ z).biUnion fun r => (bandP z M r).biUnion fun p => candidates M i T p r

/-- Each represented t has precisely one ordered pair in the indicated ranges. -/
private theorem many_pairs {M i z T : ℕ} (hm : i+1 < M) (hz : M+1000 ≤ z)
    (ht : z^16384 ≤ T) (hT : T ≤ z^16385)
    (hQ : (1:ℝ)/50000 ≤ ∑ r ∈ bandQ z, (1:ℝ)/r)
    (hP : ∀ r ∈ bandQ z, (1:ℝ)/50000 ≤ ∑ p ∈ bandP z M r, (1:ℝ)/p) :
    T ≤ 25000000000000 * (allPairs M i z T).card := by
  let G (r : ℕ) := (bandP z M r).biUnion fun p => candidates M i T p r
  have sep (r : ℕ) (hr : r ∈ bandQ z) (p : ℕ) (hp : p ∈ bandP z M r)
      (s : ℕ) (hs : s ∈ bandQ z) (q : ℕ) (hq : q ∈ bandP z M s)
      (t : ℕ) (h1 : t ∈ candidates M i T p r) (h2 : t ∈ candidates M i T q s) :
      p=q ∧ r=s := by
    obtain ⟨hrz, hpr⟩ := mem_filter.mp hr
    obtain ⟨hsz, hps⟩ := mem_filter.mp hs
    obtain ⟨hpz, hpp⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hqz, hpq⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact distinguish (by omega : M ≤ z) (by omega) hT
      (mem_Ioc.mp hpz).1 (mem_Ioc.mp hpz).2 (mem_Ioc.mp hrz).1
      (mem_Ioc.mp hqz).1 (mem_Ioc.mp hqz).2 (mem_Ioc.mp hsz).1
      hpq hps hpp hpr hm h1 h2
  apply combine (bandQ z) G (50000*10000) T hQ
  · intro r hr s hs t hrt hst
    obtain ⟨p,hp,h1⟩ := mem_biUnion.mp hrt
    obtain ⟨q,hq,h2⟩ := mem_biUnion.mp hst
    exact (sep r hr p hp s hs q hq t h1 h2).2
  intro r hr
  rw [Nat.mul_assoc 50000]
  apply combine _ (fun p => candidates M i T p r) (10000*r) T (hP r hr)
  · intro p hp q hq t hpt hqt
    exact (sep r hr p hp r hr q hq t hpt hqt).1
  intro p hp
  obtain ⟨hrz, hpr⟩ := mem_filter.mp hr
  obtain ⟨hp', ha, hb⟩ := mem_filter.mp hp
  obtain ⟨hpz, hpp⟩ := mem_filter.mp hp'
  rw [mul_right_comm 10000]
  exact count_pair hm hz (mem_Ioc.mp hpz).1 (mem_Ioc.mp hpz).2
    (mem_Ioc.mp hrz).1 (mem_Ioc.mp hrz).2 ha hb ht hpp hpr

private theorem survivors {M i T z Y : ℕ} (hm : i+1 < M) (hz : M+1000 ≤ z)
    (ht : z^16384 ≤ T) (hT : T ≤ z^16385) (hmt : M+2 ≤ T) (hy : M+5 ≤ Y)
    (many : T ≤ 25000000000000 * (allPairs M i z T).card) :
    T ≤ 10000000000000000 * ((range T).filter fun t =>
      let s := M*(t+1)-1-i
      ∀ p ∈ s.primeFactors, Y < p → p ∣ (s/p).centralBinom).card := by
  obtain ⟨E, hE, hsmall⟩ := tiny hm hy hmt
  have hz1 : 1 ≤ z := by omega
  have size := card_le_card_sdiff_add_card (s := allPairs M i z T) (t := E)
  apply le_trans (show T ≤ 10000000000000000 * ((allPairs M i z T) \ E).card by omega)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht'
  obtain ⟨htp, htE⟩ := mem_sdiff.mp ht'
  obtain ⟨r, hr, hp'⟩ := mem_biUnion.mp htp
  obtain ⟨p, hp, hpt⟩ := mem_biUnion.mp hp'
  obtain ⟨hrz, hpr⟩ := mem_filter.mp hr
  obtain ⟨hpz, hpp⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨htT, c, he, hc1, hc2⟩ := mem_filter.mp hpt
  have htT' := mem_range.mp htT
  have hc := remainder_bound (by omega : M ≤ z) hz1 hT
    (mem_Ioc.mp hpz).1 (mem_Ioc.mp hrz).1 htT' he
  refine mem_filter.mpr ⟨htT, ?_⟩
  intro s q hq hqy
  have ⟨hqprime,hqs,hne⟩ := Nat.mem_primeFactors.mp hq
  have eq : s = p*r*c := he
  have hd : q ∣ p*r*c := eq ▸ hqs
  rcases hqprime.dvd_mul.mp hd with h | h
  · rcases hqprime.dvd_mul.mp h with h | h
    · have hqp := (Nat.prime_dvd_prime_iff_eq hqprime hpp).mp h
      rw [hqp, eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpp.pos]
      exact carry hpp hc1
    · have hqr := (Nat.prime_dvd_prime_iff_eq hqprime hpr).mp h
      rw [hqr, eq, Nat.mul_comm p r, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpr.pos]
      exact carry hpr hc2
  · have hc0 : 0 < c := by
      by_contra! h
      exact hne (by rw [eq, show c=0 by omega, mul_zero])
    have hqT : q^1024 ≤ T := by
      apply le_trans (Nat.pow_le_pow_left ((Nat.le_of_dvd hc0 h).trans hc) _)
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hz1 (show 15*1024 ≤ 16384 by decide)).trans ht
    exact hsmall t htT' htE q hqprime hqy hqT hqs

end PairSieve

open PairSieve

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1.H1 := by
  refine ⟨10000000000000000, by decide, ?_⟩
  intro B M r i hM _ _ _
  obtain ⟨Z,hZ⟩ := harmonic (M := M) (by omega)
  obtain ⟨T₀,hT₀⟩ := scale (max Z (M+1000))
  refine ⟨T₀ + (M+5)^(r+1) + M+2, ?_⟩
  intro T hl
  obtain ⟨z,hz,ht,hT⟩ := hT₀ T (by omega)
  obtain ⟨hQ,hP⟩ := hZ z (by omega)
  have hzm : M + 1000 ≤ z := by omega
  have good := survivors hM hzm ht hT (by omega) (le_refl (M+5))
    (many_pairs hM hzm ht hT hQ hP)
  apply le_trans good
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht'
  obtain ⟨htt, valid⟩ := mem_filter.mp ht'
  refine mem_filter.mpr ⟨htt, ?_⟩
  intro p hp _ hpT hmod
  have hpy : M+5 < p := by
    by_contra! h
    have := Nat.pow_le_pow_left h (r+1)
    omega
  let n := M*(t+1)-1
  have he : n-i = p*(n/p) := by
    have h := Nat.mod_add_div n p
    have hh : n%p = i := hmod
    omega
  have hpos : n-i ≠ 0 := by
    have := Nat.le_mul_of_pos_right M (show 0 < t+1 by omega)
    dsimp [n]; omega
  have hd : p ∣ n-i := he.symm ▸ dvd_mul_right p (n/p)
  have hf : p ∣ ((n-i)/p).centralBinom :=
    valid p (Nat.mem_primeFactors.mpr ⟨hp,hd,hpos⟩) hpy
  rw [he,Nat.mul_div_cancel_left _ hp.pos] at hf
  let q := n / p
  let b := Nat.log p (2*q)+1
  have hfac : q.centralBinom.factorization p =
      ((Ico 1 b).filter (fun j => p^j ≤ q % p^j + q % p^j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa only [show 2*q-q=q by omega] using
      (Nat.factorization_choose hp (show q ≤ 2*q by omega) (show Nat.log p (2*q) < b by omega))
  have hpos' := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hf
  rw [hfac] at hpos'
  obtain ⟨j,hj⟩ := card_pos.mp hpos'
  obtain ⟨hj1,hdig⟩ := mem_filter.mp hj
  have hlow := (mem_Ico.mp hj1).1
  refine ⟨j+1, by omega, ?_⟩
  have hdig' : p^j ≤ 2*(n / p % p^j) := by rw [two_mul]; exact hdig
  rw [← Nat.mod_mul_right_div_self] at hdig'
  have h := Nat.mul_le_mul_left p hdig'
  rw [mul_left_comm p 2] at h
  rw [pow_succ']
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
