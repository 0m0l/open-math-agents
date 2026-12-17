import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3

/-!
After discarding T/1000 initial indices every exceptional prime exceeds
r², where r is the integer fourth root of M T / 1000. All the primes are
at most M T ≤ 16000 r⁴. Cover by two polynomial windows with reciprocal
sums tending to log(3/2) and log(4/3), and bound the rounding cost by
Chebyshev's estimate for the number of primes up to M T.
-/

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

namespace Erdos396Dyadic

open Finset Filter FirstMomentMertens396 FirstMomentMedium396
open scoped Topology Classical

private theorem outer_window :
    ∀ᶠ r : ℕ in atTop, primeRecipWindow (r^3) (16000*r^4) ≤ 29/100 := by
  have lg : Real.log (4/3) < 29/100 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  have lim := poly_window 1 16000 3 4 (by decide) (by decide) (by decide) (by decide) (by
    filter_upwards [eventually_ge_atTop 16000] with r hr
    constructor
    · simpa only [one_mul] using
        (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 3 ≤ 4)).trans
          (Nat.le_mul_of_pos_left _ (by decide : 0 < 16000))
    · calc
        _ ≤ r*r^4 := Nat.mul_le_mul_right _ hr
        _ = r^5 := by ring
        _ ≤ r^6 := Nat.pow_le_pow_right (by omega) (by decide)
        _ = _ := by ring)
  norm_num only [one_mul, Nat.cast_ofNat] at lim
  exact (lim.eventually (gt_mem_nhds lg)).mono fun _ h => le_of_lt h

private theorem middle_window :
    ∀ᶠ r : ℕ in atTop, primeRecipWindow (r^2) (1000*r^3) ≤ 42/100 := by
  have lg : Real.log (3/2) < 42/100 := by
    refine (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3/2)).2 ?_
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 42/100) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have lim := poly_window 1 1000 2 3 (by decide) (by decide) (by decide) (by decide) (by
    filter_upwards [eventually_ge_atTop 1000] with r hr
    constructor
    · simpa only [one_mul] using
        (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 2 ≤ 3)).trans
          (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000))
    · calc
        _ ≤ r*r^3 := Nat.mul_le_mul_right _ hr
        _ = _ := by ring)
  norm_num only [one_mul, Nat.cast_ofNat] at lim
  exact (lim.eventually (gt_mem_nhds lg)).mono fun _ h => le_of_lt h


private theorem full_window :
    ∀ᶠ r : ℕ in atTop, primeRecipWindow (r^2) (16000*r^4) ≤ 71/100 := by
  filter_upwards [middle_window, outer_window] with r hmid houter
  let A := (Ioc (r^2) (1000*r^3)).filter Nat.Prime
  let B := (Ioc (r^3) (16000*r^4)).filter Nat.Prime
  have sub : (Ioc (r^2) (16000*r^4)).filter Nat.Prime ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have pr := (mem_filter.mp hp).2
    by_cases h : p ≤ r^3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,pr⟩)
  have incl := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) sub
    (by intros; positivity)
  have eq : (∑ p ∈ A ∪ B, (p:ℝ)⁻¹) + (∑ p ∈ A ∩ B, (p:ℝ)⁻¹) =
      (∑ p ∈ A, (p:ℝ)⁻¹) + (∑ p ∈ B, (p:ℝ)⁻¹) := sum_union_inter
  have nonneg : 0 ≤ ∑ p ∈ A ∩ B, (p:ℝ)⁻¹ := sum_nonneg (by intros; positivity)
  change (∑ p ∈ A, (p:ℝ)⁻¹) ≤ 42/100 at hmid
  change (∑ p ∈ B, (p:ℝ)⁻¹) ≤ 29/100 at houter
  unfold primeRecipWindow
  linarith

private theorem sparse (M : ℕ) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, 1000*Nat.primeCounting (M*T) ≤ T := by
  have growth : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hm) tendsto_id
  have cheb := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  let C := (Real.log 4 + 1)
  have hc : 0 < C := by dsimp [C]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 4)]
  filter_upwards [growth.eventually cheb, (Real.tendsto_log_atTop.comp growth).eventually
    (eventually_ge_atTop (1000*C*M))] with T h hlog
  change 1000*C*M ≤ Real.log ((M*T:ℕ):ℝ) at hlog
  have pos : 0 < Real.log ((M*T:ℕ):ℝ) := lt_of_lt_of_le (by positivity) hlog
  rw [Nat.floor_natCast] at h
  have bound : (1000:ℝ)*Nat.primeCounting (M*T) ≤ T := by
    calc
      _ ≤ 1000*(C*((M*T:ℕ):ℝ)/Real.log ((M*T:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by
        rw [←mul_div_assoc, div_le_iff₀ pos]
        calc
          _ = (T:ℝ)*(1000*C*M) := by rw [Nat.cast_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  exact_mod_cast bound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R2.H1.lean#L352-L386 (via LTS Wiki)
private lemma card_filter_dvd_sub_le (M b p L : ℕ) (_hM : 0 < M) (hp : p.Prime) (hcop : Nat.Coprime M p)
    (hbM : b ≤ M) :
    ((Finset.range L).filter (fun t => p ∣ M * (t + 1) - b)).card ≤ L / p + 1 := by
  have hp_pos : 0 < p := hp.pos
  refine (Finset.card_le_card_of_injOn (· / p) (t := Finset.range (L / p + 1)) ?_ ?_).trans (by simp)
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
  · intro t₁ ht₁ t₂ ht₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this ht₂ ht₁ hdiv.symm (le_of_not_ge hle)).symm
    have hsub1 : b ≤ M * (t₁ + 1) := hbM.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos _))
    have hsub2 : b ≤ M * (t₂ + 1) := hbM.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos _))
    have hd1 : p ∣ M * (t₁ + 1) - b := ht₁.2
    have hd2 : p ∣ M * (t₂ + 1) - b := ht₂.2
    have hle2 : M * (t₁ + 1) - b ≤ M * (t₂ + 1) - b :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left M (Nat.add_le_add_right hle 1)) b
    have hdiff : M * (t₂ - t₁) = (M * (t₂ + 1) - b) - (M * (t₁ + 1) - b) := by
      zify [hle, hsub1, hsub2, hle2]
      ring
    have hpd : p ∣ M * (t₂ - t₁) := hdiff ▸ Nat.dvd_sub hd2 hd1
    have hpt : p ∣ t₂ - t₁ := hcop.symm.dvd_of_dvd_mul_left hpd
    have hlt_p : t₂ - t₁ < p := by
      have h1 := Nat.div_add_mod t₁ p
      have h2 := Nat.div_add_mod t₂ p
      change t₁ / p = t₂ / p at hdiv
      rw [hdiv] at h1
      have hm1 := Nat.mod_lt t₁ hp_pos
      have hm2 := Nat.mod_lt t₂ hp_pos
      omega
    have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hpt hlt_p
    omega

private theorem cast_div_upper {T p : ℕ} (hp : 0 < p) :
    ((T / p : ℕ) : ℝ) ≤ (T : ℝ)*(p:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<p)]
  exact_mod_cast Nat.div_mul_le_self T p

private theorem total_upper (T : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (hc : 1000*P.card ≤ T) (hs : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 71/100) :
    8*(T/1000+∑ p ∈ P, (T/p+1)) ≤ 7*T := by
  have hdiv : ((∑ p ∈ P, T / p : ℕ) : ℝ) ≤ (T:ℝ)*(71/100) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ P, (T:ℝ)*(p:ℝ)⁻¹ :=
        sum_le_sum fun p h => cast_div_upper (hp p h)
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hdiv' : 100 * (∑ p ∈ P, T / p) ≤ 71 * T := by
    have h : (100:ℝ)*((∑ p ∈ P, T / p : ℕ) : ℝ) ≤ 71*T := by linarith
    exact_mod_cast h
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

theorem band_estimate :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3.H1 := by
  intro k M hM
  have pos : 0 < M := by omega
  obtain ⟨R, hR⟩ := eventually_atTop.1 full_window
  obtain ⟨N, hN⟩ := eventually_atTop.1 (sparse M pos)
  refine ⟨max N (1000*(max R M)^4), fun m hm i hi => ?_⟩
  let T := 4^m
  have hT : max N (1000*(max R M)^4) ≤ T := hm.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  let r := Nat.sqrt (Nat.sqrt (M*T/1000))
  have spec (n : ℕ) : n ≤ r ↔ n^4 ≤ M*T/1000 := by
    dsimp [r]
    rw [Nat.le_sqrt', Nat.le_sqrt', ←pow_mul]
  have hr : max R M ≤ r := by
    apply (spec _).2
    have := Nat.le_mul_of_pos_left T pos
    omega
  have lo := (spec r).mp le_rfl
  have hi : M*T ≤ 16000*r^4 := by
    have high : M*T/1000 < (r+1)^4 := lt_of_not_ge (fun h => by
      have := (spec _).mpr h
      omega)
    calc
      _ ≤ 1000*(r+1)^4 := by omega
      _ ≤ 1000*(2*r)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  let P := (Ioc (r^2) (M*T)).filter Nat.Prime
  let F := fun p : ℕ => (range T).filter (fun t => p ∣ M*(t+1)-(i+1))
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (mem_filter.mp h).2
  have hc : 1000*P.card ≤ T := by
    apply le_trans _ (hN T (by omega))
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp h).1).2,hp p h⟩
  have hs : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 71/100 := by
    apply le_trans _ (hR r (by omega))
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p h
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u.trans hi⟩,hp p h⟩
  apply le_trans _ (total_upper T P (fun p h => (hp p h).pos) hc hs)
  apply Nat.mul_le_mul_left
  apply le_trans _ (show ((range (T/1000)) ∪ (P.biUnion F)).card ≤ T/1000 +
      ∑ p ∈ P, (T/p + 1) from ?_)
  · apply card_le_card
    intro t ht
    obtain ⟨ht,p,prime,hd,hpow⟩ := mem_filter.mp ht
    by_cases small : t < T/1000
    · exact mem_union_left _ (mem_range.mpr small)
    have hlt : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M (mem_range.mp ht)
    have hgt : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have nlb : r^4 ≤ M*(t+1)-1 := by
      have := Nat.mul_lt_mul_of_pos_left (show T < 1000*(t+1) by omega) pos
      rw [←mul_assoc M 1000, mul_comm M 1000, mul_assoc 1000] at this
      omega
    have lower : r^2 < p := by
      by_contra! h
      have hh := Nat.pow_le_pow_left h 2
      rw [←pow_mul] at hh
      norm_num at hh
      omega
    rw [Nat.sub_sub,show 1+i = i+1 by omega] at hd
    have upper : p ≤ M*T := le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨lower,upper⟩,prime⟩, mem_filter.mpr ⟨ht,hd⟩⟩)
  · apply le_trans (card_union_le _ _)
    rw [card_range]
    apply Nat.add_le_add_left
    apply le_trans card_biUnion_le
    apply sum_le_sum
    intro p h
    have prime := hp p h
    have big : M < p := by
      have := (mem_Ioc.mp (mem_filter.mp h).1).1
      have := Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 2)
      rw [pow_one] at this
      omega
    have cop : M.Coprime p :=
      (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos big)).symm
    exact card_filter_dvd_sub_le M (i+1) p T pos prime cop (by omega)

end Erdos396Dyadic

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3.H1 :=
  Erdos396Dyadic.band_estimate
