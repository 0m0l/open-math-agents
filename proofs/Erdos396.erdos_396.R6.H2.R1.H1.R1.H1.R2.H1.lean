import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos396.erdos_396.R6.H2.R1.H1.R1.H1.R1.H1.lean (LTS ed5baad). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos396.erdos_396.R6.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

/-! Select one prime in each of u disjoint power intervals. Each interval
has reciprocal mass bounded below, and the largest prime recovers the
last factor. The integer root defining the bands ensures small cofactors
at every sufficiently large scale. -/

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

open Finset Nat Filter FirstMomentMedium396 FirstMomentMertens396
open scoped Topology

namespace ProductBands396

-- Each new band lies entirely above the previous ones. Factorization
-- at the largest prime recovers the last coordinate uniquely.
private theorem bands (M a k : ℕ) (hM : 0 < M) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∃ S : Finset ℕ, b ≤ ∑ d ∈ S, (d:ℝ)⁻¹ ∧
        ∀ d ∈ S, (r^a)^k ≤ d ∧ d ≤ (r^(a+k))^k ∧ d.Coprime M ∧
          ∀ p : ℕ, p.Prime → p ∣ d → r^a < p ∧ p ≤ r^(a+k) := by
  induction k with
  | zero =>
    exact ⟨1, one_pos, Eventually.of_forall fun r => ⟨{1}, by simp, by
      intro d hd
      obtain rfl := mem_singleton.mp hd
      simp only [pow_zero, le_refl, true_and]
      refine ⟨by simp, ?_⟩
      intro p hp h
      exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one h))⟩⟩
  | succ k ih =>
    obtain ⟨b,hb,hS⟩ := ih
    let L := Real.log (((a+k+1:ℕ):ℝ)/(a+k:ℕ))
    have hL : 0 < L := Real.log_pos (by
      rw [one_lt_div (by positivity)]
      exact_mod_cast Nat.lt_succ_self _)
    have hlim := poly_window 1 1 (a+k) (a+k+1) one_pos one_pos (by omega) (by omega) (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      simp only [one_mul, ← pow_mul]
      exact ⟨Nat.pow_le_pow_right hr (by omega), Nat.pow_le_pow_right hr (by omega)⟩)
    refine ⟨L/2*b, by positivity, ?_⟩
    filter_upwards [hS, hlim.eventually (lt_mem_nhds (show L/2 < L by linarith)),
      eventually_ge_atTop (M+1)] with r hS hr hrM
    obtain ⟨S,hs,hsd⟩ := hS
    simp only [one_mul] at hr
    let P := (Ioc (r^(a+k)) (r^(a+k+1))).filter Nat.Prime
    have pr : 0 < r := by omega
    have hpow := Nat.pow_le_pow_right pr (show a ≤ a+k by omega)
    have hstep := Nat.pow_le_pow_right pr (show a+k ≤ a+k+1 by omega)
    let f := fun t : ℕ × ℕ => t.1 * t.2
    have hinj : Set.InjOn f ↑(P ×ˢ S) := by
      rintro ⟨p,d⟩ hm ⟨q,e⟩ hn heq
      change p*d = q*e at heq
      obtain ⟨hp,hd⟩ := mem_product.mp hm
      obtain ⟨hq,he⟩ := mem_product.mp hn
      obtain ⟨hpw,hp⟩ := mem_filter.mp hp
      obtain ⟨_,hq⟩ := mem_filter.mp hq
      have ep : p = q := by
        rcases hp.dvd_mul.mp (show p ∣ q*e by rw [← heq]; exact dvd_mul_right _ _) with h|h
        · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h
        · exact False.elim (not_lt.mpr ((hsd e he).2.2.2 p hp h).2 (mem_Ioc.mp hpw).1)
      subst q
      exact Prod.ext rfl (Nat.mul_left_cancel hp.pos heq)
    refine ⟨(P ×ˢ S).image f, ?_, ?_⟩
    · rw [sum_image hinj, sum_product]
      change L/2 < ∑ p ∈ P, (p:ℝ)⁻¹ at hr
      apply le_trans (mul_le_mul hr.le hs hb.le (by positivity))
      simp only [sum_mul, mul_sum, f, Nat.cast_mul, mul_inv]
      exact le_of_eq sum_comm
    · intro d hd
      obtain ⟨⟨p,e⟩,hpe,rfl⟩ := mem_image.mp hd
      obtain ⟨hp,he⟩ := mem_product.mp hpe
      obtain ⟨hpw,hp⟩ := mem_filter.mp hp
      obtain ⟨hp1,hp2⟩ := mem_Ioc.mp hpw
      obtain ⟨he1,he2,he3,he4⟩ := hsd e he
      change (r^a)^(k+1) ≤ p*e ∧ p*e ≤ _ ∧ Coprime (p*e) M ∧ _
      refine ⟨by rw [Nat.pow_succ']; exact Nat.mul_le_mul (hpow.trans hp1.le) he1, ?_, ?_, ?_⟩
      · rw [← add_assoc, Nat.pow_succ']
        exact Nat.mul_le_mul hp2 (he2.trans (Nat.pow_le_pow_left hstep _))
      · apply Nat.Coprime.mul_left _ he3
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have h := Nat.le_of_dvd hM hd
        have hl : r ≤ r^a := by simpa using Nat.pow_le_pow_right pr ha
        omega
      · intro q hq h
        rcases hq.dvd_mul.mp h with h | h
        · have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          subst q
          exact ⟨lt_of_le_of_lt hpow hp1, by rwa [← add_assoc]⟩
        · exact ⟨(he4 q hq h).1, by rw [← add_assoc]; exact (he4 q hq h).2.trans hstep⟩

end ProductBands396

open scoped Classical
private theorem rich_products : ∀ M u : ℕ, 0 < M → 0 < u →
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ T ≥ N,
    let D := (range T).filter fun d => 0 < d ∧ 2*d ≤ T ∧ d.Coprime M ∧
      (T/d)^u ≤ T ∧ ∀ p : ℕ, p.Prime → p ∣ d → p^u ≤ T ∧ T < p^(u+1)
    b ≤ ∑ d ∈ D, (1 : ℝ) / d := by
  classical
  intro M u hM hu
  let a := u*u+1
  let e := (a+u)*u
  have he : 0 < e := by unfold e; positivity
  have hgap : e + 1 = a*(u+1) := by unfold e a; ring
  obtain ⟨b,hb,hS⟩ := ProductBands396.bands M a u hM (by unfold a; omega)
  obtain ⟨R,hR⟩ := eventually_atTop.1 hS
  refine ⟨b,hb,2 * (max R (2*2^e))^e,?_⟩
  intro T hT
  let r := nthRoot e (T/2)
  have hr : max R (2*2^e) ≤ r :=
    (Nat.le_nthRoot_iff he.ne').2 (by omega)
  have hr1 : 0 < r := lt_of_lt_of_le (by positivity : 0 < 2*2^e) (by omega)
  have lo : r^e ≤ T/2 := (Nat.le_nthRoot_iff he.ne').1 (le_refl r)
  have hi : T/2 < (r+1)^e := lt_of_not_ge (fun h =>
    (not_lt.mpr ((Nat.le_nthRoot_iff he.ne').2 h) (Nat.lt_succ_self r)))
  have ht : T < (r^a)^(u+1) := by
    calc
      T < 2 * (r+1)^e := by omega
      _ ≤ 2 * (2*r)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (2*2^e) * r^e := by rw [mul_pow, mul_assoc]
      _ ≤ r * r^e := Nat.mul_le_mul_right _ (by omega)
      _ = (r^a)^(u+1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, hgap, pow_mul]
  obtain ⟨S,hs,hsd⟩ := hR r (by omega)
  dsimp only
  simp only [one_div]
  refine hs.trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
  intro d hd
  obtain ⟨h1,h2,h3,h4⟩ := hsd d hd
  have hpos : 0 < d := lt_of_lt_of_le (by positivity) h1
  have h2' : d ≤ T/2 := h2.trans (by rw [← pow_mul]; exact lo)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hpos, by omega, h3, ?_, ?_⟩
  · have hq : T/d < r^a := by
      by_contra! h
      rw [pow_succ] at ht
      exact ht.not_ge ((Nat.mul_le_mul h1 h).trans (Nat.mul_div_le T d))
    exact (Nat.pow_le_pow_left hq.le u).trans (by omega)
  · intro p hp hpd
    obtain ⟨hp1,hp2⟩ := h4 p hp hpd
    exact ⟨(Nat.pow_le_pow_left hp2 u).trans (by rw [← pow_mul]; exact lo.trans (Nat.div_le_self _ _)),
      ht.trans_le (Nat.pow_le_pow_left hp1.le _)⟩

open scoped Classical

-- Count a progression of admissible cofactors 1 + M*i directly.
private theorem progression_multiples : ∀ M T d : ℕ, 0 < M → 0 < d → 2*d ≤ T →
  (T : ℝ) / (2 * M) * (1 / d) ≤
    ((range T).filter fun n => 0 < n ∧ ∃ m : ℕ, n = d*m ∧ m.Coprime M).card := by
  intro M T d hM hd hT
  let K := (T-d-1)/(d*M) + 1
  have hDM : 0 < d*M := Nat.mul_pos hd hM
  have hsize : T ≤ 2*M*d*K := by
    have h : T-d-1 < d*M*K := Nat.lt_mul_div_succ _ hDM
    rw [show 2*M*d*K = 2*(d*M*K) by ring]
    omega
  have hlow : (T : ℝ) / (2 * M) * (1 / d) ≤ (K : ℝ) := by
    rw [← div_mul_eq_div_mul_one_div, div_le_iff₀ (by positivity)]
    rw [mul_comm (K : ℝ)]
    exact_mod_cast hsize
  apply hlow.trans
  rw [← card_range K]
  norm_cast
  apply Finset.card_le_card_of_injOn (fun i => d * (M*i+1))
  · intro i hi
    have hle : d*M*i ≤ T-d-1 := by
      have hh : i ≤ (T-d-1)/(d*M) := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_le _ _)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, by positivity, M*i+1, rfl, ?_⟩
    · change d * (M*i+1) < T
      rw [mul_add, mul_one, ← mul_assoc]
      omega
    · exact (Nat.coprime_mul_left_add_left 1 M i).mpr (Nat.coprime_one_left M)
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd h))

-- Counting rough divisors by submultisets of prime factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.H3.lean
private theorem rough_overlap : ∀ u T : ℕ, ∀ D S : Finset ℕ,
  (∀ d ∈ D, 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → T < p^(u+1)) →
  (∀ n ∈ S, 0 < n ∧ n < T) →
  (∑ d ∈ D, (S.filter fun n => d ∣ n).card) ≤ 2^u * S.card := by
  intro u T D S hD hS
  have key : ∀ n ∈ S, (D.filter (fun d => d ∣ n)).card ≤ 2 ^ u := by
    intro n hn
    obtain ⟨hn0, hnT⟩ := hS n hn
    set Ms : Multiset ℕ := Multiset.filter (fun p => T < p ^ (u + 1)) (n.primeFactorsList : Multiset ℕ)
      with hMs
    have hcardM : Multiset.card Ms ≤ u := by
      by_contra h
      push Not at h
      have hle : Ms ≤ (n.primeFactorsList : Multiset ℕ) := Multiset.filter_le _ _
      have hprod_dvd : Ms.prod ∣ n := by
        have := Multiset.prod_dvd_prod_of_le hle
        rwa [Multiset.prod_coe, Nat.prod_primeFactorsList (by omega)] at this
      have hprod_le : Ms.prod ≤ n := Nat.le_of_dvd hn0 hprod_dvd
      have hpow : (T + 1) ^ (Multiset.card Ms) ≤ (Ms.map (fun p => p ^ (u + 1))).prod := by
        have := Multiset.pow_card_le_prod (s := Ms.map (fun p => p ^ (u + 1))) (a := T + 1) (by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
          have := (Multiset.mem_filter.mp hp).2
          omega)
        rwa [Multiset.card_map] at this
      have hmp : (Ms.map (fun p => p ^ (u + 1))).prod = Ms.prod ^ (u + 1) := by
        simpa using (Multiset.prod_map_pow (m := Ms) (f := fun p => p) (n := u + 1))
      have h1 : (T + 1) ^ (u + 1) ≤ (T + 1) ^ (Multiset.card Ms) :=
        Nat.pow_le_pow_right (by omega) h
      have h2 : Ms.prod ^ (u + 1) ≤ n ^ (u + 1) := Nat.pow_le_pow_left hprod_le _
      have h3 : n ^ (u + 1) < (T + 1) ^ (u + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    calc (D.filter (fun d => d ∣ n)).card ≤ (Multiset.powerset Ms).toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun d => (d.primeFactorsList : Multiset ℕ)) ?_ ?_
          · intro d hd
            simp only [Finset.mem_coe, Finset.mem_filter] at hd
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
            rw [hMs, Multiset.le_filter]
            refine ⟨Multiset.coe_le.mpr (Nat.primeFactorsList_sublist_of_dvd hd.2 (by omega)).subperm, ?_⟩
            intro a ha
            have ha' : a ∈ d.primeFactorsList := Multiset.mem_coe.mp ha
            exact (hD d hd.1).2 a (Nat.prime_of_mem_primeFactorsList ha')
              (Nat.dvd_of_mem_primeFactorsList ha')
          · intro d₁ hd₁ d₂ hd₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
            have hp : d₁.primeFactorsList.Perm d₂.primeFactorsList := Multiset.coe_eq_coe.mp heq
            have e1 := Nat.prod_primeFactorsList (hD d₁ hd₁.1).1.ne'
            have e2 := Nat.prod_primeFactorsList (hD d₂ hd₂.1).1.ne'
            rw [← e1, ← e2]
            exact hp.prod_eq
      _ ≤ Multiset.card (Multiset.powerset Ms) := Multiset.toFinset_card_le _
      _ = 2 ^ Multiset.card Ms := Multiset.card_powerset _
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hcardM
  have swap : ∑ d ∈ D, (S.filter fun n => d ∣ n).card = ∑ n ∈ S, (D.filter fun d => d ∣ n).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [swap]
  calc ∑ n ∈ S, (D.filter fun d => d ∣ n).card ≤ ∑ n ∈ S, 2 ^ u := Finset.sum_le_sum key
    _ = 2 ^ u * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

-- Adapted from the rough-divisor double count.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.lean
private theorem lower_count : ∀ M u : ℕ, 0 < M → 0 < u →
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ T ≥ N,
    c * T ≤ ((range T).filter fun n => n.Coprime M ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T).card := by
  classical
  intro M u hM hu
  obtain ⟨b, hb, N, hN⟩ := rich_products M u hM hu
  refine ⟨b / (2 * M * (2:ℝ)^u), by positivity, N, ?_⟩
  intro T hT
  let D := (range T).filter fun d => 0 < d ∧ 2*d ≤ T ∧ d.Coprime M ∧
    (T/d)^u ≤ T ∧ ∀ p : ℕ, p.Prime → p ∣ d → p^u ≤ T ∧ T < p^(u+1)
  let S := (range T).filter fun n => 0 < n ∧ n.Coprime M ∧
    ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  have bound := rough_overlap u T D S (by
    intro d hd
    have h := (mem_filter.mp hd).2
    exact ⟨h.1, fun p hp hpd => (h.2.2.2.2 p hp hpd).2⟩) (by
    intro n hn
    exact ⟨(mem_filter.mp hn).2.1, mem_range.mp (mem_filter.mp hn).1⟩)
  have each (d : ℕ) (hd : d ∈ D) :
      (T : ℝ) / (2*M) * (1 / d) ≤ ((S.filter fun n => d ∣ n).card : ℝ) := by
    obtain ⟨hdpos, hsize, hcop, hsmall, hprime⟩ := (mem_filter.mp hd).2
    apply (progression_multiples M T d hM hdpos hsize).trans
    exact_mod_cast (card_le_card (show ((range T).filter fun n =>
      0 < n ∧ ∃ m : ℕ, n = d*m ∧ m.Coprime M) ⊆ S.filter (fun n => d ∣ n) from by
      intro n hn
      obtain ⟨hlt, hnpos, m, rfl, hm⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hlt, hnpos, hcop.mul_left hm, ?_⟩,
        dvd_mul_right d m⟩
      intro p hp hpd
      rcases hp.dvd_mul.mp hpd with h | h
      · exact (hprime p hp h).1
      · have hmpos : 0 < m := Nat.pos_of_mul_pos_left hnpos
        have hmt : m ≤ T/d := (Nat.le_div_iff_mul_le hdpos).mpr
          (by simpa [Nat.mul_comm] using (mem_range.mp hlt).le)
        exact (Nat.pow_le_pow_left ((Nat.le_of_dvd hmpos h).trans hmt) _).trans hsmall))
  have hl := mul_le_mul_of_nonneg_left (hN T hT)
    (show 0 ≤ (T : ℝ) / (2*M) by positivity)
  change (T : ℝ) / (2*M) * b ≤ _ * (∑ d ∈ D, (1 : ℝ) / d) at hl
  rw [mul_sum] at hl
  have hsum := hl.trans (sum_le_sum each)
  have hreal : (∑ d ∈ D, ((S.filter fun n => d ∣ n).card : ℝ)) ≤
      (2 : ℝ)^u * S.card := by exact_mod_cast bound
  have hfinal := hsum.trans hreal
  have hScard : S.card ≤ ((range T).filter fun n => n.Coprime M ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T).card := by
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
  apply le_trans _ (by exact_mod_cast hScard : (S.card : ℝ) ≤ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hfinal
  linarith only [hfinal]

-- Apply the count at T/2. For T ≥ 2 we have T/2 ≥ T/3 in the reals
-- after casting the natural quotient.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2.H1 := by
  intro M s hM hs
  obtain ⟨c, hc, N, hN⟩ := lower_count M s hM (by omega)
  refine ⟨c / 3, by positivity, max 2 (2*N), ?_⟩
  intro T hT
  have hthird : (T : ℝ) ≤ 3 * ((T/2 : ℕ) : ℝ) := by
    exact_mod_cast (show T ≤ 3 * (T/2) by omega)
  have hc' : c / 3 * (T : ℝ) ≤ c * ((T/2 : ℕ) : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hthird hc.le]
  apply (hc'.trans (hN (T/2) (by omega))).trans
  norm_cast
  apply card_le_card
  intro n hn
  obtain ⟨hr, hcop, hall⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hr, hcop, mem_smoothNumbers'.mpr ?_⟩
  intro p hp hpn
  exact Nat.lt_succ_of_le ((le_nthRoot_iff (by omega : s ≠ 0)).mpr
    ((hall p hp hpn).trans (Nat.div_le_self T 2)))
