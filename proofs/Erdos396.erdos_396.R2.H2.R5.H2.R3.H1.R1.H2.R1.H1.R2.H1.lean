import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R1.H1,
-- solved in proofs/Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1.H2.R1.H1.R1.H1.lean (LTS f1c780f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f1c780fe0d8f9d6df1fcd27728d6f3bf4156c874/proofs/Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
Discard T/100 initial terms. On the remaining terms, every exceptional
prime lies in the band x < 100 p² and p⁴ ≤ x³, where x = MT. There is
at most one hit per residue period of each prime. The band fits inside
(r², 1000 r³] for r the integer fourth root of x/100, so its reciprocal
sum is eventually below 0.42. Counting the band primes also controls
the rounding cost by T/100.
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

namespace Erdos396Band

open Finset Filter FirstMomentMertens396 FirstMomentMedium396
open scoped Topology Classical

-- The two intermediate estimates follow the parallel decomposition in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1.H2.R1.H1.R2.H1.R1.lean
/-- Discard an initial segment and bound the remaining residue classes prime by prime. -/
private def Cover : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let x := M * T
  let P := (range (x + 1)).filter (fun p => Nat.Prime p ∧ x < 100 * p ^ 2 ∧ p ^ 4 ≤ x ^ 3)
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
  ((range T).filter E).card ≤ T / 100 + ∑ p ∈ P, (T / p + 1)

/-- The reciprocal-prime sum on a fixed power interval, including rounding costs. -/
private def Harmonic : Prop := ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ T ≥ N,
  let x := M * T
  let P := (range (x + 1)).filter (fun p => Nat.Prime p ∧ x < 100 * p ^ 2 ∧ p ^ 4 ≤ x ^ 3)
  100 * (∑ p ∈ P, (T / p + 1)) ≤ 43 * T

private theorem cover_bound : Cover := by
  classical
  intro k M hM
  refine ⟨100*M, ?_⟩
  intro T hT x P n E
  let S (p : ℕ) := (range T).filter (fun t => M*(t+1) ≡ k+2 [MOD p])
  have lower (t : ℕ) : k+2 < M*(t+1) :=
    hM.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  -- For t outside the initial segment, n(t)+1 > x/100.
  have cover : (range T).filter E ⊆ range (T/100) ∪ P.biUnion S := by
    intro t ht
    obtain ⟨htr, p, hp, hd, hp2, hp4⟩ := mem_filter.mp ht
    have htx : M*(t+1) ≤ x := Nat.mul_le_mul_left M (mem_range.mp htr)
    have hnt : n t + 1 = M*(t+1) := by
      have := lower t
      dsimp [n]
      omega
    have := lower t
    apply mem_union.mpr
    by_cases h : t < T/100
    · exact Or.inl (mem_range.mpr h)
    right
    have hpx : p ≤ x := by
      have := Nat.le_of_dvd (show 0 < n t - (k+1) by omega) hd
      omega
    have hxp : x < 100*p^2 := by
      have hh := Nat.mul_lt_mul_of_pos_left
        (show T < 100*(t+1) by omega) (show 0 < M by omega)
      rw [mul_left_comm M 100] at hh
      rw [sq]
      omega
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hxp,
        hp4.trans (Nat.pow_le_pow_left (by omega) _)⟩, ?_⟩
    refine mem_filter.mpr ⟨htr, Nat.ModEq.symm ?_⟩
    rw [Nat.modEq_iff_dvd' (lower t).le]
    rwa [show M*(t+1)-(k+2)=n t-(k+1) by omega]
  -- Every retained prime exceeds M. Thus the quotient t/p determines
  -- t uniquely within its single admissible residue class.
  have bound (p : ℕ) (hp : p ∈ P) : (S p).card ≤ T/p+1 := by
    obtain ⟨_,hprime,hbig,_⟩ := mem_filter.mp hp
    have hpx : M < p := by
      by_contra! h
      have hm := Nat.mul_le_mul_left M hT
      have hh := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h 2)
      rw [mul_left_comm M 100] at hm
      rw [sq M] at hh
      exact hbig.not_ge (hh.trans hm)
    have hco := hprime.coprime_iff_not_dvd.mpr
      (fun h => hpx.not_ge (Nat.le_of_dvd (show 0 < M by omega) h))
    rw [← card_range (T/p+1)]
    apply card_le_card_of_injOn (fun t => t/p)
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le))
    · intro t ht u hu heq
      have h := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hco
      have hr : t % p = u % p := Nat.ModEq.add_right_cancel' 1 h
      change t / p = u / p at heq
      have hd := Nat.mod_add_div t p
      rw [hr, heq, Nat.mod_add_div] at hd
      exact hd.symm
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum bound)) _

private theorem outer_window :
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

private theorem in_window {x p r : ℕ}
    (hr : 1 ≤ r) (lo : r^4 ≤ x / 100) (hi : x / 100 < (r+1)^4)
    (hp : x < 100 * p ^ 2) (hp' : p ^ 4 ≤ x ^ 3) :
    r^2 < p ∧ p ≤ 1000*r^3 := by
  have hx : x ≤ 1600*r^4 := by
    calc
      x ≤ 100*(r+1)^4 := by omega
      _ ≤ 100*(2*r)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  constructor
  · by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    rw [←pow_mul] at hh
    norm_num at hh
    omega
  · apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      p^4 ≤ x^3 := hp'
      _ ≤ (1600*r^4)^3 := Nat.pow_le_pow_left hx _
      _ ≤ (1000*r^3)^4 := by ring_nf; omega

private theorem cast_div_upper {T p : ℕ} (hp : 0 < p) :
    ((T / p : ℕ) : ℝ) ≤ (T : ℝ)*(p:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<p)]
  exact_mod_cast Nat.div_mul_le_self T p

private theorem band_estimate : Harmonic := by
  intro M hM
  obtain ⟨R, hR⟩ := eventually_atTop.1 outer_window
  refine ⟨100*(max R (1000*M))^4, fun T hT => ?_⟩
  let x := M*T
  let P := (range (x+1)).filter (fun p => Nat.Prime p ∧ x < 100*p^2 ∧ p^4 ≤ x^3)
  let r := Nat.sqrt (Nat.sqrt (x/100))
  have spec (n : ℕ) : n ≤ r ↔ n^4 ≤ x/100 := by
    dsimp [r]
    rw [Nat.le_sqrt', Nat.le_sqrt', ←pow_mul]
  have hr : max R (1000*M) ≤ r := by
    apply (spec _).2
    have hh : T ≤ x := Nat.le_mul_of_pos_left _ hM
    omega
  have lo := (spec r).mp le_rfl
  have hi : x / 100 < (r+1)^4 := lt_of_not_ge (fun h => by
    have := (spec _).mpr h
    omega)
  have incl : P ⊆ (Ioc (r^2) (1000*r^3)).filter Nat.Prime := by
    intro p hp
    obtain ⟨_, hp, h1, h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr (in_window (by omega) lo hi h1 h2), hp⟩
  have hsum : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 42/100 := by
    apply le_trans _ (hR r (by omega))
    exact sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
  have hcard : 100*P.card ≤ T := by
    have hc : P.card ≤ 1000*r^3 := by
      have := card_le_card (Subset.trans incl (filter_subset _ _))
      rw [Nat.card_Ioc] at this
      omega
    apply Nat.le_of_mul_le_mul_left _ hM
    calc
      M*(100*P.card) ≤ M*(100*(1000*r^3)) := by gcongr
      _ = 100*((1000*M)*r^3) := by ring
      _ ≤ 100*(r*r^3) := by gcongr; omega
      _ = 100*r^4 := by ring
      _ ≤ x := by omega
  have hdiv : ((∑ p ∈ P, T / p : ℕ) : ℝ) ≤ (T:ℝ)*(42/100) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ P, (T:ℝ)*(p:ℝ)⁻¹ := sum_le_sum fun p hp =>
        cast_div_upper (mem_filter.mp hp).2.1.pos
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hdiv' : 100 * (∑ p ∈ P, T / p) ≤ 42 * T := by
    have h : (100:ℝ)*((∑ p ∈ P, T / p : ℕ) : ℝ) ≤ 42*T := by linarith
    exact_mod_cast h
  change 100 * (∑ p ∈ P, (T / p + 1)) ≤ 43 * T
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

end Erdos396Band

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2.H1 := by
  intro k M hM
  obtain ⟨A, ha⟩ := Erdos396Band.cover_bound k M hM
  obtain ⟨B, hb⟩ := Erdos396Band.band_estimate M (by omega)
  refine ⟨max A B, fun T ht => ?_⟩
  have h := ha T (by omega)
  have g := hb T (by omega)
  dsimp only at h g ⊢
  omega
