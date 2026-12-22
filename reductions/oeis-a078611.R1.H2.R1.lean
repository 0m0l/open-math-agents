import OMAReductions.R_oeis_a078611_R1
import Mathlib

-- Credit: @Aranduil
-- Off-diagonal divisor switching with the moving cofactor endpoint retained.
-- The two-fifths cutoff keeps the ordinary divisor d below square root.
-- The Mobius identity is inspired by Huang--Li, arXiv:2005.03811, section 3.
namespace OMA.R_oeis_a078611_R1_H2_R1
open Finset ArithmeticFunction

/-- One-sided estimate for ordinary prime weights in residue classes.
The Mobius weights outside the innermost sum depend only on its moduli. -/
def H1 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime →
    (∀ q r : ℕ, q.Prime → r.Prime → q+r=2*p → q%8=p%8) →
    let N := 2*p
    let D := Nat.nthRoot 5 (N^2)
    let P := (range p).filter (fun q => q.Prime ∧ q%8=p%8)
    let J : ℝ := 2*(∏ l ∈ (Nat.primesLE D).erase 2, (1-1/((l:ℝ)-1)^2))
    let Z := ∑ q ∈ P with 9 ∣ N-q, Real.log q
    J*((∑ q ∈ P, Real.log q)-Z/3) ≤ (∑ d ∈ Icc 1 D, (-(moebius d:ℝ)*Real.log d)*
      ∑ b ∈ Icc 1 (Nat.sqrt N), (moebius b:ℝ)*
        ∑ q ∈ P with q ≡ N [MOD Nat.lcm d (b^2)], Real.log q)

/-- One-sided estimate for the shifted Mobius sum; its reference mean is
the actual signed mass. It may have a nonzero bias. -/
def H2 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime →
    (∀ q r : ℕ, q.Prime → r.Prime → q+r=2*p → q%8=p%8) →
    let N := 2*p
    let D := Nat.nthRoot 5 (N^2)
    let P := (range p).filter (fun q => q.Prime ∧ q%8=p%8)
    let J : ℝ := 2*(∏ l ∈ (Nat.primesLE D).erase 2, (1-1/((l:ℝ)-1)^2))
    let Z := ∑ q ∈ P with 9 ∣ N-q, Real.log q
    (∑ k ∈ Icc 1 (N/(D+1)), (moebius k:ℝ)*
      ∑ q ∈ P with q ≡ N [MOD k] ∧ q+(D+1)*k ≤ N,
        (moebius (N-q):ℝ)*Real.log q*Real.log ((N-q)/k:ℕ)) ≤ J*((∑ q ∈ P, (moebius (N-q):ℝ)*Real.log q)+Z/3)



/-- Complementary divisor identity, including nonsquarefree m. -/
lemma mobility {m k : ℕ} (hk : k ∣ m) :
    (moebius m : ℝ)^2 * (moebius (m/k):ℝ) = (moebius m:ℝ)*(moebius k:ℝ) := by
  by_cases hs : Squarefree m
  · have hfac := Nat.mul_div_cancel' hk
    have hc : k.Coprime (m/k) := Nat.coprime_of_squarefree_mul (by rwa [hfac])
    have hmul := isMultiplicative_moebius.map_mul_of_coprime hc
    rw [hfac] at hmul
    have h1 := moebius_sq_eq_one_of_squarefree hs
    have h2 := moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hk)
    exact_mod_cast (show moebius m^2*moebius (m/k)=moebius m*moebius k by
      rw [h1,one_mul,hmul]; nlinarith only [congrArg (· * moebius (m/k)) h2])
  · simp [moebius_eq_zero_of_not_squarefree hs]

/-- At every cutoff D, the squarefree divisor split detects primes exactly.
The cutoff on k is strict and depends on m. -/
lemma hyperbola (m D : ℕ) :
    (∑ d ∈ m.divisors with d ≤ D, -(moebius m:ℝ)^2 * (moebius d:ℝ)*Real.log d) -
    (∑ k ∈ m.divisors with D*k < m, (moebius m:ℝ)*(moebius k:ℝ)*Real.log (m/k:ℕ)) =
    if m.Prime then Real.log m else 0 := by
  classical
  let f := fun d : ℕ => (moebius m:ℝ)^2*(moebius d:ℝ)*Real.log d
  have large :
      (∑ k ∈ m.divisors with D*k < m, (moebius m:ℝ)*(moebius k:ℝ)*Real.log (m/k:ℕ)) =
      ∑ d ∈ m.divisors with D < d, f d := by
    rw [sum_filter,sum_filter,← Nat.sum_div_divisors m (fun d => if D < d then f d else 0)]
    apply sum_congr rfl
    intro k hk
    have hd := Nat.dvd_of_mem_divisors hk
    have hpos := Nat.pos_of_mem_divisors hk
    have he := Nat.div_mul_cancel hd
    have cond : D*k < m ↔ D < m/k := by
      rw [← he] at ⊢
      simp [hpos.ne',hpos]
    by_cases h : D*k < m
    · simp [h,cond.mp h,f,mobility hd]
    · simp [h,mt cond.mpr h]
  have split := sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ D) f
  simp only [not_le] at split
  have small : (∑ d ∈ m.divisors with d ≤ D, -(moebius m:ℝ)^2*(moebius d:ℝ)*Real.log d) =
      -(∑ d ∈ m.divisors with d ≤ D, f d) := by simp [f]
  have total : ∑ d ∈ m.divisors, f d = -(moebius m:ℝ)^2 * vonMangoldt m := by
    have hl : (∑ d ∈ m.divisors, (moebius d:ℝ)*Real.log d) = -vonMangoldt m := sum_moebius_mul_log_eq
    simp only [f,mul_assoc,←mul_sum,hl,mul_neg,neg_mul]
  have detect : (moebius m:ℝ)^2*vonMangoldt m = if m.Prime then Real.log m else 0 := by
    by_cases hm : m.Prime
    · have hsq : (moebius m:ℝ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hm.squarefree
      simp [hm,hsq,vonMangoldt_apply_prime hm]
    · rw [if_neg hm]
      by_cases hs : Squarefree m
      · have hp : ¬IsPrimePow m := fun h => hm (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,h⟩)
        simp [vonMangoldt_eq_zero_iff.mpr hp]
      · simp [moebius_eq_zero_of_not_squarefree hs]
  rw [small,large,←detect]
  linarith


/-- Interchange a sum indexed by a different divisor set at each q with
a uniformly bounded sum indexed by k. -/
lemma interchange {P K : Finset ℕ} (allowed : ℕ → Finset ℕ)
    (test : ℕ → ℕ → Prop) [∀ k, DecidablePred (test k)] (f : ℕ → ℕ → ℝ)
    (mem : ∀ q ∈ P, ∀ k, k ∈ allowed q ↔ k ∈ K ∧ test k q) :
    (∑ q ∈ P, ∑ k ∈ allowed q, f q k) =
    ∑ k ∈ K, ∑ q ∈ P with test k q, f q k := by
  classical
  calc
    _ = ∑ q ∈ P, ∑ k ∈ K, if test k q then f q k else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_filter]
      exact mem q hq k
    _ = _ := by rw [sum_comm]; simp only [sum_filter]

/-- The order on q in the cofactor sum depends on k. This records the
moving endpoint explicitly, including the case D divides m. -/
lemma aggregate {N D : ℕ} {P : Finset ℕ} (hlt : ∀ q ∈ P, q < N) :
    (∑ d ∈ Icc 1 D, (-(moebius d:ℝ)*Real.log d)*
      ∑ q ∈ P with q ≡ N [MOD d], (moebius (N-q):ℝ)^2*Real.log q) -
    (∑ k ∈ Icc 1 (N/(D+1)), (moebius k:ℝ)*
      ∑ q ∈ P with q ≡ N [MOD k] ∧ q+(D+1)*k ≤ N,
        (moebius (N-q):ℝ)*Real.log q*Real.log ((N-q)/k:ℕ)) =
    ∑ q ∈ P with (N-q).Prime, Real.log q*Real.log (N-q:ℕ) := by
  classical
  let f := fun q d : ℕ => Real.log q * (-(moebius (N-q):ℝ)^2*(moebius d:ℝ)*Real.log d)
  let g := fun q k : ℕ => Real.log q * ((moebius (N-q):ℝ)*(moebius k:ℝ)*Real.log ((N-q)/k:ℕ))
  let small := fun q => (N-q).divisors.filter (fun d => d ≤ D)
  let large := fun q => (N-q).divisors.filter (fun k => D*k < N-q)
  have hs := interchange (P:=P) (K:=Icc 1 D) small (fun d q => q ≡ N [MOD d]) f (by
    intro q hq k
    have hh := hlt q hq
    simp only [small,mem_filter,Nat.mem_divisors,mem_Icc,Nat.modEq_iff_dvd' hh.le]
    constructor
    · rintro ⟨⟨hd,_⟩,hle⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hle⟩,hd⟩
    · rintro ⟨⟨_,hk⟩,hd⟩; exact ⟨⟨hd,by omega⟩,hk⟩)
  have hl := interchange (P:=P) (K:=Icc 1 (N/(D+1))) large
    (fun k q => q ≡ N [MOD k] ∧ q+(D+1)*k ≤ N) g (by
    intro q hq k
    have hh := hlt q hq
    simp only [large,mem_filter,Nat.mem_divisors,mem_Icc,Nat.modEq_iff_dvd' hh.le]
    constructor
    · rintro ⟨⟨hd,_⟩,hk⟩
      have hkp := Nat.pos_of_dvd_of_pos hd (show 0 < N-q by omega)
      have hd' := Nat.div_mul_cancel hd
      have hdk : D < (N-q)/k := (Nat.mul_lt_mul_right hkp).mp (by rwa [hd'])
      have cap : (D+1)*k ≤ N-q := (Nat.mul_le_mul_right k (show D+1≤(N-q)/k by omega)).trans_eq hd'
      exact ⟨⟨hkp,(Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)⟩,hd,by omega⟩
    · rintro ⟨⟨hk,_⟩,hd,cap⟩
      rw [Nat.add_mul,one_mul] at cap
      exact ⟨⟨hd,by omega⟩,by omega⟩)
  have hsmall : (∑ d ∈ Icc 1 D, (-(moebius d:ℝ)*Real.log d)*
      ∑ q ∈ P with q ≡ N [MOD d], (moebius (N-q):ℝ)^2*Real.log q) =
      ∑ q ∈ P, ∑ d ∈ small q, f q d := by
    rw [hs]; apply sum_congr rfl
    intro d _; rw [mul_sum]; apply sum_congr rfl; intro q _; dsimp [f]; ring
  have hlarge : (∑ k ∈ Icc 1 (N/(D+1)), (moebius k:ℝ)*
      ∑ q ∈ P with q ≡ N [MOD k] ∧ q+(D+1)*k ≤ N,
        (moebius (N-q):ℝ)*Real.log q*Real.log ((N-q)/k:ℕ)) =
      ∑ q ∈ P, ∑ k ∈ large q, g q k := by
    rw [hl]; apply sum_congr rfl
    intro k _; rw [mul_sum]; apply sum_congr rfl; intro q _; dsimp [g]; ring
  rw [hsmall,hlarge,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro q hq
  dsimp only [f,g,small,large]
  rw [←mul_sum,←mul_sum,←mul_sub,hyperbola]
  split <;> simp_all

/-- The diagonal residue modulo 8 always contains a lower prime q for which
9 divides 2p-q. The largest representative needed in the reduced classes is 193. -/
lemma reserve_witness {p : ℕ} (hp : p.Prime) (hb : 193 < p) :
    ∃ q < p, q.Prime ∧ q%8=p%8 ∧ 9 ∣ 2*p-q := by
  let t := p%72
  have cop : p.Coprime 72 := hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 72) h; omega)
  have ht : t.Coprime 72 := by dsimp [t]; exact (Nat.mod_modEq p 72).gcd_eq.trans cop
  have table : ∀ a : Fin 72, a.val.Coprime 72 →
      ∃ s : Fin 194, s.val.Prime ∧ s.val%8=a.val%8 ∧ s.val%9=(2*a.val)%9 := by decide +kernel
  obtain ⟨s,hs,h8,h9⟩ := table ⟨t,Nat.mod_lt _ (by decide)⟩ ht
  have hsle := s.isLt
  have ht8 : t%8=p%8 := by dsimp [t]; omega
  have ht9 : (2*t)%9=(2*p)%9 := by dsimp [t]; omega
  refine ⟨s.val,by omega,hs,h8.trans ht8,?_⟩
  exact (Nat.modEq_iff_dvd' (by omega : s.val ≤ 2*p)).mp (h9.trans ht9)

/-- The Mobius twist loses the full mass of the guaranteed zeroes.
Both the bound and strict positivity are pointwise for p>193. -/
lemma reserve_bound {p : ℕ} (hp : p.Prime) (hb : 193 < p) :
    let P := (range p).filter (fun q => q.Prime ∧ q%8=p%8)
    let Z := ∑ q ∈ P with 9 ∣ 2*p-q, Real.log q
    0 < Z ∧
      (∑ q ∈ P, (moebius (2*p-q):ℝ)*Real.log q) + Z ≤ ∑ q ∈ P, Real.log q := by
  classical
  intro P Z
  obtain ⟨q,hqp,hq,h8,h9⟩ := reserve_witness hp hb
  have hm : q ∈ P := mem_filter.mpr ⟨mem_range.mpr hqp,hq,h8⟩
  have nn (a : ℕ) (ha : a∈P) : 0 ≤ Real.log a :=
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp ha).2.1.one_le)
  constructor
  · have hh : q ∈ P.filter (fun a => 9∣2*p-a) := mem_filter.mpr ⟨hm,h9⟩
    exact (Real.log_pos (by exact_mod_cast hq.one_lt)).trans_le
      (single_le_sum (fun a ha => nn a (mem_filter.mp ha).1) hh)
  · have zsum : Z = ∑ q ∈ P, if 9 ∣ 2*p-q then Real.log q else 0 := Finset.sum_filter ..
    rw [zsum,←sum_add_distrib]
    apply sum_le_sum
    intro a ha
    by_cases h : 9∣2*p-a
    · have hns : ¬Squarefree (2*p-a) :=
        fun hs => Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three h
      simp [h,moebius_eq_zero_of_not_squarefree hns]
    · have hmu : (moebius (2*p-a):ℝ) ≤ 1 := by
        exact_mod_cast (le_abs_self _).trans (abs_moebius_le_one (n:=2*p-a))
      simpa [h] using mul_le_mul_of_nonneg_right hmu (nn a ha)

/-- Strict positivity of the finite singular-series factor at the chosen cutoff. -/
lemma factor_pos (D : ℕ) :
    0 < 2*(∏ l ∈ (Nat.primesLE D).erase 2, (1-1/((l:ℝ)-1)^2)) := by
  apply mul_pos (by norm_num)
  apply prod_pos
  intro l hl
  obtain ⟨hne,hp⟩ := mem_erase.mp hl
  have lt : 3 ≤ l := by have := (Nat.mem_primesLE.mp hp).2.two_le; omega
  have h : (2:ℝ)≤(l:ℝ)-1 := by linarith only [show (3:ℝ)≤l by exact_mod_cast lt]
  have hh : 1<((l:ℝ)-1)^2 := by nlinarith [sq_nonneg ((l:ℝ)-3)]
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hh)

/-- The squarefree mask is exactly a sum over square divisors, even when the
bound N is larger than m. No prime powers have to be discarded as an error. -/
lemma square_divisor_sum {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (∑ b ∈ Icc 1 (Nat.sqrt N) with b^2 ∣ m, (moebius b:ℝ)) = (moebius m:ℝ)^2 := by
  let r := Nat.floorRoot 2 m
  have hr : r≠0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hm.ne'⟩
  have setEq : ((Icc 1 (Nat.sqrt N)).filter (fun b => b^2 ∣ m)) = r.divisors := by
    ext b
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp h.2,hr⟩
    · rintro ⟨hd,_⟩
      have hh : b^2 ∣ m := Nat.pow_dvd_iff_dvd_floorRoot.mpr hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hr),Nat.le_sqrt'.mpr ((Nat.le_of_dvd hm hh).trans hmN)⟩,hh⟩
  have key : r=1 ↔ Squarefree m := by
    constructor
    · intro he
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hpp
      have hpr : p∣r := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [pow_two] using hpp)
      rw [he] at hpr; exact hp.ne_one (Nat.dvd_one.mp hpr)
    · intro hs
      by_contra hn
      obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd hn
      have hsq : p^2∣m := Nat.pow_dvd_iff_dvd_floorRoot.mpr hpr
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using hsq)
  rw [setEq]
  have hs : ∑ b ∈ r.divisors, moebius b = if r=1 then 1 else 0 := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  by_cases sf : Squarefree m
  · rw [if_pos (key.mpr sf)] at hs
    have hh : (moebius m:ℝ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree sf
    rw [hh]; exact_mod_cast hs
  · rw [if_neg (mt key.mp sf)] at hs
    simp only [moebius_eq_zero_of_not_squarefree sf,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact_mod_cast hs

/-- After removing the squarefree mask, the small-divisor term uses ordinary
prime weights restricted to the single congruence q = N modulo lcm(d,b^2). -/
lemma plain_small {N D : ℕ} {P : Finset ℕ} (hlt : ∀ q ∈ P, q < N) :
    (∑ d ∈ Icc 1 D, (-(moebius d:ℝ)*Real.log d)*
      ∑ q ∈ P with q ≡ N [MOD d], (moebius (N-q):ℝ)^2*Real.log q) =
    ∑ d ∈ Icc 1 D, (-(moebius d:ℝ)*Real.log d)*
      ∑ b ∈ Icc 1 (Nat.sqrt N), (moebius b:ℝ)*
        ∑ q ∈ P with q ≡ N [MOD Nat.lcm d (b^2)], Real.log q := by
  classical
  apply sum_congr rfl
  intro d hd
  congr 1
  let F := fun q b : ℕ => if q ≡ N [MOD Nat.lcm d (b^2)] then (moebius b:ℝ)*Real.log q else 0
  calc
    _ = ∑ q ∈ P, ∑ b ∈ Icc 1 (Nat.sqrt N), F q b := by
      rw [sum_filter]
      apply sum_congr rfl
      intro q hq
      have h := hlt q hq
      have eqn (b : ℕ) : q ≡ N [MOD Nat.lcm d (b^2)] ↔ q ≡ N [MOD d] ∧ b^2∣N-q := by
        simp only [Nat.modEq_iff_dvd' h.le,Nat.lcm_dvd_iff]
      by_cases good : q ≡ N [MOD d]
      · rw [if_pos good,← square_divisor_sum (N:=N) (show 0 < N-q by omega) (Nat.sub_le _ _),sum_mul,sum_filter]
        apply sum_congr rfl
        intro b _; simp [F,eqn,good]
      · simp [F,eqn,good]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [mul_sum,sum_filter]

theorem main : H1 → H2 → OMA.R_oeis_a078611_R1.H2 := by
  classical
  intro small_sum switched_sum p hp500 hp
  have pair : ∃ q < p, q.Prime ∧ (2*p-q).Prime := by
    by_cases same : ∀ q r : ℕ, q.Prime → r.Prime → q+r=2*p → q%8=p%8
    · let N := 2*p
      let D := Nat.nthRoot 5 (N^2)
      let P := (range p).filter (fun q => q.Prime ∧ q%8=p%8)
      let J : ℝ := 2*(∏ l ∈ (Nat.primesLE D).erase 2, (1-1/((l:ℝ)-1)^2))
      let Z := ∑ q ∈ P with 9 ∣ N-q, Real.log q
      let W := ∑ q ∈ P, Real.log q
      let U := ∑ q ∈ P, (moebius (N-q):ℝ)*Real.log q
      let S := (∑ d ∈ Icc 1 D, (-(moebius d:ℝ)*Real.log d)*
      ∑ b ∈ Icc 1 (Nat.sqrt N), (moebius b:ℝ)*
        ∑ q ∈ P with q ≡ N [MOD Nat.lcm d (b^2)], Real.log q)
      let T := (∑ k ∈ Icc 1 (N/(D+1)), (moebius k:ℝ)*
      ∑ q ∈ P with q ≡ N [MOD k] ∧ q+(D+1)*k ≤ N,
        (moebius (N-q):ℝ)*Real.log q*Real.log ((N-q)/k:ℕ))
      have hlt : ∀ q ∈ P, q < N := by
        intro q hq; have h := mem_range.mp (mem_filter.mp hq).1; dsimp [N]; omega
      have hh := aggregate (D:=D) hlt
      rw [plain_small hlt] at hh
      change S-T = ∑ q ∈ P with (N-q).Prime, Real.log q*Real.log (N-q:ℕ) at hh
      have hJ : 0 < J := factor_pos D
      have hs : J*(W-Z/3)≤S := small_sum p hp500 hp same
      have ht : T ≤ J*(U+Z/3) := switched_sum p hp500 hp same
      obtain ⟨hz,hμ⟩ := reserve_bound hp (show 193 < p by omega)
      change 0 < Z at hz
      change U+Z ≤ W at hμ
      have hpos : 0 < S-T := by nlinarith only [hs,ht,mul_pos hJ hz,mul_le_mul_of_nonneg_left hμ hJ.le]
      rw [hh] at hpos
      have nonempty : (P.filter (fun q : ℕ => (N-q).Prime)).Nonempty := by
        by_contra empty
        rw [Finset.not_nonempty_iff_eq_empty.mp empty,sum_empty] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨q,hq⟩ := nonempty
      obtain ⟨hqP,hr⟩ := mem_filter.mp hq
      exact ⟨q,mem_range.mp (mem_filter.mp hqP).1,(mem_filter.mp hqP).2.1,hr⟩
    · push Not at same
      obtain ⟨q,r,hq,hr,hs,hm⟩ := same
      by_cases h : q < p
      · exact ⟨q,h,hq,by rwa [show 2*p-q=r by omega]⟩
      · have hne : q≠p := fun he => hm (congrArg (·%8) he)
        exact ⟨r,by omega,hr,by rwa [show 2*p-r=q by omega]⟩
  obtain ⟨q,hq,hprime,hr⟩ := pair
  have := hprime.pos
  exact ⟨p-q,by omega,by omega,by rwa [show p-(p-q)=q by omega],
    by rwa [show p+(p-q)=2*p-q by omega]⟩

end OMA.R_oeis_a078611_R1_H2_R1
