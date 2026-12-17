import OMAReductions.R_Erdos288_erdos_288_R5
import Mathlib

/-! Write L for lcm(1,…,b) and v=L/c. The forced-partner theorem of the
parent reduction puts every prime in (b/K,b] into c for fixed K and large b.
We prove that v then divides lcm(1,…,⌊b/K⌋)²; Chebyshev’s upper bound
makes v subexponential in b. The top-half residue method of the singleton
variant i2_card_eq_1.R3 consequently recovers v at any fixed positive
exponential scale. Primes in (b/3,b/2] give an additional congruence with
a single breakpoint at the left endpoint. Both tests use only integer
arithmetic on the endpoint and a finite search for a breakpoint.
-/

-- Credit: @nixhound
open Finset
namespace OMA.R_Erdos288_erdos_288_R5_H1_R1

/-- A weak dyadic prime-product estimate, a consequence of the prime number theorem. -/
def H1 : Prop := ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
  2^b ≤ (∏ p ∈ (Ioc (b/2) b).filter Nat.Prime, p)^4

/-- The positive residues that are divisors of the lcm and pass a second band of
prime tests are eventually exponentially large at some positive rate. -/
def H2 : Prop := ∃ k B : ℕ, ∀ b : ℕ, B ≤ b →
  let L := Nat.lcmUpto b
  let S := (Ioc (b/2) b).filter Nat.Prime
  let P := ∏ p ∈ S, p
  let s := ((P-1) * (∑ p ∈ S, L/p)) % P
  0 < s → s ∣ L →
  (∃ j : ℕ, 1 ≤ j ∧ 2*j ≤ b ∧ ∀ p : ℕ, p.Prime → 3 < p → 2*p ≤ b → b < 3*p →
     p ∣ (if j ≤ p then 3 else 1)*(L/p)+2*s) → 2^b ≤ s^k


lemma harmonic_interval_multiple (a b p : ℕ) (hw : 2*a ≤ b) (hp : 0 < p) (hpb : p ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ p ∣ x := by
  by_cases hap : a ≤ p
  · exact ⟨p,hap,hpb,dvd_refl p⟩
  · have rem := Nat.mod_lt b hp
    have div := Nat.mod_add_div b p
    refine ⟨p*(b/p),by omega,by omega,dvd_mul_right _ _⟩

lemma harmonic_forced_prime {K a b c N p : ℕ} (ha : 1 ≤ a) (hw : 2*a ≤ b)
    (hbc : b < c) (hp : p.Prime) (hpb : p ≤ b) (hscale : b < K*p)
    (hlarge : K * (Finset.Icc 1 K).lcm id < p)
    (hs : (∑ x ∈ Finset.Icc a b, ((x:ℕ):ℚ)⁻¹) + ((c:ℕ):ℚ)⁻¹ = N) : p ∣ c := by
  obtain ⟨y,hcy,hyc,hpdy,_⟩ := Erdos288.PLB.partner_lower_bound K a b c c N p
    ⟨ha,by omega,hbc,le_rfl,by simpa only [Finset.Icc_self,Finset.sum_singleton] using hs⟩
    hp hlarge hscale (by simpa using hp.pos) (harmonic_interval_multiple a b p hw hp.pos hpb)
  exact (le_antisymm hyc hcy) ▸ hpdy

lemma smooth_lcm_cofactor {s b c v : ℕ} (hs : 0 < s) (large : s^3 ≤ b)
    (product : c*v = Nat.lcmUpto b)
    (survive : ∀ p : ℕ, p.Prime → b / s < p → p ≤ b → p ∣ c) :
    v ∣ (Nat.lcmUpto (b/s))^2 := by
  let D := b/s
  have ds : s^2 ≤ D := (Nat.le_div_iff_mul_le hs).2 (by simpa [pow_succ] using large)
  have cut : b < (D+1)*s := by simpa [D,Nat.mul_comm] using Nat.lt_mul_div_succ b hs
  have bn : b ≠ 0 := by have := pow_pos hs 3; omega
  have nz : c*v ≠ 0 := product ▸ Nat.lcmUpto_ne_zero b
  have cn := (mul_ne_zero_iff.mp nz).1
  have vn := (mul_ne_zero_iff.mp nz).2
  apply (Nat.factorization_prime_le_iff_dvd vn (pow_ne_zero _ (Nat.lcmUpto_ne_zero D))).mp
  intro p hp
  have fac : c.factorization p + v.factorization p = p.log b := by
    rw [← Nat.factorization_lcmUpto _ hp,←product,Nat.factorization_mul cn vn]; rfl
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_lcmUpto _ hp]
  change v.factorization p ≤ 2*p.log D
  by_cases small : p ≤ D
  · let d := p.log D
    have pos : 0 < d := Nat.log_pos hp.one_lt small
    have peak : D+1 ≤ p^(d+1) := Nat.lt_pow_succ_log_self hp.one_lt D
    have cover : s ≤ p^d := by
      by_cases ps : p ≤ s
      · by_contra! h
        have hprod := Nat.mul_le_mul h.le ps
        rw [pow_succ] at peak
        rw [pow_two] at ds
        omega
      · exact (Nat.le_of_not_ge ps).trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ d by omega))
    have endpoint : b < p^(2*d+1) := by
      have h := cut.trans_le (Nat.mul_le_mul peak cover)
      rw [←pow_add] at h
      rwa [show d+1+d = 2*d+1 by omega] at h
    have := Nat.log_lt_of_lt_pow bn endpoint
    change v.factorization p ≤ 2*d
    omega
  · have dp : D+1 ≤ p := by omega
    have sp : s ≤ p := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans (ds.trans (by omega))
    have bp : b < p^2 := by simpa [pow_two] using cut.trans_le (Nat.mul_le_mul dp sp)
    have short := Nat.log_lt_of_lt_pow bn bp
    by_cases pb : p ≤ b
    · have h := hp.factorization_pos_of_dvd cn (survive p hp (by omega) pb)
      omega
    · rw [Nat.log_of_lt (by omega : b < p)] at fac
      omega

lemma lcmUpto_le_four_pow_four_mul (d : ℕ) : Nat.lcmUpto d ≤ 4^(4*d) := by
  have h := Chebyshev.psi_le_const_mul_self (x:=(d:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have log4 : (4:ℝ) ≤ 3 * Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num at *
    linarith [Real.log_two_gt_d9]
  have bound : Real.log (Nat.lcmUpto d) ≤ Real.log ((4:ℝ)^(4*d)) := by
    rw [Real.log_pow]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr log4) (Nat.cast_nonneg (α:=ℝ) d)]
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos d) (by positivity)).mp bound

lemma smooth_lcm_cofactor_le {s b c v : ℕ} (hs : 0 < s) (large : s^3 ≤ b)
    (product : c*v = Nat.lcmUpto b)
    (survive : ∀ p : ℕ, p.Prime → b / s < p → p ≤ b → p ∣ c) :
    v ≤ 4^(8*(b/s)) := by
  have h := Nat.le_of_dvd (pow_pos (Nat.lcmUpto_pos (b/s)) 2)
    (smooth_lcm_cofactor hs large product survive)
  have cap := Nat.pow_le_pow_left (lcmUpto_le_four_pow_four_mul (b/s)) 2
  apply h.trans
  simpa only [←pow_mul,show 4*(b/s)*2 = 8*(b/s) by omega] using cap

theorem prime_partner_residue (S : Finset ℕ) {c v L : ℕ} (hL : c*v=L)
    (pr : ∀ p ∈ S, p.Prime) (div : ∀ p ∈ S, p ∣ L)
    (partner : ∀ p ∈ S, p^2 ∣ p+c) :
    let P := ∏ p ∈ S, p
    let A := ∑ p ∈ S, L/p
    Nat.ModEq P v ((P-1)*A) := by
  intro P A
  have individual (p : ℕ) (hm : p ∈ S) : p ∣ v+L/p := by
    have hp := pr p hm
    obtain ⟨k, hk⟩ := partner p hm
    have equal : p*(v+L/p)=p*(p*(k*v)) := calc
      _ = p*v+L := by rw [Nat.mul_add,Nat.mul_div_cancel' (div p hm)]
      _ = (p+c)*v := by rw [← hL]; ring
      _ = _ := by rw [hk]; ring
    exact ⟨k*v, Nat.eq_of_mul_eq_mul_left hp.pos equal⟩
  have allDvd : P ∣ v+A := by
    apply Finset.prod_dvd_of_isRelPrime (s:=fun p : ℕ => p)
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr hne)
    intro p hp
    change p ∣ v+∑ q ∈ S, L/q
    rw [←Finset.add_sum_erase S (fun q => L/q) hp, ←Nat.add_assoc]
    apply dvd_add (individual p hp)
    apply Finset.dvd_sum
    intro q hq
    have hs := Finset.mem_of_mem_erase hq
    have dist := Finset.ne_of_mem_erase hq
    have cop := (Nat.coprime_primes (pr p hp) (pr q hs)).mpr dist.symm
    apply cop.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (div q hs)]
    exact div p hp
  have pos : 0 < P := Finset.prod_pos fun p hp => (pr p hp).pos
  apply Nat.ModEq.add_right_cancel' A
  have adjust : (P-1)*A+A = P*A := calc
    _ = (P-1+1)*A := by ring
    _ = _ := by rw [Nat.sub_add_cancel pos]
  rw [adjust]
  exact allDvd.modEq_zero_nat.trans (dvd_mul_right P A).zero_modEq_nat

theorem top_half_partner_residue {b c v : ℕ} (hL : c*v=Nat.lcmUpto b)
    (partner : ∀ p : ℕ, p.Prime → p ≤ b → b < 2*p → p^2 ∣ p+c) :
    let S := (Ioc (b/2) b).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let A := ∑ p ∈ S, Nat.lcmUpto b/p
    Nat.ModEq P v ((P-1)*A) := by
  intro S
  apply prime_partner_residue S hL (fun p hp => (mem_filter.mp hp).2)
  · intro p hp
    obtain ⟨mem, prime⟩ := mem_filter.mp hp
    apply Finset.dvd_lcm (s:=Icc 1 b) (f:=id)
    exact mem_Icc.mpr ⟨prime.pos, (mem_Ioc.mp mem).2⟩
  · intro p hp
    obtain ⟨mem,prime⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    exact partner p prime hi (by omega)

theorem harmonic_den_dvd_lcmUpto (a b : ℕ) :
    (∑ j ∈ Icc a b, ((j:ℕ):ℚ)⁻¹).den ∣ Nat.lcmUpto b := by
  refine (Rat.den_sum_dvd_lcm_den (Icc a b) (fun j : ℕ => (j:ℚ)⁻¹)).trans ?_
  apply Finset.lcm_dvd
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · simp
  · rw [Rat.inv_natCast_den_of_pos pos]
    exact Finset.dvd_lcm (s:=Icc 1 b) (f:=id) (mem_Icc.mpr ⟨pos,(mem_Icc.mp hj).2⟩)

theorem harmonic_middle_residue {a c v L p : ℕ} (hL : c*v=L) (hp : p.Prime) (hb : 3<p)
    (hd : p^2 ∣ (if a≤p then 3 else 1)*c+2*p) :
    p ∣ (if a≤p then 3 else 1)*(L/p)+2*v := by
  let t : ℕ := if a≤p then 3 else 1
  change p^2 ∣ t*c+2*p at hd
  change p ∣ t*(L/p)+2*v
  have ht : ¬ p ∣ t := by
    have bound : 0 < t ∧ t < p := by dsimp [t]; split <;> omega
    exact fun h => (Nat.not_le_of_lt bound.2) (Nat.le_of_dvd bound.1 h)
  have dp : p ∣ t*c+2*p := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have dc : p ∣ c := (hp.dvd_mul.mp ((Nat.dvd_add_iff_left (dvd_mul_left p 2)).mpr dp)).resolve_left ht
  have dL : p ∣ L := hL ▸ dc.trans (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hd
  have eq : p*(t*(L/p)+2*v) = p*(p*(k*v)) := calc
    _ = t*(p*(L/p))+2*p*v := by ring
    _ = t*L+2*p*v := by rw [Nat.mul_div_cancel' dL]
    _ = (t*c+2*p)*v := by rw [←hL]; ring
    _ = _ := by rw [hk]; ring
  exact ⟨k*v,Nat.eq_of_mul_eq_mul_left hp.pos eq⟩

lemma band_dvd_numerator {p U D : ℕ} (hp : p.Prime) {q : ℚ}
    (localDen : ¬ p ∣ q.den) (value : q * D = U) (k : ℕ) (hD : p^k ∣ D) : p^k ∣ U := by
  have calcQ : (q.num : ℚ) * D = (U : ℚ) * q.den := by
    rw [← Rat.mul_den_eq_num, ← value]; ring
  have calcZ : q.num * (D : ℤ) = ((U*q.den : ℕ) : ℤ) := by exact_mod_cast calcQ
  have divZ : ((p^k : ℕ) : ℤ) ∣ ((U*q.den : ℕ) : ℤ) := by
    rw [←calcZ]; exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hD) _
  exact ((hp.coprime_iff_not_dvd.mpr localDen).pow_left k).dvd_of_dvd_mul_right
    (Int.natCast_dvd_natCast.mp divZ)

lemma band_square_congruence {p A D c : ℕ} (hp : p.Prime) (ha : ¬ p ∣ A)
    (hc : 0 < c) (hD : 0 < D)
    (integ : ¬p ∣ ((A : ℚ)/(D*p)+(c : ℚ)⁻¹).den) : p^2 ∣ A*c+D*p := by
  let q := (A : ℚ)/(D*p)+(c : ℚ)⁻¹
  have cp : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have dp : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have pp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have value : q * ((D*p*c : ℕ) : ℚ) = ((A*c+D*p : ℕ) : ℚ) := by
    dsimp [q]; push_cast; field_simp
  have first : p ∣ A*c+D*p := by
    simpa using band_dvd_numerator (q:=q) hp integ value 1
      (by rw [pow_one]; exact (dvd_mul_left p D).mul_right c)
  have dvdC : p ∣ c := (hp.dvd_mul.mp ((Nat.dvd_add_iff_left (dvd_mul_left p D)).mpr first)).resolve_left ha
  apply band_dvd_numerator hp integ value 2
  rw [pow_two]; exact Nat.mul_dvd_mul (dvd_mul_left p D) dvdC

lemma band_filtered_integral {p a b c N : ℕ} (hp : p.Prime)
    (sol : (∑ x ∈ Icc a b, (x : ℚ)⁻¹)+(c : ℚ)⁻¹ = N) :
    ¬p ∣ ((∑ x ∈ (Icc a b).filter (p ∣ ·), (x : ℚ)⁻¹)+(c : ℚ)⁻¹).den := by
  have units (T : Finset ℕ) (hT : ∀ x ∈ T, ¬p ∣ x) : ¬ p ∣ (∑ x ∈ T, (x : ℚ)⁻¹).den := by
    induction T using Finset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | insert u T hu ih =>
      have U : ¬p ∣ ((u : ℚ)⁻¹).den := by
        rw [Rat.inv_natCast_den]; split_ifs
        · exact hp.not_dvd_one
        · exact hT u (mem_insert_self _ _)
      rw [sum_insert hu]
      intro d
      exact hp.not_dvd_mul U (ih (fun x hx => hT x (mem_insert_of_mem hx)))
        (d.trans (Rat.add_den_dvd _ _))
  let S := (Icc a b).filter fun x => ¬p ∣ x
  have hS : ¬p ∣ (∑ x ∈ S, (x : ℚ)⁻¹).den := units _ (fun x hx => (mem_filter.mp hx).2)
  have split := sum_filter_add_sum_filter_not (Icc a b) (p ∣ ·) (fun x : ℕ => (x : ℚ)⁻¹)
  have eqn : (∑ x ∈ (Icc a b).filter (p ∣ ·), (x : ℚ)⁻¹)+(c : ℚ)⁻¹ = N-∑ x ∈ S, (x : ℚ)⁻¹ := by
    dsimp [S]; linarith
  rw [eqn]
  intro d
  have := d.trans (Rat.sub_den_dvd _ _)
  simp only [Rat.den_natCast, one_mul] at this
  exact hS this

lemma band_third_square {a b c N p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha : 1 ≤ a) (hap : a ≤ 2*p) (hb : 2*p ≤ b) (hb' : b < 3*p) (hc : 0 < c)
    (sol : (∑ x ∈ Icc a b, (x : ℚ)⁻¹)+(c : ℚ)⁻¹=N) :
    p^2 ∣ (if a ≤ p then 3 else 1)*c+2*p := by
  let F := (Icc a b).filter (p ∣ ·)
  have classify {x} (hx : x ∈ F) : x = p ∨ x = 2*p := by
    obtain ⟨hb0, k, hk⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb0
    have bound : k < 3 := Nat.lt_of_mul_lt_mul_left (by omega : p*k < p*3)
    interval_cases k <;> simp_all [two_mul, mul_two]
  have htwo : 2*p ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨hap,hb⟩,dvd_mul_left _ _⟩
  have integ := band_filtered_integral hp sol
  change ¬p ∣ ((∑ x ∈ F, (x : ℚ)⁻¹)+(c : ℚ)⁻¹).den at integ
  have pp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases left : a ≤ p
  · have one : p ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨left,by omega⟩,dvd_refl _⟩
    have shape : F = {p, 2*p} := by
      ext x; simp only [mem_insert, mem_singleton]; exact ⟨classify, fun h => h.elim (· ▸ one) (· ▸ htwo)⟩
    have neq : p ≠ 2*p := by omega
    rw [shape, sum_pair neq] at integ
    have calcQ : (p : ℚ)⁻¹+ ((2*p : ℕ) : ℚ)⁻¹ = (3:ℚ)/(2*p) := by push_cast; field_simp; ring
    rw [calcQ] at integ
    rw [if_pos left]
    exact band_square_congruence hp (fun d => (Nat.le_of_dvd (by decide : 0 < 3) d).not_gt hp3) hc (by decide : 0 < 2) integ
  · have shape : F = {2*p} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx; rcases classify hx with rfl | he
        · exact (left (mem_Icc.mp (mem_filter.mp hx).1).1).elim
        · exact he
      · rintro rfl; exact htwo
    rw [shape, sum_singleton] at integ
    rw [if_neg left]
    apply band_square_congruence hp hp.not_dvd_one hc (by decide : 0 < 2)
    simpa using integ

/-- For every fixed m, the cofactor to the singleton denominator has m-th
power smaller than 2^b once b is sufficiently large, uniformly in a. -/
theorem harmonic_cofactor_subexponential (m : ℕ) : ∃ B : ℕ, ∀ a b c N v : ℕ,
    B ≤ b → 1 ≤ a → 2*a ≤ b → b < c → c*v = Nat.lcmUpto b →
    (∑ x ∈ Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = N → v^m < 2^b := by
  let K := 16*m+1
  have Kpos : 0 < K := by dsimp [K]; omega
  refine ⟨K^3+(K*(Icc 1 K).lcm id+1)*K,?_⟩
  intro a b c N v large ha hw hbc eq sol
  have cut : K*(Icc 1 K).lcm id+1 ≤ b/K := (Nat.le_div_iff_mul_le Kpos).mpr (by omega)
  have survive (p : ℕ) (hp : p.Prime) (lo : b/K < p) (hi : p ≤ b) : p ∣ c := by
    apply harmonic_forced_prime (K := K) ha hw hbc hp hi _ (by omega) sol
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul Kpos).mp lo
  have size := smooth_lcm_cofactor_le Kpos (by omega : K^3 ≤ b) eq survive
  calc
    v^m ≤ (4^(8*(b/K)))^m := Nat.pow_le_pow_left size m
    _ = 2^((16*m)*(b/K)) := by
      rw [show (4:ℕ) = 2^2 by decide, ←pow_mul, ←pow_mul]
      congr 1; ring
    _ < 2^b := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      have Dpos : 0 < b/K := by omega
      have cap := Nat.div_mul_le_self b K
      change b/K*(16*m+1) ≤ b at cap
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (b/K)] at cap
      omega

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R5.H1 := by
  rintro ⟨B₁,primeBound⟩ ⟨k,B₂,residueBound⟩
  obtain ⟨B₃,smallFour⟩ := harmonic_cofactor_subexponential 4
  obtain ⟨B₄,smallK⟩ := harmonic_cofactor_subexponential k
  refine ⟨B₁+B₂+B₃+B₄,?_⟩
  intro a b c N ha hw hbc den partner sol
  by_contra! big
  let L := Nat.lcmUpto b
  let S := (Ioc (b/2) b).filter Nat.Prime
  let P := ∏ p ∈ S, p
  let A := ∑ p ∈ S, L/p
  have cdiv : c ∣ L := den ▸ harmonic_den_dvd_lcmUpto a b
  obtain ⟨v,hv⟩ := cdiv
  have eq : c*v=Nat.lcmUpto b := hv.symm
  have pos : 0 < v := Nat.pos_of_ne_zero (fun h => by
    have := Nat.lcmUpto_ne_zero b
    simp_all)
  have small := smallFour a b c N v (by omega) ha hw hbc eq sol
  have primeSize : 2^b ≤ P^4 := primeBound b (by omega)
  have vP : v < P := lt_of_not_ge (fun h => (small.trans_le primeSize).not_ge (Nat.pow_le_pow_left h 4))
  have congr : Nat.ModEq P v ((P-1)*A) := top_half_partner_residue eq partner
  have identify : ((P-1)*A)%P = v := (show ((P-1)*A)%P = v%P from congr.symm).trans (Nat.mod_eq_of_lt vP)
  have estimate := residueBound b (by omega)
  have breakpoint : ∃ j : ℕ, 1 ≤ j ∧ 2*j ≤ b ∧ ∀ p : ℕ, p.Prime → 3 < p → 2*p ≤ b → b < 3*p →
        p ∣ (if j ≤ p then 3 else 1)*(L/p)+2*v := by
    refine ⟨a,ha,hw,?_⟩
    intro p hp hp3 hlow hhigh
    exact harmonic_middle_residue eq hp hp3
      (band_third_square hp hp3 ha (by omega) hlow hhigh (by omega) sol)
  change 0 < ((P-1)*A)%P → ((P-1)*A)%P ∣ L →
    (∃ j : ℕ, 1 ≤ j ∧ 2*j ≤ b ∧ ∀ p : ℕ, p.Prime → 3 < p → 2*p ≤ b → b < 3*p →
     p ∣ (if j ≤ p then 3 else 1)*(L/p)+2*(((P-1)*A)%P)) → 2^b ≤ (((P-1)*A)%P)^k at estimate
  rw [identify] at estimate
  exact (smallK a b c N v (by omega) ha hw hbc eq sol).not_ge
    (estimate pos ⟨c,by simpa only [Nat.mul_comm] using hv⟩ breakpoint)


end OMA.R_Erdos288_erdos_288_R5_H1_R1
