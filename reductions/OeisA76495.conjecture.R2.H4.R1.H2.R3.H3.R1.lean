import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3
import Mathlib

-- Credit: @para1lel

/-
# A076495, valuations with 10 dividing a+1

Put n=2^a s² and write σ(n)=kn+5. The valuation class already separated
in H4 aside, t=(a+1)/10 must be odd. For every divisor d>1 of t and
j=1,2,5,10, the Mersenne number 2^(jd)-1 then admits −10k as a square.

At each of the first three possible quotients, quadratic reciprocity
restricts the residues of d so strongly that two nontrivial factors of t
cannot coexist. At quotient 26 the only possibility is t=1.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1

open Finset ArithmeticFunction

private lemma geometric (a : ℕ) : sigma 1 (2^a) + 1 = 2^(a+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_add (1:ℕ) (a+1)

/-- Periods of the base two give congruences for the quotient and
    the square root of the odd cofactor. -/
private lemma mersenne {d period a s k : ℕ} (hd : d ∣ 2^period-1)
    (ha : period ∣ a+1) (hs : Nat.Coprime 2 s)
    (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5) :
    d ∣ sigma 1 (2^a*s^2) ∧ d ∣ k*s^2+10 := by
  have hd' : d ∣ sigma 1 (2^a) := by
    have h := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ha)
    rwa [← geometric, Nat.add_sub_cancel] at h
  have hsig : d ∣ sigma 1 (2^a*s^2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left a).pow_right 2)]
    exact dvd_mul_of_dvd_left hd' _
  refine ⟨hsig,?_⟩
  have hlin : 2*sigma 1 (2^a*s^2) = sigma 1 (2^a)*(k*s^2) + (k*s^2+10) := by
    rw [he,show sigma 1 (2^a)*(k*s^2) + (k*s^2+10) =
        (sigma 1 (2^a)+1)*(k*s^2) + 10 by ring,geometric]
    ring
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd' (k*s^2))).mpr
  rw [← hlin]
  exact dvd_mul_of_dvd_right hsig _

private def sign (k : ℕ) : ℤ := -(10*(k:ℤ))

private lemma root_test {k s m : ℕ} (hm : m ∣ k*s^2+10) : jacobiSym (sign k) m ≠ -1 := by
  intro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  refine ⟨(k:ZMod m)*s,?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  unfold sign
  push_cast at hz ⊢
  linear_combination -(k:ZMod m)*hz

private lemma pow_period {c b L : ℕ} (hL : 2^(b+L) ≡ 2^b [MOD c]) (r j : ℕ) :
    2^(b+r+L*j) ≡ 2^(b+r) [MOD c] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have he : b+r+L*(j+1) = b+L+(r+L*j) := by ring
    rw [he,pow_add]
    apply Nat.ModEq.trans (hL.mul_right _)
    rwa [← pow_add,← add_assoc]

private def allowed (k b L v : ℕ) : Prop :=
  jacobiSym (sign k) (2^(b+(v-b)%L)-1) ≠ -1

private def checks (k b L d : ℕ) : Prop :=
  allowed k b L d ∧ allowed k b L (2*d) ∧ allowed k b L (5*d) ∧ allowed k b L (10*d)

private lemma transfer {k s t d b L r j : ℕ} (hd : d ∣ t) (hd1 : 0 < d)
    (hrep : d = b+r+L*j) (hb : 0 < b) (hL : 2^(b+L) ≡ 2^b [MOD 4*(sign k).natAbs])
    (hm : 2^(10*t)-1 ∣ k*s^2+10) : checks k b L (b+r) := by
  have test (u : ℕ) (hu : u ∣ 10) (hp : 0 < u) : allowed k b L (u*(b+r)) := by
    let v := u*(b+r)
    have hv : b ≤ v := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hp)
    have hg := (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul hu hd)).trans hm
    have hj := root_test hg
    have ht : 2^d ≡ 2^(b+r) [MOD 4*(sign k).natAbs] := hrep.symm ▸ pow_period hL r j
    have hpow : 2^(u*d) ≡ 2^v [MOD 4*(sign k).natAbs] := by
      unfold v
      rw [mul_comm u d, mul_comm u (b+r), pow_mul, pow_mul]
      exact ht.pow u
    have hrep' : v = b+(v-b)%L+L*((v-b)/L) := by
      rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hv]
    have hsmall : 2^v ≡ 2^(b+(v-b)%L) [MOD 4*(sign k).natAbs] := by
      conv_lhs => rw [hrep']
      exact pow_period hL _ _
    have hmod := Nat.ModEq.sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
      (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (hpow.trans hsmall) (Nat.ModEq.refl 1)
    have ho (a : ℕ) (ha : 0 < a) : Odd (2^a-1) := by
      have hdv : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
      have hpos : 0 < 2^a := by positivity
      exact Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.mod_right _ (ho _ (Nat.mul_pos hp hd1))] at hj
    unfold allowed
    rw [jacobiSym.mod_right _ (ho _ (by omega))]
    rw [Nat.ModEq] at hmod
    rw [hmod] at hj
    exact hj
  exact ⟨by simpa using test 1 (by decide) (by decide),test 2 (by decide) (by decide),
    test 5 (by decide) (by decide),test 10 (by decide) (by decide)⟩

private lemma table23 {r : ℕ} (hl : 3 ≤ r) (hu : r < 47) (ho : r%2 = 1)
    (h11 : ¬11 ∣ r) (ht : checks 23 3 44 r) : r%44 = 29 := by
  interval_cases r <;> first | omega | norm_num [checks,allowed,sign] at ht

private lemma table26 {r : ℕ} (hl : 4 ≤ r) (hu : r < 16) (ho : r%2 = 1)
    (ht : checks 26 4 12 r) : False := by
  interval_cases r <;> first | omega | norm_num [checks,allowed,sign] at ht

private lemma table53 {r : ℕ} (hl : 3 ≤ r) (hu : r < 55) (ho : r%2 = 1)
    (ht : checks 53 3 52 r) : r%52 = 3 ∨ r%52 = 49 := by
  interval_cases r <;> first | omega | norm_num [checks,allowed,sign] at ht

private lemma small23 {s t : ℕ} (ht : Odd t) (h : 2^(10*t)-1 ∣ 23*s^2+10)
    (d : ℕ) (hd : d ∣ t) (hg : 1 < d) : d%44 = 29 := by
  have hn : ¬11 ∣ d := by
    intro h11
    have hpow : 23 ∣ 2^(10*t)-1 := (by decide : 23 ∣ 2^11-1).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_of_dvd_right (h11.trans hd) 10))
    have := (Nat.dvd_add_iff_right (dvd_mul_right 23 (s^2))).mpr (hpow.trans h)
    omega
  have ho := Nat.odd_iff.mp (ht.of_dvd_nat hd)
  have hm := transfer (b := 3) (r := (d-3)%44) (L := 44) (j := (d-3)/44) hd
    (by omega) (by omega) (by decide) (by decide +kernel) h
  have hu := table23 (by omega) (by omega) (by omega) (by omega) hm
  omega

private lemma small26 {s t : ℕ} (ht : Odd t) (h : 2^(10*t)-1 ∣ 26*s^2+10) : t = 1 := by
  have ho := Nat.odd_iff.mp ht
  have hn : ¬3 ∣ t := by
    intro h3
    have hpow : 7 ∣ 2^(10*t)-1 := (by decide : 7 ∣ 2^3-1).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_of_dvd_right h3 10))
    exact root_test (hpow.trans h) (by norm_num [sign])
  by_contra hne
  have hm := transfer (b := 4) (r := (t-4)%12) (L := 12) (j := (t-4)/12)
    (dvd_refl t) (by omega) (by omega) (by decide) (by decide +kernel) h
  exact table26 (by omega) (by omega) (by omega) hm

private lemma small53 {s t : ℕ} (ht : Odd t) (h : 2^(10*t)-1 ∣ 53*s^2+10)
    (d : ℕ) (hd : d ∣ t) (hg : 1 < d) : d%52 = 3 ∨ d%52 = 49 := by
  have ho := Nat.odd_iff.mp (ht.of_dvd_nat hd)
  have hm := transfer (b := 3) (r := (d-3)%52) (L := 52) (j := (d-3)/52) hd
    (by omega) (by omega) (by decide) (by decide +kernel) h
  have hu := table53 (by omega) (by omega) (by omega) hm
  omega

private lemma divisors_force_prime {t : ℕ} (ht : 1 < t) (P : ℕ → Prop)
    (h : ∀ d : ℕ, d ∣ t → 1 < d → P d)
    (hm : ∀ x y, P x → P y → ¬P (x*y)) : t.Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨ht,?_⟩
  intro x hx hxt hdiv
  obtain ⟨y,he⟩ := hdiv
  have hy : 1 < y := by
    by_contra! hbad
    interval_cases y <;> simp at he <;> omega
  have hx' := h x ⟨y,he⟩ hx
  have hy' := h y ⟨x,by rw [mul_comm];exact he⟩ hy
  exact hm x y hx' hy' (he ▸ h t (dvd_refl _) ht)

/-- The first six primes in the progression 29 mod 44 each have a
    nonresidue witness among the factors of their Mersenne numbers. -/
private lemma classify23 {s t : ℕ} (ht : Odd t) (h : 2^(10*t)-1 ∣ 23*s^2+10) :
    t = 1 ∨ (t.Prime ∧ t%44 = 29 ∧ 733 ≤ t) := by
  by_cases ht1 : t = 1
  · exact Or.inl ht1
  have ht2 : 1 < t := by have := Nat.odd_iff.mp ht;omega
  have ht3 := small23 ht h t (dvd_refl _) ht2
  have hp := divisors_force_prime ht2 (fun d => d%44 = 29) (small23 ht h)
    (by intro x y hx hy;rw [Nat.mul_mod,hx,hy];decide)
  refine Or.inr ⟨hp,ht3,?_⟩
  by_contra! hlim
  have hh (u d : ℕ) (hu : t = u) (hd : d ∣ 2^(10*u)-1) : jacobiSym (-230) d ≠ -1 := by
    rw [← hu] at hd
    exact root_test (hd.trans h)
  have hr : t = 29 ∨ t = 73 ∨ t = 293 ∨ t = 337 ∨ t = 557 ∨ t = 601 := by
    have hj : ∀ i : Fin 16, (44*i.val+29).Prime →
        i.val=0 ∨ i.val=1 ∨ i.val=6 ∨ i.val=7 ∨ i.val=12 ∨ i.val=13 := by decide +kernel
    let j : Fin 16 := ⟨t/44,by omega⟩
    have he : 44*j.val+29 = t := by dsimp [j];omega
    have jk := hj j (by rwa [he])
    omega
  rcases hr with ht|ht|ht|ht|ht|ht
  · exact hh 29 59 ht (by decide +kernel) (by norm_num)
  · exact hh 73 8761 ht (by decide +kernel) (by norm_num)
  · exact hh 293 26371 ht (by decide +kernel) (by norm_num)
  · exact hh 337 3371 ht (by decide +kernel) (by norm_num)
  · exact hh 557 3343 ht (by decide +kernel) (by norm_num)
  · exact hh 601 6011 ht (by decide +kernel) (by norm_num)

private lemma classify53 {s t : ℕ} (ht : Odd t) (h : 2^(10*t)-1 ∣ 53*s^2+10) :
    t = 1 ∨ (t.Prime ∧ (t%52 = 3 ∨ t%52 = 49)) := by
  by_cases ht1 : t = 1
  · exact Or.inl ht1
  have ht2 : 1 < t := by have := Nat.odd_iff.mp ht;omega
  refine Or.inr ⟨?_, small53 ht h t (dvd_refl _) ht2⟩
  apply divisors_force_prime ht2 (fun d => d%52 = 3 ∨ d%52 = 49) (small53 ht h)
  intro x y hx hy
  rw [Nat.mul_mod]
  rcases hx with h|h <;> rcases hy with h'|h' <;> rw [h,h'] <;> decide

private def possible (k d : ℕ) : Bool :=
  (List.range d).any fun j => (k*j^2+10)%d == 0

private lemma possible_of_dvd {k s d : ℕ} (hd : 0 < d) (h : d ∣ k*s^2+10) :
    possible k d = true := by
  apply List.any_eq_true.mpr
  refine ⟨s%d,List.mem_range.mpr (Nat.mod_lt _ hd),?_⟩
  have hcong := (((Nat.mod_modEq s d).pow 2).mul_left k).add_right 10
  exact beq_iff_eq.mpr (hcong.trans (Nat.modEq_zero_iff_dvd.mpr h))

private lemma gap {k s : ℕ} (hr : 2^10-1 ∣ k*s^2+10) :
    k = 23 ∨ k = 26 ∨ k = 53 ∨ 86 ≤ k := by
  by_cases h : 86 ≤ k
  · exact Or.inr (Or.inr (Or.inr h))
  have hp (d : ℕ) (hd : d ∣ 2^10-1) (hpos : 0 < d) := possible_of_dvd hpos (hd.trans hr)
  have ht : ∀ i : Fin 86, possible i.val 3 = true → possible i.val 11 = true →
      possible i.val 31 = true → i.val = 23 ∨ i.val = 26 ∨ i.val = 53 := by decide +kernel
  rcases ht ⟨k,by omega⟩ (hp 3 (by decide) (by decide)) (hp 11 (by decide) (by decide))
      (hp 31 (by decide) (by decide)) with h|h|h <;> simp_all

private lemma jacobi_all {a s k : ℕ} (ha : 10 ∣ a+1)
    (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5) {d : ℕ} (hd : d ∣ sigma 1 (2^a*s^2)) :
    jacobiSym (sign k) d ≠ -1 := by
  intro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  have h2 : 2 ∣ a+1 := (by decide : 2 ∣ 10).trans ha
  obtain ⟨u,hu⟩ := h2
  have hlin : d ∣ k*(2^u*s)^2+10 := by
    rw [mul_pow,← pow_mul,mul_comm u 2,← hu,pow_succ]
    rw [show k*(2^a*2*s^2)+10 = sigma 1 (2^a*s^2)*2 by rw [he]; ring]
    exact dvd_mul_of_dvd_left hd _
  refine ⟨(k:ZMod d)*(2^u*s),?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hlin
  unfold sign
  push_cast at hz ⊢
  linear_combination -(k:ZMod d)*hz

private lemma seven {a s : ℕ} (ha : 10 ∣ a+1)
    (he : sigma 1 (2^a*s^2) = 53*(2^a*s^2)+5) (hs : s ≠ 0) (h7 : 7 ∣ s) :
    7 ≤ s.factorization 7 := by
  have hp : Nat.Prime 7 := by decide
  have hpos := (Nat.factorization_le_iff_dvd (by decide : (7:ℕ) ≠ 0) hs).mpr h7 7
  rw [hp.factorization_self] at hpos
  let n := 2^a*s^2
  have hn : n ≠ 0 := by unfold n; positivity
  have he7 : n.factorization 7 = 2*s.factorization 7 := by
    unfold n
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬7 ∣ 2^a from fun h =>
        (by decide : ¬(7:ℕ) ∣ 2) (hp.dvd_of_dvd_pow h)),zero_add,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have hmul := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization 7))
  rw [Nat.ordProj_mul_ordCompl_eq_self,he7] at hmul
  have htest (u d : ℕ) (hu : s.factorization 7 = u)
      (hd : d ∣ ∑ i ∈ range (2*u+1), 7^i) : jacobiSym (-530) d ≠ -1 := by
    apply jacobi_all ha he
    change d ∣ sigma 1 n
    rw [hmul,hu,sigma_one_apply_prime_pow hp]
    exact dvd_mul_of_dvd_left hd _
  by_contra! hbad
  generalize s.factorization 7 = u at hpos hbad htest
  interval_cases u
  · exact htest 1 19 rfl (by decide +kernel) (by norm_num)
  · exact htest 2 2801 rfl (by decide +kernel) (by norm_num)
  · exact htest 3 29 rfl (by decide +kernel) (by norm_num)
  · exact htest 4 19 rfl (by decide +kernel) (by norm_num)
  · exact htest 5 1123 rfl (by decide +kernel) (by norm_num)
  · exact htest 6 16148168401 rfl (by decide +kernel) (by norm_num)

private lemma period_odd {a s k t : ℕ} (ht : a+1 = 10*t) (hs : Nat.Coprime 2 s)
    (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5)
    (hex : ¬ (20 ∣ a+1 ∧ ¬5 ∣ 2^a*s^2)) : Odd t := by
  rcases Nat.even_or_odd t with heven|ho
  · have h20 : 20 ∣ a+1 := by have := heven.two_dvd;omega
    have h5 : 5 ∣ 2^a*s^2 := of_not_not (fun hn => hex ⟨h20,hn⟩)
    have hp : Nat.Prime 5 := by decide
    have hs5 : 5 ∣ s := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h5).resolve_left
      (fun h => (by decide : ¬(5:ℕ) ∣ 2) (hp.dvd_of_dvd_pow h)))
    have h25 : 25 ∣ 2^a*s^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs5 2) _
    have hh := (mersenne (by decide : 25 ∣ 2^20-1) h20 hs he).1
    rw [he] at hh
    have := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h25 k)).mpr hh
    omega
  · exact ho

/-- Recover the odd square cofactor using the parity lemma of the
    original A076495 reduction. -/
private lemma cofactor {n : ℕ} (hn : n ≠ 0) (ho : Odd (sigma 1 n)) (he : Even n) :
    ∃ s : ℕ, n = 2^n.factorization 2*s^2 ∧ Nat.Coprime 2 s := by
  let S := n.primeFactors.erase 2
  let s := ∏ p ∈ S, p ^ (n.factorization p / 2)
  have hs : s^2 = ∏ p ∈ S, p ^ n.factorization p := by
    unfold s
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    rw [← pow_mul,Nat.div_two_mul_two_of_even
      (SigmaR2.factorizationEvenOfOddSigma ho p hp' h2)]
  refine ⟨s,?_,?_⟩
  · rw [hs]
    have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he.two_dvd,hn⟩
    exact (Nat.prod_primeFactors_pow_factorization hn).trans
      (mul_prod_erase n.primeFactors (fun p => p^n.factorization p) h2).symm
  · apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    exact (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors hp')).mpr
      (Ne.symm h2) |>.pow_right _

private lemma support {n a s : ℕ} (h : n = 2^a*s^2) (hn : 0 < n)
    (hc : 1968 ≤ n.primeFactors.card) : 1967 ≤ s.primeFactors.card := by
  have hp : (2^a:ℕ).primeFactors.card ≤ 1 := by
    by_cases h : a = 0
    · simp [h]
    rw [Nat.primeFactors_pow 2 h,Nat.prime_two.primeFactors,card_singleton]
  have hs : s ≠ 0 := by intro he; simp [h,he] at hn
  rw [h,Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_pow s (by decide : (2:ℕ) ≠ 0)] at hc
  have := hc.trans (card_union_le _ _)
  omega

private lemma eligible {a k s : ℕ} (ha : 10 ∣ a+1) (hc : Nat.Coprime 2 s)
    (hs : 1967 ≤ s.primeFactors.card) (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5) :
    Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
    2^(a+1)-1 ∣ k*s^2+10 ∧
    (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1) := by
  have h1023 : 1023 ∣ k*s^2+10 := (mersenne (dvd_refl (2^10-1)) ha hc he).2
  have h (p : ℕ) (hp : p.Prime) (hd : p ∣ 1023) (h10 : ¬p ∣ 10) : p.Coprime s := by
    rw [hp.coprime_iff_not_dvd]
    intro hdv
    exact h10 ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      (dvd_pow hdv (by decide : (2:ℕ) ≠ 0)) k)).mpr (hd.trans h1023))
  have hcop : Nat.Coprime 1023 s := (h 3 (by decide) (by decide) (by decide)).mul_left
    ((h 11 (by decide) (by decide) (by decide)).mul_left (h 31 (by decide) (by decide) (by decide)))
  exact ⟨hc,hcop,hs,(mersenne (dvd_refl _) (dvd_refl (a+1)) hc he).2,
    fun _ hd => jacobi_all ha he hd⟩

/-- Quotient 23 permits the base period or a prime in the progression 29 mod 44. -/
def H1 : Prop :=
  ∀ a t s : ℕ, a+1 = 10*t → (t = 1 ∨ (t.Prime ∧ t%44 = 29 ∧ 733 ≤ t)) →
    (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ 23*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(23:ℤ))) d ≠ -1)) → sigma 1 (2^a*s^2) ≠ 23*(2^a*s^2)+5

/-- Quotient 26 forces the valuation of two to be exactly nine. -/
def H2 : Prop :=
  ∀ s : ℕ, (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(9+1)-1 ∣ 26*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^9*s^2) → jacobiSym (-(10*(26:ℤ))) d ≠ -1)) → 1023*sigma 1 (s^2) ≠ 13312*s^2+5

/-- Quotient 53 permits the base period or a prime congruent to ±3 mod 52. -/
def H3 : Prop :=
  ∀ a t s : ℕ, a+1 = 10*t → (t = 1 ∨ (t.Prime ∧ (t%52 = 3 ∨ t%52 = 49))) →
    (7 ∣ s → 7 ≤ s.factorization 7) → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ 53*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(53:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ 53*(2^a*s^2)+5

/-- All other quotients are at least 86, with an odd remaining period. -/
def H4 : Prop :=
  ∀ a t s k : ℕ, a+1 = 10*t → Odd t → 86 ≤ k → (Nat.Coprime 2 s ∧ Nat.Coprime 1023 s ∧ 1967 ≤ s.primeFactors.card ∧
      2^(a+1)-1 ∣ k*s^2+10 ∧
      (∀ d : ℕ, d ∣ sigma 1 (2^a*s^2) → jacobiSym (-(10*(k:ℤ))) d ≠ -1)) →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4 n he ho _ ha hc _ _ _ hex hr
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hr
  let k := sigma 1 n / n
  have hq : sigma 1 n = k*n+5 := by
    rw [mul_comm k, ← hr]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨s,heq,hs⟩ := cofactor hn.ne' ho he
  let a := n.factorization 2
  have hn' : n = 2^a*s^2 := heq
  have hs0 : s ≠ 0 := by intro h; simp [hn',h] at hn
  have he' : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5 := by rw [← hn']; exact hq
  have h10 : 10 ∣ a+1 := ha
  obtain ⟨t,ht⟩ := ha
  change a+1 = 10*t at ht
  have hne : ¬ (20 ∣ a+1 ∧ ¬5 ∣ 2^a*s^2) := by rw [← hn'];exact hex
  have hot := period_odd ht hs he' hne
  have hel := eligible h10 hs (support hn' hn hc) he'
  have hM := (mersenne (dvd_refl (2^(10*t)-1)) (dvd_of_eq ht.symm) hs he').2
  rcases gap (mersenne (dvd_refl _) h10 hs he').2 with h|h|h|h
  · rw [h] at hM he' hel
    exact h1 a t s ht (classify23 hot hM) hel he'
  · rw [h] at hM he' hel
    have ht1 := small26 hot hM
    have ha9 : a = 9 := by omega
    rw [ha9] at he' hel
    apply h2 s hel
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left 9).pow_right 2),
      show sigma 1 (2^9) = 1023 from Nat.add_right_cancel (geometric 9)] at he'
    exact he'.trans (by ring)
  · rw [h] at hM he' hel
    exact h3 a t s ht (classify53 hot hM) (seven h10 he' hs0) hel he'
  · exact h4 a t s k ht hot h hel he'

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1
