import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H2_R1

/-!
In the Fibonacci totient problem, the early multiplier 3
excludes all odd ranks d from 17 through 99. The finite products use
Ron Knott's Fibonacci factorization table, with all primality and
product claims checked in Lean. In the remaining branch the quotient
F_(3*d)/F_d has an odd prime factor not congruent to 1 modulo q.
The aligned witnesses are bounded below using rank divisibility into
p-1 or p+1 and the hypothesis d divides q+1. Finally split by whether
a multiplier-3 witness has rank coming from a proper divisor of d.
Credit to @Nutcasey for the merged parent reduction.
-/

namespace FibonacciRankGap

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1

theorem rank_prime_iff_fib {p d l : ℕ} (hd : 0 < d) (hl : l.Prime) (hno : ¬ p ∣ Nat.fib d) :
    rankOfApparition p / (rankOfApparition p).gcd d = l ↔ p ∣ Nat.fib (d*l) := by
  constructor
  · intro h
    exact (normalized_rank_test hd).mpr (h.symm ▸ dvd_refl l)
  · intro h
    have hh := (normalized_rank_test hd).mp h
    rcases (Nat.dvd_prime hl).mp hh with he | he
    · exact (hno ((normalized_rank_test hd).mpr (he.symm ▸ dvd_refl 1) |>.trans
          (by simp : Nat.fib (d*1) ∣ Nat.fib d))).elim
    · exact he

theorem neighbor_witness_bound {q d l p : ℕ} (hq : q.Prime) (hq5 : 5 < q)
    (hd : Odd d) (hdiv : d ∣ q+1) (hlodd : Odd l) (hp : p.Prime)
    (hc : p ≡ 1 [MOD q]) (h : rankOfApparition p / (rankOfApparition p).gcd d = l) :
    let g := (rankOfApparition p).gcd d
    2*q*(g+1)+1 ≤ p ∧ p ∣ Nat.fib (g*l) := by
  let r := rankOfApparition p
  let g := r.gcd d
  change r/g = l at h
  have hg : g ∣ d := Nat.gcd_dvd_right _ _
  have hgr : g ∣ r := Nat.gcd_dvd_left _ _
  have hgodd : Odd g := hd.of_dvd_nat hg
  have hgpos : 0 < g := hgodd.pos
  have hr : r = g*l := by
    calc
      r = (r/g)*g := (Nat.div_mul_cancel hgr).symm
      _ = g*l := by rw [h,Nat.mul_comm]
  have hpf : p ∣ Nat.fib (g*l) := by simpa only [← hr] using fib_at_rank p
  have hf := aligned_odd_factor hq hq5 hp hc (hgodd.mul hlodd) hpf
  obtain ⟨k,hk⟩ := hf
  have hpone := hp.one_lt
  have hkpos : 0 < k := by by_contra! hzero; simp [show k=0 by omega] at hk; omega
  have he : p = 4*q*k+1 := by omega
  have hplarge : 5 < p := by
    have hh := Nat.mul_le_mul_left (4*q) hkpos
    omega
  have hgq : g ∣ q+1 := hg.trans hdiv
  have hgc : g.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hh
    have hh' : q ∣ q+1 := hh.trans hgq
    exact hq.not_dvd_one (by simpa using Nat.dvd_sub hh' (dvd_refl q))
  have hbound : g+1 ≤ 2*k := by
    rcases rank_dvd_neighbor hp (by omega) (by omega) with hlo | hhi
    · have hpk : g ∣ 4*q*k := hk ▸ hgr.trans hlo
      have hck : g.Coprime (4*q) := (by simpa only [show (4:ℕ)=2^2 by decide] using
        hgodd.coprime_two_right.pow_right 2 : g.Coprime 4).mul_right hgc
      have hkg : g ∣ k := hck.dvd_of_dvd_mul_left hpk
      have hh := Nat.le_of_dvd hkpos hkg
      omega
    · have hrp : g ∣ p+1 := hgr.trans hhi
      have h4 : g ∣ 4*k*(q+1) := dvd_mul_of_dvd_right hgq _
      have hsub : g ∣ (4*k*(q+1)-(p+1)) := Nat.dvd_sub h4 hrp
      have hdiff : 4*k*(q+1)-(p+1) = 2*(2*k-1) := by
        have hcalc : 4*k*(q+1) = 4*q*k+4*k := by ring
        rw [hcalc,he]
        omega
      rw [hdiff] at hsub
      have hkg := hgodd.coprime_two_right.dvd_of_dvd_mul_left hsub
      have hh := Nat.le_of_dvd (show 0<2*k-1 by omega) hkg
      omega
  refine ⟨?_,hpf⟩
  have hh := Nat.mul_le_mul_left (2*q) hbound
  change 2*q*(g+1)+1 ≤ p
  calc
    _ ≤ 2*q*(2*k)+1 := Nat.add_le_add_right hh 1
    _ = 4*q*k+1 := by ring
    _ = p := he.symm


theorem exclude_row_no_anchor {d q : ℕ} (a : List ℕ)
    (ha : a.prod = Nat.fib d) (hap : ∀ r ∈ a, Nat.Prime r)
    (hcert : ∀ r ∈ a, 53 < r → r%4=1 → d ∣ r+1 → False)
    (hq : q.Prime) (hl : 53 < q) (hc : q%4=1) (hd : d ∣ q+1)
    (hqd : q ∣ Nat.fib d) : False := by
  have ha' := OMA.R_arxiv_2604_17847_R1.prime_mem_of_dvd_product hq a hap (ha ▸ hqd)
  exact hcert q ha' hl hc hd

theorem exclude_row {d q p : ℕ} (a b : List ℕ)
    (ha : a.prod = Nat.fib d) (hb : b.prod = Nat.fib (d*3))
    (hap : ∀ r ∈ a, Nat.Prime r) (hbp : ∀ r ∈ b, Nat.Prime r)
    (hcert : ∀ r ∈ a, 53 < r → r%4=1 → d ∣ r+1 → ∀ s ∈ b, ¬ s ≡ 1 [MOD r])
    (hq : q.Prime) (hl : 53 < q) (hc : q%4=1) (hd : d ∣ q+1) (hqd : q ∣ Nat.fib d)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (d*3)) : False := by
  have ha' := OMA.R_arxiv_2604_17847_R1.prime_mem_of_dvd_product hq a hap (ha ▸ hqd)
  have hb' := OMA.R_arxiv_2604_17847_R1.prime_mem_of_dvd_product hp b hbp (hb ▸ hpf)
  exact (hcert q ha' hl hc hd p hb') hpc


end FibonacciRankGap

namespace FibonacciRankGap

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1

private theorem int_cassini (n : ℕ) :
    (Nat.fib (n+1) : ℤ)^2 - (Nat.fib n : ℤ)*Nat.fib (n+1) - (Nat.fib n : ℤ)^2 = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two,Nat.cast_add,pow_succ]
    linear_combination -ih

theorem triple_fib_quotient {d : ℕ} (hodd : Odd d) :
    (Nat.fib (d*3) / Nat.fib d : ℕ) = 5*(Nat.fib d)^2-3 := by
  have hd := hodd.pos
  have hfpos := Nat.fib_pos.mpr hd
  have triple :
      (Nat.fib (d*3) : ℤ) = (Nat.fib d : ℤ)*(5*(Nat.fib d : ℤ)^2-3) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hdk : d = k+1 := hk
    have hc := int_cassini d
    rw [hodd.neg_one_pow] at hc
    have hadd : Nat.fib (d*3) = Nat.fib (2*d)*Nat.fib k + Nat.fib (2*d+1)*Nat.fib d := by
      rw [show d*3 = 2*d+k+1 by omega, Nat.fib_add, ← hdk]
    have hprev : (Nat.fib k : ℤ) = (Nat.fib (d+1) : ℤ) - Nat.fib d := by
      rw [show d+1 = k+2 by omega, Nat.fib_add_two, Nat.cast_add, ← hdk]
      ring
    have hle : Nat.fib d ≤ 2*Nat.fib (d+1) := by
      have hh := Nat.fib_le_fib_succ (n := d)
      omega
    rw [hadd,Nat.fib_two_mul,Nat.fib_two_mul_add_one]
    push_cast [Nat.cast_sub hle]
    rw [hprev]
    linear_combination 3*(Nat.fib d : ℤ)*hc
  have hcast : ((Nat.fib (d*3) / Nat.fib d : ℕ) : ℤ) = 5*(Nat.fib d : ℤ)^2-3 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hfpos.ne')
    rw [← triple]
    exact_mod_cast fib_quotient_product d 3
  have hle : 3 ≤ 5*(Nat.fib d)^2 := by nlinarith
  exact_mod_cast (show ((Nat.fib (d*3) / Nat.fib d : ℕ) : ℤ) =
      ((5*(Nat.fib d)^2-3 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hle]
    exact hcast)

theorem no_third_multiplier_of_prime_power {q d c a e : ℕ}
    (hq : q.Prime) (hl : 53 < q) (hodd : Odd d) (hqd : q ∣ Nat.fib d)
    (hcpos : 0 < c) (hcle : c ≤ 2) (ha : a.Prime)
    (he : Nat.fib (d*3)/Nat.fib d = c*a^e) {p : ℕ} (hp : p.Prime)
    (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (d*3)) (hno : ¬ p ∣ Nat.fib d) : False := by
  let : Fact q.Prime := ⟨hq⟩
  have hpq : q < p := by
    have hpd : q ∣ p-1 := hpc.symm.dvd'
    have hle := Nat.le_of_dvd (show 0<p-1 by have := hp.one_lt; omega) hpd
    omega
  have hpp : p ∣ c*a^e := by
    rw [← he]
    have hprod : p ∣ Nat.fib d * (Nat.fib (d*3) / Nat.fib d) := by
      rwa [fib_quotient_product]
    exact (hp.dvd_mul.mp hprod).resolve_left hno
  have hpa : p ∣ a := by
    apply hp.dvd_of_dvd_pow
    exact (hp.dvd_mul.mp hpp).resolve_left (fun h => by have := Nat.le_of_dvd hcpos h; omega)
  have hpa' : p = a := ((Nat.dvd_prime ha).mp hpa).resolve_left hp.ne_one
  have az : (a : ZMod q) = 1 :=
    by simpa using (ZMod.natCast_eq_natCast_iff a 1 q).mpr (hpa' ▸ hpc)
  have fz : (Nat.fib d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hqd
  have hh : 3 ≤ 5*(Nat.fib d)^2 := by have := Nat.fib_pos.mpr hodd.pos; nlinarith
  have hfib : 5*(Nat.fib d)^2-3 = c*a^e := (triple_fib_quotient hodd).symm.trans he
  have hz := congrArg (fun n : ℕ => (n : ZMod q)) hfib
  push_cast [Nat.cast_sub hh] at hz
  simp only [fz,zero_pow (show 2 ≠ 0 by decide),mul_zero,zero_sub,az,one_pow,mul_one] at hz
  have hzero : (↑(c+3) : ZMod q) = 0 := by
    push_cast
    rw [← hz,neg_add_cancel]
  have hqD := (ZMod.natCast_eq_zero_iff ..).mp hzero
  have := Nat.le_of_dvd (show 0<c+3 by omega) hqD
  omega


end FibonacciRankGap

namespace FibonacciRankGap

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1

private theorem product_congruent_twos {q : ℕ} (a : List ℕ)
    (h : ∀ p ∈ a, p ≠ 2 → p ≡ 1 [MOD q]) :
    a.prod ≡ 2^(a.count 2) [MOD q] := by
  induction a with
  | nil => exact Nat.ModEq.refl 1
  | cons p a ih =>
    have htail := ih (fun s hs hn => h s (List.mem_cons_of_mem _ hs) hn)
    by_cases htwo : p=2
    · subst p
      simpa [List.count_cons,pow_succ,Nat.mul_comm] using htail.mul_left 2
    · have hhead := h p (List.mem_cons_self ..) htwo
      simpa [List.count_cons,htwo] using hhead.mul htail

private theorem sq_mod_four (a : ℕ) : a^2%4=a%2 := by
  have H := (Nat.mod_modEq a 4).pow 2
  change (a%4)^2%4 = a^2%4 at H
  have h := Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)
  have ht := Nat.mod_lt a (by decide : 0 < 4)
  generalize he : a%4 = u at *
  interval_cases u <;> norm_num at H h ⊢ <;> omega

/-- An odd rank with an aligned factor among the triple quotient's primes also needs
an unaligned odd factor. In fact the unaligned factor exists for every eligible q,d. -/
theorem unaligned_odd_factor {q d : ℕ} (_hq : q.Prime) (hl : 53 < q)
    (hodd : Odd d) (hqd : q ∣ Nat.fib d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.fib (d*3)/Nat.fib d ∧ ¬ p ≡ 1 [MOD q] := by
  let Q := Nat.fib (d*3)/Nat.fib d
  have hQ : Q = 5*(Nat.fib d)^2-3 := triple_fib_quotient hodd
  have hfpos := Nat.fib_pos.mpr hodd.pos
  have hh : 3 < 5*(Nat.fib d)^2 := by nlinarith
  have hpos : 0 < Q := by omega
  have hQadd : Q+3 = 5*(Nat.fib d)^2 := by omega
  have h4 : ¬ 4 ∣ Q := by
    intro hd
    have H := Nat.dvd_iff_mod_eq_zero.mp hd
    have hx : (Q+3)%4 = Nat.fib d%2 := by
      rw [hQadd,Nat.mul_mod,sq_mod_four]
      norm_num
      omega
    omega
  have hcount : Q.primeFactorsList.count 2 ≤ 1 := by
    rw [Nat.primeFactorsList_count_eq]
    by_contra! h
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hpos.ne').mpr (by omega))
  by_contra! hnone
  have hlist : ∀ p ∈ Q.primeFactorsList, p ≠ 2 → p ≡ 1 [MOD q] := by
    intro a ha hb
    exact hnone a (Nat.prime_of_mem_primeFactorsList ha) hb (Nat.dvd_of_mem_primeFactorsList ha)
  have h := product_congruent_twos Q.primeFactorsList hlist
  rw [Nat.prod_primeFactorsList hpos.ne'] at h
  let c := 2^(Q.primeFactorsList.count 2)
  have hcle : c ≤ 2 := by
    dsimp [c]
    generalize he : Q.primeFactorsList.count 2 = k at *
    interval_cases k <;> decide
  have hfz : (Nat.fib d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hqd
  have hz : (Q : ZMod q) = -(3 : ZMod q) := by
    rw [hQ]
    push_cast [Nat.cast_sub hh.le]
    simp [hfz]
  have hc : (Q : ZMod q) = (c : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff Q c q).mpr h
  have hzero : (↑(c+3) : ZMod q) = 0 := by
    push_cast
    rw [← hc,hz,neg_add_cancel]
  have hqD := (ZMod.natCast_eq_zero_iff ..).mp hzero
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hb := Nat.le_of_dvd (show 0<c+3 by omega) hqD
  omega


end FibonacciRankGap

namespace FibonacciRankGap

open OMA.R_arxiv_2604_17847_R1

private theorem prime_10651 : Nat.Prime 10651 := by
  apply prime_of_predecessor_factors _ 7 [2, 3, 5, 5, 71] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_11717 : Nat.Prime 11717 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 29, 101] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_13799 : Nat.Prime 13799 := by
  apply prime_of_predecessor_factors _ 7 [2, 6899] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_14243 : Nat.Prime 14243 := by
  apply prime_of_predecessor_factors _ 2 [2, 7121] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_14419 : Nat.Prime 14419 := by
  apply prime_of_predecessor_factors _ 2 [2, 3, 3, 3, 3, 89] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_15889 : Nat.Prime 15889 := by
  apply prime_of_predecessor_factors _ 21 [2, 2, 2, 2, 3, 331] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_16249 : Nat.Prime 16249 := by
  apply prime_of_predecessor_factors _ 17 [2, 2, 2, 3, 677] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_17159 : Nat.Prime 17159 := by
  apply prime_of_predecessor_factors _ 7 [2, 23, 373] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_17491 : Nat.Prime 17491 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 5, 11, 53] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_17609 : Nat.Prime 17609 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 31, 71] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_18077 : Nat.Prime 18077 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 4519] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_18371 : Nat.Prime 18371 := by
  apply prime_of_predecessor_factors _ 11 [2, 5, 11, 167] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_18481 : Nat.Prime 18481 := by
  apply prime_of_predecessor_factors _ 13 [2, 2, 2, 2, 3, 5, 7, 11] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_19441 : Nat.Prime 19441 := by
  apply prime_of_predecessor_factors _ 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_19801 : Nat.Prime 19801 := by
  apply prime_of_predecessor_factors _ 13 [2, 2, 2, 3, 3, 5, 5, 11] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_20357 : Nat.Prime 20357 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 7, 727] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_20641 : Nat.Prime 20641 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 2, 3, 5, 43] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_20773 : Nat.Prime 20773 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 3, 577] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_20981 : Nat.Prime 20981 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 5, 1049] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_21611 : Nat.Prime 21611 := by
  apply prime_of_predecessor_factors _ 2 [2, 5, 2161] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_22877 : Nat.Prime 22877 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 7, 19, 43] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_25237 : Nat.Prime 25237 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 3, 701] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_28403 : Nat.Prime 28403 := by
  apply prime_of_predecessor_factors _ 5 [2, 11, 1291] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_28559 : Nat.Prime 28559 := by
  apply prime_of_predecessor_factors _ 11 [2, 109, 131] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_28657 : Nat.Prime 28657 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 2, 3, 3, 199] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_29641 : Nat.Prime 29641 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 3, 5, 13, 19] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_29717 : Nat.Prime 29717 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 17, 19, 23] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_31721 : Nat.Prime 31721 := by
  apply prime_of_predecessor_factors _ 11 [2, 2, 2, 5, 13, 61] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_32189 : Nat.Prime 32189 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 13, 619] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_32803 : Nat.Prime 32803 := by
  apply prime_of_predecessor_factors _ 5 [2, 3, 7, 11, 71] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_34439 : Nat.Prime 34439 := by
  apply prime_of_predecessor_factors _ 11 [2, 67, 257] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_36017 : Nat.Prime 36017 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2251] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_36229 : Nat.Prime 36229 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 3019] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_39239 : Nat.Prime 39239 := by
  apply prime_of_predecessor_factors _ 7 [2, 23, 853] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_39953 : Nat.Prime 39953 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 11, 227] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_40193 : Nat.Prime 40193 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 157] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_41399 : Nat.Prime 41399 := by
  apply prime_of_predecessor_factors _ 7 [2, 7, 2957] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_44579 : Nat.Prime 44579 := by
  apply prime_of_predecessor_factors _ 2 [2, 31, 719] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_45319 : Nat.Prime 45319 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 7, 13, 83] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_46523 : Nat.Prime 46523 := by
  apply prime_of_predecessor_factors _ 5 [2, 7, 3323] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_54833 : Nat.Prime 54833 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 23, 149] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_57641 : Nat.Prime 57641 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 5, 11, 131] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_59369 : Nat.Prime 59369 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 41, 181] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_63443 : Nat.Prime 63443 := by
  apply prime_of_predecessor_factors _ 2 [2, 31721] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_31721 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_63907 : Nat.Prime 63907 := by
  apply prime_of_predecessor_factors _ 2 [2, 3, 10651] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_10651 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_65239 : Nat.Prime 65239 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 83, 131] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_76259 : Nat.Prime 76259 := by
  apply prime_of_predecessor_factors _ 2 [2, 7, 13, 419] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_77543 : Nat.Prime 77543 := by
  apply prime_of_predecessor_factors _ 5 [2, 137, 283] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_78479 : Nat.Prime 78479 := by
  apply prime_of_predecessor_factors _ 7 [2, 39239] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_39239 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_82799 : Nat.Prime 82799 := by
  apply prime_of_predecessor_factors _ 13 [2, 41399] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_41399 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_85469 : Nat.Prime 85469 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 23, 929] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_102013 : Nat.Prime 102013 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 3, 8501] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_103681 : Nat.Prime 103681 := by
  apply prime_of_predecessor_factors _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_108289 : Nat.Prime 108289 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 47] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_109441 : Nat.Prime 109441 := by
  apply prime_of_predecessor_factors _ 14 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 19] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_111109 : Nat.Prime 111109 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 47, 197] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_116849 : Nat.Prime 116849 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 67, 109] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_122323 : Nat.Prime 122323 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 19, 29, 37] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_123953 : Nat.Prime 123953 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 61, 127] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_125887 : Nat.Prime 125887 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 20981] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_20981 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_135721 : Nat.Prime 135721 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 3, 3, 5, 13, 29] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_137273 : Nat.Prime 137273 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 17159] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_17159 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_141961 : Nat.Prime 141961 := by
  apply prime_of_predecessor_factors _ 31 [2, 2, 2, 3, 5, 7, 13, 13] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_152519 : Nat.Prime 152519 := by
  apply prime_of_predecessor_factors _ 11 [2, 76259] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_76259 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_152897 : Nat.Prime 152897 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 2, 2389] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_166273 : Nat.Prime 166273 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 2, 2, 2, 2, 3, 433] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_190709 : Nat.Prime 190709 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 7, 7, 7, 139] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_201121 : Nat.Prime 201121 := by
  apply prime_of_predecessor_factors _ 11 [2, 2, 2, 2, 2, 3, 5, 419] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_258721 : Nat.Prime 258721 := by
  apply prime_of_predecessor_factors _ 23 [2, 2, 2, 2, 2, 3, 5, 7, 7, 11] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_281989 : Nat.Prime 281989 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 3, 3, 7, 373] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_290557 : Nat.Prime 290557 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 3, 7, 1153] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_322073 : Nat.Prime 322073 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 127, 317] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_381419 : Nat.Prime 381419 := by
  apply prime_of_predecessor_factors _ 2 [2, 190709] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_190709 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_401909 : Nat.Prime 401909 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 13, 59, 131] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_474541 : Nat.Prime 474541 := by
  apply prime_of_predecessor_factors _ 13 [2, 2, 3, 5, 11, 719] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_514229 : Nat.Prime 514229 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 11, 13, 29, 31] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_640457 : Nat.Prime 640457 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 223, 359] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_741469 : Nat.Prime 741469 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 7, 7, 13, 97] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_747829 : Nat.Prime 747829 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 3, 20773] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_20773 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_988681 : Nat.Prime 988681 := by
  apply prime_of_predecessor_factors _ 13 [2, 2, 2, 3, 5, 7, 11, 107] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_993589 : Nat.Prime 993589 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 82799] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_82799 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1429913 : Nat.Prime 1429913 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 11, 16249] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_16249 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1435097 : Nat.Prime 1435097 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 13, 13799] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_13799 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1536349 : Nat.Prime 1536349 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 11, 103, 113] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1668481 : Nat.Prime 1668481 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 79] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1872319 : Nat.Prime 1872319 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 7, 44579] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_44579 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2011211 : Nat.Prime 2011211 := by
  apply prime_of_predecessor_factors _ 10 [2, 5, 201121] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_201121 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2191261 : Nat.Prime 2191261 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 5, 59, 619] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2536031 : Nat.Prime 2536031 := by
  apply prime_of_predecessor_factors _ 7 [2, 5, 7, 36229] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_36229 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2605289 : Nat.Prime 2605289 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 2, 7, 46523] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_46523 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2903507 : Nat.Prime 2903507 := by
  apply prime_of_predecessor_factors _ 2 [2, 83, 17491] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_17491 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_3084989 : Nat.Prime 3084989 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 97, 7951] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_3595103 : Nat.Prime 3595103 := by
  apply prime_of_predecessor_factors _ 5 [2, 7, 491, 523] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_4139537 : Nat.Prime 4139537 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 258721] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_258721 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_4832521 : Nat.Prime 4832521 := by
  apply prime_of_predecessor_factors _ 23 [2, 2, 2, 3, 5, 7, 11, 523] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_6168709 : Nat.Prime 6168709 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 3, 7, 7, 13, 269] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_6376021 : Nat.Prime 6376021 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 5, 7, 17, 19, 47] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_6650333 : Nat.Prime 6650333 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 13, 17, 7523] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_9375829 : Nat.Prime 9375829 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 7, 11, 73, 139] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_13051873 : Nat.Prime 13051873 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 2, 2, 3, 3, 45319] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_45319 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_22885141 : Nat.Prime 22885141 := by
  apply prime_of_predecessor_factors _ 10 [2, 2, 3, 5, 381419] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_381419 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_28937449 : Nat.Prime 28937449 := by
  apply prime_of_predecessor_factors _ 11 [2, 2, 2, 3, 3, 401909] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_401909 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_29420747 : Nat.Prime 29420747 := by
  apply prime_of_predecessor_factors _ 2 [2, 457, 32189] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_32189 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_35239681 : Nat.Prime 35239681 := by
  apply prime_of_predecessor_factors _ 17 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 19, 23] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_39639893 : Nat.Prime 39639893 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 347, 28559] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_28559 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_40762577 : Nat.Prime 40762577 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 409, 6229] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_55945741 : Nat.Prime 55945741 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 5, 53, 73, 241] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_57624139 : Nat.Prime 57624139 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 3, 11, 13, 61, 367] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_67735001 : Nat.Prime 67735001 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 5, 5, 5, 5, 19, 23, 31] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_69375437 : Nat.Prime 69375437 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 13, 17, 78479] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_78479 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_75491183 : Nat.Prime 75491183 := by
  apply prime_of_predecessor_factors _ 5 [2, 13, 2903507] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_2903507 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_86020717 : Nat.Prime 86020717 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 47, 152519] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_152519 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_97639037 : Nat.Prime 97639037 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 11, 97, 22877] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_22877 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_103854299 : Nat.Prime 103854299 := by
  apply prime_of_predecessor_factors _ 2 [2, 1583, 32803] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_32803 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_142017737 : Nat.Prime 142017737 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 7, 2536031] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_2536031 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_159607993 : Nat.Prime 159607993 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 3, 6650333] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_6650333 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_230686501 : Nat.Prime 230686501 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 3, 5, 5, 5, 11, 11, 31, 41] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_361040209 : Nat.Prime 361040209 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 3, 97, 77543] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_77543 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_370248451 : Nat.Prime 370248451 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 5, 5, 11, 13, 41, 421] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_433494437 : Nat.Prime 433494437 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 29, 89, 199, 211] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_555003497 : Nat.Prime 555003497 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 69375437] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_69375437 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_782377909 : Nat.Prime 782377909 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 13, 41, 122323] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_122323 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_805134061 : Nat.Prime 805134061 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 3, 3, 5, 37, 59, 683] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1297027681 : Nat.Prime 1297027681 := by
  apply prime_of_predecessor_factors _ 14 [2, 2, 2, 2, 2, 3, 5, 13, 13, 59, 271] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1360418597 : Nat.Prime 1360418597 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3061, 111109] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_111109 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2710260697 : Nat.Prime 2710260697 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 3, 11, 13, 181, 4363] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_2971215073 : Nat.Prime 2971215073 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 2, 2, 3, 3, 7, 23, 139, 461] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_3415914041 : Nat.Prime 3415914041 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 2, 5, 7, 11, 17, 65239] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_65239 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_3821263937 : Nat.Prime 3821263937 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 2, 7, 47, 347, 523] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_4636701283 : Nat.Prime 4636701283 := by
  apply prime_of_predecessor_factors _ 2 [2, 3, 503, 1536349] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1536349 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_6766879543 : Nat.Prime 6766879543 := by
  apply prime_of_predecessor_factors _ 6 [2, 3, 23, 2269, 21611] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_21611 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_9603629381 : Nat.Prime 9603629381 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 5, 47, 643, 15889] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_15889 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_14736206161 : Nat.Prime 14736206161 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 3, 3, 5, 13, 29, 233, 233] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_18546805133 : Nat.Prime 18546805133 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 4636701283] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_4636701283 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_39589685693 : Nat.Prime 39589685693 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 19, 20641, 25237] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_20641 | exact prime_25237 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_46165371073 : Nat.Prime 46165371073 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 2, 2, 3, 2357, 102013] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_102013 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_153646615783 : Nat.Prime 153646615783 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 3, 11, 11, 71, 993589] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_993589 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_229602768949 : Nat.Prime 229602768949 := by
  apply prime_of_predecessor_factors _ 10 [2, 2, 3, 3, 7, 53, 269, 63907] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_63907 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_347502052673 : Nat.Prime 347502052673 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 2, 17, 17, 1303, 14419] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_14419 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_433823721139 : Nat.Prime 433823721139 := by
  apply prime_of_predecessor_factors _ 3 [2, 3, 3, 85469, 281989] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_85469 | exact prime_281989 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_448607550257 : Nat.Prime 448607550257 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 953, 29420747] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_29420747 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_515433841589 : Nat.Prime 515433841589 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 61, 73, 28937449] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_28937449 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_3962738232781 : Nat.Prime 3962738232781 := by
  apply prime_of_predecessor_factors _ 10 [2, 2, 3, 5, 18371, 3595103] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_18371 | exact prime_3595103 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_4531100550901 : Nat.Prime 4531100550901 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 5, 5, 7, 11, 31, 47, 61, 2207] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_6857029027549 : Nat.Prime 6857029027549 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 3, 3, 7, 29, 41, 22885141] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_22885141 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_8749412625119 : Nat.Prime 8749412625119 := by
  apply prime_of_predecessor_factors _ 11 [2, 11, 19, 125887, 166273] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_125887 | exact prime_166273 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_23370617748293 : Nat.Prime 23370617748293 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 19, 152897, 2011211] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_152897 | exact prime_2011211 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_48175350116081 : Nat.Prime 48175350116081 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 2, 2, 5, 11, 29, 73, 89, 290557] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_290557 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_73840189573217 : Nat.Prime 73840189573217 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 11, 31, 6766879543] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_6766879543 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_92180471494753 : Nat.Prime 92180471494753 := by
  apply prime_of_predecessor_factors _ 5 [2, 2, 2, 2, 2, 3, 3, 137, 179, 13051873] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_13051873 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_594960058508093 : Nat.Prime 594960058508093 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 17, 8749412625119] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_8749412625119 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1033043205255409 : Nat.Prime 1033043205255409 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 3, 3, 3, 3, 83, 9603629381] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_9603629381 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1459000305513721 : Nat.Prime 1459000305513721 := by
  apply prime_of_predecessor_factors _ 23 [2, 2, 2, 3, 3, 3, 5, 17, 19, 37, 107, 113, 9349] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1665088321800481 : Nat.Prime 1665088321800481 := by
  apply prime_of_predecessor_factors _ 11 [2, 2, 2, 2, 2, 3, 5, 59, 73, 89, 157, 57641] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_57641 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_30560446291135003 : Nat.Prime 30560446291135003 := by
  apply prime_of_predecessor_factors _ 2 [2, 3, 11, 11, 173, 311, 782377909] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_782377909 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_99194853094755497 : Nat.Prime 99194853094755497 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 13, 29, 211, 421, 370248451] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_370248451 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_3169251245945843761 : Nat.Prime 3169251245945843761 := by
  apply prime_of_predecessor_factors _ 14 [2, 2, 2, 2, 3, 5, 13, 17, 17, 73, 18481, 2605289] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_18481 | exact prime_2605289 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_5741461760879844361 : Nat.Prime 5741461760879844361 := by
  apply prime_of_predecessor_factors _ 13 [2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 19, 137273, 75491183] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_137273 | exact prime_75491183 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_6279830532252706321 : Nat.Prime 6279830532252706321 := by
  apply prime_of_predecessor_factors _ 17 [2, 2, 2, 2, 3, 3, 5, 31, 71, 3962738232781] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_3962738232781 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_7698999052751136773 : Nat.Prime 7698999052751136773 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 39953, 48175350116081] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_39953 | exact prime_48175350116081 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_23812215284009787769 : Nat.Prime 23812215284009787769 := by
  apply prime_of_predecessor_factors _ 11 [2, 2, 2, 3, 3, 7, 83, 97, 1123, 2791, 1872319] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1872319 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_76674415738994499773 : Nat.Prime 76674415738994499773 := by
  apply prime_of_predecessor_factors _ 2 [2, 2, 1283, 34439, 433823721139] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_34439 | exact prime_433823721139 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_227993117754975870677 : Nat.Prime 227993117754975870677 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 19, 491, 3733, 28403, 57624139] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_28403 | exact prime_57624139 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1228102094655551230559 : Nat.Prime 1228102094655551230559 := by
  apply prime_of_predecessor_factors _ 11 [2, 71, 283, 30560446291135003] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_30560446291135003 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_12369243068750242280033 : Nat.Prime 12369243068750242280033 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 7, 747829, 73840189573217] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_747829 | exact prime_73840189573217 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_14297347971975757800833 : Nat.Prime 14297347971975757800833 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 2, 2, 2, 2, 7, 103854299, 153646615783] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_103854299 | exact prime_153646615783 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_16000411124306403070561 : Nat.Prime 16000411124306403070561 := by
  apply prime_of_predecessor_factors _ 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 17609, 23370617748293] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_17609 | exact prime_23370617748293 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_1483547330343905886515273 : Nat.Prime 1483547330343905886515273 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 2, 151, 1228102094655551230559] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1228102094655551230559 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_185790722054921374395775013 : Nat.Prime 185790722054921374395775013 := by
  apply prime_of_predecessor_factors _ 3 [2, 2, 11, 29, 2659, 7459, 14243, 515433841589] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_14243 | exact prime_515433841589 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_4072353155773627601222196481 : Nat.Prime 4072353155773627601222196481 := by
  apply prime_of_predecessor_factors _ 17 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 19, 23, 89, 107, 199, 9901, 19801, 103681] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19801 | exact prime_103681 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem prime_5050260704396247169315999021 : Nat.Prime 5050260704396247169315999021 := by
  apply prime_of_predecessor_factors _ 6 [2, 2, 3, 5, 67, 89, 199, 1597, 3571, 9901, 19801, 63443] (by decide)
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19801 | exact prime_63443 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide)

private theorem screen_17 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 17 ∣ q+1) (hqd : q ∣ Nat.fib 17)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (17*3)) : False := by
  apply exclude_row [1597] [2, 1597, 6376021] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_6376021 | norm_num
  · simp [Nat.ModEq]

private theorem screen_19 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 19 ∣ q+1) (hqd : q ∣ Nat.fib 19)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (19*3)) : False := by
  apply exclude_row [37, 113] [2, 37, 113, 797, 54833] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_54833 | norm_num
  · simp [Nat.ModEq]

private theorem screen_21 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 21 ∣ q+1) (hqd : q ∣ Nat.fib 21)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (21*3)) : False := by
  apply exclude_row_no_anchor [2, 13, 421] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · simp

private theorem screen_23 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 23 ∣ q+1) (hqd : q ∣ Nat.fib 23)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (23*3)) : False := by
  apply exclude_row [28657] [2, 137, 829, 18077, 28657] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_28657 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_18077 | exact prime_28657 | norm_num
  · simp [Nat.ModEq]

private theorem screen_25 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 25 ∣ q+1) (hqd : q ∣ Nat.fib 25)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (25*3)) : False := by
  apply exclude_row_no_anchor [5, 5, 3001] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · simp

private theorem screen_27 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 27 ∣ q+1) (hqd : q ∣ Nat.fib 27)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (27*3)) : False := by
  apply exclude_row_no_anchor [2, 17, 53, 109] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  · simp

private theorem screen_29 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 29 ∣ q+1) (hqd : q ∣ Nat.fib 29)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (29*3)) : False := by
  apply exclude_row_no_anchor [514229] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_514229 | norm_num
  · simp

private theorem screen_31 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 31 ∣ q+1) (hqd : q ∣ Nat.fib 31)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (31*3)) : False := by
  apply exclude_row [557, 2417] [2, 557, 2417, 4531100550901] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_4531100550901 | norm_num
  · simp [Nat.ModEq]

private theorem screen_33 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 33 ∣ q+1) (hqd : q ∣ Nat.fib 33)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (33*3)) : False := by
  apply exclude_row_no_anchor [2, 89, 19801] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19801 | norm_num
  · simp

private theorem screen_35 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 35 ∣ q+1) (hqd : q ∣ Nat.fib 35)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (35*3)) : False := by
  apply exclude_row_no_anchor [5, 13, 141961] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_141961 | norm_num
  · simp

private theorem screen_37 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 37 ∣ q+1) (hqd : q ∣ Nat.fib 37)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (37*3)) : False := by
  apply exclude_row [73, 149, 2221] [2, 73, 149, 2221, 1459000305513721] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1459000305513721 | norm_num
  · simp [Nat.ModEq]

private theorem screen_39 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 39 ∣ q+1) (hqd : q ∣ Nat.fib 39)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (39*3)) : False := by
  apply exclude_row [2, 233, 135721] [2, 17, 233, 29717, 135721, 39589685693] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_135721 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_29717 | exact prime_135721 | exact prime_39589685693 | norm_num
  · simp [Nat.ModEq]

private theorem screen_41 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 41 ∣ q+1) (hqd : q ∣ Nat.fib 41)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (41*3)) : False := by
  apply exclude_row_no_anchor [2789, 59369] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_59369 | norm_num
  · simp

private theorem screen_43 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 43 ∣ q+1) (hqd : q ∣ Nat.fib 43)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (43*3)) : False := by
  apply exclude_row [433494437] [2, 257, 5417, 8513, 39639893, 433494437] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_433494437 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_39639893 | exact prime_433494437 | norm_num
  · simp [Nat.ModEq]

private theorem screen_45 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 45 ∣ q+1) (hqd : q ∣ Nat.fib 45)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (45*3)) : False := by
  apply exclude_row_no_anchor [2, 5, 17, 61, 109441] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_109441 | norm_num
  · simp

private theorem screen_47 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 47 ∣ q+1) (hqd : q ∣ Nat.fib 47)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (47*3)) : False := by
  apply exclude_row [2971215073] [2, 108289, 1435097, 142017737, 2971215073] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_2971215073 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_108289 | exact prime_1435097 | exact prime_142017737 | exact prime_2971215073 | norm_num
  · simp [Nat.ModEq]

private theorem screen_49 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 49 ∣ q+1) (hqd : q ∣ Nat.fib 49)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (49*3)) : False := by
  apply exclude_row [13, 97, 6168709] [2, 13, 97, 293, 421, 3529, 6168709, 347502052673] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_6168709 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_6168709 | exact prime_347502052673 | norm_num
  · simp [Nat.ModEq]

private theorem screen_51 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 51 ∣ q+1) (hqd : q ∣ Nat.fib 51)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (51*3)) : False := by
  apply exclude_row_no_anchor [2, 1597, 6376021] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_6376021 | norm_num
  · simp

private theorem screen_53 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 53 ∣ q+1) (hqd : q ∣ Nat.fib 53)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (53*3)) : False := by
  apply exclude_row [953, 55945741] [2, 317, 953, 55945741, 97639037, 229602768949] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_55945741 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_55945741 | exact prime_97639037 | exact prime_229602768949 | norm_num
  · simp [Nat.ModEq]

private theorem screen_55 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 55 ∣ q+1) (hqd : q ∣ Nat.fib 55)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (55*3)) : False := by
  apply exclude_row_no_anchor [5, 89, 661, 474541] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_474541 | norm_num
  · simp

private theorem screen_57 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 57 ∣ q+1) (hqd : q ∣ Nat.fib 57)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (57*3)) : False := by
  apply exclude_row [2, 37, 113, 797, 54833] [2, 17, 37, 113, 797, 6841, 54833, 5741461760879844361] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_54833 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_54833 | exact prime_5741461760879844361 | norm_num
  · simp [Nat.ModEq]

private theorem screen_59 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 59 ∣ q+1) (hqd : q ∣ Nat.fib 59)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (59*3)) : False := by
  apply exclude_row [353, 2710260697] [2, 353, 2191261, 805134061, 1297027681, 2710260697] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_2710260697 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_2191261 | exact prime_805134061 | exact prime_1297027681 | exact prime_2710260697 | norm_num
  · simp [Nat.ModEq]

private theorem screen_61 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 61 ∣ q+1) (hqd : q ∣ Nat.fib 61)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (61*3)) : False := by
  apply exclude_row [4513, 555003497] [2, 1097, 4513, 555003497, 14297347971975757800833] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_555003497 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_555003497 | exact prime_14297347971975757800833 | norm_num
  · simp [Nat.ModEq]

private theorem screen_63 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 63 ∣ q+1) (hqd : q ∣ Nat.fib 63)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (63*3)) : False := by
  apply exclude_row_no_anchor [2, 13, 17, 421, 35239681] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_35239681 | norm_num
  · simp

private theorem screen_65 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 65 ∣ q+1) (hqd : q ∣ Nat.fib 65)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (65*3)) : False := by
  apply exclude_row_no_anchor [5, 233, 14736206161] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_14736206161 | norm_num
  · simp

private theorem screen_67 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 67 ∣ q+1) (hqd : q ∣ Nat.fib 67)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (67*3)) : False := by
  apply exclude_row [269, 116849, 1429913] [2, 269, 5050260704396247169315999021, 1429913, 116849] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_116849 | exact prime_1429913 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_116849 | exact prime_1429913 | exact prime_5050260704396247169315999021 | norm_num
  · simp [Nat.ModEq]

private theorem screen_69 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 69 ∣ q+1) (hqd : q ∣ Nat.fib 69)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (69*3)) : False := by
  apply exclude_row [2, 137, 829, 18077, 28657] [2, 17, 137, 829, 18077, 28657, 4072353155773627601222196481] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_18077 | exact prime_28657 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_18077 | exact prime_28657 | exact prime_4072353155773627601222196481 | norm_num
  · simp [Nat.ModEq]

private theorem screen_71 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 71 ∣ q+1) (hqd : q ∣ Nat.fib 71)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (71*3)) : False := by
  apply exclude_row [6673, 46165371073] [2, 1277, 6673, 46165371073, 185790722054921374395775013] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_46165371073 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_46165371073 | exact prime_185790722054921374395775013 | norm_num
  · simp [Nat.ModEq]

private theorem screen_73 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 73 ∣ q+1) (hqd : q ∣ Nat.fib 73)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (73*3)) : False := by
  apply exclude_row [9375829, 86020717] [2, 123953, 4139537, 9375829, 86020717, 3169251245945843761] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_9375829 | exact prime_86020717 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_123953 | exact prime_4139537 | exact prime_9375829 | exact prime_86020717 | exact prime_3169251245945843761 | norm_num
  · simp [Nat.ModEq]

private theorem screen_75 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 75 ∣ q+1) (hqd : q ∣ Nat.fib 75)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (75*3)) : False := by
  apply exclude_row_no_anchor [2, 5, 5, 61, 3001, 230686501] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_230686501 | norm_num
  · simp

private theorem screen_77 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 77 ∣ q+1) (hqd : q ∣ Nat.fib 77)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (77*3)) : False := by
  apply exclude_row_no_anchor [13, 89, 988681, 4832521] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_988681 | exact prime_4832521 | norm_num
  · simp

private theorem screen_79 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 79 ∣ q+1) (hqd : q ∣ Nat.fib 79)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (79*3)) : False := by
  apply exclude_row [157, 92180471494753] [2, 157, 1668481, 40762577, 92180471494753, 7698999052751136773] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_92180471494753 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1668481 | exact prime_40762577 | exact prime_92180471494753 | exact prime_7698999052751136773 | norm_num
  · simp [Nat.ModEq]

private theorem screen_81 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 81 ∣ q+1) (hqd : q ∣ Nat.fib 81)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (81*3)) : False := by
  apply exclude_row [2, 17, 53, 109, 2269, 4373, 19441] [2, 17, 53, 109, 2269, 4373, 19441, 448607550257, 16000411124306403070561] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19441 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19441 | exact prime_448607550257 | exact prime_16000411124306403070561 | norm_num
  · simp [Nat.ModEq]

private theorem screen_83 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 83 ∣ q+1) (hqd : q ∣ Nat.fib 83)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (83*3)) : False := by
  apply exclude_row [99194853094755497] [2, 1033043205255409, 99194853094755497, 23812215284009787769] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_99194853094755497 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1033043205255409 | exact prime_99194853094755497 | exact prime_23812215284009787769 | norm_num
  · simp [Nat.ModEq]

private theorem screen_85 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 85 ∣ q+1) (hqd : q ∣ Nat.fib 85)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (85*3)) : False := by
  apply exclude_row_no_anchor [5, 1597, 9521, 3415914041] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_3415914041 | norm_num
  · simp

private theorem screen_87 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 87 ∣ q+1) (hqd : q ∣ Nat.fib 87)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (87*3)) : False := by
  apply exclude_row [2, 173, 514229, 3821263937] [2, 17, 173, 2089, 20357, 36017, 40193, 322073, 514229, 3821263937, 6857029027549] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_514229 | exact prime_3821263937 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_20357 | exact prime_36017 | exact prime_40193 | exact prime_322073 | exact prime_514229 | exact prime_3821263937 | exact prime_6857029027549 | norm_num
  · simp [Nat.ModEq]

private theorem screen_89 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 89 ∣ q+1) (hqd : q ∣ Nat.fib 89)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (89*3)) : False := by
  apply exclude_row_no_anchor [1069, 1665088321800481] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_1665088321800481 | norm_num
  · simp

private theorem screen_91 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 91 ∣ q+1) (hqd : q ∣ Nat.fib 91)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (91*3)) : False := by
  apply exclude_row [13, 13, 233, 741469, 159607993] [2, 13, 13, 233, 421, 135721, 640457, 741469, 159607993, 1483547330343905886515273] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_741469 | exact prime_159607993 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_135721 | exact prime_640457 | exact prime_741469 | exact prime_159607993 | exact prime_1483547330343905886515273 | norm_num
  · simp [Nat.ModEq]

private theorem screen_93 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 93 ∣ q+1) (hqd : q ∣ Nat.fib 93)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (93*3)) : False := by
  apply exclude_row [2, 557, 2417, 4531100550901] [2, 17, 557, 2417, 11717, 4531100550901, 594960058508093, 6279830532252706321] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_4531100550901 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_11717 | exact prime_4531100550901 | exact prime_594960058508093 | exact prime_6279830532252706321 | norm_num
  · simp [Nat.ModEq]

private theorem screen_95 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 95 ∣ q+1) (hqd : q ∣ Nat.fib 95)
    (_hp : p.Prime) (_hpc : p ≡ 1 [MOD q]) (_hpf : p ∣ Nat.fib (95*3)) : False := by
  apply exclude_row_no_anchor [5, 37, 113, 761, 29641, 67735001] (by decide +kernel) ?_ ?_ hq hl hc hd hqd
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_29641 | exact prime_67735001 | norm_num
  · simp

private theorem screen_97 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 97 ∣ q+1) (hqd : q ∣ Nat.fib 97)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (97*3)) : False := by
  apply exclude_row [193, 389, 3084989, 361040209] [2, 193, 389, 3084989, 361040209, 76674415738994499773, 227993117754975870677] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_3084989 | exact prime_361040209 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_3084989 | exact prime_361040209 | exact prime_76674415738994499773 | exact prime_227993117754975870677 | norm_num
  · simp [Nat.ModEq]

private theorem screen_99 {q p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hd : 99 ∣ q+1) (hqd : q ∣ Nat.fib 99)
    (hp : p.Prime) (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (99*3)) : False := by
  apply exclude_row [2, 17, 89, 197, 19801, 18546805133] [2, 17, 53, 89, 109, 197, 593, 4157, 19801, 1360418597, 18546805133, 12369243068750242280033] (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ hq hl hc hd hqd hp hpc hpf
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19801 | exact prime_18546805133 | norm_num
  ·
    simp only [List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact prime_19801 | exact prime_1360418597 | exact prime_18546805133 | exact prime_12369243068750242280033 | norm_num
  · simp [Nat.ModEq]

theorem no_small_third_multiplier {q d p : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hc : q%4=1) (hodd : Odd d) (hd : d ∣ q+1) (hqd : q ∣ Nat.fib d)
    (hlo : 48 < 3*d) (hhi : d ≤ 99) (hp : p.Prime)
    (hpc : p ≡ 1 [MOD q]) (hpf : p ∣ Nat.fib (d*3)) : False := by
  obtain ⟨k,hk⟩ := hodd
  subst d
  have hklo : 8 ≤ k := by omega
  have hkhi : k ≤ 49 := by omega
  interval_cases k
  all_goals first
    | exact screen_17 hq hl hc hd hqd hp hpc hpf
    | exact screen_19 hq hl hc hd hqd hp hpc hpf
    | exact screen_21 hq hl hc hd hqd hp hpc hpf
    | exact screen_23 hq hl hc hd hqd hp hpc hpf
    | exact screen_25 hq hl hc hd hqd hp hpc hpf
    | exact screen_27 hq hl hc hd hqd hp hpc hpf
    | exact screen_29 hq hl hc hd hqd hp hpc hpf
    | exact screen_31 hq hl hc hd hqd hp hpc hpf
    | exact screen_33 hq hl hc hd hqd hp hpc hpf
    | exact screen_35 hq hl hc hd hqd hp hpc hpf
    | exact screen_37 hq hl hc hd hqd hp hpc hpf
    | exact screen_39 hq hl hc hd hqd hp hpc hpf
    | exact screen_41 hq hl hc hd hqd hp hpc hpf
    | exact screen_43 hq hl hc hd hqd hp hpc hpf
    | exact screen_45 hq hl hc hd hqd hp hpc hpf
    | exact screen_47 hq hl hc hd hqd hp hpc hpf
    | exact screen_49 hq hl hc hd hqd hp hpc hpf
    | exact screen_51 hq hl hc hd hqd hp hpc hpf
    | exact screen_53 hq hl hc hd hqd hp hpc hpf
    | exact screen_55 hq hl hc hd hqd hp hpc hpf
    | exact screen_57 hq hl hc hd hqd hp hpc hpf
    | exact screen_59 hq hl hc hd hqd hp hpc hpf
    | exact screen_61 hq hl hc hd hqd hp hpc hpf
    | exact screen_63 hq hl hc hd hqd hp hpc hpf
    | exact screen_65 hq hl hc hd hqd hp hpc hpf
    | exact screen_67 hq hl hc hd hqd hp hpc hpf
    | exact screen_69 hq hl hc hd hqd hp hpc hpf
    | exact screen_71 hq hl hc hd hqd hp hpc hpf
    | exact screen_73 hq hl hc hd hqd hp hpc hpf
    | exact screen_75 hq hl hc hd hqd hp hpc hpf
    | exact screen_77 hq hl hc hd hqd hp hpc hpf
    | exact screen_79 hq hl hc hd hqd hp hpc hpf
    | exact screen_81 hq hl hc hd hqd hp hpc hpf
    | exact screen_83 hq hl hc hd hqd hp hpc hpf
    | exact screen_85 hq hl hc hd hqd hp hpc hpf
    | exact screen_87 hq hl hc hd hqd hp hpc hpf
    | exact screen_89 hq hl hc hd hqd hp hpc hpf
    | exact screen_91 hq hl hc hd hqd hp hpc hpf
    | exact screen_93 hq hl hc hd hqd hp hpc hpf
    | exact screen_95 hq hl hc hd hqd hp hpc hpf
    | exact screen_97 hq hl hc hd hqd hp hpc hpf
    | exact screen_99 hq hl hc hd hqd hp hpc hpf

end FibonacciRankGap

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1
open FibonacciRankGap

/-- At least one early witness for the multiplier 3 uses a proper divisor of the rank. -/
def H1 : Prop :=
  ∀ q d : ℕ, q.Prime → 53 < q → q%4=1 → Odd d →
    d = rankOfApparition q → pisano q = 4*d → d ∣ q+1 →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    99 < d → 4*q < Nat.fib (3*d) →
    (∃ h : ℕ, h.Prime ∧ h ≠ 2 ∧ h ∣ Nat.fib (d*3)/Nat.fib d ∧ ¬ h ≡ 1 [MOD q]) →
    (∀ l < q, l.Prime → l%4=3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2*q*((rankOfApparition p).gcd d+1)+1 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
      rankOfApparition p / (rankOfApparition p).gcd d = 3 ∧
      (rankOfApparition p).gcd d < d) →
    ∃ l > q, l.Prime ∧ l%4=3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        rankOfApparition p / (rankOfApparition p).gcd d ≠ l

/-- Every early witness for the multiplier 3 has rank exactly 3*d. -/
def H2 : Prop :=
  ∀ q d : ℕ, q.Prime → 53 < q → q%4=1 → Odd d →
    d = rankOfApparition q → pisano q = 4*d → d ∣ q+1 →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    99 < d → 4*q < Nat.fib (3*d) →
    (∃ h : ℕ, h.Prime ∧ h ≠ 2 ∧ h ∣ Nat.fib (d*3)/Nat.fib d ∧ ¬ h ≡ 1 [MOD q]) →
    (∀ l < q, l.Prime → l%4=3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2*q*((rankOfApparition p).gcd d+1)+1 ≤ p) →
    (∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
      rankOfApparition p / (rankOfApparition p).gcd d = 3 →
      (rankOfApparition p).gcd d = d) →
    ∃ l > q, l.Prime ∧ l%4=3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        rankOfApparition p / (rankOfApparition p).gcd d ≠ l

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q d hq hl hc hodd hd hP hdiv hbad hout hlo hf cover
  have hdpos := hodd.pos
  have hqd : q ∣ Nat.fib d := hd.symm ▸ fib_at_rank q
  obtain ⟨p,hp,hpc,h3⟩ := cover 3 (by omega) (by decide) (by decide)
  have no : ¬ p ∣ Nat.fib d := by
    intro hpfd
    have dP : d ∣ pisano q := hP.symm ▸ dvd_mul_left d 4
    have hpp := hpfd.trans (Nat.fib_dvd _ _ dP)
    exact hbad ((totient_witness_iff hq (by omega)).mpr (Or.inr ⟨p,hp,hpc,hpp⟩))
  have hpf := (rank_prime_iff_fib hdpos (by decide : Nat.Prime 3) no).mp h3
  have hlarge : 99 < d := by
    by_contra! hsmall
    exact no_small_third_multiplier hq hl hc hodd hdiv hqd hlo hsmall hp hpc hpf
  have hnotunit := unaligned_odd_factor hq hl hodd hqd
  have hcover : ∀ l < q, l.Prime → l%4=3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2*q*((rankOfApparition p).gcd d+1)+1 ≤ p := by
    intro l hlt hlp hl3
    obtain ⟨p,hp,hpc,hr⟩ := cover l hlt hlp hl3
    have hlodd : Odd l := Nat.odd_iff.mpr (by omega)
    exact ⟨p,hp,hpc,hr,(neighbor_witness_bound hq (by omega) hodd hdiv hlodd hp hpc hr).1⟩
  by_cases hproper : ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
      rankOfApparition p / (rankOfApparition p).gcd d = 3 ∧
      (rankOfApparition p).gcd d < d
  · exact h1 q d hq hl hc hodd hd hP hdiv hbad hout hlarge hf hnotunit hcover hproper
  · apply h2 q d hq hl hc hodd hd hP hdiv hbad hout hlarge hf hnotunit hcover
    intro p hp hpc hr
    apply le_antisymm (Nat.le_of_dvd hdpos (Nat.gcd_dvd_right _ _))
    exact Nat.le_of_not_gt (fun h => hproper ⟨p,hp,hpc,hr,h⟩)


end OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1
