import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R2
import Mathlib.Data.Nat.Choose.Lucas

/-!
For p >= i, every carry in C(n,i) is associated with a unique
offset u<i and a maximal block q=p^e in n-u. Its lower remainder
u is below p. Under @Satoshi-Kusumoto's local obstruction, both
j and n-j have remainders at most u at q, so each carry in C(n,i)
also occurs in C(j,i) and C(n-j,i). Lucas' theorem splits C(n,j)
into the lower single-digit coefficient and the upper coefficient
at q. Neither is divisible by p, so the exact obstruction rules
out every common prime at least i, including the case p=i.

The kernel checks n<=128. The remaining cases are i=4,5,6,8
and i=7 or 9<=i<=26, with prime-power caps and transferred
valuation bounds available to both branches.
-/

namespace CommonBinomialPrime

theorem residue_choose_congruence {p : ℕ} (hp : p.Prime) (e N J u r : ℕ)
    (hu : u < p) (hr : r < p) :
    (p^(e+1)*N+u).choose (p^(e+1)*J+r) ≡
      u.choose r * N.choose J [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (p^(e+1)*N+u) % p=u := by
    rw [pow_succ',mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
  have hj : (p^(e+1)*J+r) % p=r := by
    rw [pow_succ',mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have hN : (p^(e+1)*N+u)/p=p^e*N := by
    rw [pow_succ',mul_assoc,Nat.add_comm,Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt hu,zero_add]
  have hJ : (p^(e+1)*J+r)/p=p^e*J := by
    rw [pow_succ',mul_assoc,Nat.add_comm,Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt hr,zero_add]
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := p^(e+1)*N+u) (k := p^(e+1)*J+r)
  rw [hn,hj,hN,hJ] at hl
  exact hl.trans ((Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    (p := p) (a := N) (b := J) (k := e)).mul_left (u.choose r))

theorem no_dvd_of_maximal_block {p n j q u : ℕ} (hp : p.Prime) (hq : ∃ t : ℕ, q=p^(t+1))
    (hu : n % q=u) (hl : j % q ≤ u) (hup : ¬p ∣ (n/q).choose (j/q)) (hsmall : u < p) :
    ¬p ∣ n.choose j := by
  obtain ⟨t,rfl⟩ := hq
  have hn' : n=p^(t+1)*(n/p^(t+1))+u := by
    have hh := Nat.mod_add_div n (p^(t+1))
    rw [hu,Nat.add_comm] at hh
    exact hh.symm
  have hj' : j=p^(t+1)*(j/p^(t+1))+j % p^(t+1) := by
    have hh := Nat.mod_add_div j (p^(t+1))
    rw [Nat.add_comm] at hh
    exact hh.symm
  have hc := residue_choose_congruence hp t (n/p^(t+1)) (j/p^(t+1)) u (j % p^(t+1))
    hsmall (hl.trans_lt hsmall)
  rw [← hn',← hj'] at hc
  intro hd
  have hc' : u.choose (j % p^(t+1)) * (n/p^(t+1)).choose (j/p^(t+1)) ≡ 0 [MOD p] :=
    hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  rcases hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hc') with hlow | hhigh
  · have hmul := Nat.choose_mul_factorial_mul_factorial hl
    have hfac : p∣u.factorial := hmul ▸ (hlow.trans
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    exact (not_le_of_gt hsmall) (hp.dvd_factorial.mp hfac)
  · exact hup hhigh

theorem local_block_of_carry {n i j p b : ℕ} (hin : i ≤ n) (hp : p.Prime) (hip : i ≤ p)
    (hb : 0 < b) (hbcarry : n % p^b < i % p^b)
    (h : ∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p
      i < q → j % q+(n-j) % q=u ∧ ¬p ∣ (n/q).choose (j/q)) :
    ∃ e ≥ b, let q := p^e
      n % q=n % p^b ∧ j % q+(n-j) % q=n % p^b ∧ ¬p ∣ (n/q).choose (j/q) := by
  have hqbig : i < p^b := by
    have hpP : p ≤ p^b := by simpa using Nat.pow_le_pow_right hp.one_le hb
    by_contra! hle
    have hEq : i=p^b := by omega
    rw [hEq,Nat.mod_self] at hbcarry
    exact (Nat.not_lt_zero _) hbcarry
  let u := n % p^b
  have hui : u < i := by simpa only [u,Nat.mod_eq_of_lt hqbig] using hbcarry
  have hnu : n-u≠0 := by omega
  have hd : p^b∣n-u := by
    change p^b∣n-n % p^b
    refine ⟨n/p^b,?_⟩
    have hh := Nat.mod_add_div n (p^b)
    omega
  have hpd : p∣n-u := (dvd_pow_self p hb.ne').trans hd
  have hmem : p∈(n-u).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hnu⟩
  let e := (n-u).factorization p
  let q := p^e
  have hbe : b ≤ e := (hp.pow_dvd_iff_le_factorization hnu).mp hd
  have hq : i < q := hqbig.trans_le (Nat.pow_le_pow_right hp.one_le hbe)
  obtain ⟨hrem,hupper⟩ := h u hui p hmem hip hq
  change j % q+(n-j) % q=u at hrem
  change ¬p∣(n/q).choose (j/q) at hupper
  have hqd : q∣n-u := (hp.pow_dvd_iff_le_factorization hnu).mpr (le_refl _)
  have hnq : n % q=u := by
    have hde : n=(n-u)+u := by omega
    rw [hde,Nat.add_mod,Nat.mod_eq_zero_of_dvd hqd,zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (hui.trans hq)]
  exact ⟨e,hbe,hnq,hrem,hupper⟩

theorem no_common_prime_of_local {n i j : ℕ} (hin : i ≤ n)
    (h : ∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p
      i < q → j % q+(n-j) % q=u ∧ ¬p ∣ (n/q).choose (j/q)) :
    ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p∣n.choose i ∧ p∣n.choose j := by
  rintro ⟨p,hp,hip,hi,hj⟩
  obtain ⟨b,hb,hbcarry⟩ := OMA.R_Erdos699_erdos_699_R1_H2_R1.carry_of_dvd hp hin hi
  obtain ⟨e,hbe,hnq,hrem,hupper⟩ := local_block_of_carry hin hp hip hb hbcarry h
  have he : ∃ t : ℕ, p^e=p^(t+1) := by
    refine ⟨e-1,?_⟩
    rw [show e-1+1=e by omega]
  have hr : j % p^e ≤ n % p^b := (Nat.le_add_right _ _).trans_eq hrem
  have hlow : n % p^b < p := hbcarry.trans_le ((Nat.mod_le _ _).trans hip)
  exact (no_dvd_of_maximal_block hp he hnq hr hupper hlow) hj

end CommonBinomialPrime

namespace CommonBinomialPrime

private theorem carry_test {n i q : ℕ} (hi : i ≤ n) (hq : 0 < q) :
    (q ≤ i % q+(n-i) % q) ↔ n % q < i % q := by
  have hm : (i % q+(n-i) % q) % q=n % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hi]
  have hi_lt := Nat.mod_lt i hq
  have hj_lt := Nat.mod_lt (n-i) hq
  by_cases h : q ≤ i % q+(n-i) % q
  · have hs : i % q+(n-i) % q-q < q := by omega
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt hs] at hm
    exact iff_of_true h (by omega)
  · rw [Nat.mod_eq_of_lt (by omega)] at hm
    exact iff_of_false h (by omega)

theorem transferred_valuation {n i j p : ℕ} (hp : p.Prime) (hip : i ≤ p)
    (hij : i ≤ j) (hcomp : i ≤ n-j) (hjn : j ≤ n)
    (h : ∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p
      i < q → j % q+(n-j) % q=u ∧ ¬p ∣ (n/q).choose (j/q)) :
    (n.choose i).factorization p ≤ (j.choose i).factorization p ∧
    (n.choose i).factorization p ≤ ((n-j).choose i).factorization p := by
  have hin := hij.trans hjn
  have transfer {k : ℕ} (hik : i ≤ k) (hkn : k ≤ n)
      (hplace : ∀ e : ℕ, k % p^e ≤ j % p^e+(n-j) % p^e) :
      (n.choose i).factorization p ≤ (k.choose i).factorization p := by
    let B := Nat.log p n+1
    have hB : Nat.log p n < B := by dsimp [B]; omega
    have hBk : Nat.log p k < B := (Nat.log_mono_right hkn).trans_lt hB
    rw [Nat.factorization_choose hp hin hB,Nat.factorization_choose hp hik hBk]
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hbB,hc⟩ := Finset.mem_filter.mp hb
    have hbpos : 0 < b := (Finset.mem_Ico.mp hbB).1
    have hrem := (carry_test hin (pow_pos hp.pos b)).mp hc
    obtain ⟨e,hbe,_,hjr,_⟩ := local_block_of_carry hin hp hip hbpos hrem h
    have hsmall : k % p^e < p^b := (hplace e).trans_lt (by rw [hjr]; exact Nat.mod_lt _ (pow_pos hp.pos b))
    have hmod : k % p^b=k % p^e := by
      rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow p hbe),Nat.mod_eq_of_lt hsmall]
    refine Finset.mem_filter.mpr ⟨hbB,(carry_test hik (pow_pos hp.pos b)).mpr ?_⟩
    rw [hmod]
    exact ((hplace e).trans_eq hjr).trans_lt hrem
  exact ⟨transfer hij hjn (fun _ => Nat.le_add_right _ _),
    transfer hcomp (Nat.sub_le _ _) (fun _ => Nat.le_add_left _ _)⟩

end CommonBinomialPrime

namespace CommonBinomialPrime

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem small_common_prime :
    ∀ n : Fin 129, ∀ i : Fin 18, ∀ j : Fin 27,
    4 ≤ i.val → j.val ≤ n.val/2 → n.val ≤ j.val^2 → j.val^3 < n.val^2 →
    3*i.val < 2*j.val →
    ∃ p : Fin 129, p.val.Prime ∧ i.val ≤ p.val ∧
      p.val ∣ n.val.choose i.val ∧ p.val ∣ n.val.choose j.val := by decide +kernel

theorem finite_common_prime {n i j : ℕ} (hn : n ≤ 128) (hi : 4 ≤ i) (hj : j ≤ n/2)
    (hs : n ≤ j^2) (hc : j^3 < n^2) (hij : 3*i < 2*j) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p∣n.choose i ∧ p∣n.choose j := by
  have hj_lt : j < 27 := by
    by_contra! h
    have hc' := Nat.pow_le_pow_left h 3
    have hn' := Nat.pow_le_pow_left hn 2
    norm_num at hc' hn'
    omega
  have hi_lt : i < 18 := by omega
  obtain ⟨p,hp⟩ := small_common_prime ⟨n,by omega⟩ ⟨i,hi_lt⟩ ⟨j,hj_lt⟩ hi hj hs hc hij
  exact ⟨p.val,hp⟩

end CommonBinomialPrime

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2_H1_R1

open CommonBinomialPrime

private theorem local_prime_power_le {n i j : ℕ} (hij : i ≤ j)
    (h : ∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p
      i < q → j%q+(n-j)%q=u ∧ ¬p ∣ (n/q).choose (j/q)) :
    ∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p
      i < q → q ≤ j := by
  intro u hu p hp hip
  let q := p^(n-u).factorization p
  change i < q → q ≤ j
  intro hq
  have hr : j%q+(n-j)%q=u := (h u hu p hp hip hq).1
  have hjr : j%q ≤ u := (Nat.le_add_right _ _).trans_eq hr
  by_contra! hlt
  rw [Nat.mod_eq_of_lt hlt] at hjr
  omega

def H1 : Prop :=
  ∀ n i j : ℕ, 128 < n → (i=4 ∨ i=5 ∨ i=6 ∨ i=8) →
    j ≤ n/2 → n ≤ j^2 → j^3 < n^2 → n^(i-Nat.primeCounting' i) ≤ j^i →
    3*i < 2*j →
    (∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p; i < q → q ≤ j) →
    (∀ p : ℕ, p.Prime → i ≤ p →
      (n.choose i).factorization p ≤ (j.choose i).factorization p ∧
      (n.choose i).factorization p ≤ ((n-j).choose i).factorization p) →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p∣n.choose i ∧ p∣n.choose j

def H2 : Prop :=
  ∀ n i j : ℕ, 128 < n → (i=7 ∨ 9 ≤ i) → i ≤ 26 →
    j ≤ n/2 → n ≤ j^2 → j^3 < n^2 → n^(i-Nat.primeCounting' i) ≤ j^i →
    3*i < 2*j →
    (∀ u < i, ∀ p ∈ (n-u).primeFactors, i ≤ p →
      let q := p^(n-u).factorization p; i < q → q ≤ j) →
    (∀ p : ℕ, p.Prime → i ≤ p →
      (n.choose i).factorization p ≤ (j.choose i).factorization p ∧
      (n.choose i).factorization p ≤ ((n-j).choose i).factorization p) →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p∣n.choose i ∧ p∣n.choose j

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2.H1 := by
  intro hsmall hlarge n i j hi hi₂ hj hs hc hpow hsep hlocal
  have hij : i ≤ j := by omega
  have hjn : j ≤ n := hj.trans (Nat.div_le_self _ _)
  have hno := no_common_prime_of_local (hij.trans hjn) hlocal
  by_cases hn : n ≤ 128
  · exact hno (finite_common_prime hn hi hj hs hc hsep)
  have hcap := local_prime_power_le hij hlocal
  have hval (p : ℕ) (hp : p.Prime) (hip : i ≤ p) :=
    transferred_valuation hp hip hij (by omega) hjn hlocal
  by_cases hcases : i=4 ∨ i=5 ∨ i=6 ∨ i=8
  · exact hno (hsmall n i j (by omega) hcases hj hs hc hpow hsep hcap hval)
  · exact hno (hlarge n i j (by omega) (by omega) hi₂ hj hs hc hpow hsep hcap hval)

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2_H1_R1
