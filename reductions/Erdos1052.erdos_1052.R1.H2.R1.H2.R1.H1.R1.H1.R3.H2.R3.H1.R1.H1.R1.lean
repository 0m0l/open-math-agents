import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1

/-!
# Prime orders and the second occurrence of a binary divisor

Write a for the exponent of 2 in a unitary perfect number, q for a repeated odd prime in
2^a+1, and k for the order of -2^64 modulo q. Earlier team computations give local examples
with k=3 and k=13. Neither index occurs under the full hypotheses. The first would force 11
to divide n. The second gives three distinct binary prime factors that are 2 modulo 3 and a
fourth repeated prime that is 1 modulo 3, contradicting the product bound at 3329.

The residual order divides a/64, is odd, and satisfies 256k ∣ q-1. Since q divides
2^(64k)+1, a uniform bound for k suffices. If the square of q divides the binary factor, q
divides the exponent or satisfies the base-two Wieferich congruence. When the binary factor
contains only one copy, the unitary divisor product gives an odd prime-power supplier. A
simple odd supplier must have size at least 2q-1.

The unitary product, pointwise product bound and unique divisibility by 3 are in the imported
reductions. The general Wieferich criterion below comes from the merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3 (odd_add_dvd kernel_pointwise_budget)
open Finset
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1_H1_R1.Arithmetic

theorem indexLayer {a p : ℕ} (ha : a % 128 = 64) (hp : p ∣ a) (hc : p.Coprime 64) :
    2^(64*p)+1 ∣ 2^a+1 := by
  have eq : a=64*(a/64) := by omega
  have hpt : p ∣ a/64 := hc.dvd_of_dvd_mul_left (eq ▸ hp)
  obtain ⟨v,hv⟩ := hpt
  have eo : Odd (a/64) := ⟨a/128,by omega⟩
  have ev : Odd v := Odd.of_dvd_nat eo ⟨p,hv.trans (Nat.mul_comm _ _)⟩
  have ea : a=(64*p)*v := by rw [Nat.mul_assoc,←hv]; exact eq
  simpa only [ea,pow_mul] using odd_add_dvd (x:=2^(64*p)) ev

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twoIndices {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (had : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h5 : 5 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (hb : 274177 ∈ S ∨ 137089 ∈ S) (h11 : ¬11 ∣ n) :
    ¬3 ∣ padicValNat 2 n ∧ ¬13 ∣ padicValNat 2 n := by
  let a := padicValNat 2 n
  change a%128=64 at ha
  change ¬3 ∣ a ∧ ¬13 ∣ a
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (by change 1 ≤ a; omega)
  obtain ⟨_,minS,K,K',P,hP,hK,_,E,mem⟩ := core_setup h hS had hu htwo
  obtain ⟨closeP,seed,uniqueP,_⟩ := facts hP hK E
  have p5 := (mem 5).mpr ⟨by decide, by decide, h5, big_notMem minS (by decide)⟩
  have binary {r : ℕ} (pr : r.Prime) (rm : r%3=2) (rd : r ∣ 2^a+1) : r ∈ S := by
    have r2 : r ≠ 2 := by
      rintro rfl
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp rd)
    by_contra miss
    have eq := uniqueP 3 (by decide) (by decide) (big_notMem minS (by decide)) r
      (seed r pr r2 miss rd) 5 p5 (by omega) (by decide)
    subst r
    have ea : a=64*(a/64) := by omega
    have dr := Nat.mod_eq_zero_of_dvd rd
    rw [ea, pow_mul, Nat.add_mod, Nat.pow_mod, show 2^64%5=1 by decide, one_pow] at dr
    norm_num at dr
  constructor
  · intro h3
    have d : 769 ∣ 2^a+1 := (by decide : 769 ∣ 2^(64*3)+1).trans (indexLayer ha h3 (by decide))
    have p769 := seed 769 (by norm_num1) (by decide) (big_notMem minS (by decide)) d
    have p11 := closeP 11 (by decide) (by decide) (big_notMem minS (by decide)) 769 p769 (by decide)
    exact h11 ((mem 11).mp p11).2.2.1
  · intro h13
    let B : ℕ := 2^64+1
    let D : ℕ := ((2^64)^13+1)/(B*3329)
    have layer : (2^64)^13+1 ∣ 2^a+1 := by
      simpa only [pow_mul] using indexLayer ha h13 (by decide)
    obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 B (by decide)
    obtain ⟨r,rp,rd,rm⟩ := exists_prime_mod3 D (by decide)
    have ps := binary pp pm (pd.trans ((by decide : B ∣ (2^64)^13+1).trans layer))
    have rs := binary rp rm (rd.trans ((by decide : D ∣ (2^64)^13+1).trans layer))
    have ss := binary (r:=3329) (by norm_num1) (by decide) ((by decide : 3329 ∣ (2^64)^13+1).trans layer)
    obtain ⟨b,bm,bc⟩ : ∃ b ∈ S, b%3=1 := by
      rcases hb with e|e
      · exact ⟨274177,e,by decide⟩
      · exact ⟨137089,e,by decide⟩
    have pr : p ≠ r := by
      rintro rfl
      exact pp.not_dvd_one ((show B.gcd D = 1 by decide) ▸ Nat.dvd_gcd pd rd)
    have pn : p ≠ 3329 := fun e => (by decide : ¬3329 ∣ B) (e ▸ pd)
    have rn : r ≠ 3329 := fun e => (by decide : ¬3329 ∣ D) (e ▸ rd)
    have bp : b ≠ p := by omega
    have br : b ≠ r := by omega
    have bn : b ≠ 3329 := by omega
    have four : ({b,p,r,3329} : Finset ℕ).card = 4 := by simp [bp,br,bn,pr,pn,rn]
    have incl : ({b,p,r,3329} : Finset ℕ) ⊆ S := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl <;> assumption
    have count := Finset.card_le_card incl
    have bound := kernel_pointwise_budget ss (fun z hz => (had z hz).2) hu
    omega

/-- A square divisor whose exponent is coprime to the prime yields a Wieferich congruence. -/
theorem wieferich_of_square_shift {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : ¬p ∣ e) (hd : p ^ 2 ∣ z ^ e + 1) : z ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
  have hpz : ¬p ∣ z := by
    intro h
    have hz := h.trans (dvd_pow_self z he0)
    have hshift := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hz).mp hshift)
  let x : ZMod (p ^ 2) := z
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (z ^ e + 1) (p ^ 2)).mpr hd
    push_cast at h
    exact eq_neg_iff_add_eq_zero.mpr h
  have h2e : x ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; ring
  have hcop : z.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpz).symm.pow_right 2
  have heuler : x ^ (p * (p - 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    push_cast at h
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
    exact h
  have hprimecop : p.Coprime (2 * e) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr hp2, hp.coprime_iff_not_dvd.mpr he⟩
  have horder : orderOf x ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hcop' : (orderOf x).Coprime p := (hprimecop.coprime_dvd_right horder).symm
  have hfinal := hcop'.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler)
  have hpow : x ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hfinal
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact hpow

theorem squareOrOddSource {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (pr : q.Prime) (square : q^2 ∣ n) :
    q^2 ∣ 2^padicValNat 2 n+1 ∨ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ q ∣ 1+p^n.factorization p := by
  classical
  by_cases other : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ q ∣ 1+p^n.factorization p
  · exact Or.inr other
  left
  have twoMem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩
  let odd := n.primeFactors.erase 2
  have cop : q.Coprime (∏ p ∈ odd, (1+p^n.factorization p)) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    exact pr.coprime_iff_not_dvd.mpr (fun d => other ⟨p,mem,ne,d⟩)
  have total := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1+p^n.factorization p) twoMem] at total
  have divides : q^2 ∣ (1+2^n.factorization 2)*(∏ p ∈ odd, (1+p^n.factorization p)) :=
    total ▸ square.trans (dvd_mul_left n 2)
  simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using
    (cop.pow_left 2).dvd_of_dvd_mul_right divides

theorem classifyOddSource {n p q : ℕ} (hn : n ≠ 0) (pp : p ∈ n.primeFactors)
    (p2 : p ≠ 2) (qp : q.Prime) (q2 : q ≠ 2) (d : q ∣ 1+p^n.factorization p) :
    p ≠ q ∧ (2 ≤ n.factorization p ∨ (n.factorization p = 1 ∧ q ∣ p+1 ∧ 2*q ≤ p+1)) := by
  have pr := Nat.prime_of_mem_primeFactors pp
  have ep := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors pp)
  have distinct : p ≠ q := by
    rintro rfl
    exact pr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p ep.ne')).mp d)
  refine ⟨distinct,?_⟩
  by_cases multi : 2 ≤ n.factorization p
  · exact Or.inl multi
  have one : n.factorization p = 1 := by omega
  have dq : q ∣ p+1 := by simpa only [one,pow_one,Nat.add_comm 1] using d
  have d2 : 2 ∣ p+1 := by obtain ⟨t,ht⟩ := pr.odd_of_ne_two p2; omega
  have cop := (Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)
  exact Or.inr ⟨one,dq,Nat.le_of_dvd (Nat.succ_pos _) (cop.mul_dvd_of_dvd_of_dvd d2 dq)⟩

theorem orderPeriod {q a : ℕ} (hq : q.Prime) (ha : a%128=64)
    (d : q ∣ 2^a+1) (qmod : q%256=1) :
    let k := orderOf (-(2 : ZMod q)^64)
    k.Prime → k ∣ a/64 ∧ Odd k ∧ 256*k ∣ q-1 ∧ q ∣ 2^(64*k)+1 := by
  intro k pk
  have : Fact q.Prime := ⟨hq⟩
  have eq : a=64*(a/64) := by omega
  have oddIndex : Odd (a/64) := ⟨a/128,by omega⟩
  have neg : (2:ZMod q)^a = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr d
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have kt : k ∣ a/64 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [oddIndex.neg_pow, ← pow_mul, ←eq, neg, neg_neg]
  have ko := Odd.of_dvd_nat oddIndex kt
  have oddOrder : (-(2:ZMod q)^64)^k = 1 := pow_orderOf_eq_one _
  have power : (2:ZMod q)^(64*k) = -1 := by
    rw [ko.neg_pow] at oddOrder
    rw [pow_mul,←oddOrder,neg_neg]
  have dq : q ∣ 2^(64*k)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [power,neg_add_cancel]
  have nz : -(2:ZMod q)^64 ≠ 0 := by
    rintro hz
    rw [hz,zero_pow pk.ne_zero] at oddOrder
    exact zero_ne_one oddOrder
  have kd : k ∣ q-1 := ZMod.orderOf_dvd_card_sub_one nz
  have pd : 256 ∣ q-1 := by omega
  have kn : k ≠ 2 := by obtain ⟨t,ht⟩ := ko; omega
  have cop : k.Coprime 256 := ((Nat.coprime_primes pk Nat.prime_two).mpr kn).pow_right 8
  exact ⟨kt,ko,cop.symm.mul_dvd_of_dvd_of_dvd pd kd,dq⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1_H1_R1.Arithmetic

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1_H1_R1.Arithmetic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1_H1_R1

/-- The repeated binary prime also divides the exponent of 2. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    S.card ≤ 518 →
    ∀ q ∈ S, q ∣ 2 ^ padicValNat 2 n + 1 → q % 256 = 1 →
      let k := orderOf (-(2 : ZMod q) ^ 64)
      k.Prime → ¬ k ∣ 2 ^ padicValNat 2 n + 1 →
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) → 5 ≤ k → k ≠ 13 →
      256 * k ∣ q - 1 → q ∣ 2 ^ (64 * k) + 1 →
      q ∣ padicValNat 2 n → k ≤ K

/-- The square divides the binary component and gives a base-two Wieferich congruence. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    S.card ≤ 518 →
    ∀ q ∈ S, q ∣ 2 ^ padicValNat 2 n + 1 → q % 256 = 1 →
      let k := orderOf (-(2 : ZMod q) ^ 64)
      k.Prime → ¬ k ∣ 2 ^ padicValNat 2 n + 1 →
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) → 5 ≤ k → k ≠ 13 →
      256 * k ∣ q - 1 → q ∣ 2 ^ (64 * k) + 1 →
      ¬ q ∣ padicValNat 2 n → q ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (q - 1) ≡ 1 [MOD q ^ 2] → k ≤ K

/-- An odd prime power with exponent at least two supplies another factor of q. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    S.card ≤ 518 →
    ∀ q ∈ S, q ∣ 2 ^ padicValNat 2 n + 1 → q % 256 = 1 →
      let k := orderOf (-(2 : ZMod q) ^ 64)
      k.Prime → ¬ k ∣ 2 ^ padicValNat 2 n + 1 →
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) → 5 ≤ k → k ≠ 13 →
      256 * k ∣ q - 1 → q ∣ 2 ^ (64 * k) + 1 →
      ¬ q ∣ padicValNat 2 n → ¬ q ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
      (∃ p ∈ S, p ≠ q ∧ q ∣ 1 + p ^ n.factorization p) → k ≤ K

/-- The other supplier is a simple prime at least twice q minus one. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    S.card ≤ 518 →
    ∀ q ∈ S, q ∣ 2 ^ padicValNat 2 n + 1 → q % 256 = 1 →
      let k := orderOf (-(2 : ZMod q) ^ 64)
      k.Prime → ¬ k ∣ 2 ^ padicValNat 2 n + 1 →
      (¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) → 5 ≤ k → k ≠ 13 →
      256 * k ∣ q - 1 → q ∣ 2 ^ (64 * k) + 1 →
      ¬ q ∣ padicValNat 2 n → ¬ q ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
      (¬ ∃ p ∈ S, p ≠ q ∧ q ∣ 1 + p ^ n.factorization p) →
      (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧ n.factorization p = 1 ∧ q ∣ p + 1 ∧ 2*q ≤ p+1) → k ≤ K

section Proof

lemma indexArithmetic {a : ℕ} (h : a%128=64) : a=64*(a/64) ∧ 1 ≤ a := by omega

lemma primeIndexAtLeastFive {k : ℕ} (h : k.Prime) (o : Odd k) (e : k ≠ 3) : 5 ≤ k := by
  have := h.two_le
  obtain ⟨u,hu⟩ := o
  omega

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1.H1 := by
  rintro ⟨K1,h1⟩ ⟨K2,h2⟩ ⟨K3,powerSupplier⟩ ⟨K4,external⟩
  let K := max (max K1 K2) (max K3 K4)
  refine ⟨2^(64*K)+1,?_⟩
  intro n hn hns S hS had hu h4 h3 h5 h7 h19 hwide h16 hmod h31 hsmall h223 ha hb hsize q qm dq q256
  let a := padicValNat 2 n
  let k := orderOf (-(2 : ZMod q)^64)
  change k.Prime → ¬ k ∣ 2^a+1 → q ≤ 2^(64*K)+1
  intro pk miss
  have no11 : ¬ 11 ∣ n := by
    intro d
    have bad := hsmall 11 (by decide) d (by decide)
    norm_num at bad
  have excl := twoIndices hn hS had hu h5 ha hb no11
  obtain ⟨qp,q2,qsq⟩ := (hS q).mp qm
  obtain ⟨kt,ko,congruence,period⟩ := orderPeriod qp ha dq q256 pk
  obtain ⟨eq,apos⟩ := indexArithmetic ha
  have ka : k ∣ a := kt.trans ⟨64,eq.trans (Nat.mul_comm _ _)⟩
  have k3 : k ≠ 3 := fun e => excl.1 (e ▸ ka)
  have k13 : k ≠ 13 := fun e => excl.2 (e ▸ ka)
  have k5 := primeIndexAtLeastFive pk ko k3
  specialize h1 n hn hns S hS had hu h4 h3 h5 h7 h19 hwide h16 hmod h31 hsmall h223 ha hb hsize q qm dq q256 pk miss excl k5 k13 congruence period
  specialize h2 n hn hns S hS had hu h4 h3 h5 h7 h19 hwide h16 hmod h31 hsmall h223 ha hb hsize q qm dq q256 pk miss excl k5 k13 congruence period
  specialize powerSupplier n hn hns S hS had hu h4 h3 h5 h7 h19 hwide h16 hmod h31 hsmall h223 ha hb hsize q qm dq q256 pk miss excl k5 k13 congruence period
  specialize external n hn hns S hS had hu h4 h3 h5 h7 h19 hwide h16 hmod h31 hsmall h223 ha hb hsize q qm dq q256 pk miss excl k5 k13 congruence period
  have bound : k ≤ K := by
    by_cases shared : q ∣ a
    · have bound1 := h1 shared
      exact bound1.trans ((le_max_left _ _).trans (le_max_left _ _))
    by_cases square : q^2 ∣ 2^a+1
    · have bound2 := h2 shared square (wieferich_of_square_shift qp q2 shared square)
      exact bound2.trans ((le_max_right _ _).trans (le_max_left _ _))
    by_cases repeated : ∃ p ∈ S, p ≠ q ∧ q ∣ 1+p^n.factorization p
    · have bound3 := powerSupplier shared square repeated
      exact bound3.trans ((le_max_left _ _).trans (le_max_right _ _))
    have two : 2 ∣ n := dvd_of_one_le_padicValNat apos
    obtain ⟨p,pm,p2,dp⟩ := (squareOrOddSource hn two qp qsq).resolve_left square
    obtain ⟨dist,more|simple⟩ := classifyOddSource hn.2.ne' pm p2 qp q2 dp
    · have pr := Nat.prime_of_mem_primeFactors pm
      have ps := (hS p).mpr ⟨pr,p2,(Nat.Prime.pow_dvd_iff_le_factorization pr hn.2.ne').mpr more⟩
      exact (repeated ⟨p,ps,dist,dp⟩).elim
    · have bound4 := external shared square repeated ⟨p,pm,p2,dist,simple⟩
      exact bound4.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (Nat.le_of_dvd (Nat.succ_pos _) period).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 bound)) 1)

end Proof

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H1_R1_H1_R1
