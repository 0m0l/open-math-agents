import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1

/-!
# Supplier regimes in the large-499 branch

The usual balance leaves either a large supplier of 313 or the prime 2503.
In the latter case only two smaller suppliers of 2503 survive the cofactor
table. Both must themselves have a larger simple supplier.

The prime support and earlier supplier floors come from PRs 58465 and 69539.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem five_power_order_divisor {q b a v : ℕ} (prime : q.Prime) (odd : q≠2)
    (factor : q ∣ b^a+1) (div : 2^v ∣ a) : 2^(v+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have neg_one_ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr factor
  push_cast at zero
  obtain ⟨m,hm⟩ := div
  have hx : ((b:ZMod q)^m)^(2^v) = -1 := by
    rw [← pow_mul,mul_comm,←hm]
    linear_combination zero
  have hx0 : (b:ZMod q)^m ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by norm_num))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have h1 : ¬ ((b:ZMod q)^m)^(2^v)=1 := by rw [hx]; exact neg_one_ne
  have h2 : ((b:ZMod q)^m)^(2^(v+1))=1 := by rw [pow_succ,pow_mul,hx]; norm_num
  rw [← orderOf_eq_prime_pow h1 h2]
  exact ZMod.orderOf_dvd_card_sub_one hx0

private theorem odd_binary_blocked_by_period {p a m : ℕ} (period : (2:ZMod p)^m=1)
    (odd : Odd m) (different : (-1:ZMod p)≠1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,odd.neg_one_pow,period,one_pow] at eq
  exact different eq

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem odd_binary_blocked_by_negative_even_power {p a m : ℕ} (period : (2:ZMod p)^m= -1)
    (even : Even m) (odd : Odd a) (different : (1:ZMod p)≠ -1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,even.neg_one_pow,period,odd.neg_one_pow] at eq
  exact different eq

set_option maxRecDepth 16000 in
theorem five_odd_deep_2503_supplier_candidates {a e p k : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) = 2^(a+1)*5^e*(∏ q∈P,q))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hp : p∈P) (large : 20023≤p) (shift : p+1=2503*k) (rem : k%6=2) :
    p=20023 ∨ p=125149 ∨ 260311≤p := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have exclude (c t : ℕ) (cp : c.Prime) (ne2 : c≠2) (ne5 : c∉({5}:Finset ℕ))
      (mem : t∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ))
      (div : c∣t+1) (size : t<20023) : ¬c∣k := by
    intro dk
    have dp : c∣p+1 := shift.symm ▸ dk.mul_left 2503
    have eq := unique c cp ne2 ne5 p hp t (core mem) dp div
    omega
  have no7 := exclude 7 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have no37 := exclude 37 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have table : ∀ j : Fin 104, j.val%6=2 → ¬7∣j.val → ¬37∣j.val →
      j.val=8 ∨ j.val=50 ∨ ∃ d∈({5,7,11,13,17,59,67,113,227}:Finset ℕ),
        d<2503*j.val-1 ∧ d∣2503*j.val-1 := by decide +kernel
  by_cases small : k<104
  · rcases table ⟨k,small⟩ rem no7 no37 with
        eq|eq|⟨d,hd,less,div⟩
    · change k=8 at eq
      exact Or.inl (by omega)
    · change k=50 at eq
      exact Or.inr (Or.inl (by omega))
    · have nonunit : ∀ r∈({5,7,11,13,17,59,67,113,227}:Finset ℕ), 1<r := by decide
      have pform : 2503*k-1=p := by omega
      change d<2503*k-1 at less
      change d∣2503*k-1 at div
      rw [pform] at less div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with one|all
      · have : 1<d := nonunit d hd
        omega
      · omega
  · exact Or.inr (Or.inr (by omega))

private theorem binary_pow_20023 : (2:ZMod 20023)^10011=1 := by
  have pow0 : (2:ZMod 20023)^0=1 := by simp
  have pow1 : (2:ZMod 20023)^1=2 := by
    calc
      (2:ZMod 20023)^1 = (2:ZMod 20023)^(0*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (1:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow0]
      _ = 2 := by decide
  have pow2 : (2:ZMod 20023)^2=4 := by
    calc
      (2:ZMod 20023)^2 = (2:ZMod 20023)^(1*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (2:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow1]
      _ = 4 := by decide
  have pow4 : (2:ZMod 20023)^4=16 := by
    calc
      (2:ZMod 20023)^4 = (2:ZMod 20023)^(2*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (4:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow2]
      _ = 16 := by decide
  have pow9 : (2:ZMod 20023)^9=512 := by
    calc
      (2:ZMod 20023)^9 = (2:ZMod 20023)^(4*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (16:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow4]
      _ = 512 := by decide
  have pow19 : (2:ZMod 20023)^19=3690 := by
    calc
      (2:ZMod 20023)^19 = (2:ZMod 20023)^(9*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (512:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow9]
      _ = 3690 := by decide
  have pow39 : (2:ZMod 20023)^39=920 := by
    calc
      (2:ZMod 20023)^39 = (2:ZMod 20023)^(19*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (3690:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow19]
      _ = 920 := by decide
  have pow78 : (2:ZMod 20023)^78=5434 := by
    calc
      (2:ZMod 20023)^78 = (2:ZMod 20023)^(39*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (920:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow39]
      _ = 5434 := by decide
  have pow156 : (2:ZMod 20023)^156=14454 := by
    calc
      (2:ZMod 20023)^156 = (2:ZMod 20023)^(78*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (5434:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow78]
      _ = 14454 := by decide
  have pow312 : (2:ZMod 20023)^312=18157 := by
    calc
      (2:ZMod 20023)^312 = (2:ZMod 20023)^(156*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (14454:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow156]
      _ = 18157 := by decide
  have pow625 : (2:ZMod 20023)^625=15931 := by
    calc
      (2:ZMod 20023)^625 = (2:ZMod 20023)^(312*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (18157:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow312]
      _ = 15931 := by decide
  have pow1251 : (2:ZMod 20023)^1251=10472 := by
    calc
      (2:ZMod 20023)^1251 = (2:ZMod 20023)^(625*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (15931:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow625]
      _ = 10472 := by decide
  have pow2502 : (2:ZMod 20023)^2502=16836 := by
    calc
      (2:ZMod 20023)^2502 = (2:ZMod 20023)^(1251*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (10472:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow1251]
      _ = 16836 := by decide
  have pow5005 : (2:ZMod 20023)^5005=10616 := by
    calc
      (2:ZMod 20023)^5005 = (2:ZMod 20023)^(2502*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (16836:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow2502]
      _ = 10616 := by decide
  have pow10011 : (2:ZMod 20023)^10011=1 := by
    calc
      (2:ZMod 20023)^10011 = (2:ZMod 20023)^(5005*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (10616:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow5005]
      _ = 1 := by decide
  exact pow10011

private theorem binary_pow_125149 : (2:ZMod 125149)^62574=-1 := by
  have pow0 : (2:ZMod 125149)^0=1 := by simp
  have pow1 : (2:ZMod 125149)^1=2 := by
    calc
      (2:ZMod 125149)^1 = (2:ZMod 125149)^(0*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (1:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow0]
      _ = 2 := by decide
  have pow3 : (2:ZMod 125149)^3=8 := by
    calc
      (2:ZMod 125149)^3 = (2:ZMod 125149)^(1*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (2:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow1]
        simp only [pow_one]
      _ = 8 := by decide
  have pow7 : (2:ZMod 125149)^7=128 := by
    calc
      (2:ZMod 125149)^7 = (2:ZMod 125149)^(3*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (8:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow3]
      _ = 128 := by decide
  have pow15 : (2:ZMod 125149)^15=32768 := by
    calc
      (2:ZMod 125149)^15 = (2:ZMod 125149)^(7*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (128:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow7]
      _ = 32768 := by decide
  have pow30 : (2:ZMod 125149)^30=88553 := by
    calc
      (2:ZMod 125149)^30 = (2:ZMod 125149)^(15*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (32768:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow15]
      _ = 88553 := by decide
  have pow61 : (2:ZMod 125149)^61=95534 := by
    calc
      (2:ZMod 125149)^61 = (2:ZMod 125149)^(30*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (88553:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow30]
      _ = 95534 := by decide
  have pow122 : (2:ZMod 125149)^122=4033 := by
    calc
      (2:ZMod 125149)^122 = (2:ZMod 125149)^(61*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (95534:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow61]
      _ = 4033 := by decide
  have pow244 : (2:ZMod 125149)^244=120868 := by
    calc
      (2:ZMod 125149)^244 = (2:ZMod 125149)^(122*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (4033:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow122]
      _ = 120868 := by decide
  have pow488 : (2:ZMod 125149)^488=55207 := by
    calc
      (2:ZMod 125149)^488 = (2:ZMod 125149)^(244*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (120868:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow244]
      _ = 55207 := by decide
  have pow977 : (2:ZMod 125149)^977=118504 := by
    calc
      (2:ZMod 125149)^977 = (2:ZMod 125149)^(488*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (55207:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow488]
      _ = 118504 := by decide
  have pow1955 : (2:ZMod 125149)^1955=82005 := by
    calc
      (2:ZMod 125149)^1955 = (2:ZMod 125149)^(977*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (118504:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow977]
      _ = 82005 := by decide
  have pow3910 : (2:ZMod 125149)^3910=63659 := by
    calc
      (2:ZMod 125149)^3910 = (2:ZMod 125149)^(1955*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (82005:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow1955]
      _ = 63659 := by decide
  have pow7821 : (2:ZMod 125149)^7821=37024 := by
    calc
      (2:ZMod 125149)^7821 = (2:ZMod 125149)^(3910*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (63659:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow3910]
      _ = 37024 := by decide
  have pow15643 : (2:ZMod 125149)^15643=39158 := by
    calc
      (2:ZMod 125149)^15643 = (2:ZMod 125149)^(7821*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (37024:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow7821]
      _ = 39158 := by decide
  have pow31287 : (2:ZMod 125149)^31287=46832 := by
    calc
      (2:ZMod 125149)^31287 = (2:ZMod 125149)^(15643*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (39158:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow15643]
      _ = 46832 := by decide
  have pow62574 : (2:ZMod 125149)^62574=125148 := by
    calc
      (2:ZMod 125149)^62574 = (2:ZMod 125149)^(31287*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (46832:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow31287]
      _ = 125148 := by decide
  simpa only [show (125148:ZMod 125149)=-1 by decide] using pow62574

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_deep_small_2503_suppliers_unseeded {a e p : ℕ}
    (odd : Odd a) (deep : 2^9∣e) (choice : p=20023 ∨ p=125149) :
    ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have facts : p.Prime ∧ p≠2 ∧ ¬1024∣p-1 := by
    rcases choice with rfl|rfl
    · exact ⟨by norm_num,by decide,by decide⟩
    · exact ⟨by norm_num,by decide,by decide⟩
  obtain ⟨pr,ne2,bad⟩ := facts
  refine ⟨?_,fun d => bad (five_power_order_divisor (b:=5) (v:=9) pr ne2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) deep)⟩
  rcases choice with rfl|rfl
  · exact odd_binary_blocked_by_period (m:=10011) binary_pow_20023 (by decide) (by decide)
  · exact odd_binary_blocked_by_negative_even_power (m:=62574) binary_pow_125149
      (by decide) odd (by decide)

theorem five_simple_supplier_from_seed_exclusion {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) = 2^(a+1)*5^e*(∏ q∈P,q))
    (mem : p∈P) (nb : ¬p∣2^a+1) (nf : ¬p∣1+5^e) :
    ∃ r∈P, p<r ∧ p∣r+1 := by
  have pData := prime p mem
  have lhs : p ∣ (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) := by
    rw [balance]
    exact (Finset.dvd_prod_of_mem (fun q=>q) mem).mul_left _
  rcases pData.1.dvd_mul.mp lhs with pf|shift
  · exact ((pData.1.dvd_mul.mp pf).elim nb nf).elim
  obtain ⟨r,hr,edge⟩ := (Prime.dvd_finsetProd_iff pData.1.prime _).mp shift
  have size := two_mul_le
    pData.1 pData.2 (prime r hr).1 (prime r hr).2 edge
  have lo := pData.1.two_le
  exact ⟨r,hr,by omega,edge⟩

theorem five_odd_deep_small_2503_supplier_next {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) = 2^(a+1)*5^e*(∏ q∈P,q))
    (no2mod3 : ∀ q∈P,q%3≠2) (odd : Odd a) (deep : 2^9∣e)
    (hp : p∈P) (choice : p=20023 ∨ p=125149) :
    ∃ r∈P, p∣r+1 ∧ 8*p-1≤r := by
  obtain ⟨nb,nf⟩ := five_odd_deep_small_2503_suppliers_unseeded odd deep choice
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance hp nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have pr := (prime r hr).1
  have rOdd := Nat.odd_iff.mp (pr.odd_of_ne_two (prime r hr).2)
  have psize : 3<p := by rcases choice with eq|eq <;> omega
  have no0 : r%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have r3 : r%3=1 := by have := no2mod3 r hr; omega
  have table : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := table ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans rOdd)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans r3)
  change r%6=1 at r6
  have p6 : p%6=1 := by rcases choice with rfl|rfl <;> decide
  have collect : (p%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (shift ▸ rfl)
  rw [p6] at collect
  have k6 : k%6=2 := by omega
  by_contra! tooSmall
  have kmin : k<8 := by
    by_contra! le
    have larger := Nat.mul_le_mul_left p le
    omega
  have k2 : k=2 := by omega
  have divisible : (p*2-1).Prime := by
    have same : p*2-1=r := by rw [k2] at shift; omega
    rwa [same]
  rcases choice with rfl|rfl
  · have no : ¬Nat.Prime 40045 := by norm_num
    exact no divisible
  · have no : ¬Nat.Prime 250297 := by norm_num
    exact no divisible

theorem five_odd_deep_support_even {a e : ℕ} {P : Finset ℕ}
    (ares : a%6=1) (eeven : Even e) (three : 3∈P)
    (prime : ∀ p∈P, p.Prime)
    (no2mod3 : ∀ p∈P,p%3≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p)) :
    Even P.card := by
  have six : (2^6:ℕ) ≡ 1 [MOD 9] := by decide
  have aeq : a = 6*(a/6)+1 := by omega
  have binaryResidue : (2^a+1)%9 = 3 := by
    have power := ((six.pow (a/6)).mul_right 2).add_right 1
    have m : (2^a+1) ≡ 3 [MOD 9] := by
      conv_lhs => rw [aeq,pow_add,pow_mul]
      simpa using power
    exact m
  let u := (2^a+1)/3
  have binary : 2^a+1=3*u := by dsimp [u]; omega
  have ures : u%3=1 := by dsimp [u]; omega
  have cast_one (n : ℕ) (hn : n%3=1) : (n:ZMod 3)=1 := by
    have m := congrArg (fun i : ℕ => (i:ZMod 3)) (Nat.mod_add_div n 3)
    push_cast at m
    have zero : (3:ZMod 3)=0 := by decide
    simpa [hn,zero] using m.symm
  have rest (p : ℕ) (hp : p∈P.erase 3) : (p:ZMod 3)=1 := by
    have mem := Finset.mem_of_mem_erase hp
    have uneq := (Finset.mem_erase.mp hp).1
    have nonzero : p%3≠0 := by
      intro zero
      exact uneq (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p mem)).mp
        (Nat.dvd_of_mod_eq_zero zero)).symm)
    exact cast_one p (by have := no2mod3 p mem; omega)
  have splitP : insert 3 (P.erase 3)=P := Finset.insert_erase three
  have missing : 3∉P.erase 3 := Finset.notMem_erase 3 P
  have primeProduct : (∏ p∈P,p)=3*(∏ p∈P.erase 3,p) := by
    nth_rewrite 1 [←splitP]
    rw [Finset.prod_insert missing]
  have reduced : u*(1+5^e)*(∏ p∈P,(p+1)) =
      2^(a+1)*5^e*(∏ p∈P.erase 3,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    simpa only [binary,primeProduct,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
  have lower : (∏ p∈P.erase 3,(p:ZMod 3))=1 := by
    calc
      _ = ∏ _ ∈ P.erase 3, (1:ZMod 3) := Finset.prod_congr rfl rest
      _ = 1 := Finset.prod_const_one
  have upper : (∏ p∈P,((p:ZMod 3)+1)) = (2:ZMod 3)^(P.erase 3).card := by
    calc
      _ = ((3:ZMod 3)+1)*(∏ p∈P.erase 3,((p:ZMod 3)+1)) := by
        nth_rewrite 1 [←splitP]
        rw [Finset.prod_insert missing]
        simp only [Nat.cast_ofNat]
      _ = ∏ _ ∈ P.erase 3, (2:ZMod 3) := by
        rw [show (3:ZMod 3)+1=1 by decide,one_mul]
        apply Finset.prod_congr rfl
        intro p hp
        rw [rest p hp]
        norm_num
      _ = _ := Finset.prod_const 2
  have evenPower (n : ℕ) (hn : Even n) : (2:ZMod 3)^n=1 := by
    obtain ⟨k,hk⟩ := hn
    rw [hk,←two_mul,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
  have ap1 : Even (a+1) := by use (a+1)/2; omega
  have fives : (5:ZMod 3)^e=1 := by
    rw [show (5:ZMod 3)=2 by decide,evenPower e eeven]
  have ringEquation := congrArg (fun n : ℕ => (n:ZMod 3)) reduced
  push_cast at ringEquation
  rw [cast_one u ures,evenPower (a+1) ap1,fives,lower,upper] at ringEquation
  rw [show ((1:ZMod 3)+1)=2 by decide] at ringEquation
  have twoPower : (2:ZMod 3)^P.card=1 := by
    rw [←Finset.card_erase_add_one three,pow_succ]
    simpa [mul_comm] using ringEquation
  rcases Nat.even_or_odd P.card with ev|od
  · exact ev
  · obtain ⟨k,hk⟩ := od
    rw [hk,pow_add,evenPower (2*k) (by use k; omega),one_mul] at twoPower
    exact False.elim ((by decide : (2:ZMod 3)≠1) twoPower)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j)≠2^j) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    20≤a → Even P.card →
    (∃ p∈P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ 102793≤p) →
    2503∈P → 20023∈P →
    (∃ r∈P, 20023∣r+1 ∧ 160183≤r) → a≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j)≠2^j) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    20≤a → Even P.card →
    (∃ p∈P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ 102793≤p) →
    2503∈P → 125149∈P →
    (∃ r∈P, 125149∣r+1 ∧ 1001191≤r) → a≤A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j)≠2^j) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    20≤a → Even P.card →
    (∃ p∈P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ 102793≤p) →
    2503∈P → (∃ p∈P, 2503∣p+1 ∧ 260311≤p) → a≤A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j)≠2^j) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    20≤a → Even P.card →
    (∃ p∈P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ 102793≤p) →
    (∃ p∈P, 313∣p+1 ∧ 15649≤p) → a≤A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨E,hE⟩
  let M := max 19 (max (max A B) (max C E))
  refine ⟨M,?_⟩
  intro n
  dsimp only
  intro hn repeated odd divs a14 deep no2 core small valuations exterior src313 src499
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ)))
  by_cases low : a≤19
  · exact low.trans (by unfold M; omega)
  have minimum : 20≤a := by omega
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have eEven : Even e := by
    obtain ⟨m,h⟩ := deep
    exact ⟨256*m,by omega⟩
  have parity := five_odd_deep_support_even (divs a dvd_rfl) eEven (core (by decide))
    (fun p hp => (prime p hp).1) no2 balance
  obtain ⟨q,hq,k,shift,rem,split,next⟩ := src313
  rcases split with eq|high
  · subst q
    obtain ⟨p,hp,j,shiftp,modp,lower⟩ := next rfl
    rcases five_odd_deep_2503_supplier_candidates prime balance core hp lower shiftp modp with
      first|second|last
    · subst p
      have ns := five_odd_deep_small_2503_supplier_next prime balance no2 odd deep hp (Or.inl rfl)
      exact (hA n hn repeated odd divs a14 deep no2 core small valuations exterior
        minimum parity src499 hq hp ns).trans (by unfold M; omega)
    · subst p
      have ns := five_odd_deep_small_2503_supplier_next prime balance no2 odd deep hp (Or.inr rfl)
      exact (hB n hn repeated odd divs a14 deep no2 core small valuations exterior
        minimum parity src499 hq hp ns).trans (by unfold M; omega)
    · exact (hC n hn repeated odd divs a14 deep no2 core small valuations exterior
        minimum parity src499 hq ⟨p,hp,⟨j,shiftp⟩,last⟩).trans (by unfold M; omega)
  · exact (hE n hn repeated odd divs a14 deep no2 core small valuations exterior
      minimum parity src499 ⟨q,hq,⟨k,shift⟩,high⟩).trans (by unfold M; omega)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R2
