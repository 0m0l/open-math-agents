import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-!
# The first possible large suppliers of 997

The support cannot use a cofactor that would duplicate a contribution to an
occupied prime or introduce an excluded prime. The resulting finite table
leaves two specific suppliers of 997 and the range from 510463. The prime
199399 must itself be supplied by a prime at least 29112253.

Credit: @manolosake.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

set_option maxRecDepth 12000 in
theorem five_odd_core_small_primes {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P) :
    ∀ p ≤ 85, p ∈ P ↔ p ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) := by
  intro p small
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  change p ∈ P ↔ p ∈ D
  refine ⟨fun hp => ?_,fun h => core h⟩
  by_contra absent
  have grew : insert p D ⊆ P := Finset.insert_subset hp core
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent,
    show (∏ q ∈ D, (q+1)) = 264110109208461967360000000 by decide +kernel,
    show (∏ q ∈ D, q) = 133597401152914293061087803 by decide +kernel] at bound
  omega

theorem five_shift_exclusions_of_small_residues {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p≤197 → p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (size : 313 < r) (eq : r+1=q*k) :
    ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), ¬c∣k := by
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have candidates : ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), c.Prime ∧ c≠2 ∧ c≠5 ∧
      ((∃ t∈D, t ≤ 313 ∧ c∣t+1) ∨ (c ≤ 85 ∧ c∉D) ∨ (c≤197 ∧ c%3=2)) := by decide +kernel
  intro c hc div
  obtain ⟨cp,c2,c5,obs⟩ := candidates c hc
  have p5 : c∉({5}:Finset ℕ) := fun h => c5 (Finset.mem_singleton.mp h)
  have supplies : c∣r+1 := eq ▸ dvd_mul_of_dvd_right div q
  rcases obs with ⟨t,ht,small,old⟩|⟨small,absent⟩|bad
  · have same := unique c cp c2 p5 r hr t (core ht) supplies old
    omega
  · exact absent ((five_odd_core_small_primes balance core c small).mp (close c cp c2 p5 r hr supplies))
  · exact no2mod3 c (close c cp c2 p5 r hr supplies) bad.1 bad.2

theorem five_odd_shift_exclusions {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (size : 313 < r) (eq : r+1=q*k) :
    ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), ¬c∣k :=
  five_shift_exclusions_of_small_residues prime balance (fun p hp _ => no2mod3 p hp) core hr size eq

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

set_option maxRecDepth 16000 in
theorem five_odd_four_997_cofactor_exclusions {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ)⊆P) (hr : r∈P)
    (large : 313<r) (shift : r+1=q*k) :
    ∀ d∈(({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
    113,131,137,149,167,173,179,191,197}:Finset ℕ) ∪ {97,151,163,193,241}), ¬d∣k := by
  have base := five_odd_shift_exclusions prime balance no2mod3 core hr large shift
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no97 : 97∉P := by
    intro mem
    have same := unique 7 (by decide) (by decide) (by decide) 97 mem 13
      (core (by decide)) (by decide) (by decide)
    omega
  have no151 : 151∉P := by
    intro mem
    have same := unique 19 (by decide) (by decide) (by decide) 151 mem 37
      (core (by decide)) (by decide) (by decide)
    omega
  have no163 : 163∉P := fun mem =>
    no2mod3 41 (close 41 (by decide) (by decide) (by decide) 163 mem (by decide)) (by decide)
  have no193 : 193∉P := fun mem =>
    no97 (close 97 (by decide) (by decide) (by decide) 193 mem (by decide))
  have no241 : 241∉P := fun mem =>
    no2mod3 11 (close 11 (by decide) (by decide) (by decide) 241 mem (by decide)) (by decide)
  have extra : ∀ d∈({97,151,163,193,241}:Finset ℕ), d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) := by decide
  intro d hd div
  change d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
    113,131,137,149,167,173,179,191,197}:Finset ℕ) ∪ {97,151,163,193,241} at hd
  rcases Finset.mem_union.mp hd with baseMem|extraMem
  · have membership :
        d∈({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
          113,131,137,149,167,173,179,191,197}:Finset ℕ) := baseMem
    exact base d membership div
  · obtain ⟨dp,d2,d5⟩ := extra d extraMem
    have mem : d∈P := close d dp d2 d5 r hr (shift.symm ▸ div.mul_left q)
    simp only [Finset.mem_insert,Finset.mem_singleton] at extraMem
    rcases extraMem with rfl|rfl|rfl|rfl|rfl
    · exact no97 mem
    · exact no151 mem
    · exact no163 mem
    · exact no193 mem
    · exact no241 mem

set_option maxRecDepth 16000 in
theorem five_odd_four_997_supplier_cases {a e r k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ)⊆P) (hr : r∈P)
    (floor : 133597≤r) (shift : r+1=997*k) (rem : k%6=2) :
    r=199399 ∨ 510463≤r := by
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have table : ∀ i : Fin 63, let j := 134+6*i.val
      (∀ d∈(({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
    113,131,137,149,167,173,179,191,197}:Finset ℕ) ∪ {97,151,163,193,241}), ¬d∣j) → j=200 ∨
        ∃ d∈({5,7,11,13,17,43,73}:Finset ℕ), d<997*j-1 ∧ d∣997*j-1 := by decide +kernel
  by_cases small : k<512
  · have klo : 134≤k := by omega
    let i : Fin 63 := ⟨(k-134)/6,by omega⟩
    have eq : 134+6*i.val=k := by dsimp [i]; omega
    have opts := table i
    simp only [eq] at opts
    rcases opts blocked with k200|⟨d,hd,less,div⟩
    · exact Or.inl (by omega)
    · have mem : ∀ p∈({5,7,11,13,17,43,73}:Finset ℕ), 1<p := by decide
      have eqr : 997*k-1=r := by omega
      rw [eqr] at less div
      rcases (Nat.dvd_prime (prime r hr).1).mp div with one|same
      · have := mem d hd
        omega
      · omega
  · exact Or.inr (by omega)

private theorem odd_order_period (prime : Nat.Prime 199399) :
    (2 : ZMod 199399)^99699 = 1 := by
  have square : (167391 : ZMod 199399)^2 = 2 := by
    change ((167391 : ℕ) : ZMod 199399)^2 = ((2 : ℕ) : ZMod 199399)
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by norm_num)
  have rootNonzero : (167391 : ZMod 199399) ≠ 0 := by
    intro zero
    exact (by norm_num : ¬199399∣167391)
      ((ZMod.natCast_eq_zero_iff 167391 199399).mp zero)
  rw [← square, ← pow_mul]
  exact @ZMod.pow_card_sub_one_eq_one 199399 ⟨prime⟩ _ rootNonzero

private theorem prime_mod_six {r : ℕ} (prime : r.Prime) (large : 3<r)
    (no2mod3 : r%3≠2) : r%6=1 := by
  have rOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have no0 : r%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      (Nat.dvd_of_mod_eq_zero zero)
    omega
  have r3 : r%3=1 := by omega
  have table : ∀ j : Fin 6, j.val%2=1 → j.val%3=1 → j.val=1 := by decide
  exact table ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans rOdd)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans r3)

set_option maxRecDepth 16000 in
theorem five_odd_four_199399_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ)⊆P)
    (four : 4∣e) (mem : 199399∈P) :
    ∃ r∈P, 199399∣r+1 ∧ 29112253≤r := by
  have nb : ¬199399∣2^a+1 :=
    odd_binary_blocked_by_period (m:=99699) (odd_order_period (prime 199399 mem).1) (by decide) (by decide)
  have nf : ¬199399∣1+5^e := by
    intro hf
    exact (by decide : ¬8∣199399-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime 199399 mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using hf) four)
  obtain ⟨r,hr,larger,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have rem := prime_mod_six rp (lt_trans (by decide) larger) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by
    rw [Nat.add_mod, rem]
  have k6 : k%6=2 := calc
    k%6 = ((199399%6)*(k%6))%6 := by
      rw [show 199399%6=1 by decide, one_mul, Nat.mod_mod]
    _ = (199399*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) larger) shift
  have eqr : 199399*k-1=r := by rw [← shift, Nat.add_sub_cancel]
  have certificate : ∀ i : Fin 24, let j := 2+6*i.val
      (∀ d∈(({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
    113,131,137,149,167,173,179,191,197}:Finset ℕ) ∪ {97,151,163,193,241}), ¬d∣j) →
      ∃ d∈({7,11,13,17,47,103}:Finset ℕ), 1<d ∧ d<199399*j-1 ∧ d∣199399*j-1 := by
    decide +kernel
  have kMin : 146≤k := by
    clear shift
    by_contra! small
    let i : Fin 24 := ⟨k/6, by omega⟩
    have same : 2+6*i.val=k := by dsimp [i]; omega
    have witness := certificate i
    simp only [same] at witness
    obtain ⟨c,_,lo,hi,div⟩ := witness blocked
    rw [eqr] at hi div
    rcases (Nat.dvd_prime rp).mp div with one|whole
    · exact (Nat.lt_irrefl 1) (one ▸ lo)
    · exact (Nat.lt_irrefl r) (whole ▸ hi)
  have reach := Nat.mul_le_mul_left 199399 kMin
  exact Nat.le_of_succ_le_succ (by simpa only [← shift] using reach)

private theorem initial_cases {a e r k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ)⊆P) (hr : r∈P)
    (hlo : 121633≤r) (shift : r+1=997*k) (rem : k%6=2) :
    r=121633 ∨ r=199399 ∨ 510463≤r := by
  by_cases floor : 133597≤r
  · exact Or.inr (five_odd_four_997_supplier_cases prime balance no2mod3 core hr floor shift rem)
  · have options : k=122 ∨ k=128 := by omega
    rcases options with rfl|rfl
    · exact Or.inl (by omega)
    · have same : r=127615 := by omega
      subst r
      exact ((by norm_num : ¬Nat.Prime 127615) (prime _ hr).1).elim


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 283<e → e%8=4 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p≤85, p∈P ↔ p∈D) → (∀ p∈P, ¬313∣p+1) →
    (∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) → ¬d∣e) →
    (∀ c∈({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r)) →
    20≤a → Even P.card → 997∈P →
    121633∈P → a≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 283<e → e%8=4 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p≤85, p∈P ↔ p∈D) → (∀ p∈P, ¬313∣p+1) →
    (∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) → ¬d∣e) →
    (∀ c∈({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r)) →
    20≤a → Even P.card → 997∈P →
    199399∈P → (∃ r∈P, 199399∣r+1 ∧ 29112253≤r) → a≤A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 283<e → e%8=4 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p≤85, p∈P ↔ p∈D) → (∀ p∈P, ¬313∣p+1) →
    (∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) → ¬d∣e) →
    (∀ c∈({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r)) →
    20≤a → Even P.card → 997∈P →
    (∃ p∈P, 997∣p+1 ∧ 510463≤p) → a≤A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  let M := max 19 (max A (max B C))
  refine ⟨M,?_⟩
  intro n
  dsimp only
  intro hn repeated odd divs a14 emin four no2 core small no313 noE exterior p997 src997
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ)))
  by_cases low : a≤19
  · exact low.trans (by unfold M; omega)
  have minimum : 20≤a := by omega
  have eEven : Even e := ⟨e/2,by omega⟩
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have parity := five_odd_deep_support_even (divs a dvd_rfl) eEven (core (by decide))
    (fun p hp => (prime p hp).1) no2 balance
  obtain ⟨r,hr,k,shift,mod6,lower⟩ := src997
  rcases initial_cases prime balance no2 core hr lower shift mod6 with first|second|last
  · subst r
    exact (hA n hn repeated odd divs a14 emin four no2 core small no313 noE exterior
      minimum parity p997 hr).trans (by unfold M; omega)
  · subst r
    have successor := five_odd_four_199399_needs_large_supplier prime balance no2 core fourDvd hr
    exact (hB n hn repeated odd divs a14 emin four no2 core small no313 noE exterior
      minimum parity p997 hr successor).trans (by unfold M; omega)
  · exact (hC n hn repeated odd divs a14 emin four no2 core small no313 noE exterior
      minimum parity p997 ⟨r,hr,⟨k,shift⟩,last⟩).trans (by unfold M; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1
