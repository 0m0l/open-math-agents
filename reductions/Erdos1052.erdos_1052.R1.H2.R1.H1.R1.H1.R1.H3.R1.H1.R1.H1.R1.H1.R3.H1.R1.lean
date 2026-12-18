import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.Ring.GeomSum


namespace FiveLedger
open scoped BigOperators
variable {n : ℕ}
theorem transfer (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) {d p : ℕ} (dp : d.Coprime 2)
    (hp : p ∈ n.primeFactors) (term : d ∣ 1+p^n.factorization p) : d∣n := by
  apply dp.dvd_of_dvd_mul_left
  rw [← B]
  exact term.trans (Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) hp)

theorem mem_of_dvd (nz : n≠0) {p : ℕ} (P : p.Prime) (d : p∣n) : p∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨P, d, nz⟩

theorem doubleSource (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) {q p r : ℕ} (dc : (q^2).Coprime 2)
    (pm : p∈n.primeFactors) (rm : r∈n.primeFactors) (pr : p≠r)
    (hp : q∣1+p^n.factorization p) (hr : q∣1+r^n.factorization r) : q^2∣n := by
  apply dc.dvd_of_dvd_mul_left
  rw [← B, ← Finset.mul_prod_erase _ (fun x => 1+x^n.factorization x) pm]
  have rleft : r ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨pr.symm,rm⟩
  have hR := hr.trans (Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) rleft)
  exact (show q^2=q*q by rw [pow_two]) ▸ Nat.mul_dvd_mul hp hR



theorem simpleExp (nz : n≠0) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p : ℕ} (P : p.Prime)
    (n2 : p≠2) (n3 : p≠3) (m : p∈n.primeFactors) : n.factorization p=1 := by
  have pos := P.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors m)
  have upper : ¬ 2 ≤ n.factorization p := fun h => n3 ((H p).mp
    ⟨P,n2,(P.pow_dvd_iff_le_factorization nz).mpr h⟩)
  omega

theorem walk (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p q : ℕ}
    (P : p.Prime) (cp : p.Coprime 2) (Q : q.Prime) (q2 : q≠2) (q3 : q≠3)
    (mq : q∈n.primeFactors) (D : p∣q+1) : p∈n.primeFactors := by
  apply mem_of_dvd nz P
  apply transfer B cp mq
  rw [simpleExp nz H Q q2 q3 mq,pow_one,add_comm]
  exact D

theorem squareAt (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p q : ℕ}
    (P : p.Prime) (p2 : p≠2) (p3 : p≠3) (cp : (p^2).Coprime 2)
    (Q : q.Prime) (q2 : q≠2) (q3 : q≠3) (mq : q∈n.primeFactors)
    (D : p^2∣q+1) : False := by
  apply p3
  apply (H p).mp
  refine ⟨P,p2,transfer B cp mq ?_⟩
  rw [simpleExp nz H Q q2 q3 mq,pow_one,add_comm]
  exact D

theorem collision (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p q r : ℕ}
    (P : p.Prime) (p2 : p≠2) (p3 : p≠3) (cp : (p^2).Coprime 2)
    (Q : q.Prime) (q2 : q≠2) (q3 : q≠3) (mq : q∈n.primeFactors)
    (R : r.Prime) (r2 : r≠2) (r3 : r≠3) (mr : r∈n.primeFactors)
    (qr : q≠r) (D : p∣q+1) (F : p∣r+1) : False := by
  apply p3
  apply (H p).mp
  refine ⟨P,p2,doubleSource B cp mq mr qr ?_ ?_⟩
  · rw [simpleExp nz H Q q2 q3 mq,pow_one,add_comm]; exact D
  · rw [simpleExp nz H R r2 r3 mr,pow_one,add_comm]; exact F


theorem base_shift_dvd_at_phase {b d a : ℕ} (h : a%(2*d)=d) :
    1+b^d∣1+b^a := by
  have hd := Nat.div_add_mod a (2*d)
  rw [h] at hd
  have e : a=d*(2*(a/(2*d))+1) := by
    calc
      a = 2*d*(a/(2*d))+d := hd.symm
      _ = _ := by ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨_,rfl⟩
  rw [e,pow_mul]
  simpa [one_pow,add_comm] using odd.nat_add_dvd_pow_add_pow (b^d) 1

theorem three_in_support (nz : n≠0)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : 3∈n.primeFactors := by
  exact mem_of_dvd nz Nat.prime_three
    ((dvd_pow_self 3 (by decide : 2≠0)).trans ((H 3).mpr rfl).2.2)

theorem five_reserved (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (phase : n.factorization 3%4=2) :
    5∈n.primeFactors ∧
    (∀ p∈n.primeFactors,p≠3 → ¬5∣1+p^n.factorization p) ∧
    ¬25∣1+3^n.factorization 3 := by
  have m3 := three_in_support nz H
  have da : 5∣1+3^n.factorization 3 := (by decide : 5∣1+3^2).trans
    (base_shift_dvd_at_phase (b:=3) (d:=2) phase)
  have m5 := mem_of_dvd nz (by norm_num : Nat.Prime 5) (transfer B (by decide) m3 da)
  have no25 : ¬25∣n := fun h => (by decide : 5≠3) ((H 5).mp ⟨by norm_num,by decide,h⟩)
  refine ⟨m5,?_,fun h=>no25 (transfer B (by decide) m3 h)⟩
  intro p pm p3 dp
  exact no25 (doubleSource B (q:=5) (by decide) pm m3 p3 dp da)

theorem no_simple_four_mod_five (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (phase : n.factorization 3%4=2) {p : ℕ}
    (pm : p∈n.primeFactors) (p4 : p%5=4) : False := by
  have pp := (Nat.mem_primeFactors.mp pm).1
  have p2 : p≠2 := by omega
  have p3 : p≠3 := by omega
  have d : 5∣1+p := Nat.dvd_of_mod_eq_zero (by omega)
  have e := simpleExp nz H pp p2 p3 pm
  exact (five_reserved nz B H phase).2.1 p pm p3 (by simpa [e] using d)

theorem five_not_divides_ternary_exponent (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (phase : n.factorization 3%4=2) :
    ¬5∣n.factorization 3 := by
  intro hd
  obtain ⟨k,hk⟩ := hd
  have ph : k%4=2 := by omega
  have d : 25∣1+3^n.factorization 3 := (by decide : 25∣1+3^10).trans
    (base_shift_dvd_at_phase (b:=3) (d:=10) (by rw [hk]; omega))
  exact (five_reserved nz B H phase).2.2 d

theorem binary_phase_receives_prime (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    {d r : ℕ} (dpos : 0<d) (rp : r.Prime) (r2 : r≠2)
    (rd : r∣1+2^d) (phase : n.factorization 2%(2*d)=d) :
    r∈n.primeFactors := by
  have h2 : 0<n.factorization 2 := by
    by_contra! h
    have e : n.factorization 2=0 := by omega
    simp [e] at phase; omega
  have h2d : 2∣n := by
    simpa only [pow_one] using
      (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr (by omega : 1≤n.factorization 2)
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2d,nz⟩
  have rc : r.Coprime 2 := (Nat.coprime_primes rp Nat.prime_two).mpr r2
  exact mem_of_dvd nz rp (transfer B rc m2 (rd.trans (base_shift_dvd_at_phase (b:=2) phase)))

theorem direct_five_phase_exclusion (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (ternary : n.factorization 3%4=2)
    {d r : ℕ} (dpos : 0<d) (rp : r.Prime) (r4 : r%5=4) (rd : r∣1+2^d) :
    n.factorization 2%(2*d)≠d := by
  intro phase
  exact no_simple_four_mod_five nz B H ternary
    (binary_phase_receives_prime nz B dpos rp (by omega) rd phase) r4

end FiveLedger

namespace FiveLedger
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem cert_prime_1084521185281 : Nat.Prime 1084521185281 := by
  apply lucas_primality 1084521185281 ((11 : ℕ) : ZMod 1084521185281)
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · intro r P d
    change r ∣ 1084521185280 at d
    have fact : 1084521185280 = 2^23 * 3^2 * 5 * 13^2 * 17 := by decide
    rw [fact] at d
    have cs : r=2 ∨ r=3 ∨ r=5 ∨ r=13 ∨ r=17 := by
      simp only [P.dvd_mul] at d
      have f2 : r∣2^23 → r=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have f3 : r∣3^2 → r=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have f5 : r∣5 → r=5 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      have f13 : r∣13^2 → r=13 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have f17 : r∣17 → r=17 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      tauto
    rcases cs with rfl|rfl|rfl|rfl|rfl
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (1084521185280 : ZMod 1084521185281)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (98746825640 : ZMod 1084521185281)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (357159406756 : ZMod 1084521185281)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (156570829692 : ZMod 1084521185281)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (23073860677 : ZMod 1084521185281)≠1) h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_multiplier_20_1084521185281 : 1084521185281∣1+(2:ℕ)^9437184 := by
  apply (ZMod.natCast_eq_zero_iff (1+(2:ℕ)^9437184) 1084521185281).mp
  push_cast
  reduce_mod_char

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem exclude_multiplier_20 {n : ℕ} (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (phase : n.factorization 3%4=2) :
    n.factorization 2 % (2*9437184) ≠ 9437184 := by
  intro aphase

  have m1084521185281 := binary_phase_receives_prime nz B (by decide) cert_prime_1084521185281 (by decide) root_multiplier_20_1084521185281 aphase

  have m37 := walk nz B H (p:=37) (by norm_num) (by decide) cert_prime_1084521185281 (by decide) (by decide) m1084521185281 (by decide)

  have m19 := walk nz B H (p:=19) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m37 (by decide)

  exact no_simple_four_mod_five nz B H phase m19 (by decide)

end FiveLedger


namespace FiveLedger

theorem even_factor_phase_of_odd_multiplier_dvd {a t m q : ℕ} (hm : Odd m)
    (eq : a=2^t*m) (mdiv : q∣m) :
    a%(2*(2^t*q))=2^t*q := by
  obtain ⟨k,mk⟩ := mdiv
  have ko : Odd k := (Nat.odd_mul.mp (mk ▸ hm)).2
  rw [eq,mk,←mul_assoc,mul_comm 2 (2^t*q),Nat.mul_mod_mul_left, Nat.odd_iff.mp ko,mul_one]

theorem valuation3_bound_from_fixed_phase {a t m j : ℕ} (hm : Odd m)
    (eq : a=2^t*m)
    (forbid : a%(2*(2^t*3^j))≠2^t*3^j) :
    padicValNat 3 a < j := by
  rw [←Nat.factorization_def a Nat.prime_three]
  by_contra! hi
  have az : a≠0 := by rw [eq]; exact mul_ne_zero (pow_ne_zero _ (by decide)) hm.pos.ne'
  have dv := (Nat.prime_three.pow_dvd_iff_le_factorization az).mpr hi
  rw [eq] at dv
  have cp : (3^j).Coprime (2^t) := ((by decide : Nat.Coprime 3 2).pow_left j).pow_right t
  exact forbid (even_factor_phase_of_odd_multiplier_dvd hm eq (cp.dvd_of_dvd_mul_left dv))

end FiveLedger


namespace FiveLedger
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem twentyfour_cert_prime_1147278307885057 : Nat.Prime 1147278307885057 := by
  apply lucas_primality 1147278307885057 ((7 : ℕ) : ZMod 1147278307885057)
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · intro r P d
    change r ∣ 1147278307885056 at d
    have fact : 1147278307885056 = 2^26 * 3^7 * 7817 := by decide
    rw [fact] at d
    have cs : r=2 ∨ r=3 ∨ r=7817 := by
      simp only [P.dvd_mul] at d
      have f2 : r∣2^26 → r=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have f3 : r∣3^7 → r=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have f7817 : r∣7817 → r=7817 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      tauto
    rcases cs with rfl|rfl|rfl
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (1147278307885056 : ZMod 1147278307885057)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (189142637698642 : ZMod 1147278307885057)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (472187976066434 : ZMod 1147278307885057)≠1) h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem twentyfour_cert_prime_3696342919 : Nat.Prime 3696342919 := by
  apply lucas_primality 3696342919 ((3 : ℕ) : ZMod 3696342919)
  · norm_num only [Nat.reduceSub]; reduce_mod_char
  · intro r P d
    change r ∣ 3696342918 at d
    have fact : 3696342918 = 2 * 3 * 47 * 2213 * 5923 := by decide
    rw [fact] at d
    have cs : r=2 ∨ r=3 ∨ r=47 ∨ r=2213 ∨ r=5923 := by
      simp only [P.dvd_mul] at d
      have f2 : r∣2 → r=2 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      have f3 : r∣3 → r=3 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      have f47 : r∣47 → r=47 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      have f2213 : r∣2213 → r=2213 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      have f5923 : r∣5923 → r=5923 := (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp
      tauto
    rcases cs with rfl|rfl|rfl|rfl|rfl
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (3696342918 : ZMod 3696342919)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (2908302189 : ZMod 3696342919)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (2907337793 : ZMod 3696342919)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (2772118797 : ZMod 3696342919)≠1) h
    · intro h; norm_num only [Nat.reduceSub,Nat.reduceDiv] at h; reduce_mod_char at h; exact (by decide : (2232599062 : ZMod 3696342919)≠1) h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_multiplier_24_1147278307885057 : 1147278307885057∣1+(2:ℕ)^4076863488 := by
  apply (ZMod.natCast_eq_zero_iff (1+(2:ℕ)^4076863488) 1147278307885057).mp
  push_cast
  reduce_mod_char

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem exclude_multiplier_24 {n : ℕ} (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (phase : n.factorization 3%4=2) :
    n.factorization 2 % (2*4076863488) ≠ 4076863488 := by
  intro aphase

  have m1147278307885057 := binary_phase_receives_prime nz B (by decide) twentyfour_cert_prime_1147278307885057 (by decide) root_multiplier_24_1147278307885057 aphase

  have m3696342919 := walk nz B H (p:=3696342919) twentyfour_cert_prime_3696342919 (by decide) twentyfour_cert_prime_1147278307885057 (by decide) (by decide) m1147278307885057 (by decide)

  exact no_simple_four_mod_five nz B H phase m3696342919 (by decide)

end FiveLedger

namespace FiveLedger

theorem branch_v3_bound_t24 {n m : ℕ} (nz : n≠0)
    (B : ∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (H : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (phase : n.factorization 3%4=2) (hm : Odd m)
    (eq : n.factorization 2=2^24*m) :
    padicValNat 3 (n.factorization 2) ≤4 := by
  have b : padicValNat 3 (n.factorization 2)<5 := by
    apply valuation3_bound_from_fixed_phase hm eq
    simpa only [Nat.reducePow,Nat.reduceMul] using exclude_multiplier_24 nz B H phase
  omega

end FiveLedger

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3_H1_R1

-- uses note #248778
-- uses note #271911
-- uses note #365914
-- uses note #368949

private theorem oddTetBound {a t m : ℕ} (ho : Odd a) (eq : a=2^t*m)
    (h9 : a%18≠9) : t=0 ∧ padicValNat 3 a≤1 := by
  have ht : t=0 := by
    by_contra h
    apply (Nat.not_even_iff_odd.mpr ho)
    apply even_iff_two_dvd.mpr
    rw [eq]
    exact (dvd_pow_self 2 h).trans (dvd_mul_right _ _)
  refine ⟨ht,?_⟩
  rw [←Nat.factorization_def a Nat.prime_three]
  by_contra! h
  have az : a≠0 := by obtain ⟨k,hk⟩:=ho; omega
  have d : 3^2∣a := (Nat.prime_three.pow_dvd_iff_le_factorization az).mpr (by omega)
  change 9∣a at d
  obtain ⟨k,hk⟩ := d
  obtain ⟨j,hj⟩ := ho
  exact h9 (by omega)

def H1 : Prop :=
  ∃ A, ∀ n, Erdos1052.IsUnitaryPerfect n →
    (∀ p,p.Prime∧p≠2∧p^2∣n↔p=3) →
    let a:=padicValNat 2 n
    let e:=n.factorization 3
    800<e → e%4=2 →
    (∀ d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ),e%(2*d)≠d) →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ),a%(2*d)≠d) →
    (∀ d∈({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ),a%(2*d)≠d) →
    (∀ d∈({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ),a%(2*d)≠d) →
    ¬5∣e → Even a → ∀ t m,Odd m → a=2^t*m → t≤A

def H2 : Prop :=
  ∀ t, t≠20 → t≠24 → ∃ A, ∀ n, Erdos1052.IsUnitaryPerfect n →
    (∀ p,p.Prime∧p≠2∧p^2∣n↔p=3) →
    let a:=padicValNat 2 n
    let e:=n.factorization 3
    800<e → e%4=2 →
    (∀ d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ),e%(2*d)≠d) →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ),a%(2*d)≠d) →
    (∀ d∈({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ),a%(2*d)≠d) →
    (∀ d∈({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ),a%(2*d)≠d) →
    ¬5∣e → Even a → ∀ m,Odd m → a=2^t*m → padicValNat 3 a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H1 := by
  rintro ⟨A,hA⟩ hPoint
  classical
  let C (u : ℕ) := if h20 : u=20 then 1 else if h24 : u=24 then 4 else Classical.choose (hPoint u h20 h24)
  let CB := (Finset.range (A+1)).sup C
  refine ⟨max (max A CB) 1,?_⟩
  intro n hn hn3 hlo hphase eFilt aFilt bFilt cFilt a t m hm eq
  have nz : n≠0 := hn.2.ne'
  have B : (∏ p∈n.primeFactors,(1+p^n.factorization p)=2*n) :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have f2 := n.factorization_def Nat.prime_two
  have h5 := FiveLedger.five_not_divides_ternary_exponent nz B hn3 hphase
  rcases Nat.even_or_odd (padicValNat 2 n) with he|ho
  · have ht := hA n hn hn3 hlo hphase eFilt aFilt bFilt cFilt h5 he t m hm eq
    have hv : padicValNat 3 a≤C t := by
      by_cases h20 : t=20
      · subst t
        simp only [C,dif_pos rfl]
        have eq2 : n.factorization 2=2^20*m := by rw [f2]; exact eq
        have vv : padicValNat 3 (n.factorization 2)<2 := by
          apply FiveLedger.valuation3_bound_from_fixed_phase hm eq2
          simpa only [Nat.reducePow,Nat.reduceMul] using
            FiveLedger.exclude_multiplier_20 nz B hn3 hphase
        rw [f2] at vv
        change padicValNat 3 (padicValNat 2 n)≤1
        omega
      · by_cases h24 : t=24
        · subst t
          simp only [C,dif_neg h20,dif_pos rfl]
          have eq2 : n.factorization 2=2^24*m := by rw [f2]; exact eq
          have vv := FiveLedger.branch_v3_bound_t24 nz B hn3 hphase hm eq2
          rw [f2] at vv
          exact vv
        · simpa only [C,dif_neg h20,dif_neg h24] using
            (Classical.choose_spec (hPoint t h20 h24)) n hn hn3 hlo hphase eFilt aFilt bFilt cFilt h5 he m hm eq
    have supC : C t≤CB := Finset.le_sup (f:=C) (Finset.mem_range.mpr (by omega))
    exact ⟨ht.trans ((le_max_left A CB).trans (le_max_left _ _)),
      hv.trans (supC.trans ((le_max_right A CB).trans (le_max_left _ _)))⟩
  · have h9 : padicValNat 2 n%18≠9 := cFilt 9 (by decide)
    obtain ⟨ht,hv⟩ := oddTetBound ho eq h9
    exact ⟨by simp [ht],hv.trans (le_max_right _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3_H1_R1
