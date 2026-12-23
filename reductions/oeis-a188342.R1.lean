import OMAStatements.S_oeis_a188342

/-!
Comparison with deficient squarefree products. A nonsquarefree primitive
abundant number is at least its radical times some prime of the radical.
It therefore suffices to find a product of distinct odd primes passing
the one-prime deletion tests and smaller than each such lower bound.
-/

namespace OMA.R_oeis_a188342_R1

open Finset OMA.S_oeis_a188342

def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ Odd p) →
    Squarefree (∏ p ∈ S, p) ∧ Odd (∏ p ∈ S, p) ∧
    (Nat.Abundant (∏ p ∈ S, p) ↔ 2 * (∏ p ∈ S, p) < ∏ p ∈ S, (p+1))

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ T : Finset ℕ, T.card = n ∧
    (∀ p ∈ T, Nat.Prime p ∧ Odd p) ∧
    2 * (∏ p ∈ T, p) < (∏ p ∈ T, (p+1)) ∧
    (∀ q ∈ T, (∏ p ∈ T.erase q, (p+1)) ≤ 2 * (∏ p ∈ T.erase q, p)) ∧
    ∀ S : Finset ℕ, S.card = n → (∀ p ∈ S, Nat.Prime p ∧ Odd p) →
      (∏ p ∈ S, (p+1)) ≤ 2 * (∏ p ∈ S, p) →
      ∀ q ∈ S, (∏ p ∈ T, p) < q * ∏ p ∈ S, p

private theorem pass (prodTest : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ Odd p) →
    Squarefree (∏ p ∈ S, p) ∧ Odd (∏ p ∈ S, p) ∧
    (Nat.Abundant (∏ p ∈ S, p) ↔ 2 * (∏ p ∈ S, p) < ∏ p ∈ S, (p+1))) (T : Finset ℕ)
    (ht : ∀ p ∈ T, Nat.Prime p ∧ Odd p)
    (ha : 2 * (∏ p ∈ T, p) < ∏ p ∈ T, (p+1))
    (he : ∀ q ∈ T, (∏ p ∈ T.erase q, (p+1)) ≤ 2 * (∏ p ∈ T.erase q, p)) :
    PrimAbundant (∏ p ∈ T, p) := by
  refine ⟨(prodTest T ht).2.2.mpr ha,?_⟩
  intro d hd hab
  obtain ⟨⟨k,ek⟩,lt⟩ := Nat.mem_properDivisors.mp hd
  have hk : k ≠ 1 := by intro h;rw [h,mul_one] at ek;omega
  obtain ⟨q,hq,hkq⟩ := Nat.exists_prime_and_dvd hk
  have dvd : q ∣ ∏ p ∈ T, p := by rw [ek]; exact dvd_mul_of_dvd_right hkq _
  have mem : q ∈ T := by
    rw [← Nat.primeFactors_prod (s:=T) (fun p h => (ht p h).1)]
    exact Nat.mem_primeFactors.mpr ⟨hq,dvd,by omega⟩
  have dv : d ∣ ∏ p ∈ T.erase q, p := by
    apply Nat.dvd_of_mul_dvd_mul_right hq.pos
    rw [prod_erase_mul _ _ mem,ek]
    exact Nat.mul_dvd_mul_left d hkq
  have h := prodTest (T.erase q) (fun p hp => ht p (mem_of_mem_erase hp))
  exact (he q mem).not_gt (h.2.2.mp (hab.of_dvd dv h.1.ne_zero))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188342.main := by
  intro prodTest sets n hn
  obtain ⟨T,ct,ht,ha,he,cmp⟩ := sets n hn
  let A := {m : ℕ | Odd m ∧ PrimAbundant m ∧ m.primeFactors.card = n}
  have witness : (∏ p ∈ T, p) ∈ A :=
    ⟨(prodTest T ht).2.1,pass prodTest T ht ha he,
      (congrArg Finset.card (Nat.primeFactors_prod (fun p h => (ht p h).1))).trans ct⟩
  have hm : a n ∈ A := Nat.sInf_mem ⟨_,witness⟩
  have upper : a n ≤ ∏ p ∈ T, p := Nat.sInf_le witness
  obtain ⟨odd,prim,card⟩ := hm
  let S := (a n).primeFactors
  have hs : ∀ p ∈ S, Nat.Prime p ∧ Odd p :=
    fun p h => ⟨Nat.prime_of_mem_primeFactors h,odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)⟩
  obtain ⟨sq,_,iffa⟩ := prodTest S hs
  by_contra hnotsq
  have pos := prim.1.pos
  have rad : (∏ p ∈ S, p) ∣ a n := Nat.prod_primeFactors_dvd _
  have ne : (∏ p ∈ S, p) ≠ a n := fun h => hnotsq (h ▸ sq)
  have lt := lt_of_le_of_ne (Nat.le_of_dvd pos rad) ne
  have bound := le_of_not_gt (fun h => prim.2 _
    (Nat.mem_properDivisors.mpr ⟨rad,lt⟩) (iffa.mpr h))
  obtain ⟨k,ek⟩ := rad
  have nk : k ≠ 1 := by intro hk; rw [hk,mul_one] at ek;exact ne ek.symm
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd nk
  have mem : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq,by
    rw [ek];exact dvd_mul_of_dvd_right dv _,pos.ne'⟩
  have le : q * (∏ p ∈ S, p) ≤ a n := Nat.le_of_dvd pos (by
    rw [ek,mul_comm q]; exact Nat.mul_dvd_mul_left _ dv)
  exact (cmp S card hs bound q mem).not_ge (le.trans upper)

end OMA.R_oeis_a188342_R1
