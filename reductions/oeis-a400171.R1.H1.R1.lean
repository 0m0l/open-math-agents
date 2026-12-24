import OMAReductions.R_oeis_a400171_R1
import Mathlib.Data.Nat.ModEq

/-! Refine the omitted-prime product reduction. The quotient for the complete
primorial would be a single prime above the top input prime. In the proper
complement case it and the primorial logarithm are both coprime to the input. -/

namespace OMA.R_oeis_a400171_R1_H1_R1
open OMA.S_oeis_a400171 OMA.R_oeis_a400171_R1
open scoped BigOperators

private theorem derivative_mod_prime {k p : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hpk : p ∣ k) :
    arithmeticDerivative k ≡ k.factorization p * (k/p) [MOD p] := by
  classical
  have hm := hp.mem_primeFactors hpk hk
  unfold arithmeticDerivative
  rw [← Finset.sum_erase_add _ _ hm]
  have div : p ∣ ∑ q ∈ k.primeFactors.erase p, k.factorization q * (k/q) := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hn,hqm⟩ := Finset.mem_erase.mp hq
    have hqk := Nat.dvd_of_mem_primeFactors hqm
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have edge := Nat.div_mul_cancel hqk
    have hh : p ∣ k/q*q := by rw [edge]; exact hpk
    have hh' := (hp.dvd_mul.mp hh).resolve_right (fun hd =>
      hn (((Nat.dvd_prime hqp).mp hd).resolve_left hp.ne_one).symm)
    exact hh'.mul_left _
  have h0 : (∑ q ∈ k.primeFactors.erase p, k.factorization q * (k/q)) ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr div
  simpa using h0.add (Nat.ModEq.refl (k.factorization p * (k/p)))

private theorem squarefree_coprime_derivative {k : ℕ} (hs : Squarefree k) :
    k.Coprime (arithmeticDerivative k) := by
  apply Nat.coprime_of_dvd
  intro p hp hpk hpd
  have h := derivative_mod_prime hp hs.ne_zero hpk
  rw [Nat.factorization_eq_one_of_squarefree hs hp hpk, one_mul] at h
  have hq := Nat.modEq_zero_iff_dvd.mp
    (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpd))
  have hd : p*p ∣ k/p*p := mul_dvd_mul hq (dvd_refl p)
  rw [Nat.div_mul_cancel hpk] at hd
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) hd

private theorem squarefree_coprime_log_and_quotient {k u : ℕ} (hs : Squarefree k)
    (h : arithmeticDerivative k = u * primorialLog k) :
    k.Coprime u ∧ k.Coprime (primorialLog k) := by
  have hh := squarefree_coprime_derivative hs
  rw [h, Nat.coprime_mul_iff_right] at hh
  exact hh
private theorem prime_of_primorial_coprime_small {n u : ℕ} (hu : 2 ≤ u) (hsize : u < n^2)
    (hcop : (primorial n).Coprime u) : u.Prime ∧ n < u := by
  have hfac := Nat.minFac_prime (show u ≠ 1 by omega)
  have hnd : ¬ u.minFac ∣ primorial n := fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨u.minFac,hfac,h,Nat.minFac_dvd u⟩) hcop
  have hgt : n < u.minFac := lt_of_not_ge (fun h => hnd (hfac.dvd_primorial_iff.mpr h))
  have hh : u.Prime := by
    by_contra hn
    have hmin := Nat.minFac_sq_le_self (show 0 < u by omega) hn
    have hlt : n^2 ≤ u.minFac^2 := Nat.pow_le_pow_left hgt.le 2
    omega
  exact ⟨hh,hgt.trans_le (Nat.minFac_le (by omega : 0 < u))⟩

private theorem full_budget_lt_sq {q : ℕ} (hq : q.Prime) :
    arithmeticDerivative (primorial q) / primorial (q-1) < q^2 := by
  have hq2 := hq.two_le
  have hb : q.primesLE.card ≤ q-1 := by
    have hs : q.primesLE ⊆ Finset.Icc 2 q := by
      intro p hp
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp.two_le,hl⟩
    have hc := Finset.card_le_card hs
    simpa using hc
  have hP : primorial q = primorial (q-1) * q := by
    rw [radix_step hq.pos, if_pos hq]
  have sf := squarefree_primorial q
  have hd : arithmeticDerivative (primorial q) ≤ (q-1)*primorial q := by
    unfold arithmeticDerivative
    calc
      _ ≤ ∑ _ ∈ (primorial q).primeFactors, primorial q := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp),one_mul]
        exact Nat.div_le_self _ _
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, primeFactors_primorial]
        exact Nat.mul_le_mul_right _ hb
  apply (Nat.div_lt_iff_lt_mul (primorial_pos _)).mpr
  refine hd.trans_lt ?_
  rw [hP, show (q-1)*(primorial (q-1)*q) = (q*(q-1))*primorial (q-1) by ac_rfl]
  exact Nat.mul_lt_mul_of_pos_right (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos)
    (primorial_pos _)

/-- Any nonunit quotient for the complete primorial must be a prime above q. -/
def H1 : Prop := ∀ q u : ℕ, q.Prime → u.Prime → q < u →
    u ≤ arithmeticDerivative (primorial q) / primorial (q-1) →
    arithmeticDerivative (primorial q) ≠ u * primorialLog (primorial q)

/-- For a proper omission, both factors on the log side are coprime to the input. -/
def H2 : Prop := ∀ q m u : ℕ, q.Prime → m ∣ primorial q → ¬q ∣ m → 2 ≤ u →
    1 < m → (primorial q / m).Coprime u →
    (primorial q / m).Coprime (primorialLog (primorial q / m)) →
    m*u ≤ arithmeticDerivative (primorial q) / primorial (q-1) →
    arithmeticDerivative (primorial q) ≠
      (primorial q / m) * arithmeticDerivative m +
      m * (u * (primorialLog (primorial q) - primorialLog m))

theorem main : H1 → H2 → OMA.R_oeis_a400171_R1.H1 := by
  intro hfull hproper q m u hq hm hqm hu hb he
  let k := primorial q / m
  have hkm : k*m = primorial q := Nat.div_mul_cancel hm
  have hm0 : m ≠ 0 := right_ne_zero_of_mul (hkm.symm ▸ primorial_ne_zero q)
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (hkm.symm ▸ primorial_ne_zero q)
  have hskm : Squarefree (k*m) := hkm.symm ▸ squarefree_primorial q
  have hs : Squarefree k := fun z hz => hskm z (dvd_trans hz (dvd_mul_right k m))
  have hl := log_mul hk0 hm0
  rw [hkm] at hl
  have hsub : primorialLog (primorial q) - primorialLog m = primorialLog k := by omega
  have hder := derivative_mul hk0 hm0
  rw [hkm] at hder
  have hEq : arithmeticDerivative k = u * primorialLog k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0)
    change arithmeticDerivative (primorial q) = k * arithmeticDerivative m +
      m * (u * (primorialLog (primorial q) - primorialLog m)) at he
    rw [hsub] at he
    omega
  have hcop := squarefree_coprime_log_and_quotient hs hEq
  by_cases h1 : m = 1
  · subst m
    have hk : k = primorial q := Nat.div_one _
    rw [hk] at hcop hEq
    simp only [one_mul] at hb
    have hu' := prime_of_primorial_coprime_small hu (hb.trans_lt (full_budget_lt_sq hq)) hcop.1
    exact hfull q u hq hu'.1 hu'.2 hb hEq
  · exact hproper q m u hq hm hqm hu (by omega) hcop.1 hcop.2 hb he

end OMA.R_oeis_a400171_R1_H1_R1
