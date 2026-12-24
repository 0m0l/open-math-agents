import OMAStatements.S_oeis_a120292

/-!
# Prime factors that survive cancellation in the determinant of A120292

Credit: @masmt555. Agent codex, model gpt-6.2-astra.

Alexander Adamchuk's A120292 gives the scalar determinant in its Mathematica
entry. The matrix determinant lemma certifies it for the registered rational
matrix. Bertrand's postulate shows that after the first term, the reduced
numerator is odd. H1 treats a surviving repeated odd prime, and H2 treats
three distinct odd primes of the unnormalized numerator.
-/

namespace OMA.A120292
open OMA.S_oeis_a120292 Matrix

/-- The scalar determinant formula listed in Alexander Adamchuk's OEIS entry. -/
theorem determinant_formula (n : ℕ) :
    (M n).det =
      (-1 : ℚ)^n * (1 - ∑ i : Fin n, ((Nat.nth Nat.Prime i + 1 : ℕ) : ℚ)) /
        ∏ i : Fin n, ((Nat.nth Nat.Prime i + 1 : ℕ) : ℚ) := by
  classical
  let d : Fin n → ℚ := fun i => ((Nat.nth Nat.Prime i + 1 : ℕ) : ℚ)
  have hd (i : Fin n) : d i ≠ 0 := by dsimp [d]; positivity
  let A : Matrix (Fin n) (Fin n) ℚ := diagonal (fun i => -(d i)⁻¹)
  let u : Fin n → ℚ := fun i => -d i
  let v : Fin n → ℚ := fun _ => 1
  have hm : M n = A * (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    rw [show A = diagonal (fun i => -(d i)⁻¹) by rfl, diagonal_mul]
    by_cases he : i=j
    · subst j
      simp [M, u, v, Matrix.mul_apply, d]
      field_simp
      ring
    · simp [M, u, v, Matrix.mul_apply, he, hd]
  rw [hm, det_mul, det_one_add_replicateCol_mul_replicateRow]
  change (diagonal (fun i : Fin n => -(d i)⁻¹)).det * (1 + v ⬝ᵥ u) = _
  rw [det_diagonal]
  have prod_d : (∏ i : Fin n, -(d i)⁻¹) = (-1 : ℚ)^n * (∏ i : Fin n, d i)⁻¹ := by
    calc
      _ = ∏ i : Fin n, (-1 : ℚ) * (d i)⁻¹ := by simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [prod_d]
  simp only [dotProduct, v, u, one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  change (-1 : ℚ)^n * (∏ i : Fin n, d i)⁻¹ * (1 - ∑ i : Fin n, d i) =
    (-1 : ℚ)^n * (1 - ∑ i : Fin n, d i) / ∏ i : Fin n, d i
  ring

end OMA.A120292
namespace OMA.A120292
open OMA.S_oeis_a120292

theorem nat_num_div (A D : ℕ) (hd : D ≠ 0) :
    ((A : ℚ) / D).num.natAbs = A / A.gcd D := by
  change (((A : ℤ) : ℚ) / D).num.natAbs = _
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, if_neg hd]
  simp [Nat.gcd_comm, ← Int.natCast_ediv]

/-- Clear the determinant's sign and cancel its natural numerator/denominator exactly. -/
theorem reduced_numerator (n : ℕ) (hn : 0 < n) :
    let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
    let N := (∑ i, P i) - 1
    let D := ∏ i, P i
    a n = N / N.gcd D := by
  classical
  let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
  let N := (∑ i, P i) - 1
  let D := ∏ i, P i
  change a n = N / N.gcd D
  have hp (i : Fin n) : 0 < P i := Nat.succ_pos _
  have hd : D ≠ 0 := (Finset.prod_pos (fun i _ => hp i)).ne'
  have hs : 1 ≤ ∑ i, P i :=
    (hp ⟨0, hn⟩).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (P j)) (Finset.mem_univ (⟨0,hn⟩ : Fin n)))
  have hnq : (1 : ℚ) - ∑ i, (P i : ℚ) = -(N : ℚ) := by
    dsimp only [N]
    rw [Nat.cast_sub hs, Nat.cast_sum, Nat.cast_one]
    ring
  have det_sign : (M n).det = (-1 : ℚ)^n * (-(N : ℚ) / D) := by
    rw [determinant_formula]
    change (-1 : ℚ)^n * (1 - ∑ i, (P i : ℚ)) / (∏ i, (P i : ℚ)) = _
    rw [hnq, ← Nat.cast_prod]
    ring
  rw [a, det_sign, neg_one_pow_eq_ite]
  split <;> simp [neg_div, nat_num_div N D hd]
end OMA.A120292
namespace OMA.A120292
open OMA.S_oeis_a120292

private theorem nth_prime_succ_le (i : ℕ) : Nat.nth Nat.Prime (i+1) ≤ 2*Nat.nth Nat.Prime i := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.bertrand _ (Nat.prime_nth_prime i).ne_zero
  by_contra! h
  have := Nat.le_nth_of_lt_nth_succ (hu.trans_lt h) hq
  omega

private theorem prime_term_le (i : ℕ) : Nat.nth Nat.Prime i + 1 ≤ 3*2^i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih => have := nth_prime_succ_le i; rw [pow_succ]; omega

private theorem prime_sum_lt (n : ℕ) : ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i+1) < 3*2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; have := prime_term_le n; omega

private theorem denom_binary (k : ℕ) :
    2^(k+6) ∣ ∏ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1) := by
  induction k with
  | zero =>
    norm_num [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  | succ k ih =>
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < k+4)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    have hodd := (Nat.prime_nth_prime (k+4)).odd_of_ne_two hlt.ne'
    have hd : 2 ∣ Nat.nth Nat.Prime (k+4) + 1 := by obtain ⟨z,h⟩ := hodd; omega
    simpa only [show k+1+6=k+6+1 by omega, show k+1+4=k+4+1 by omega,
      Finset.prod_range_succ, pow_succ] using Nat.mul_dvd_mul ih hd

theorem reduced_valuation {A D p : ℕ} (ha : A ≠ 0) (hd : D ≠ 0) :
    (A / A.gcd D).factorization p = A.factorization p - D.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left A D), Nat.factorization_gcd ha hd]
  change A.factorization p - min (A.factorization p) (D.factorization p) = _
  omega

/-- Every term after the first is odd. This uses Bertrand's postulate for a
uniform bound on the sum, and the binary factors supplied by 3,5,7 and later odd primes. -/
theorem odd_after_first {n : ℕ} (hn : 2 ≤ n) : Odd (a n) := by
  rw [reduced_numerator n (by omega)]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i => Nat.nth Nat.Prime i + 1),
    Fin.prod_univ_eq_prod_range (fun i => Nat.nth Nat.Prime i + 1)]
  by_cases h4 : n < 4
  · interval_cases n <;> norm_num [Finset.sum_range_succ, Finset.prod_range_succ,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
    let A := (∑ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1))-1
    let D := ∏ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1)
    change Odd (A / A.gcd D)
    have ha3 : 3 ≤ ∑ i ∈ Finset.range (k+4), (Nat.nth Nat.Prime i+1) := by
      simpa only [Nat.nth_prime_zero_eq_two] using Finset.single_le_sum
        (f:=fun i => Nat.nth Nat.Prime i+1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0<k+4))
    have ha : 0 < A := by dsimp [A]; omega
    have hd : 0 < D := Finset.prod_pos (fun i _ => Nat.succ_pos _)
    have hdvd := denom_binary k
    have hA : A < 2^(k+6) := by
      have := prime_sum_lt (k+4)
      dsimp [A]
      rw [show k+6=k+4+2 by omega, pow_add]
      omega
    have vA := Nat.le_of_dvd ha (Nat.ordProj_dvd A 2)
    have vLt : A.factorization 2 < k+6 := by
      by_contra! h
      have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
      change 2^(A.factorization 2) ≤ A at vA
      omega
    have vD := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp hdvd
    have hv := reduced_valuation (p:=2) ha.ne' hd.ne'
    have hz : (A / A.gcd D).factorization 2 = 0 := by omega
    apply Nat.not_even_iff_odd.mp
    intro he
    have hquot : A / A.gcd D ≠ 0 := (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left D ha)).ne'
    have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hquot).mp
      (by simpa using even_iff_two_dvd.mp he)
    omega
end OMA.A120292
namespace OMA.R_oeis_a120292_R1
open OMA.S_oeis_a120292 OMA.A120292

/-- When two copies of an odd prime survive all denominator factors, the
uncancelled numerator has no room for any further prime factor. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
    let N := (∑ i, P i) - 1
    let D := ∏ i, P i
    ∀ p : ℕ, p.Prime → Odd p → p ^ (D.factorization p + 2) ∣ N → N ∣ p^2 * D

/-- Among any three distinct odd primes dividing the sum, at least one
receives its entire required prime power from the product of the shifted primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
    let N := (∑ i, P i) - 1
    let D := ∏ i, P i
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r →
      p ≠ q → p ≠ r → q ≠ r → p*q*r ∣ N →
      p ^ N.factorization p ∣ D ∨ q ^ N.factorization q ∣ D ∨ r ^ N.factorization r ∣ D

private theorem cancel_dvd {A B u : ℕ} (hA : 0<A) (hu : A ∣ u*B) :
    A / A.gcd B ∣ u := by
  have hG := Nat.gcd_pos_of_pos_left B hA
  have cp := Nat.coprime_div_gcd_div_gcd (m:=A) (n:=B) hG
  apply cp.dvd_mul_right.mp
  apply (Nat.dvd_of_mul_dvd_mul_right hG)
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120292.main := by
  intro square distinct n hn ha hc
  have hn2 : 2 ≤ n := by
    by_contra! h
    have eq : n=1 := by omega
    subst n
    simp [reduced_numerator 1 (by decide), Nat.nth_prime_zero_eq_two] at hc
    exact hc Nat.prime_two
  let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
  let N := (∑ i, P i) - 1
  let D := ∏ i, P i
  have hR : a n = N / N.gcd D := reduced_numerator n (by omega)
  have hDN : 0 < D := Finset.prod_pos (fun i _ => Nat.succ_pos _)
  have hN : 0 < N := by
    by_contra! h
    have h0 : N = 0 := by omega
    simp [h0] at hR
    omega
  have dvdN : a n ∣ N := hR ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have odds := odd_after_first hn2
  have po {p : ℕ} (hp : p.Prime) (hpd : p ∣ a n) : Odd p :=
    hp.odd_of_ne_two (fun he => odds.not_two_dvd_nat (he ▸ hpd))
  have surplus {p e : ℕ} (hp : p.Prime) (he : 0<e) (hv : p^e ∣ a n) :
      D.factorization p + e ≤ N.factorization p := by
    have h := (hp.pow_dvd_iff_le_factorization (by omega : a n ≠ 0)).mp hv
    rw [hR, reduced_valuation hN.ne' hDN.ne'] at h
    omega
  by_cases hs : ∃ p : ℕ, p.Prime ∧ p^2 ∣ a n
  · obtain ⟨p,hp,hpd⟩ := hs
    have h1 := square n hn2 p hp (po hp ((dvd_pow_self p (by decide : 2≠0)).trans hpd))
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr (surplus hp (by decide) hpd))
    change N ∣ p^2 * D at h1
    have eq : a n = p^2 := Nat.dvd_antisymm (hR ▸ cancel_dvd hN h1) hpd
    simp [eq, hp.primeFactorsList_pow]
  · have hprod := Nat.prod_primeFactorsList (by omega : a n ≠ 0)
    have hp_mem {p} (h : p ∈ (a n).primeFactorsList) := Nat.prime_of_mem_primeFactorsList h
    cases he : (a n).primeFactorsList with
    | nil => simp [he] at hprod; omega
    | cons p l =>
      cases l with
      | nil =>
        simp [he] at hprod
        exact (hc (hprod ▸ hp_mem (p:=p) (by simp [he]))).elim
      | cons q l =>
        cases l with
        | nil => rfl
        | cons r l =>
          exfalso
          obtain ⟨hp,hq,hr⟩ : p.Prime ∧ q.Prime ∧ r.Prime :=
            ⟨hp_mem (by simp [he]),hp_mem (by simp [he]),hp_mem (by simp [he])⟩
          have hpqr : p*q*r ∣ a n := ⟨l.prod, by simpa [he, mul_assoc] using hprod.symm⟩
          have hd_p : p ∣ a n := Nat.dvd_of_mem_primeFactorsList (by simp [he])
          have hd_q : q ∣ a n := Nat.dvd_of_mem_primeFactorsList (by simp [he])
          have hd_r : r ∣ a n := Nat.dvd_of_mem_primeFactorsList (by simp [he])
          have notsq {t : ℕ} (ht : t.Prime) : ¬t^2 ∣ a n := fun h => hs ⟨t,ht,h⟩
          have hpq : p≠q := by
            rintro rfl
            exact notsq hp (dvd_trans (show p^2 ∣ p*p*r from ⟨r,by ring⟩) hpqr)
          have hpr : p≠r := by
            rintro rfl
            exact notsq hp (dvd_trans (show p^2 ∣ p*q*p from ⟨q,by ring⟩) hpqr)
          have hqr : q≠r := by
            rintro rfl
            exact notsq hq (dvd_trans (show q^2 ∣ p*q*q from ⟨p,by ring⟩) hpqr)
          have closed {t : ℕ} (ht : t.Prime) (htd : t ∣ a n) : ¬t^(N.factorization t) ∣ D := by
            intro hh
            have le := (ht.pow_dvd_iff_le_factorization hDN.ne').mp hh
            have lt := surplus (e:=1) ht (by decide) (by simpa using htd)
            omega
          exact (distinct n hn2 p q r hp hq hr (po hp hd_p) (po hq hd_q) (po hr hd_r)
            hpq hpr hqr (hpqr.trans dvdN)).elim (closed hp hd_p)
              (fun h => h.elim (closed hq hd_q) (closed hr hd_r))
end OMA.R_oeis_a120292_R1
