import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1_H2_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1_H2_R1.H1 := by
  intro E T A D a d small spec eq
  induction T using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h | h
    · subst T
      simp only [prod_empty, mul_one] at eq
      subst D
      exact .refl
    let q := T.max' h
    have mem : q ∈ T := T.max'_mem h
    have upper : ∀ r ∈ T, r ≤ q := fun r hr => T.le_max' r hr
    obtain ⟨pq, big, allowed⟩ := spec q mem
    -- The maximum cannot divide any successor. The only possible
    -- predecessor below q would have to be the even number q - 1.
    have qa : q ∣ A := by
      have div : q ∣ A * ∏ r ∈ T, (r+1) := by
        rw [eq]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r) mem) _
      rcases pq.dvd_mul.mp div with p | p
      · exact p
      obtain ⟨r, hr, divr⟩ := (pq.prime.dvd_finsetProd_iff _).mp p
      have le := upper r hr
      have lb := Nat.le_of_dvd (Nat.succ_pos r) divr
      by_cases same : r = q
      · subst r
        exact (pq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp divr)).elim
      obtain ⟨u, hu⟩ := pq.odd_of_ne_two (by omega)
      have br := (spec r hr).2.1
      obtain ⟨v, hv⟩ := (spec r hr).1.odd_of_ne_two (by omega)
      omega
    have largest : ∀ p : ℕ, p.Prime → p ∣ A → p ≤ q := by
      intro p pp pa
      have div := dvd_mul_of_dvd_left pa (∏ r ∈ T, (r+1))
      rw [eq] at div
      rcases pp.dvd_mul.mp div with z | z
      · exact (small p pp z).trans big.le
      obtain ⟨r, hr, pr⟩ := (pp.prime.dvd_finsetProd_iff _).mp z
      exact (Nat.le_of_dvd (spec r hr).1.pos pr).trans (upper r hr)
    have single : ¬ q^2 ∣ A := by
      intro sq
      rw [pow_two] at sq
      have div := dvd_mul_of_dvd_left sq (∏ r ∈ T, (r+1))
      rw [eq, ← prod_erase_mul _ _ mem, ← mul_assoc] at div
      rcases pq.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_right pq.pos div) with z | z
      · exact (not_le_of_gt big) (small q pq z)
      obtain ⟨r, hr, qr⟩ := (pq.prime.dvd_finsetProd_iff _).mp z
      obtain ⟨ne, hr⟩ := mem_erase.mp hr
      exact ne ((Nat.prime_dvd_prime_iff_eq pq (spec r hr).1).mp qr).symm
    have nextEq : A / q * (q+1) * (∏ r ∈ T.erase q, (r+1)) =
        D * ∏ r ∈ T.erase q, r := by
      apply Nat.eq_of_mul_eq_mul_right pq.pos
      calc
        _ = A / q * q * ((∏ r ∈ T.erase q, (r+1)) * (q+1)) := by ring
        _ = A * ∏ r ∈ T, (r+1) := by rw [Nat.div_mul_cancel qa, prod_erase_mul _ _ mem]
        _ = _ := by rw [eq, mul_assoc D, prod_erase_mul _ _ mem]
    refine Relation.ReflTransGen.head ⟨q, pq, allowed, qa, single, largest, rfl⟩ ?_
    apply ih (T.erase q) (erase_ssubset mem) _ _ _ nextEq
    · exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd a qa) pq.pos) (Nat.succ_pos _)
    · exact fun r hr => spec r (mem_of_mem_erase hr)
