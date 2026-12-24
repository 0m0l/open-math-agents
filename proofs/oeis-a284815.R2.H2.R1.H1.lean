import OMAReductions.R_oeis_a284815_R2_H2_R1

-- Step oeis-a284815.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a284815.R2.H2.R1
-- Credit: @chocomoonc
-- H1 := ∀ P Z : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → (∀ z ∈ Z, ∀ p ∈ P, ¬p ∣ z) →
--   let L := Z.lcm id; let M := L * ∏ p ∈ P, p;
--   ∃ E : ℕ → ℕ, (∀ p ∈ P, M ∣ p * E p) ∧ M ∣ L * (1 + ∑ p ∈ P, E p)

private lemma prime_not_dvd_finset_lcm {p : ℕ} (hp : p.Prime) :
    ∀ Z : Finset ℕ, (∀ z ∈ Z, ¬ p ∣ z) → ¬ p ∣ Z.lcm id := by
  intro Z
  induction Z using Finset.induction with
  | empty =>
    intro _
    simpa using hp.not_dvd_one
  | @insert z s _ ih =>
    intro hz hd
    rw [Finset.lcm_insert] at hd
    have hmul : p ∣ z * s.lcm id :=
      hd.trans (lcm_dvd (dvd_mul_right z (s.lcm id)) (dvd_mul_left (s.lcm id) z))
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact hz z (Finset.mem_insert_self z s) h1
    · exact ih (fun w hw => hz w (Finset.mem_insert_of_mem hw)) h2

private lemma prod_primes_dvd {S : ℕ} :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ∣ S) → (∏ p ∈ P, p) ∣ S := by
  intro P
  induction P using Finset.induction with
  | empty =>
    intro _ _
    simp
  | @insert a s ha ih =>
    intro hP hdvd
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hP a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := hP p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes haP hpP).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma exists_neg_inv_nat {p a : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ a) :
    ∃ k : ℕ, p ∣ 1 + a * k := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hnd
  refine ⟨(-(a : ZMod p)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ ha, add_neg_cancel]

theorem OMA.solution : OMA.R_oeis_a284815_R2_H2_R1.H1 := by
  classical
  intro P Z hP hZ
  dsimp only
  set L : ℕ := Z.lcm id
  set M : ℕ := L * ∏ p ∈ P, p
  have hk : ∀ p, p ∈ P → ∃ k : ℕ, p ∣ 1 + (L * ∏ q ∈ P.erase p, q) * k := by
    intro p hp
    have hpP : p.Prime := hP p hp
    have hndL : ¬ p ∣ L := prime_not_dvd_finset_lcm hpP Z (fun z hz => hZ z hz p hp)
    have hndQ : ¬ p ∣ ∏ q ∈ P.erase p, q := by
      intro hd
      obtain ⟨q, hq, hpq⟩ := (hpP.prime.dvd_finsetProd_iff id).mp hd
      have hqP : q.Prime := hP q (Finset.mem_of_mem_erase hq)
      have hne : q ≠ p := Finset.ne_of_mem_erase hq
      exact hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hpq).symm
    have hnd : ¬ p ∣ L * ∏ q ∈ P.erase p, q := fun hd =>
      (hpP.dvd_mul.mp hd).elim hndL hndQ
    exact exists_neg_inv_nat hpP hnd
  let E : ℕ → ℕ := fun p =>
    if hp : p ∈ P then (L * ∏ q ∈ P.erase p, q) * Classical.choose (hk p hp) else 0
  refine ⟨E, ?_, ?_⟩
  · intro p hp
    have hprod : p * ∏ q ∈ P.erase p, q = ∏ q ∈ P, q := Finset.mul_prod_erase P id hp
    refine ⟨Classical.choose (hk p hp), ?_⟩
    simp only [E, dif_pos hp]
    calc
      p * (L * (∏ q ∈ P.erase p, q) * Classical.choose (hk p hp))
          = L * (p * ∏ q ∈ P.erase p, q) * Classical.choose (hk p hp) := by ring
      _ = M * Classical.choose (hk p hp) := by rw [hprod]
  · refine Nat.mul_dvd_mul_left L (prod_primes_dvd P hP fun p hp => ?_)
    have hsum : 1 + ∑ q ∈ P, E q = (1 + E p) + ∑ q ∈ P.erase p, E q := by
      rw [← Finset.add_sum_erase P E hp]
      ring
    rw [hsum]
    refine dvd_add ?_ ?_
    · simpa [E, dif_pos hp] using Classical.choose_spec (hk p hp)
    · refine Finset.dvd_sum fun q hq => ?_
      have hqP : q ∈ P := Finset.mem_of_mem_erase hq
      have hpq : p ∈ P.erase q := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩
      have hdQ : p ∣ ∏ r ∈ P.erase q, r := Finset.dvd_prod_of_mem id hpq
      simp only [E, dif_pos hqP]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdQ L) _
