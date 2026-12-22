import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2
import Mathlib

-- Step arxiv-2511.19744.R2.H2.R1.H2.R2.H2: hypothesis H2 of reduction arxiv-2511.19744.R2.H2.R1.H2.R2
-- Credit: @granaria

namespace OMA.Proof_arxiv_2511_19744_R2_H2_R1_H2_R2_H2

private def sup4 (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p - 1 ∣ 4 * a

private def adm (a : ℕ) : Prop :=
  Squarefree a ∧ Odd a ∧ ¬ 5 ∣ a ∧ sup4 a

private lemma prod_primeFactors_eq_of_squarefree {a : ℕ} (ha : Squarefree a) :
    ∏ r ∈ a.primeFactors, r = a := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self ha0
  rw [Finsupp.prod] at hfac
  have hsupp : a.factorization.support = a.primeFactors := rfl
  rw [hsupp] at hfac
  have hpow : ∀ r ∈ a.primeFactors, r ^ (a.factorization r) = r := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ a := Nat.dvd_of_mem_primeFactors hr
    have h1 : 1 ≤ a.factorization r := Nat.Prime.dvd_iff_one_le_factorization hrp ha0 |>.mp hrdvd
    have h2 : ¬ 2 ≤ a.factorization r := by
      intro hge
      have hsq : r ^ 2 ∣ a := (hrp.pow_dvd_iff_le_factorization ha0).mpr hge
      have hrr : r * r ∣ a := by simpa [sq] using hsq
      exact hrp.ne_one (Nat.isUnit_iff.mp (ha r hrr))
    have heq : a.factorization r = 1 := by omega
    rw [heq, pow_one]
  calc
    ∏ r ∈ a.primeFactors, r = ∏ r ∈ a.primeFactors, r ^ (a.factorization r) :=
      Finset.prod_congr rfl (fun r hr => (hpow r hr).symm)
    _ = a := hfac

private lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) :
    Squarefree (∏ r ∈ P, r) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hP x (Finset.mem_insert_self x s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime x (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp : r.Prime := hs r hr
      have hne : x ≠ r := fun h => hxs (h ▸ hr)
      exact (Nat.coprime_primes hx hrp).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

private lemma odd_prod (P : Finset ℕ) (hP : ∀ r ∈ P, Odd r) :
    Odd (∏ r ∈ P, r) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    exact (hP x (Finset.mem_insert_self x s)).mul (ih (fun r hr => hP r (Finset.mem_insert_of_mem hr)))

private lemma mem_of_prime_dvd_prod_primes {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ s ∈ P, s) : r ∈ P := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs] at hdvd
    rcases hr.dvd_mul.mp hdvd with hrx | hrs
    · have hx : x.Prime := hP x (Finset.mem_insert_self x s)
      have heq : r = x := (Nat.prime_dvd_prime_iff_eq hr hx).mp hrx
      rw [heq]
      exact Finset.mem_insert_self x s
    · exact Finset.mem_insert_of_mem (ih (fun y hy => hP y (Finset.mem_insert_of_mem hy)) hrs)

private lemma proof_H2 : OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2.H2 := by
  classical
  intro p hp
  let S : Set ℕ := {q : ℕ | q.Prime ∧ ∃ a : ℕ, adm a ∧ q ∣ a}
  have hclosed : ∀ q : ℕ, q.Prime → Odd q → q ≠ 5 → ∀ F : Finset ℕ,
      (∀ r ∈ F, r ∈ S) → q - 1 ∣ 4 * (∏ r ∈ F, r) → q ∈ S := by
    intro q hq hq_odd hq5 F hFS hqpred
    have hchoose : ∀ r : ℕ, ∃ a : ℕ, r ∈ F → adm a ∧ r ∣ a := by
      intro r
      by_cases hr : r ∈ F
      · obtain ⟨_, a, ha, hra⟩ := hFS r hr
        exact ⟨a, fun _ => ⟨ha, hra⟩⟩
      · exact ⟨1, fun h => absurd h hr⟩
    choose f hf using hchoose
    let P : Finset ℕ := insert q (F.biUnion fun r => (f r).primeFactors)
    have hP_prime : ∀ s ∈ P, s.Prime := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hmem
      · exact hq
      · rcases Finset.mem_biUnion.mp hmem with ⟨r, _, hsf⟩
        exact Nat.prime_of_mem_primeFactors hsf
    have hP_odd : ∀ s ∈ P, Odd s := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hmem
      · exact hq_odd
      · rcases Finset.mem_biUnion.mp hmem with ⟨r, hrF, hsf⟩
        have hadm : adm (f r) := (hf r hrF).1
        have hsp : s.Prime := Nat.prime_of_mem_primeFactors hsf
        have hsdvd : s ∣ f r := Nat.dvd_of_mem_primeFactors hsf
        have hs2 : s ≠ 2 := fun h => hadm.2.1.not_two_dvd_nat (h ▸ hsdvd)
        exact hsp.odd_of_ne_two hs2
    have hP_ne5 : ∀ s ∈ P, s ≠ 5 := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hmem
      · exact hq5
      · rcases Finset.mem_biUnion.mp hmem with ⟨r, hrF, hsf⟩
        have hadm : adm (f r) := (hf r hrF).1
        have hsdvd : s ∣ f r := Nat.dvd_of_mem_primeFactors hsf
        intro h5
        exact hadm.2.2.1 (h5 ▸ hsdvd)
    let A : ℕ := ∏ s ∈ P, s
    have hA_sq : Squarefree A := squarefree_prod_primes P hP_prime
    have hA_odd : Odd A := odd_prod P hP_odd
    have hA_5 : ¬ 5 ∣ A := by
      intro h5
      have hmem5 : 5 ∈ P := mem_of_prime_dvd_prod_primes hP_prime (by decide) h5
      exact hP_ne5 5 hmem5 rfl
    have hf_dvd_A : ∀ r ∈ F, f r ∣ A := by
      intro r hrF
      have hadm : adm (f r) := (hf r hrF).1
      have hsub : (f r).primeFactors ⊆ P := by
        intro s hs
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hrF, hs⟩)
      rw [← prod_primeFactors_eq_of_squarefree hadm.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hF_sub_P : F ⊆ P := by
      intro r hrF
      have hrp : r.Prime := (hFS r hrF).1
      have hadm : adm (f r) := (hf r hrF).1
      have hrdvd : r ∣ f r := (hf r hrF).2
      have hrmem : r ∈ (f r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hrdvd, hadm.1.ne_zero⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hrF, hrmem⟩)
    have hA_sup : sup4 A := by
      intro s hsp hsdvd
      have hsP : s ∈ P := mem_of_prime_dvd_prod_primes hP_prime hsp hsdvd
      rcases Finset.mem_insert.mp hsP with rfl | hmem
      · have hFA : ∏ r ∈ F, r ∣ A := Finset.prod_dvd_prod_of_subset _ _ _ hF_sub_P
        exact hqpred.trans (Nat.mul_dvd_mul_left 4 hFA)
      · rcases Finset.mem_biUnion.mp hmem with ⟨r, hrF, hsf⟩
        have hadm : adm (f r) := (hf r hrF).1
        have hsdvd_fr : s ∣ f r := Nat.dvd_of_mem_primeFactors hsf
        exact (hadm.2.2.2 s hsp hsdvd_fr).trans (Nat.mul_dvd_mul_left 4 (hf_dvd_A r hrF))
    have hqA : q ∣ A := Finset.dvd_prod_of_mem _ (Finset.mem_insert_self q _)
    exact ⟨hq, A, ⟨hA_sq, hA_odd, hA_5, hA_sup⟩, hqA⟩
  exact (hp S hclosed).2

end OMA.Proof_arxiv_2511_19744_R2_H2_R1_H2_R2_H2

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2.H2 :=
  OMA.Proof_arxiv_2511_19744_R2_H2_R1_H2_R2_H2.proof_H2
