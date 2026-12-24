import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2
import Mathlib

-- Credit: @granaria
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16ff4a0e4fba9ae38cd5ce422e571e47f07e73af/proofs/AgohGiuga.agoh_giuga.variants.isStrongGiuga_growth.lean

namespace OMA.Proof_arxiv_2511_19744_R2_H2_R1_H2_R2_H2

private def sup4 (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p - 1 ∣ 4 * a

private def adm (a : ℕ) : Prop :=
  Squarefree a ∧ Odd a ∧ ¬ 5 ∣ a ∧ sup4 a

open Finset in
open scoped Classical in
private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  exact Nat.prod_primeFactors_of_squarefree hsq

open Finset in
open scoped Classical in
private lemma squarefree_prod_primes (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, Nat.squarefree_mul_iff]
    have q := h x (mem_insert_self x s)
    exact ⟨Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes q (h p (mem_insert_of_mem hp))).mpr
      fun r => hx (r ▸ hp), q.squarefree, ih fun p hp => h p (mem_insert_of_mem hp)⟩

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
