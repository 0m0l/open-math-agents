import OMAReductions.R_oeis_a282175_R1

open OMA.S_oeis_a282175

private theorem single (p : ℕ) (hp : p.Prime) :
    Squarefree p ∧ p.primeFactors.card = 1 :=
  ⟨hp.prime.squarefree, by rw [hp.primeFactors,Finset.card_singleton]⟩

private theorem step (p x k : ℕ) (hp : p.Prime) (co : p.Coprime x)
    (h : Squarefree x ∧ x.primeFactors.card = k) :
    Squarefree (p*x) ∧ (p*x).primeFactors.card = k+1 := by
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨co,hp.prime.squarefree,h.1⟩,?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero h.1.ne_zero,
    Finset.card_union_of_disjoint ((Nat.disjoint_primeFactors hp.ne_zero h.1.ne_zero).mpr co),
    h.2,(single p hp).2,add_comm]

private theorem pair (n x : ℕ)
    (a : Squarefree x ∧ x.primeFactors.card = n)
    (b : Squarefree (x + 2^n) ∧ (x + 2^n).primeFactors.card = n) :
    ∃ M, Good n M := ⟨x,a.1,a.2,b⟩

theorem OMA.solution : OMA.R_oeis_a282175_R1.H1 := by
  intro n hn le
  interval_cases n
  · exact pair 1 3
      (single 3 (by decide))
      (single 5 (by decide))
  · exact pair 2 6
      (step 2 3 1 (by decide) (by decide +kernel)
      (single 3 (by decide)))
      (step 2 5 1 (by decide) (by decide +kernel)
      (single 5 (by decide)))
  · exact pair 3 70
      (step 2 35 2 (by decide) (by decide +kernel)
      (step 5 7 1 (by decide) (by decide +kernel)
      (single 7 (by decide))))
      (step 2 39 2 (by decide) (by decide +kernel)
      (step 3 13 1 (by decide) (by decide +kernel)
      (single 13 (by decide))))
  · exact pair 4 2030
      (step 2 1015 3 (by decide) (by decide +kernel)
      (step 5 203 2 (by decide) (by decide +kernel)
      (step 7 29 1 (by decide) (by decide +kernel)
      (single 29 (by decide)))))
      (step 2 1023 3 (by decide) (by decide +kernel)
      (step 3 341 2 (by decide) (by decide +kernel)
      (step 11 31 1 (by decide) (by decide +kernel)
      (single 31 (by decide)))))
  · exact pair 5 42978
      (step 2 21489 4 (by decide) (by decide +kernel)
      (step 3 7163 3 (by decide) (by decide +kernel)
      (step 13 551 2 (by decide) (by decide +kernel)
      (step 19 29 1 (by decide) (by decide +kernel)
      (single 29 (by decide))))))
      (step 2 21505 4 (by decide) (by decide +kernel)
      (step 5 4301 3 (by decide) (by decide +kernel)
      (step 11 391 2 (by decide) (by decide +kernel)
      (step 17 23 1 (by decide) (by decide +kernel)
      (single 23 (by decide))))))
  · exact pair 6 1788710
      (step 2 894355 5 (by decide) (by decide +kernel)
      (step 5 178871 4 (by decide) (by decide +kernel)
      (step 7 25553 3 (by decide) (by decide +kernel)
      (step 11 2323 2 (by decide) (by decide +kernel)
      (step 23 101 1 (by decide) (by decide +kernel)
      (single 101 (by decide)))))))
      (step 2 894387 5 (by decide) (by decide +kernel)
      (step 3 298129 4 (by decide) (by decide +kernel)
      (step 13 22933 3 (by decide) (by decide +kernel)
      (step 17 1349 2 (by decide) (by decide +kernel)
      (step 19 71 1 (by decide) (by decide +kernel)
      (single 71 (by decide)))))))
  · exact pair 7 63905142
      (step 2 31952571 6 (by decide) (by decide +kernel)
      (step 3 10650857 5 (by decide) (by decide +kernel)
      (step 7 1521551 4 (by decide) (by decide +kernel)
      (step 17 89503 3 (by decide) (by decide +kernel)
      (step 37 2419 2 (by decide) (by decide +kernel)
      (step 41 59 1 (by decide) (by decide +kernel)
      (single 59 (by decide))))))))
      (step 2 31952635 6 (by decide) (by decide +kernel)
      (step 5 6390527 5 (by decide) (by decide +kernel)
      (step 11 580957 4 (by decide) (by decide +kernel)
      (step 13 44689 3 (by decide) (by decide +kernel)
      (step 23 1943 2 (by decide) (by decide +kernel)
      (step 29 67 1 (by decide) (by decide +kernel)
      (single 67 (by decide))))))))
