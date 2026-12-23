import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H2_R1

/-!
# Reduction arxiv-2402.01471.R2.H4.R1.H2.R1.H3.R1

Credit: @gityosnax

Step H3 of arxiv-2402.01471.R2.H4.R1.H2.R1: the collision cover for `k = 11` with root `a_0 + a_4 = a_1 + a_3`,
split so that every proof file fits the size and memory limits. Generation from the left gives `a_0 + a_5` as a sum
of two distinct earlier positive elements; with the root equation, the pairs `(1, 2)` and `(1, 3)` are impossible
(they would force `a_5 ≤ a_4`), and the four remaining pairs are the steps:

* H1: `a_0 + a_5 = a_1 + a_4`;
* H2: `a_0 + a_5 = a_2 + a_3`;
* H3: `a_0 + a_5 = a_2 + a_4`;
* H4: `a_0 + a_5 = a_3 + a_4`.
-/

namespace OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1_H3_R1

/-- The collision cover for `k = 11` with root `a 0 + a 4 = a 1 + a 3` and branch `a 0 + a 5 = a 1 + a 4`: at least 26
restricted sums. -/
def H1 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 1 + a 3 →
    a 0 + a 5 = a 1 + a 4 →
    26 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` with root `a 0 + a 4 = a 1 + a 3` and branch `a 0 + a 5 = a 2 + a 3`: at least 26
restricted sums. -/
def H2 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 1 + a 3 →
    a 0 + a 5 = a 2 + a 3 →
    26 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` with root `a 0 + a 4 = a 1 + a 3` and branch `a 0 + a 5 = a 2 + a 4`: at least 26
restricted sums. -/
def H3 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 1 + a 3 →
    a 0 + a 5 = a 2 + a 4 →
    26 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` with root `a 0 + a 4 = a 1 + a 3` and branch `a 0 + a 5 = a 3 + a 4`: at least 26
restricted sums. -/
def H4 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 1 + a 3 →
    a 0 + a 5 = a 3 + a 4 →
    26 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card

/-- Generation from the left at index 5. -/
theorem generation_five (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) :
   a 0 + a 5 = a 1 + a 2 ∨ a 0 + a 5 = a 1 + a 3 ∨ a 0 + a 5 = a 1 + a 4 ∨ a 0 + a 5 = a 2 + a 3 ∨
     a 0 + a 5 = a 2 + a 4 ∨ a 0 + a 5 = a 3 + a 4 := by
 obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgl 5 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 1 3 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 2 4 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1.H3 := by
  intro b1 b2 b3 b4 a hs hz hg hl hgl hgr hroot
  have h45 : a 4 < a 5 := hs (show (4 : Fin 11) < 5 by decide)
  have h23 : a 2 < a 3 := hs (show (2 : Fin 11) < 3 by decide)
  rcases generation_five a hgl with h | h | h | h | h | h
  · omega
  · omega
  · exact b1 a hs hz hg hl hgl hgr hroot h
  · exact b2 a hs hz hg hl hgl hgr hroot h
  · exact b3 a hs hz hg hl hgl hgr hroot h
  · exact b4 a hs hz hg hl hgl hgr hroot h

end OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1_H3_R1
