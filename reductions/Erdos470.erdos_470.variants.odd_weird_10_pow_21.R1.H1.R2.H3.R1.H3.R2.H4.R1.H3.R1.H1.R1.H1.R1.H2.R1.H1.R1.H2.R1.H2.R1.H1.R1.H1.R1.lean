import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-- The first unused prime is 41. -/
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 3, false), (11, 1, false), (13, 1, false), (23, 1, false), (29, 1, false),
    (41, 1, false)] 43 2

/-- The first two unused primes are 37 and one of the five primes from 41 to 59. -/
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  ∀ q ∈ ([41, 43, 47, 53, 59] : List ℕ),
    closes [(3, 3, false), (11, 1, false), (13, 1, false), (23, 1, false), (29, 1, false),
      (37, 1, false), (q, 1, false)] (q + 2) 1

private theorem slot {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(p, 1, false)] [(p, e)] :=
  .cons ⟨hp, rfl, he, by simp⟩ .nil

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h41 h37
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1] at *
  intro covered xs ys hys hpairs
  obtain _ | ⟨⟨p,e⟩, _ | ⟨⟨q,f⟩, tail⟩⟩ := ys
  · simp at hys
  · simp at hys
  have len : tail.length = 1 := by
    have := hys.2.2
    simp only [List.length_cons] at this
    omega
  have specs := hys.2.1
  simp only [List.foldr_cons] at specs
  obtain ⟨hp33, hp2, hp, hop, he, hqlo, hq2, hq, hoq, hf, htail⟩ := specs
  by_cases hp43 : 43 ≤ p
  · exact covered.1 xs ((p,e) :: (q,f) :: tail)
      ⟨hys.1, ⟨hp43, hp2, hp, hop, he, hqlo, hq2, hq, hoq, hf, htail⟩, hys.2.2⟩ hpairs
  have choices : p = 37 ∨ p = 41 := by
    have small : ∀ i : Fin 43, 33 ≤ i.val → i.val.Prime → i.val = 37 ∨ i.val = 41 := by
      decide
    exact small ⟨p, by omega⟩ hp33 hp
  rcases choices with rfl | rfl
  · by_cases hq61 : 61 ≤ q
    · have h := covered.2 (xs ++ [(37,e)]) ((q,f) :: tail)
          ⟨List.rel_append hys.1 (slot hp he), ⟨hq61, hq2, hq, hoq, hf, htail⟩, by simp [len]⟩
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpairs)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    · have hqmem : q ∈ ([41,43,47,53,59] : List ℕ) := by
        have small : ∀ i : Fin 61, 39 ≤ i.val → i.val.Prime →
            i.val ∈ ([41,43,47,53,59] : List ℕ) := by decide
        exact small ⟨q, by omega⟩ hqlo hq
      have h := h37 q hqmem (xs ++ [(37,e)] ++ [(q,f)]) tail
          ⟨List.rel_append (List.rel_append hys.1 (slot hp he)) (slot hq hf), htail, len⟩
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpairs)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  · have h := h41 (xs ++ [(41,e)]) ((q,f) :: tail)
        ⟨List.rel_append hys.1 (slot hp he), ⟨hqlo, hq2, hq, hoq, hf, htail⟩, by simp [len]⟩
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpairs)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
