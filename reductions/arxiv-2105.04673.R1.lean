-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2105_04673

namespace OMA.R_arxiv_2105_04673_R1

private lemma two_le_length_of_mem_doubled (p : List ℕ) (a : ℕ) (ha : a ∈ p)
    (hd : OMA.S_arxiv_2105_04673.IsDoubled p) : 2 ≤ p.length := by
  have h1 : 2 ≤ p.count a := hd a ha
  have h2 : p.count a ≤ p.length := List.count_le_length
  omega

private lemma count_add_count_le_length (p : List ℕ) (a b : ℕ) (hab : a ≠ b) :
    p.count a + p.count b ≤ p.length := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := hab
      simp only [if_true, if_neg hxb]
      omega
    · by_cases hxb : x = b
      · subst hxb
        simp only [if_neg hxa, if_true]
        omega
      · simp only [if_neg hxa, if_neg hxb]
        omega

private lemma three_le_dedup_length (p : List ℕ) (hne : p ≠ [])
    (hd : OMA.S_arxiv_2105_04673.IsDoubled p)
    (hsf : OMA.S_arxiv_2105_04673.SquareFree p) : 3 ≤ p.dedup.length := by
  by_contra hlt
  have hlt' : p.dedup.length < 3 := Nat.lt_of_not_ge hlt
  have hnd : p.dedup.Nodup := List.nodup_dedup p
  rcases hded : p.dedup with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hx : x ∈ (x :: xs).dedup := List.mem_dedup.mpr List.mem_cons_self
    rw [hded] at hx
    exact List.not_mem_nil hx
  · have ha : a ∈ p := List.mem_dedup.mp (by rw [hded]; simp)
    have hlen : 2 ≤ p.length := two_le_length_of_mem_doubled p a ha hd
    rcases p with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have hx0 : x0 = a := by
        have hm : x0 ∈ (x0 :: x1 :: rest).dedup := List.mem_dedup.mpr (by simp)
        rw [hded] at hm
        simpa using hm
      have hx1 : x1 = a := by
        have hm : x1 ∈ (x0 :: x1 :: rest).dedup := List.mem_dedup.mpr (by simp)
        rw [hded] at hm
        simpa using hm
      rw [hx0, hx1] at hsf
      exact hsf ⟨[a], [], rest, by simp, by simp⟩
  · rw [hded] at hnd
    have hab : a ≠ b := by
      rw [List.nodup_cons] at hnd
      intro heq
      apply hnd.1
      simp [heq]
    have ha : a ∈ p := List.mem_dedup.mp (by rw [hded]; simp)
    have hb : b ∈ p := List.mem_dedup.mp (by rw [hded]; simp)
    have hca : 2 ≤ p.count a := hd a ha
    have hcb : 2 ≤ p.count b := hd b hb
    have hsum : p.count a + p.count b ≤ p.length := count_add_count_le_length p a b hab
    have hlen : 4 ≤ p.length := by omega
    rcases p with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hmem : ∀ z, z ∈ (x0 :: x1 :: x2 :: x3 :: rest) → z = a ∨ z = b := by
        intro z hz
        have hzd : z ∈ (x0 :: x1 :: x2 :: x3 :: rest).dedup := List.mem_dedup.mpr hz
        rw [hded] at hzd
        simpa using hzd
      have h0 : x0 = a ∨ x0 = b := hmem x0 (by simp)
      have h1 : x1 = a ∨ x1 = b := hmem x1 (by simp)
      have h2 : x2 = a ∨ x2 = b := hmem x2 (by simp)
      have h3 : x3 = a ∨ x3 = b := hmem x3 (by simp)
      by_cases h01 : x0 = x1
      · subst h01
        exact hsf ⟨[x0], [], x2 :: x3 :: rest, by simp, by simp⟩
      · by_cases h12 : x1 = x2
        · subst h12
          exact hsf ⟨[x1], [x0], x3 :: rest, by simp, by simp⟩
        · by_cases h23 : x2 = x3
          · subst h23
            exact hsf ⟨[x2], [x0, x1], rest, by simp, by simp⟩
          · have h20 : x2 = x0 := by
              rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | rfl | exact absurd rfl h01 | exact absurd rfl h12
            have h31 : x3 = x1 := by
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
                first | rfl | exact absurd rfl h12 | exact absurd rfl h23
            rw [h20, h31] at hsf
            exact hsf ⟨[x0, x1], [], rest, by simp, by simp⟩
  · rw [hded] at hlt'
    simp only [List.length_cons] at hlt'
    omega

/-- Every square-free doubled pattern on at least 3 variables that contains either a dominated
3/2-power factor `u ++ v ++ u` with `9 ≤ u.length`, `v.length < u.length`, and
`∀ x, v.count x ≤ u.count x`, or an `abcbabc` factor `[a, b, c, b, a, b, c]`, is 2-avoidable. -/
def H1 : Prop :=
  ∀ p : List ℕ, p ≠ [] → OMA.S_arxiv_2105_04673.IsDoubled p →
    OMA.S_arxiv_2105_04673.SquareFree p → 3 ≤ p.dedup.length →
    ((∃ s t u v : List ℕ, p = s ++ u ++ v ++ u ++ t ∧
        9 ≤ u.length ∧ v.length < u.length ∧ ∀ x : ℕ, v.count x ≤ u.count x) ∨
      (∃ s t : List ℕ, ∃ a b c : ℕ, p = s ++ [a, b, c, b, a, b, c] ++ t)) →
    ∃ w : ℕ → Fin 2, OMA.S_arxiv_2105_04673.Avoids w p

/-- Remaining open core: every square-free doubled pattern on at least 3 variables that avoids
both dominated 3/2-power factors of base length at least 9 and `abcbabc` factors is 2-avoidable. -/
def H2 : Prop :=
  ∀ p : List ℕ, p ≠ [] → OMA.S_arxiv_2105_04673.IsDoubled p →
    OMA.S_arxiv_2105_04673.SquareFree p → 3 ≤ p.dedup.length →
    ¬ (∃ s t u v : List ℕ, p = s ++ u ++ v ++ u ++ t ∧
        9 ≤ u.length ∧ v.length < u.length ∧ ∀ x : ℕ, v.count x ≤ u.count x) →
    ¬ (∃ s t : List ℕ, ∃ a b c : ℕ, p = s ++ [a, b, c, b, a, b, c] ++ t) →
    ∃ w : ℕ → Fin 2, OMA.S_arxiv_2105_04673.Avoids w p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2105_04673.main := by
  intro h1 h2 p hne hd hsf
  have h3 : 3 ≤ p.dedup.length := three_le_dedup_length p hne hd hsf
  by_cases ha : ∃ s t u v : List ℕ, p = s ++ u ++ v ++ u ++ t ∧
      9 ≤ u.length ∧ v.length < u.length ∧ ∀ x : ℕ, v.count x ≤ u.count x
  · exact h1 p hne hd hsf h3 (Or.inl ha)
  · by_cases hb : ∃ s t : List ℕ, ∃ a b c : ℕ, p = s ++ [a, b, c, b, a, b, c] ++ t
    · exact h1 p hne hd hsf h3 (Or.inr hb)
    · exact h2 p hne hd hsf h3 ha hb

end OMA.R_arxiv_2105_04673_R1
