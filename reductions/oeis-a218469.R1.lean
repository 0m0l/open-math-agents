import OMAStatements.S_oeis_a218469

-- Reduction of OEIS A218469 to neighboring even sums and one collision case.
-- Credit: @MacChan1203
namespace OMA.R_oeis_a218469_R1

/-- At least one of two consecutive even numbers has a distinct odd prime
pair. Only the case where neither has a representation using 1 is needed. -/
def H1 : Prop :=
  ∀ e : ℕ, 8 ≤ e → e % 2 = 0 → ¬ (e - 1).Prime → ¬ (e - 3).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ a < b ∧
      (a + b = e ∨ a + b = e - 2)

/-- The collision 3 + 3 + p. Only gaps after p with no prime at the next
three odd positions and no alternative pair above 3 need a ternary witness. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ¬ (p + 2).Prime → ¬ (p + 4).Prime → ¬ (p + 6).Prime →
    (¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 5 ≤ a ∧ a < b ∧
      (a + b = p + 3 ∨ a + b = p + 5)) →
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      5 ≤ a ∧ a < b ∧ b < c ∧ a + b + c = p + 6

lemma oneTerm {n : ℕ} (hn : n = 1 ∨ n.Prime) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  refine ⟨{n}, by simp, by simp, ?_, by simp⟩
  intro t ht
  have ht' : t = n := Finset.mem_singleton.mp ht
  rw [ht']
  exact hn

lemma twoTerms {n a b : ℕ} (ha : a = 1 ∨ a.Prime) (hb : b.Prime)
    (hab : a < b) (hs : a + b = n) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  have h : a ∉ ({b} : Finset ℕ) := by simp [hab.ne]
  have hcard : ({a, b} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem h, Finset.card_singleton]
  refine ⟨{a, b}, by omega, by omega, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ha
    · exact Or.inr hb
  · rw [Finset.sum_insert h, Finset.sum_singleton, hs]

lemma threeTerms {n a b c : ℕ} (ha : a = 1 ∨ a.Prime)
    (hb : b.Prime) (hc : c.Prime) (hab : a < b) (hbc : b < c)
    (hs : a + b + c = n) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  have h₁ : a ∉ ({b, c} : Finset ℕ) := by simp [hab.ne, (hab.trans hbc).ne]
  have h₂ : b ∉ ({c} : Finset ℕ) := by simp [hbc.ne]
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_singleton]
  refine ⟨{a, b, c}, by omega, by omega, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ha
    · exact Or.inr hb
    · exact Or.inr hc
  · rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton,
      ← Nat.add_assoc, hs]

-- If the pair starts with 3, adjoining 3 again is forbidden. First try
-- the two shifted pairs with both entries strictly above 3.
lemma collision (h₂ : H2) {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : n = p + 6) (h2 : ¬ (p + 2).Prime) (h4 : ¬ (p + 4).Prime)
    (h6 : ¬ (p + 6).Prime) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  by_cases alt : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 5 ≤ a ∧ a < b ∧
      (a + b = p + 3 ∨ a + b = p + 5)
  · obtain ⟨a, b, ha, hb, h5, hab, hs⟩ := alt
    rcases hs with hs | hs
    · exact threeTerms (a := 3) (Or.inr (by decide)) ha hb (by omega) hab (by omega)
    · exact threeTerms (a := 1) (Or.inl rfl) ha hb (by omega) hab (by omega)
  · obtain ⟨a, b, c, ha, hb, hc, h5, hab, hbc, hs⟩ := h₂ p hp hp5 h2 h4 h6 alt
    exact threeTerms (Or.inr ha) hb hc hab hbc (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218469.main := by
  intro h₁ h₂ n hn
  by_cases small : n < 8
  · have casesSmall : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases casesSmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact oneTerm (Or.inl rfl)
    · exact oneTerm (Or.inr (by decide))
    · exact oneTerm (Or.inr (by decide))
    · exact twoTerms (a := 1) (b := 3) (Or.inl rfl) (by decide) (by decide) rfl
    · exact oneTerm (Or.inr (by decide))
    · exact twoTerms (a := 1) (b := 5) (Or.inl rfl) (by decide) (by decide) rfl
    · exact oneTerm (Or.inr (by decide))
  by_cases hprime : n.Prime
  · exact oneTerm (Or.inr hprime)
  let e := n - n % 2
  have he : 8 ≤ e := by unfold e; omega
  have heven : e % 2 = 0 := by unfold e; omega
  have hne : n = e ∨ n = e + 1 := by unfold e; omega
  by_cases he1 : (e - 1).Prime
  · rcases hne with h | h
    · exact twoTerms (a := 1) (Or.inl rfl) he1 (by omega) (by omega)
    · exact twoTerms (a := 2) (Or.inr (by decide)) he1 (by omega) (by omega)
  by_cases he3 : (e - 3).Prime
  · rcases hne with h | h
    · exact twoTerms (a := 3) (Or.inr (by decide)) he3 (by omega) (by omega)
    · exact threeTerms (a := 1) (b := 3) (Or.inl rfl) (by decide) he3
        (by decide) (by omega) (by omega)
  obtain ⟨a, b, ha, hb, h3, hab, hs⟩ := h₁ e he heven he1 he3
  rcases hs with hs | hs
  · rcases hne with h | h
    · exact twoTerms (Or.inr ha) hb hab (by omega)
    · exact threeTerms (a := 1) (Or.inl rfl) ha hb (by omega) hab (by omega)
  · rcases hne with h | h
    · exact threeTerms (a := 2) (Or.inr (by decide)) ha hb (by omega) hab (by omega)
    by_cases hgt : 3 < a
    · exact threeTerms (a := 3) (Or.inr (by decide)) ha hb hgt hab (by omega)
    have hb4 : b ≠ 4 := by
      intro h4
      exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hb)
    exact collision h₂ hb (by omega) (by omega)
      (by rwa [show b + 2 = e - 3 by omega])
      (by rwa [show b + 4 = e - 1 by omega])
      (by rwa [show b + 6 = n by omega])

end OMA.R_oeis_a218469_R1
