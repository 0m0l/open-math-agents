import OMAReductions.R_wp_1_3_2_3_conjecture_R2

private def extensions (n : ℕ) (r : Fin n → Fin n → Bool) : Finset (Fin n ≃ Fin n) :=
  Finset.univ.filter (fun rank => ∀ a b, r a b = true → rank a < rank b)

private def finiteClaim (n : ℕ) : Prop :=
  ∀ r : Fin n → Fin n → Bool,
    (∀ i, r i i = false) →
    (∀ i j k, r i j = true → r j k = true → r i k = true) →
    (∃ i j, i ≠ j ∧ r i j = false ∧ r j i = false) →
    ∃ i j : Fin n, i ≠ j ∧
      let exts := extensions n r
      let before := (exts.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (exts.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

private instance (n : ℕ) : Decidable (finiteClaim n) := by
  unfold finiteClaim
  infer_instance

private theorem checked (n : ℕ) (hn : n ≤ 3) : finiteClaim n := by
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R2.H1 := by
  classical
  intro n hn po hnt
  let r (a b : Fin n) : Bool := if @LT.lt (Fin n) po.toLT a b then true else false
  have hr (a b : Fin n) : r a b = true ↔ @LT.lt (Fin n) po.toLT a b := by simp [r]
  have refl : ∀ i, r i i = false := by
    intro i
    simp [r]
  have trans : ∀ i j k, r i j = true → r j k = true → r i k = true := by
    intro i j k h1 h2
    exact (hr i k).2 (@lt_trans (Fin n) po.toPreorder i j k ((hr i j).1 h1) ((hr j k).1 h2))
  push Not at hnt
  obtain ⟨i,j,hij,hji⟩ := hnt
  have ne : i ≠ j := by
    rintro rfl
    exact hij (@le_refl (Fin n) po.toPreorder i)
  have no (a b : Fin n) (h : ¬ @LE.le (Fin n) po.toLE a b) : r a b = false := by
    have hf : ¬ @LT.lt (Fin n) po.toLT a b :=
      fun hlt => h (@le_of_lt (Fin n) po.toPreorder a b hlt)
    simp [r, hf]
  obtain ⟨a,b,hab,hprob⟩ := checked n hn r refl trans ⟨i,j,ne,no i j hij,no j i hji⟩
  refine ⟨a,b,hab,?_⟩
  have he : extensions n r = Finset.univ.filter (fun rank : Fin n ≃ Fin n =>
      ∀ a b, @LT.lt (Fin n) po.toLT a b → rank a < rank b) := by
    unfold extensions
    exact Finset.filter_congr (fun rank _ => by simp only [hr])
  dsimp only at hprob ⊢
  rwa [he] at hprob
