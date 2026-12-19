import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3.H2.R1.H1`

First-moment averaging over uniform 4-colorings `χ : W → Fin 4` (via fiber bijection across
the 256 color tuples on four distinct vertices) extracts a rainbow subfamily `Q_χ ⊆ Q` of size
`≥ (μ / 256) * W.card ^ 2`. Iterative low-degree vertex peeling across `U ⊆ Finset.univ`
then extracts `R ⊆ Q_χ` of size `≥ (μ / 512) * W.card ^ 2` with minimum degree
`≥ (μ / 512) * W.card` in all four coordinates.
-/

namespace OMA.RainbowQuadCore

open Finset
open scoped Classical BigOperators

private lemma rainbow_fiber_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (u : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    ((Finset.univ : Finset (α → Fin 4)).filter
      (fun χ => (χ a, χ b, χ c, χ d) = u)).card =
    ((Finset.univ : Finset (α → Fin 4)).filter
      (fun χ => χ a = 0 ∧ χ b = 1 ∧ χ c = 2 ∧ χ d = 3)).card := by
  let shift : (α → Fin 4) → (α → Fin 4) := fun χ x =>
    if x = a then χ x + u.1
    else if x = b then χ x + (u.2.1 - 1)
    else if x = c then χ x + (u.2.2.1 - 2)
    else if x = d then χ x + (u.2.2.2 - 3)
    else χ x
  let unshift : (α → Fin 4) → (α → Fin 4) := fun χ x =>
    if x = a then χ x - u.1
    else if x = b then χ x - (u.2.1 - 1)
    else if x = c then χ x - (u.2.2.1 - 2)
    else if x = d then χ x - (u.2.2.2 - 3)
    else χ x
  symm
  refine Finset.card_bij (fun χ _ => shift χ) ?_ ?_ ?_
  · intro χ hχ
    rw [Finset.mem_filter] at hχ ⊢
    rcases hχ with ⟨_, h0, h1, h2, h3⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [shift]
    simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, h0, h1, h2, h3]
  · intro χ₁ _ χ₂ _ heq
    funext x
    have hx := congrFun heq x
    dsimp [shift] at hx
    by_cases hxa : x = a
    · simp only [if_pos hxa] at hx; exact add_right_cancel hx
    by_cases hxb : x = b
    · simp only [if_neg hxa, if_pos hxb] at hx; exact add_right_cancel hx
    by_cases hxc : x = c
    · simp only [if_neg hxa, if_neg hxb, if_pos hxc] at hx; exact add_right_cancel hx
    by_cases hxd : x = d
    · simp only [if_neg hxa, if_neg hxb, if_neg hxc, if_pos hxd] at hx; exact add_right_cancel hx
    simp only [if_neg hxa, if_neg hxb, if_neg hxc, if_neg hxd] at hx
    exact hx
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ
    have hu := hψ.2
    have ha : ψ a = u.1 := congrArg Prod.fst hu
    have hb : ψ b = u.2.1 := congrArg (fun t => t.2.1) hu
    have hc : ψ c = u.2.2.1 := congrArg (fun t => t.2.2.1) hu
    have hd : ψ d = u.2.2.2 := congrArg (fun t => t.2.2.2) hu
    refine ⟨unshift ψ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · dsimp [unshift]; simp [ha]
      · dsimp [unshift]; simp [hab.symm, hb]
      · dsimp [unshift]; simp [hac.symm, hbc.symm, hc]
      · dsimp [unshift]; simp [had.symm, hbd.symm, hcd.symm, hd]
    · funext x
      dsimp [shift, unshift]
      by_cases hxa : x = a
      · simp only [if_pos hxa, sub_add_cancel]
      by_cases hxb : x = b
      · simp only [if_neg hxa, if_pos hxb, sub_add_cancel]
      by_cases hxc : x = c
      · simp only [if_neg hxa, if_neg hxb, if_pos hxc, sub_add_cancel]
      by_cases hxd : x = d
      · simp only [if_neg hxa, if_neg hxb, if_neg hxc, if_pos hxd, sub_add_cancel]
      simp only [if_neg hxa, if_neg hxb, if_neg hxc, if_neg hxd]

private lemma exists_rainbow_coloring {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Finset (α × α × α × α))
    (hdist : ∀ q ∈ Q, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    ∃ χ : α → Fin 4,
      Q.card ≤ 256 * (Q.filter (fun q =>
        χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card := by
  let Ω : Finset (α → Fin 4) := Finset.univ
  let good : (α → Fin 4) → α × α × α × α → Prop :=
    fun χ q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3
  have hpoint (q : α × α × α × α) (hq : q ∈ Q) :
      256 * (Ω.filter (fun χ => good χ q)).card = Ω.card := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hdist q hq
    have hpart : Ω.card = ∑ u : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (Ω.filter (fun χ => (χ q.1, χ q.2.1, χ q.2.2.1, χ q.2.2.2) = u)).card := by
      simpa [Ω] using (Finset.card_eq_sum_card_fiberwise
        (f := fun χ : α → Fin 4 => (χ q.1, χ q.2.1, χ q.2.2.1, χ q.2.2.2))
        (s := Ω) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hcongr : ∑ u : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (Ω.filter (fun χ => (χ q.1, χ q.2.1, χ q.2.2.1, χ q.2.2.2) = u)).card =
        ∑ _u : Fin 4 × Fin 4 × Fin 4 × Fin 4, (Ω.filter (fun χ => good χ q)).card :=
      Finset.sum_congr rfl fun u _ => rainbow_fiber_eq hab hac had hbc hbd hcd u
    have hcard256 : (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).card = 256 := by simp
    rw [hpart, hcongr, Finset.sum_const, smul_eq_mul, hcard256]
  have hdc : ∑ χ ∈ Ω, (Q.filter (fun q => good χ q)).card =
      ∑ q ∈ Q, (Ω.filter (fun χ => good χ q)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have hsum : 256 * ∑ χ ∈ Ω, (Q.filter (fun q => good χ q)).card = Q.card * Ω.card := by
    rw [hdc, Finset.mul_sum, Finset.sum_congr rfl hpoint, Finset.sum_const, smul_eq_mul]
  have hΩ_ne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ₀, _, hmax⟩ := Ω.exists_max_image (fun χ => (Q.filter (fun q => good χ q)).card) hΩ_ne
  have hΩ_pos : 0 < Ω.card := Finset.card_pos.mpr hΩ_ne
  have hle : Q.card * Ω.card ≤ Ω.card * (256 * (Q.filter (fun q => good χ₀ q)).card) := by
    calc
      Q.card * Ω.card = 256 * ∑ χ ∈ Ω, (Q.filter (fun q => good χ q)).card := hsum.symm
      _ ≤ 256 * ∑ _χ ∈ Ω, (Q.filter (fun q => good χ₀ q)).card :=
        Nat.mul_le_mul_left 256 (Finset.sum_le_sum fun χ hχ => hmax χ hχ)
      _ = Ω.card * (256 * (Q.filter (fun q => good χ₀ q)).card) := by
        rw [Finset.sum_const, smul_eq_mul]; ring
  rw [mul_comm Q.card Ω.card] at hle
  exact ⟨χ₀, Nat.le_of_mul_le_mul_left hle hΩ_pos⟩

private lemma peel_quad {α : Type*} [Fintype α] [DecidableEq α]
    (τ : ℝ) (χ : α → Fin 4) (Q₀ : Finset (α × α × α × α))
    (hcol : ∀ q ∈ Q₀, χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3) :
    ∀ k : ℕ, ∀ (U : Finset α) (R : Finset (α × α × α × α)),
      U.card = k → R ⊆ Q₀ →
      (∀ q ∈ R, q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U) →
      2 * τ * (Fintype.card α : ℝ) ^ 2 ≤
        (R.card : ℝ) + ((Fintype.card α - U.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) →
      ∃ R' ⊆ Q₀, τ * (Fintype.card α : ℝ) ^ 2 ≤ (R'.card : ℝ) ∧
        ∀ q ∈ R',
          τ * (Fintype.card α : ℝ) ≤ ((R'.filter (fun r => r.1 = q.1)).card : ℝ) ∧
          τ * (Fintype.card α : ℝ) ≤ ((R'.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
          τ * (Fintype.card α : ℝ) ≤ ((R'.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
          τ * (Fintype.card α : ℝ) ≤ ((R'.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ)
  | 0, U, R, hk, hRQ, hRU, hinv => by
      have hU0 : U = ∅ := Finset.card_eq_zero.mp hk
      subst hU0
      refine ⟨R, hRQ, ?_, ?_⟩
      · simp only [Finset.card_empty, Nat.sub_zero] at hinv
        nlinarith
      · intro q hq
        exfalso
        exact Finset.notMem_empty _ (hRU q hq).1
  | k + 1, U, R, hk, hRQ, hRU, hinv => by
      let deg_ok : (α × α × α × α) → Prop := fun q =>
        τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.1 = q.1)).card : ℝ) ∧
        τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
        τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
        τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ)
      by_cases hgood : ∀ q ∈ R, deg_ok q
      · refine ⟨R, hRQ, ?_, hgood⟩
        have hsub_le : ((Fintype.card α - U.card : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := by
          exact_mod_cast Nat.sub_le (Fintype.card α) U.card
        by_cases hτ : 0 ≤ τ
        · have hmul_le : ((Fintype.card α - U.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) ≤
              (Fintype.card α : ℝ) * (τ * (Fintype.card α : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub_le (by positivity)
          nlinarith
        · nlinarith [sq_nonneg (Fintype.card α : ℝ)]
      · simp only [not_forall] at hgood
        rcases hgood with ⟨q, hqR, hnot⟩
        dsimp only [deg_ok] at hnot
        have hUle : U.card ≤ Fintype.card α := U.card_le_univ
        -- Identify whichever slot of q fails the degree threshold
        have hex_bad : ∃ v ∈ U, ∃ i : Fin 4, χ v = i ∧
            ((R.filter (fun r =>
              (if i = 0 then r.1 else if i = 1 then r.2.1
               else if i = 2 then r.2.2.1 else r.2.2.2) = v)).card : ℝ) <
              τ * (Fintype.card α : ℝ) := by
          obtain ⟨hc0, hc1, hc2, hc3⟩ := hcol q (hRQ hqR)
          obtain ⟨hu0, hu1, hu2, hu3⟩ := hRU q hqR
          by_cases h0 : τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.1 = q.1)).card : ℝ)
          · by_cases h1 : τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.1 = q.2.1)).card : ℝ)
            · by_cases h2 : τ * (Fintype.card α : ℝ) ≤ ((R.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ)
              · have h3 : ((R.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ) < τ * (Fintype.card α : ℝ) := by
                  by_contra hge; exact hnot ⟨h0, h1, h2, not_lt.mp hge⟩
                exact ⟨q.2.2.2, hu3, 3, hc3, by simpa using h3⟩
              · exact ⟨q.2.2.1, hu2, 2, hc2, by simpa using lt_of_not_ge h2⟩
            · exact ⟨q.2.1, hu1, 1, hc1, by simpa using lt_of_not_ge h1⟩
          · exact ⟨q.1, hu0, 0, hc0, by simpa using lt_of_not_ge h0⟩
        rcases hex_bad with ⟨v, hvU, i, hχv, hlt⟩
        let slot : (α × α × α × α) → α := fun r =>
          if i = 0 then r.1 else if i = 1 then r.2.1 else if i = 2 then r.2.2.1 else r.2.2.2
        let U₁ := U.erase v
        let R₁ := R.filter (fun r => slot r ≠ v)
        have hk1 : U₁.card = k := by
          rw [Finset.card_erase_of_mem hvU, hk]
          omega
        have hsub_eq : Fintype.card α - U₁.card = (Fintype.card α - U.card) + 1 := by omega
        have hsplit : (R.filter (fun r => slot r = v)).card + R₁.card = R.card :=
          Finset.card_filter_add_card_filter_not (fun r => slot r = v)
        have hR1U1 : ∀ r ∈ R₁, r.1 ∈ U₁ ∧ r.2.1 ∈ U₁ ∧ r.2.2.1 ∈ U₁ ∧ r.2.2.2 ∈ U₁ := by
          intro r hr
          obtain ⟨hrR, hne_slot⟩ := Finset.mem_filter.mp hr
          obtain ⟨hr0, hr1, hr2, hr3⟩ := hRU r hrR
          obtain ⟨c0, c1, c2, c3⟩ := hcol r (hRQ hrR)
          have ne0 : r.1 ≠ v := by
            rintro rfl
            have hi : i = 0 := by rw [← hχv, c0]
            exact hne_slot (by dsimp [slot]; simp [hi])
          have ne1 : r.2.1 ≠ v := by
            rintro rfl
            have hi : i = 1 := by rw [← hχv, c1]
            exact hne_slot (by dsimp [slot]; simp [hi])
          have ne2 : r.2.2.1 ≠ v := by
            rintro rfl
            have hi : i = 2 := by rw [← hχv, c2]
            exact hne_slot (by dsimp [slot]; simp [hi])
          have ne3 : r.2.2.2 ≠ v := by
            rintro rfl
            have hi : i = 3 := by rw [← hχv, c3]
            exact hne_slot (by dsimp [slot]; simp [hi])
          exact ⟨Finset.mem_erase.mpr ⟨ne0, hr0⟩, Finset.mem_erase.mpr ⟨ne1, hr1⟩,
            Finset.mem_erase.mpr ⟨ne2, hr2⟩, Finset.mem_erase.mpr ⟨ne3, hr3⟩⟩
        have hinv1 : 2 * τ * (Fintype.card α : ℝ) ^ 2 ≤
            (R₁.card : ℝ) + ((Fintype.card α - U₁.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) := by
          have hspR : (R.card : ℝ) = ((R.filter (fun r => slot r = v)).card : ℝ) + (R₁.card : ℝ) := by
            exact_mod_cast hsplit.symm
          have hlt_slot : ((R.filter (fun r => slot r = v)).card : ℝ) < τ * (Fintype.card α : ℝ) := hlt
          have hsubR : ((Fintype.card α - U₁.card : ℕ) : ℝ) =
              ((Fintype.card α - U.card : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_eq
          have hmul_step : ((Fintype.card α - U₁.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) =
              ((Fintype.card α - U.card : ℕ) : ℝ) * (τ * (Fintype.card α : ℝ)) +
                τ * (Fintype.card α : ℝ) := by
            rw [hsubR]
            ring
          linarith
        exact peel_quad τ χ Q₀ hcol k U₁ R₁ hk1 ((Finset.filter_subset _ R).trans hRQ) hR1U1 hinv1

end OMA.RainbowQuadCore

open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1.H1 := by
  intro μ hμ W Q hQ hdist
  obtain ⟨χ, hχ⟩ := OMA.RainbowQuadCore.exists_rainbow_coloring Q hdist
  let Q₀ := Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)
  have hQ₀_card : (μ / 256) * (W.card : ℝ) ^ 2 ≤ (Q₀.card : ℝ) := by
    have hχR : (Q.card : ℝ) ≤ 256 * (Q₀.card : ℝ) := by exact_mod_cast hχ
    linarith
  have hcardW : Fintype.card W = W.card := Fintype.card_coe W
  have hinv0 : 2 * (μ / 512) * (Fintype.card W : ℝ) ^ 2 ≤
      (Q₀.card : ℝ) + ((Fintype.card W - (Finset.univ : Finset W).card : ℕ) : ℝ) *
        ((μ / 512) * (Fintype.card W : ℝ)) := by
    rw [Finset.card_univ, Nat.sub_self, hcardW]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  obtain ⟨R, hRQ₀, hR_card, hR_deg⟩ :=
    OMA.RainbowQuadCore.peel_quad (μ / 512) χ Q₀
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (Finset.univ : Finset W).card Finset.univ Q₀ rfl (Finset.Subset.refl _)
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
      hinv0
  rw [hcardW] at hR_card hR_deg
  exact ⟨R, hRQ₀.trans (Finset.filter_subset _ Q), hR_card,
    ⟨χ, fun q hq => (Finset.mem_filter.mp (hRQ₀ hq)).2⟩, hR_deg⟩
