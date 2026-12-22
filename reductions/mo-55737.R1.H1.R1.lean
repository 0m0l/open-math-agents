import OMAReductions.R_mo_55737_R1

-- Reduction mo-55737.R1.H1.R1 of step mo-55737.R1.H1
-- Credit: @Pirat91
--
-- Splits the Gromov-Ollivier bounded-area short-witness step (mo-55737.R1.H1) into:
-- * H1: Probabilistic bounded-area linear isoperimetric inequality for random samples
--       at density 1/2 - δ (every subpresentation minimal factorization of area 1 ≤ k ≤ K
--       has reduced boundary length ≥ δ * (n + 1) * k with probability > 1/2).
-- * H2: Deterministic Gromov-Bowditch-Ollivier local-to-global linear isoperimetric
--       inequality (for presentations with cyclically reduced relators of length n + 1,
--       linear isoperimetry up to area K(α) implies global linear isoperimetry with c(α) > 0).

namespace OMA.R_mo_55737_R1_H1_R1

open OMA.S_mo_55737 Classical Filter

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    let pool := ((List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage
      FreeGroup.toWord_injective.injOn).toFinset.filter fun w : F =>
        FreeGroup.norm (w * w) = 2 * (n + 1)
    let samples := pool.powersetCard ⌈(3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n)⌉₊
    let isFac := fun (T : Finset F) (l : List F) =>
      ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹
    let isMin := fun (T : Finset F) (l : List F) =>
      isFac T l ∧ ∀ l' : List F, isFac T l' → l'.prod = l.prod → l.length ≤ l'.length
    samples.card < 2 * (samples.filter (fun R : Finset F =>
      ∀ T ⊆ R, ∀ l : List F, 1 ≤ l.length → l.length ≤ K → isMin T l →
        δ * ((n : ℝ) + 1) * (l.length : ℝ) ≤ (FreeGroup.norm l.prod : ℝ))).card

def H2 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ K N₀ : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), N₀ ≤ n → ∀ (T : Finset F),
      let isFac := fun (l : List F) =>
        ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹
      let isMin := fun (l : List F) =>
        isFac l ∧ ∀ l' : List F, isFac l' → l'.prod = l.prod → l.length ≤ l'.length
      (∀ r ∈ T, FreeGroup.norm r = n + 1 ∧ FreeGroup.norm (r * r) = 2 * (n + 1)) →
      (∀ l : List F, 1 ≤ l.length → l.length ≤ K → isMin l →
        α * ((n : ℝ) + 1) * (l.length : ℝ) ≤ (FreeGroup.norm l.prod : ℝ)) →
      ∀ l : List F, 1 ≤ l.length → isMin l →
        c * ((n : ℝ) + 1) * (l.length : ℝ) ≤ (FreeGroup.norm l.prod : ℝ)

lemma prod_map_conj (h : F) (l : List F) :
    (l.map fun x => h * x * h⁻¹).prod = h * l.prod * h⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

lemma prod_reverse_map_inv (l : List F) :
    (l.reverse.map Inv.inv).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

lemma mem_normalClosure_exists_conj_list (T : Finset F) {w : F}
    (hw : w ∈ Subgroup.normalClosure (T : Set F)) :
    ∃ l : List F, l.prod = w ∧
      ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹ := by
  let S : Subgroup F :=
    { carrier := {u : F | ∃ l : List F, l.prod = u ∧
        ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹}
      one_mem' := ⟨[], rfl, by simp⟩
      mul_mem' := by
        rintro a b ⟨l₁, rfl, h₁⟩ ⟨l₂, rfl, h₂⟩
        refine ⟨l₁ ++ l₂, List.prod_append, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h₁ x hx
        · exact h₂ x hx
      inv_mem' := by
        rintro a ⟨l, rfl, hl⟩
        refine ⟨l.reverse.map Inv.inv, prod_reverse_map_inv l, fun x hx => ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases hl y (List.mem_reverse.mp hy) with ⟨r, hr, g, rfl | rfl⟩
        · exact ⟨r, hr, g, Or.inr (by group)⟩
        · exact ⟨r, hr, g, Or.inl (by group)⟩ }
  have hS_norm : S.Normal := by
    constructor
    rintro n ⟨l, rfl, hl⟩ h
    refine ⟨l.map (fun x => h * x * h⁻¹), prod_map_conj h l, fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases hl y hy with ⟨r, hr, g, rfl | rfl⟩
    · exact ⟨r, hr, h * g, Or.inl (by group)⟩
    · exact ⟨r, hr, h * g, Or.inr (by group)⟩
  have hT_sub : (T : Set F) ⊆ (S : Set F) := by
    intro r hr
    refine ⟨[r], List.prod_singleton, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact ⟨r, hr, 1, Or.inl (by group)⟩
  have hle : Subgroup.normalClosure (T : Set F) ≤ S :=
    Subgroup.normalClosure_le_normal hT_sub
  exact hle hw

lemma exists_min_conj_list (T : Finset F) {w : F}
    (hw : w ∈ Subgroup.normalClosure (T : Set F)) (hne : w ≠ 1) :
    ∃ l : List F, 1 ≤ l.length ∧ l.prod = w ∧
      (∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹) ∧
      ∀ l' : List F,
        (∀ x ∈ l', ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹) →
        l'.prod = l.prod → l.length ≤ l'.length := by
  have hex : ∃ k : ℕ, ∃ l : List F, l.length = k ∧ l.prod = w ∧
      ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹ := by
    obtain ⟨l, hprod, hfac⟩ := mem_normalClosure_exists_conj_list T hw
    exact ⟨l.length, l, rfl, hprod, hfac⟩
  obtain ⟨l, hlen, hprod, hfac⟩ := Nat.find_spec hex
  have hpos : 1 ≤ l.length := by
    by_contra h0
    have hl0 : l.length = 0 := by omega
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl0
    rw [hnil, List.prod_nil] at hprod
    exact hne hprod.symm
  refine ⟨l, hpos, hprod, hfac, ?_⟩
  intro l' hfac' hprod'
  rw [hlen]
  exact Nat.find_min' hex ⟨l', rfl, hprod'.trans hprod, hfac'⟩

theorem main : H1 → H2 → OMA.R_mo_55737_R1.H1 := by
  intro h1 h2 δ hδ hhalf
  obtain ⟨K, N₀, c, hc, hglob⟩ := h2 δ hδ
  refine ⟨⌊1 / c⌋₊, ?_⟩
  filter_upwards [h1 δ hδ hhalf K, Filter.eventually_ge_atTop N₀] with n hR hn
  refine lt_of_lt_of_le hR (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro R hRmem
  obtain ⟨hRsamp, hRiso⟩ := Finset.mem_filter.mp hRmem
  refine Finset.mem_filter.mpr ⟨hRsamp, ?_⟩
  have hRpool := (Finset.mem_powersetCard.mp hRsamp).1
  intro T hTR hns
  unfold noShort at hns
  push Not at hns
  obtain ⟨w, hw_mem, hw_norm, hw_ne⟩ := hns
  obtain ⟨l, hpos, hprod, hfac, hmin⟩ := exists_min_conj_list T hw_mem hw_ne
  have hTlen : ∀ r ∈ T, FreeGroup.norm r = n + 1 ∧ FreeGroup.norm (r * r) = 2 * (n + 1) := by
    intro r hr
    have hrpool := Finset.mem_filter.mp (hRpool (hTR hr))
    have hlen : FreeGroup.norm r = n + 1 := (Set.Finite.mem_toFinset (a := r) _).mp hrpool.1
    exact ⟨hlen, hrpool.2⟩
  have hiso := hglob n hn T hTlen (hRiso T hTR) l hpos ⟨hfac, hmin⟩
  have hnorm_le : (FreeGroup.norm l.prod : ℝ) ≤ (n : ℝ) := by
    rw [hprod]
    exact_mod_cast hw_norm
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcl_le : c * (l.length : ℝ) ≤ 1 := by
    nlinarith
  have hl_le_div : (l.length : ℝ) ≤ 1 / c := (le_div_iff₀ hc).2 (by linarith)
  have hl_le : l.length ≤ ⌊1 / c⌋₊ := Nat.le_floor hl_le_div
  exact ⟨l, hl_le, by rwa [hprod], by rwa [hprod], hfac⟩

end OMA.R_mo_55737_R1_H1_R1
