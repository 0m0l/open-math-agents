import OMAStatements.S_wp_consistency

/-!
# Direct supercompact discharge, internal foundation/omega-uniqueness, and local-normality split for strongly compact vs supercompact consistency

Reduces `OMA.S_wp_consistency.main` (`HasModel false → HasModel true`) by proving unconditionally
for any countable model `E : Membership` of `ModelsZFC E`:
1. **Irreflexivity (`∀ a, ¬ E a a`)** and **asymmetry (`∀ a b, E a b → ¬ E b a`)** of internal
   membership, via pairing and foundation.
2. **Uniqueness of `omega`** (`IsOmega E ω₁ → IsOmega E ω₂ → ω₁ = ω₂`) and **`κ ≠ omega`**
   whenever `E omega κ`.
3. **Direct supercompact discharge**: if the ground model `E` already satisfies
   `HasLargeCardinal E true`, then `HasModel true` holds immediately.
4. Splits the remaining non-supercompact ground models (`HasLargeCardinal E false ∧ ¬ HasLargeCardinal E true`)
   according to whether the strongly compact cardinal `κ` already carries a normal measure at
   `target = κ` (`H1`, locally normal / measurable ground model) or fails to do so (`H2`).
-/

namespace OMA.R_wp_consistency_R1

open OMA.S_wp_consistency

private lemma mem_irrefl_of_zfc {E : Membership} (hE : ModelsZFC E) (a : ℕ) : ¬ E a a := by
  intro haa
  obtain ⟨p, hp⟩ := hE.2.2.1 a a
  have hne : ∃ x, E x p := ⟨a, (hp a).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hE.2.2.2.2.2.2.1 p hne
  have hma : m = a := by
    rcases (hp m).mp hm_mem with rfl | rfl <;> rfl
  subst hma
  exact hm_min m hm_mem haa

private lemma mem_asymm_of_zfc {E : Membership} (hE : ModelsZFC E) {a b : ℕ}
    (hab : E a b) : ¬ E b a := by
  intro hba
  obtain ⟨p, hp⟩ := hE.2.2.1 a b
  have hne : ∃ x, E x p := ⟨a, (hp a).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := hE.2.2.2.2.2.2.1 p hne
  rcases (hp m).mp hm_mem with rfl | rfl
  · exact hm_min b ((hp b).mpr (Or.inr rfl)) hba
  · exact hm_min a ((hp a).mpr (Or.inl rfl)) hab

private lemma isOmega_unique {E : Membership} (hE : ModelsZFC E) {ω₁ ω₂ : ℕ}
    (h₁ : IsOmega E ω₁) (h₂ : IsOmega E ω₂) : ω₁ = ω₂ :=
  hE.1 ω₁ ω₂ fun x => ⟨fun hx => h₁.2.2 ω₂ h₂.2.1 x hx, fun hx => h₂.2.2 ω₁ h₁.2.1 x hx⟩

/-- Ground-model case where the strongly compact cardinal `κ` already carries a normal
`κ`-complete fine ultrafilter on `P_κ(κ)` (`target = κ`), yet `E` has no supercompact cardinal. -/
def H1 : Prop :=
  ∀ (E : Membership) (κ omega : ℕ),
    ModelsZFC E →
    ¬ HasLargeCardinal E true →
    IsCardinal E κ → IsOmega E omega → E omega κ → κ ≠ omega →
    (∀ a, ¬ E a a) → (∀ a b, E a b → ¬ E b a) →
    (∀ ω', IsOmega E ω' → ω' = omega) →
    (∀ target, IsCardinal E target → (κ = target ∨ E κ target) →
      ∃ S U, IsSmallPowerset E S κ target ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S target) →
    (∃ S U, IsSmallPowerset E S κ κ ∧ IsCompleteUltrafilter E U S κ ∧
      IsFine E U S κ ∧ IsNormal E U S κ) →
    HasModel true

/-- Ground-model case where the strongly compact cardinal `κ` fails to carry even a normal
`κ`-complete fine ultrafilter at `target = κ`, and `E` has no supercompact cardinal. -/
def H2 : Prop :=
  ∀ (E : Membership) (κ omega : ℕ),
    ModelsZFC E →
    ¬ HasLargeCardinal E true →
    IsCardinal E κ → IsOmega E omega → E omega κ → κ ≠ omega →
    (∀ a, ¬ E a a) → (∀ a b, E a b → ¬ E b a) →
    (∀ ω', IsOmega E ω' → ω' = omega) →
    (∀ target, IsCardinal E target → (κ = target ∨ E κ target) →
      ∃ S U, IsSmallPowerset E S κ target ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S target) →
    (¬ ∃ S U, IsSmallPowerset E S κ κ ∧ IsCompleteUltrafilter E U S κ ∧
      IsFine E U S κ ∧ IsNormal E U S κ) →
    HasModel true

theorem main : H1 → H2 → type_of% @OMA.S_wp_consistency.main := by
  intro h1 h2 ⟨E, hZFC, hSC⟩
  by_cases hsup : HasLargeCardinal E true
  · exact ⟨E, hZFC, hsup⟩
  · obtain ⟨κ, omega, hκ, hom, hlt, hfam⟩ := hSC
    have hirr : ∀ a, ¬ E a a := mem_irrefl_of_zfc hZFC
    have hasym : ∀ a b, E a b → ¬ E b a := fun _ _ h => mem_asymm_of_zfc hZFC h
    have hne : κ ≠ omega := fun h => hirr omega (h ▸ hlt)
    have huniq : ∀ ω', IsOmega E ω' → ω' = omega := fun ω' hω' => isOmega_unique hZFC hω' hom
    have hfam' : ∀ target, IsCardinal E target → (κ = target ∨ E κ target) →
        ∃ S U, IsSmallPowerset E S κ target ∧ IsCompleteUltrafilter E U S κ ∧
          IsFine E U S target := by
      intro target ht hle
      obtain ⟨S, U, h1', h2', h3', _⟩ := hfam target ht hle
      exact ⟨S, U, h1', h2', h3'⟩
    by_cases hnorm : ∃ S U, IsSmallPowerset E S κ κ ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S κ ∧ IsNormal E U S κ
    · exact h1 E κ omega hZFC hsup hκ hom hlt hne hirr hasym huniq hfam' hnorm
    · exact h2 E κ omega hZFC hsup hκ hom hlt hne hirr hasym huniq hfam' hnorm

end OMA.R_wp_consistency_R1
