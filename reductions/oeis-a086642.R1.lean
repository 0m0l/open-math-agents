import OMAStatements.S_oeis_a086642

-- Credit: @nixhound
namespace OMA.R_oeis_a086642_R1

open OMA.S_oeis_a086642

-- The character census identifies the total number of rows.
def H1 : Prop := ∀ n : ℕ, 2 < n →
  ∃ X : Finset (Equiv.Perm (Fin n) → ℂ),
    (∀ χ, χ ∈ X ↔ IsIrrChar χ) ∧ X.card = Fintype.card (Nat.Partition n)

-- Column orthogonality and the rim-hook rule at cycle type (n-1,1).
def H2 : Prop := ∀ (n : ℕ), 2 < n → ∀ X : Finset (Equiv.Perm (Fin n) → ℂ),
  (∀ χ, χ ∈ X ↔ IsIrrChar χ) → ∃ g : Equiv.Perm (Fin n),
    (∀ χ ∈ X, χ g = 0 ∨ χ g = 1 ∨ χ g = -1) ∧
    ∑ χ ∈ X, (χ g)^2 = ((n - 1 : ℕ) : ℂ)

-- Construct distinct nonvanishing rows in every column.
def H3 : Prop := ∀ (n : ℕ), 2 < n → ∀ g : Equiv.Perm (Fin n),
  ∃ f : Fin (n-1) ↪ (Equiv.Perm (Fin n) → ℂ), ∀ i, IsIrrChar (f i) ∧ f i g ≠ 0

private lemma partition_bound (n : ℕ) : n ≤ Fintype.card (Nat.Partition n) := by
  let f (i : Fin n) : Nat.Partition n :=
    { parts := (n-i.val) ::ₘ Multiset.replicate i.val 1
      parts_pos := by
        intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · omega
        · have := Multiset.eq_of_mem_replicate ha
          omega
      parts_sum := by simp }
  have hf : Function.Injective f := by
    intro i j h
    have := congrArg (fun p : Nat.Partition n => p.parts.card) h
    simpa [f, Fin.ext_iff] using this
  simpa using Fintype.card_le_of_injective f hf

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a086642.main := by
  classical
  intro census extremal lower n hn
  obtain ⟨X,hX,hcard⟩ := census n hn
  refine ⟨X,hX,?_⟩
  have hp := partition_bound n
  have count (g : Equiv.Perm (Fin n)) :
      Nat.card {χ : X // (χ.val g) = 0} + (X.filter (fun χ => χ g ≠ 0)).card = X.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change (X.attach.filter (fun χ => χ.val g = 0)).card + _ = _
    rw [Finset.filter_attach (fun χ : Equiv.Perm (Fin n) → ℂ => χ g = 0) X, Finset.card_map, Finset.card_attach]
    exact X.card_filter_add_card_filter_not (fun χ => χ g = 0)
  constructor
  · obtain ⟨g,vals,hs⟩ := extremal n hn X hX
    have eqsum : ∑ χ ∈ X, (χ g)^2 = ∑ χ ∈ X, (if χ g ≠ 0 then (1:ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rcases vals χ hχ with h|h|h <;> simp [h]
    rw [eqsum, ← Finset.sum_filter] at hs
    simp at hs
    have he : (X.filter (fun χ => χ g ≠ 0)).card = n-1 := by exact_mod_cast hs
    exact ⟨g, by have := count g; omega⟩
  · rintro k ⟨g,rfl⟩
    obtain ⟨f,hf⟩ := lower n hn g
    let e (i : Fin (n-1)) : ↥(X.filter (fun χ => χ g ≠ 0)) :=
      ⟨f i, Finset.mem_filter.mpr ⟨(hX _).mpr (hf i).1,(hf i).2⟩⟩
    have hi : Function.Injective e := fun _ _ h => f.injective (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective e hi
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    have := count g
    omega

end OMA.R_oeis_a086642_R1
