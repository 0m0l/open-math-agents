import OMAStatements.S_mo_238152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238152.main := by
  refine ⟨fun s => inferInstance, fun x hx => ?_, fun V _ _ _ => ?_⟩
  · refine ⟨fun v => x {v} ⟨v, Finset.mem_singleton_self v⟩, fun s i => ?_, fun y hy => ?_⟩
    · have := hx {(i : ℕ → ℚ)} s (by simpa using i.property) ⟨i, Finset.mem_singleton_self _⟩
      simpa using this.symm
    · funext v
      exact hy {v} ⟨v, Finset.mem_singleton_self v⟩
  · rintro ⟨e, he⟩
    have hc : ∀ n, Countable (V n) := by
      intro n
      let b := Module.finBasis ℚ (V n)
      exact (b.equivFun.toEquiv.injective.countable)
    have : ∀ n, ∃ g : V n → ℕ, Function.Injective g := fun n => Countable.exists_injective_nat _
    choose g hg using this
    let e' : ((ℕ → ℚ) → ℚ) → (ℕ → ℕ) := fun F n => g n (e F n)
    have he' : Function.Injective e' := by
      intro F G h
      apply he
      funext n
      exact hg n (congrFun h n)
    classical
    let φ : Set (ℕ → ℕ) → ((ℕ → ℚ) → ℚ) :=
      fun S y => if (fun k => (Int.floor (y k)).toNat) ∈ S then 1 else 0
    have hφ : Function.Injective φ := by
      intro S T h
      ext m
      have := congrFun h (fun k => (m k : ℚ))
      simp only [φ, Int.floor_natCast, Int.toNat_natCast] at this
      by_cases h1 : m ∈ S <;> by_cases h2 : m ∈ T <;> simp_all
    exact Function.cantor_injective (e' ∘ φ) (he'.comp hφ)
