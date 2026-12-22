import OMAStatements.S_mo_17742
import Mathlib
open scoped Classical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_17742.main) := by
  intro h
  have : Countable (Multiplicative (ℕ × Bool →₀ ℤ)) := inferInstanceAs (Countable (_ →₀ ℤ))
  obtain ⟨A, _, _, act, r⟩ := h (Multiplicative (ℕ × Bool →₀ ℤ))
  have := Function.Surjective.countable (f := act) fun a => ⟨_, congrFun ((r Unit).2 fun _ => a).choose_spec ()⟩
  have : Function.Injective (β := MulAut _) fun s : Set ℕ => (Finsupp.domCongr (Equiv.prodCongrRight fun n => if n ∈ s then Equiv.swap false true else 1)).toMultiplicative := fun s t h => Set.ext fun n => by
    have := DFunLike.congr_fun h (.ofAdd (Finsupp.single (n, false) (1 : ℤ))); clear h
    by_cases n ∈ s <;> by_cases n ∈ t <;> simp_all [Finsupp.single_eq_single_iff]
  have := this.countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat' (α := Set ℕ)
  exact Function.cantor_injective e he
