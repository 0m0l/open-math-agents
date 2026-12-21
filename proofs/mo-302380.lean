import OMAStatements.S_mo_302380
import Mathlib.Tactic

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_302380.main := by
  have hsetle : ∀ (I : Type) (j : ℂ → I), Function.Injective j →
      #(Set ℂ) ≤ #(OMA.S_mo_302380.Dual I) := by
    intro I j hj
    classical
    let Ψ : OMA.S_mo_302380.Dual I → Set ℂ := fun φ => {x | φ (Finsupp.single (j x) 1) = 0}
    refine mk_le_of_surjective (f := Ψ) ?_
    intro A
    let g : I → ℂ := fun i => if ∃ y, y ∈ A ∧ j y = i then 0 else 1
    refine ⟨Finsupp.linearCombination ℂ g, ?_⟩
    ext x
    simp only [Ψ, Set.mem_setOf_eq, Finsupp.linearCombination_single, one_smul, g]
    constructor
    · intro h
      by_contra hx
      rw [if_neg] at h
      · exact one_ne_zero h
      · rintro ⟨y, hy, hyx⟩
        exact hx (hj hyx ▸ hy)
    · intro hx
      rw [if_pos ⟨x, hx, rfl⟩]
  have hbig : ∀ (I : Type) (j : ℂ → I), Function.Injective j → ∀ T : Type, #T ≤ 𝔠 →
      ¬ ∃ f : T → OMA.S_mo_302380.Dual I, Function.Surjective f := by
    rintro I j hj T hT ⟨f, hf⟩
    have h1 := mk_le_of_surjective hf
    have h2 := hsetle I j hj
    rw [mk_set] at h2
    have h3 : #ℂ < 2 ^ #ℂ := cantor _
    exact absurd (h3.trans_le (h2.trans (h1.trans (hT.trans mk_complex.symm.le)))) (lt_irrefl _)
  have hseq : #(ℕ → ℂ) ≤ 𝔠 := by
    rw [← power_def, mk_complex, mk_nat, continuum_power_aleph0]
  refine ⟨fun I j hj => ⟨hbig I j hj ℂ mk_complex.le, hbig I j hj _ ?_,
    fun H coeffs hc => hbig I j hj H ((mk_le_of_injective hc).trans hseq)⟩, ?_, ?_, ?_, ?_⟩
  · exact (mk_le_of_injective (f := fun x : OMA.S_mo_302380.Fock => (x : ℕ → ℂ))
      Subtype.val_injective).trans hseq
  · intro m n
    simp only [OMA.S_mo_302380.fieldEntry]
    ring
  · norm_num [OMA.S_mo_302380.fieldEntry]
  · norm_num [OMA.S_mo_302380.fieldEntry]
  · intro C
    by_cases hC : C < 0
    · refine ⟨1, 0, ?_⟩
      norm_num [OMA.S_mo_302380.fieldEntry]
      linarith
    · push_neg at hC
      refine ⟨⌈C ^ 2⌉₊ + 1, ⌈C ^ 2⌉₊, ?_⟩
      simp only [OMA.S_mo_302380.fieldEntry]
      rw [if_pos trivial, if_neg (show ¬ (⌈C ^ 2⌉₊ = ⌈C ^ 2⌉₊ + 1 + 1) by omega), add_zero]
      rw [Real.lt_sqrt hC]
      have := Nat.le_ceil (C ^ 2)
      push_cast
      linarith
