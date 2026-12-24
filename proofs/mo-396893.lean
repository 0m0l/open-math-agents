import OMAStatements.S_mo_396893

open OMA.S_mo_396893
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_396893.main := by
  classical
  intro Prog hProg evWrite ω₁ W
  have hW (γ : Ordinal.{0}) : (W γ).Countable := by
    let output (p : Prog) := (evWrite p γ).getD (fun _ => false)
    refine (Set.countable_range output).mono ?_
    intro x hx
    change ∃ p : Prog, evWrite p γ = some x at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, by simp [output, hp]⟩
  have hUncountable : ¬ Countable (Set.Iio ω₁) := by
    intro h
    have hc := Cardinal.mk_le_aleph0_iff.mpr h
    change Cardinal.mk (Set.Iio ((Cardinal.aleph 1).ord : Ordinal.{0})) ≤ ℵ₀ at hc
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord,
      ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le] at hc
    exact Cardinal.aleph0_lt_aleph_one.not_ge hc
  refine ⟨hW, hUncountable, ?_⟩
  intro code hInjective hWritable
  by_contra h
  have hMem (β : Set.Iio ω₁) : code β ∈ W ω₁ := by
    by_contra hMissing
    obtain ⟨α, hα, hWrite⟩ := hWritable β
    exact h ⟨α, code β, hα, hWrite, hMissing⟩
  let f (β : Set.Iio ω₁) : W ω₁ := ⟨code β, hMem β⟩
  haveI : Countable (W ω₁) := (hW ω₁).to_subtype
  apply hUncountable
  exact Function.Injective.countable (f := f) fun _ _ he => hInjective (congrArg Subtype.val he)
