import OMAStatements.S_mo_307010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307010.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Rank jump forces non-extendable divisor class
    intro U V _ _ _ _ _ _ res hlt
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective res := hall
    have hle : Module.finrank ℚ V ≤ Module.finrank ℚ U :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    omega
  · -- 2. Quartic K3 + line Gram matrix [[4,1],[1,-2]] has det = -9 != 0
    refine ⟨?_, fun a b h1 h2 ↦ ⟨by linarith, by linarith⟩, fun ⟨q, h1, h2⟩ ↦ by linarith⟩
    rw [Matrix.det_fin_two]; simp
  · -- 3. K3 trivial canonical class and (-2)-line adjunction
    intro d hd; subst hd; norm_num
  · -- 4. Uncountable base escapes countable union of singletons
    intro α _ U hsub
    have hcnt : (⋃ n : ℕ, U n).Countable :=
      Set.countable_iUnion fun n ↦ (hsub n).countable
    have hne : (⋃ n : ℕ, U n) ≠ Set.univ := fun heq ↦ by
      have : (Set.univ : Set α).Countable := heq ▸ hcnt
      exact not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp this)
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
    exact ⟨x, fun n hn ↦ hx (Set.mem_iUnion.mpr ⟨n, hn⟩)⟩
