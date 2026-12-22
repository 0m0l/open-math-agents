import OMAStatements.S_mo_23341

open OMA.S_mo_23341
open scoped BigOperators

namespace OMA.P_mo_23341

private theorem trivialChar {G : Type} [Group G] [Finite G] :
    IsIrredChar 1 (fun _ : G => 1) := by
  unfold IsIrredChar
  refine ⟨Nat.zero_lt_one, ⟨Representation.trivial ℂ G (Fin 1 → ℂ), ?_⟩, ?_⟩
  · funext g
    simp [Representation.character, Representation.trivial, Module.finrank_fin_fun]
  · simp [Fintype.card_eq_nat_card]

private theorem degreeRank_pos {G : Type} [Group G] [Finite G] {d : ℕ}
    (hd : IsDegree G d) : 0 < degreeRank G d := by
  classical
  unfold degreeRank
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self d), hd⟩⟩

private theorem degreeRank_one_le (G : Type) [Group G] [Finite G] :
    degreeRank G 1 ≤ 1 := by
  classical
  unfold degreeRank
  have hsub : ((Finset.range (1 + 1)).filter (IsDegree G)) ⊆ ({1} : Finset ℕ) := by
    intro d hd
    obtain ⟨hlt, χ, hχ⟩ := Finset.mem_filter.mp hd
    have hd_lt := Finset.mem_range.mp hlt
    have hd_pos := hχ.1
    exact Finset.mem_singleton.mpr (by omega)
  simpa using Finset.card_le_card hsub

private theorem constituent_isDegree {G : Type} [Group G] [Finite G]
    {χ : G → ℂ} {d : ℕ} (hd : d ∈ constituentDegrees χ) : IsDegree G d := by
  obtain ⟨θ, hθ, _⟩ := hd
  exact ⟨θ, hθ⟩

theorem counterexample : ¬ (type_of% @OMA.S_mo_23341.main) := by
  intro claim
  have hX : InX PUnit := by
    intro family hbot _
    rwa [Subsingleton.elim (⊤ : Subgroup PUnit) ⊥]
  obtain ⟨H, _, _, e, ψ, _, a, b, ha, hb, hbound⟩ :=
    claim PUnit hX 1 (fun _ => 1) trivialChar
  have ha_pos := degreeRank_pos (constituent_isDegree ha.1)
  have hb_pos := degreeRank_pos (constituent_isDegree hb.1)
  have h_one := degreeRank_one_le PUnit
  omega

end OMA.P_mo_23341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23341.main) :=
  OMA.P_mo_23341.counterexample
