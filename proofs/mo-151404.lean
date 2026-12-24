import OMAStatements.S_mo_151404
import Mathlib

open scoped commutatorElement

theorem OMA_aux_perfect {G : Type} [Group G] [IsSimpleGroup G]
    (h : ¬ IsMulCommutative G) : commutator G = ⊤ := by
  rcases (inferInstance : (commutator G).Normal).eq_bot_or_eq_top with h1 | h1
  · exfalso
    apply h
    refine ⟨⟨fun a b => ?_⟩⟩
    have h2 : ⁅a, b⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2
  · exact h1

theorem OMA.solution : type_of% @OMA.S_mo_151404.main := by
  intro Ree _ T hcard hidx hsimp hnc hrest
  have h0 : Nat.card (Ree 0) = 35942400 := by
    rw [hcard 0]
    rfl
  have hT : Nat.card T = 17971200 := by
    have h1 := T.index_mul_card
    rw [hidx, h0] at h1
    omega
  refine ⟨?_, fun n => ?_, fun n => ⟨fun e => ?_⟩⟩
  · apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [commutatorElement_def]
      simp only [Subgroup.mul_mem_iff_of_index_two hidx, Subgroup.inv_mem_iff]
      tauto
    · have := hsimp
      have h1 : commutator T = ⊤ := OMA_aux_perfect hnc
      have h2 := T.map_subtype_commutator
      rw [h1, ← MonoidHom.range_eq_map, T.range_subtype] at h2
      exact h2.le.trans (Subgroup.commutator_mono le_top le_top)
  · have := (hrest n).1
    exact OMA_aux_perfect (hrest n).2
  · have h3 : Nat.card T = Nat.card (Ree n) := Nat.card_congr e.toEquiv
    rw [hT, hcard n] at h3
    have h4 : 2 ^ 12 ∣ OMA.S_mo_151404.reeOrder n := by
      unfold OMA.S_mo_151404.reeOrder
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (pow_dvd_pow_of_dvd (dvd_pow_self 2 (by omega)) 12) _) _) _) _
    rw [← h3] at h4
    exact absurd h4 (by norm_num)
