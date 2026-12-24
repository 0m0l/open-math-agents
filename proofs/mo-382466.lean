import OMAStatements.S_mo_382466

open OMA.S_mo_382466
open Cardinal Order Ordinal

namespace OMA.P_mo_382466

lemma power_bound {m a b : Cardinal} (hm : ℵ₀ ≤ m)
    (ha : a ≤ m) (hb : b ≤ 2 ^ m) : b ^ a ≤ 2 ^ m := by
  calc
    b ^ a ≤ (2 ^ m) ^ a := power_le_power_right hb
    _ = 2 ^ (m * a) := power_mul.symm
    _ ≤ 2 ^ m := power_le_power_left two_ne_zero (Cardinal.mul_le_of_le hm le_rfl ha)

end OMA.P_mo_382466

theorem OMA.solution : type_of% @OMA.S_mo_382466.main := by
  intro bound
  let o := bound.ord + ω
  let limit := beth o
  have ho : IsSuccLimit o := isSuccLimit_add _ isSuccLimit_omega0
  have hL : IsStrongLimit limit := isStrongLimit_beth.mpr ho.isSuccPrelimit
  have hω : ℵ₀ < limit := by
    rw [← beth_zero]
    exact beth_strictMono ho.pos
  have hbound : bound < limit :=
    (le_beth_ord bound).trans_lt (beth_strictMono (lt_add_of_pos_right _ omega0_pos))
  have hcof : limit.ord.cof = ℵ₀ := by
    exact (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) ho).trans
      ((cof_add _ omega0_ne_zero).trans cof_omega0)
  refine ⟨succ limit, hbound.trans (lt_succ _), isRegular_succ hω.le, ?_⟩
  intro μ hμ
  rcases (le_of_lt_succ hμ).lt_or_eq with hμ' | rfl
  · let m := max μ ℵ₀
    have hm : ℵ₀ ≤ m := le_max_right _ _
    have hμm : μ ≤ m := le_max_left _ _
    have hmL : m < limit := max_lt hμ' hω
    have hp : 2 ^ m < limit := hL.isStrongPrelimit hmL
    have hmρ : m < 2 ^ m := cantor _
    refine ⟨succ (2 ^ m), (hL.isSuccPrelimit.succ_lt hp).trans (lt_succ _),
      hm.trans (hmρ.le.trans (le_succ _)), hμm.trans (hmρ.le.trans (le_succ _)),
      fun _ => ⟨hμm.trans_lt (hmρ.trans (lt_succ _)), isRegular_succ (hm.trans hmρ.le)⟩,
      ?_⟩
    intro a ha b hb
    exact (OMA.P_mo_382466.power_bound hm (ha.le.trans hμm) (le_of_lt_succ hb)).trans_lt
      (lt_succ _)
  · refine ⟨limit, lt_succ _, hω.le, le_rfl, ?_, ?_⟩
    · intro h
      rw [h.cof_ord] at hcof
      exact (hω.ne hcof.symm).elim
    · intro a ha b hb
      let m := max (max a b) ℵ₀
      have hm : ℵ₀ ≤ m := le_max_right _ _
      have ham : a ≤ m := (le_max_left a b).trans (le_max_left _ _)
      have hbm : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
      exact (OMA.P_mo_382466.power_bound hm ham (hbm.trans (cantor m).le)).trans_lt
        (hL.isStrongPrelimit (max_lt (max_lt ha hb) hω))
