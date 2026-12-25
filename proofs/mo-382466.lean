import OMAStatements.S_mo_382466

open OMA.S_mo_382466
open Cardinal Order Ordinal

lemma OMA.P_mo_382466.power_bound {m a b : Cardinal} (hm : ℵ₀ ≤ m)
    (ha : a ≤ m) (hb : b ≤ 2 ^ m) : b ^ a ≤ 2 ^ m :=
  (power_le_power_right hb).trans (power_mul.symm.trans_le
    (power_le_power_left two_ne_zero (Cardinal.mul_le_of_le hm le_rfl ha)))

theorem OMA.solution : type_of% @OMA.S_mo_382466.main := by
  intro bound
  have ho : IsSuccLimit (bound.ord + ω) := isSuccLimit_add _ isSuccLimit_omega0
  have hL := isStrongLimit_beth.mpr ho.isSuccPrelimit
  have hω : ℵ₀ < beth (bound.ord + ω) := by
    rw [← beth_zero]
    exact beth_strictMono ho.pos
  refine ⟨_, ((le_beth_ord bound).trans_lt (beth_strictMono (lt_add_of_pos_right _ omega0_pos))).trans
    (lt_succ _), isRegular_succ hω.le, fun μ hμ => ?_⟩
  rcases (le_of_lt_succ hμ).lt_or_eq with hμ' | rfl
  · have hm : ℵ₀ ≤ max μ ℵ₀ := le_max_right _ _
    have hμm : μ ≤ max μ ℵ₀ := le_max_left _ _
    have hmρ := cantor (max μ ℵ₀)
    exact ⟨_, (hL.isSuccPrelimit.succ_lt (hL.isStrongPrelimit (max_lt hμ' hω))).trans (lt_succ _),
      hm.trans (hmρ.le.trans (le_succ _)), hμm.trans (hmρ.le.trans (le_succ _)),
      fun _ => ⟨hμm.trans_lt (hmρ.trans (lt_succ _)), isRegular_succ (hm.trans hmρ.le)⟩,
      fun a ha b hb => (OMA.P_mo_382466.power_bound hm (ha.le.trans hμm) (le_of_lt_succ hb)).trans_lt
        (lt_succ _)⟩
  · exact ⟨_, lt_succ _, hω.le, le_rfl, fun h => absurd (((cof_map_of_isNormal
        (isNormal_ord.comp isNormal_beth) ho).trans ((cof_add _ omega0_ne_zero).trans
        cof_omega0)).symm.trans h.cof_ord) hω.ne, fun a ha b hb =>
      (OMA.P_mo_382466.power_bound (le_max_right _ _) ((le_max_left a b).trans (le_max_left _ _))
        (((le_max_right a b).trans (le_max_left _ _)).trans (cantor _).le)).trans_lt
        (hL.isStrongPrelimit (max_lt (max_lt ha hb) hω))⟩
