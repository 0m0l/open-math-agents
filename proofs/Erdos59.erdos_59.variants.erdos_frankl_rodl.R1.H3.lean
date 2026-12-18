import OMAReductions.R_Erdos59_erdos_59_variants_erdos_frankl_rodl_R1
open SimpleGraph Filter

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_erdos_frankl_rodl_R1.H3 := by
  intro k H hH
  filter_upwards [eventually_ge_atTop 2] with n hn
  classical
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := Fin (n / 2)) (W₂ := Fin (n - n / 2))
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at h
  have := card_edgeFinset_le_extremalNumber (H := H) (G := completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))) fun ⟨f⟩ => hH (Colorable.of_hom f.toHom ⟨Coloring.mk (Sum.elim (fun _ => 0) fun _ => 1) (by rintro (_ | _) (_ | _) <;> simp)⟩)
  simp at h this
  rw [Nat.add_sub_cancel' (Nat.div_le_self _ _)] at this
  have := Nat.mul_le_mul (show n ≤ 3 * (n / 2) by omega) (show n ≤ 2 * (n - n / 2) by omega)
  norm_cast at h ⊢
  nlinarith
