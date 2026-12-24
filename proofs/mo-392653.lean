import OMAStatements.S_mo_392653

open OMA.S_mo_392653 WeierstrassCurve.Affine

theorem OMA.solution : type_of% @OMA.S_mo_392653.main := by
  intro K L _ _ _ _ _ _ _ _ _ E _ _
  classical
  let f : (E.baseChange L).toAffine.Point →+ (E.baseChange L).toAffine.Point :=
    ∑ s : L ≃ₐ[K] L, Point.map (W' := E) s.toAlgHom
  have htr : tr E = f := funext fun P => by simp [tr, f]
  have hfix (s : L ≃ₐ[K] L) (P) : Point.map (W' := E) s.toAlgHom (inc E P) = inc E P := by
    cases P <;> simp [inc, Point.map, s.commutes]
  have hbase (P) : f (inc (L := L) E P) = Nat.card (L ≃ₐ[K] L) • inc E P := by
    simp [f, hfix, Nat.card_eq_fintype_card]
  simp_rw [htr]
  refine ⟨fun h p _ _ P => (h P).imp fun Q hQ => ⟨0, by simp [hQ]⟩, fun h P => ?_⟩
  have step (n : ℕ) : n ∣ Nat.card (L ≃ₐ[K] L) →
      ∀ A, ∃ Q B, inc (L := L) E A = f Q + n • inc E B := by
    induction n using Nat.recOnMul with
    | zero => exact fun hz => (Nat.card_pos.ne' (zero_dvd_iff.mp hz)).elim
    | one => exact fun _ A => ⟨0, A, by simp⟩
    | prime p hp => exact h p hp
    | mul a b ha hb =>
      intro hab A
      obtain ⟨Q, B, hB⟩ := ha (dvd_trans (dvd_mul_right a b) hab) A
      obtain ⟨U, C, hC⟩ := hb (dvd_trans (dvd_mul_left b a) hab) B
      exact ⟨Q + a • U, C, by rw [hB, hC, map_add, map_nsmul, nsmul_add, mul_smul, add_assoc]⟩
  obtain ⟨Q, B, hB⟩ := step _ dvd_rfl P
  exact ⟨Q + inc E B, by rw [map_add, hbase, ← hB]⟩
