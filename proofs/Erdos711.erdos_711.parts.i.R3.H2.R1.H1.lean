import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1

-- Step Erdos711.erdos_711.parts.i.R3.H2.R1.H1: hypothesis H1 of reduction Erdos711.erdos_711.parts.i.R3.H2.R1
-- Credit: @orangekj
-- H1 := ∀ n b : ℕ, 0 < b →   ∀ (N : Fin n → Finset ℕ) (J : Fin b → Finset ℕ),     (∀ u v : Fin b, u ≠ v → Disjoint (J u) (J v)) →     (∀ D : Finset (Fin n), ∀ v : Fin b, D.card ≤ b * ((D.biUnion N) ∩ J v).card) →     ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ N i

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H1 := by
  classical
  intro n b hb N J hdisj hcount
  refine (Finset.all_card_le_biUnion_card_iff_existsInjective' N).1 ?_
  intro D
  -- Sum the block hypothesis over all `b` blocks and cancel `b`.
  have hsum : b * D.card ≤ b * ∑ v : Fin b, ((D.biUnion N) ∩ J v).card := by
    calc b * D.card = ∑ _v : Fin b, D.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin b, b * ((D.biUnion N) ∩ J v).card :=
            Finset.sum_le_sum fun v _ => hcount D v
      _ = b * ∑ v : Fin b, ((D.biUnion N) ∩ J v).card := by rw [Finset.mul_sum]
  have hle : D.card ≤ ∑ v : Fin b, ((D.biUnion N) ∩ J v).card :=
    Nat.le_of_mul_le_mul_left hsum hb
  -- The blocks are disjoint, so the summed pieces are one subset of the neighbourhood.
  have hunion : (Finset.univ.biUnion fun v => (D.biUnion N) ∩ J v).card =
      ∑ v : Fin b, ((D.biUnion N) ∩ J v).card := by
    apply Finset.card_biUnion
    intro u _ v _ huv
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj u v huv)
  have hsub : (Finset.univ.biUnion fun v => (D.biUnion N) ∩ J v) ⊆ D.biUnion N :=
    Finset.biUnion_subset.2 fun v _ => Finset.inter_subset_left
  calc D.card ≤ ∑ v : Fin b, ((D.biUnion N) ∩ J v).card := hle
    _ = (Finset.univ.biUnion fun v => (D.biUnion N) ∩ J v).card := hunion.symm
    _ ≤ (D.biUnion N).card := Finset.card_le_card hsub
