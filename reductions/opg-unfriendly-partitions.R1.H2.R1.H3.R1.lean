import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1

namespace OMA.R_opg_unfriendly_partitions_R1_H2_R1_H3_R1

open OMA.S_opg_unfriendly_partitions

/-- Extend prescribed colours on the infinite-degree vertices while satisfying every
finite-degree vertex. This step only compares neighbours at finite-degree vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V) (seed : V → Bool),
    ∃ c : V → Bool, (∀ v, (G.neighborSet v).Infinite → c v = seed v) ∧
      ∀ v, (G.neighborSet v).Finite →
        Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
          Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}

/-- In the residual case an infinite-degree vertex has only finitely many
infinite-degree neighbours, so its low-degree neighbours also matter. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∃ v, (G.neighborSet v).Infinite ∧
      {w : V | G.Adj v w ∧ (G.neighborSet w).Infinite}.Finite) →
    ∃ c : V → Bool, IsUnfriendly G c

theorem main : H1 → H2 → OMA.R_opg_unfriendly_partitions_R1_H2_R1.H3 := by
  intro extend residual V _ _ G _ _ hex
  classical
  let D : Set V := {v | (G.neighborSet v).Infinite}
  by_cases sparse : ∃ v, v ∈ D ∧ {w : V | G.Adj v w ∧ w ∈ D}.Finite
  · exact residual V G sparse
  have dense (v : D) : {w : V | G.Adj v w ∧ w ∈ D}.Infinite :=
    fun h => sparse ⟨v, v.property, h⟩
  obtain ⟨v₀, hv₀⟩ := hex
  have : Infinite D :=
    ((dense ⟨v₀, hv₀⟩).mono (fun _ hw => hw.2)).to_subtype
  have neighbours (v : D) : ((G.induce D).neighborSet v).Infinite := by
    apply Set.Infinite.of_image Subtype.val
    apply (dense v).mono
    rintro w ⟨hadj, hw⟩
    exact ⟨⟨w, hw⟩, hadj, rfl⟩
  obtain ⟨b, hb⟩ :=
    OMA.R_opg_unfriendly_partitions_R1_H2_R1.both_colours_infinite (G.induce D) neighbours
  let seed (v : V) : Bool := if hv : v ∈ D then b ⟨v, hv⟩ else false
  obtain ⟨c, hfix, hlow⟩ := extend V G seed
  have agree (v : D) : c v = b v := by
    rw [hfix v v.property]
    simp [seed, v.property]
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ D
  · let x : D := ⟨v, hv⟩
    have hset := (Set.infinite_image_iff
      (f := (Subtype.val : D → V)) Subtype.val_injective.injOn).2 (hb x (!(b x)))
    have opposite : {w : V | G.Adj v w ∧ c w ≠ c v}.Infinite := by
      apply hset.mono
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨hw.1, ?_⟩
      change c w ≠ c x
      rw [agree w, agree x, hw.2]
      cases b x <;> decide
    have : Infinite {w : V // G.Adj v w ∧ c w ≠ c v} := opposite.to_subtype
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)
  · exact hlow v (Set.not_infinite.mp hv)

end OMA.R_opg_unfriendly_partitions_R1_H2_R1_H3_R1
