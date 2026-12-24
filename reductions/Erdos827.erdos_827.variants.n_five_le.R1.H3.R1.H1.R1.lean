import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1
-- Credit: @jfsagasti
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/19543 (Erdos827Fan.radius_coloring)

/-!
# Extending a triangle in the four-point block case of Erdős 827

For each outside point, count the faces of the block that stay rainbow.
Two faces per point give 66 incidences, so one face T has 17 clean extensions.
For any one of these extensions u, consider its three triangles over pairs
in T. Each of their radii can occur at most twice over each of the three
pairs. Removing u leaves at most five other points per radius, hence at most
15 in total. This gives every u a partner v among the other 16, with all
seven triangles not containing both u and v having distinct radii.

This argument uses neither the size of the original fan nor its matching.
The remaining questions concern a single outside point and a configuration
of 20 points. The conclusion in the latter allows changing the base triangle.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1

open EuclideanGeometry Erdos827 Finset
open scoped Classical

private theorem restrict_gp {A X : Finset ℝ²} (h : A ⊆ X)
    (gp : InGeneralPosition (X : Set ℝ²)) : InGeneralPosition (A : Set ℝ²) :=
  ⟨fun _ hx _ hy _ hz => gp.1 (h hx) (h hy) (h hz),
    fun U hU => gp.2 U (fun _ hx => h (hU hx))⟩

private theorem many_extensions {K D : Finset ℝ²} (hk : K.card = 4) (hd : D.card = 33)
    (h : ∀ u ∈ D, 2 ≤ ((K.powersetCard 3).filter fun T =>
      HasDistinctCircumradii (insert u T)).card) :
    ∃ T ∈ K.powersetCard 3, ∃ Z ⊆ D, Z.card = 17 ∧
      ∀ u ∈ Z, HasDistinctCircumradii (insert u T) := by
  let F := K.powersetCard 3
  let good (u : ℝ²) (T : Finset ℝ²) := HasDistinctCircumradii (insert u T)
  have hf : F.card = 4 := by
    rw [show F = K.powersetCard 3 from rfl, card_powersetCard, hk]
    decide
  have low : 66 ≤ ∑ u ∈ D, (F.filter (good u)).card := by
    calc
      66 = ∑ _u ∈ D, (2 : ℕ) := by simp [hd]
      _ ≤ _ := sum_le_sum h
  have swap : (∑ u ∈ D, (F.filter (good u)).card) =
      ∑ T ∈ F, (D.filter fun u => good u T).card := by
    simp only [card_filter]
    exact sum_comm
  rw [swap] at low
  have enough : ∃ T ∈ F, 17 ≤ (D.filter fun u => good u T).card := by
    by_contra! hsmall
    have high := sum_le_card_nsmul F (fun T => (D.filter fun u => good u T).card)
      16 (fun T hT => Nat.le_of_lt_succ (hsmall T hT))
    rw [hf, smul_eq_mul] at high
    omega
  obtain ⟨T, hT, ht⟩ := enough
  obtain ⟨Z, hz⟩ := card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos ht :
    0 < ((D.filter fun u => good u T).powersetCard 17).card)
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hz
  exact ⟨T, hT, Z, fun _ hu => (mem_filter.mp (sub hu)).1, size,
    fun _ hu => (mem_filter.mp (sub hu)).2⟩

/-- A fixed radius hits at most six extensions, counting the given point. -/
private theorem partner {T Z : Finset ℝ²} (ht : T.card = 3) (hz : Z.card = 17)
    (disj : Disjoint T Z) (gp : InGeneralPosition (↑(T ∪ Z) : Set ℝ²)) (u : ℝ²) (hu : u ∈ Z) :
    ∃ v ∈ Z, v ≠ u ∧
      ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ r : ℝ,
        OnCircleOfRadius (insert u B) r → ¬ OnCircleOfRadius (insert v C) r := by
  obtain ⟨c, hc, bound⟩ := Erdos827Fan.radius_coloring (T ∪ Z) gp
  let F := T.powersetCard 2
  have hf : F.card = 3 := by
    rw [show F = T.powersetCard 2 from rfl, card_powersetCard, ht]
    decide
  have sub (B : Finset ℝ²) (hb : B ∈ F) : B ⊆ T ∪ Z :=
    fun _ hx => mem_union_left _ ((mem_powersetCard.mp hb).1 hx)
  have ext (B : Finset ℝ²) (hb : B ∈ F) (z : ℝ²) (h : z ∈ Z) : z ∈ (T ∪ Z) \ B :=
    mem_sdiff.mpr ⟨mem_union_right T h,
      fun hzb => disjoint_left.mp disj ((mem_powersetCard.mp hb).1 hzb) h⟩
  have color (B : Finset ℝ²) (hb : B ∈ F) (z : ℝ²) (h : z ∈ Z) (r : ℝ)
      (hs : OnCircleOfRadius (insert z B) r) : c (insert z B) = r := by
    apply (hc _ (insert_subset (mem_union_right T h) (sub B hb)) _ r).mpr hs
    rw [card_insert_of_notMem (mem_sdiff.mp (ext B hb z h)).2, (mem_powersetCard.mp hb).2]
  let hit (r : ℝ) (C : Finset ℝ²) := ((T ∪ Z) \ C).filter fun z => c (insert z C) = r
  have six (r : ℝ) : (F.biUnion (hit r)).card ≤ 6 := by
    refine card_biUnion_le.trans ?_
    have hs := sum_le_card_nsmul F (fun C => (hit r C).card) 2
      (fun C hC => bound C (sub C hC) (mem_powersetCard.mp hC).2 r)
    rw [hf, smul_eq_mul] at hs
    exact hs
  let bad (B : Finset ℝ²) := (F.biUnion (hit (c (insert u B)))).erase u
  have five (B : Finset ℝ²) (hb : B ∈ F) : (bad B).card ≤ 5 := by
    have mem : u ∈ F.biUnion (hit (c (insert u B))) :=
      mem_biUnion.mpr ⟨B, hb, mem_filter.mpr ⟨ext B hb u hu, rfl⟩⟩
    unfold bad
    rw [card_erase_of_mem mem]
    exact Nat.sub_le_sub_right (six _) 1
  have small : (F.biUnion bad).card < (Z.erase u).card := by
    apply lt_of_le_of_lt card_biUnion_le
    have hs := sum_le_card_nsmul F (fun B => (bad B).card) 5 five
    rw [hf, smul_eq_mul] at hs
    rw [card_erase_of_mem hu, hz]
    exact lt_of_le_of_lt hs (by decide)
  obtain ⟨v, hv, free⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨hne, hvZ⟩ := mem_erase.mp hv
  refine ⟨v, hvZ, hne, ?_⟩
  intro B hB C hC r hr hs
  apply free
  refine mem_biUnion.mpr ⟨B, hB, mem_erase.mpr ⟨hne, mem_biUnion.mpr ⟨C, hC, ?_⟩⟩⟩
  exact mem_filter.mpr ⟨ext C hC v hvZ, (color C hC v hvZ r hs).trans (color B hB u hu r hr).symm⟩

/-- A point outside a saturated equal-radius block spoils at most two faces. -/
def H1 : Prop :=
  ∀ (K : Finset ℝ²), K.card = 4 → ∀ u : ℝ², u ∉ K →
    InGeneralPosition (↑(insert u K) : Set ℝ²) → ∀ r : ℝ,
    (∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r) →
    (∀ B ⊆ K, B.card = 2 → ¬ OnCircleOfRadius (insert u B) r) →
    2 ≤ ((K.powersetCard 3).filter fun T => HasDistinctCircumradii (insert u T)).card

/-- The extension question. For each u there is a second clean extension
v whose three radii over the base avoid all three of u's radii. -/
def H2 : Prop :=
  ∀ T Z : Finset ℝ², T.card = 3 → Z.card = 17 → Disjoint T Z →
    InGeneralPosition (↑(T ∪ Z) : Set ℝ²) →
    (∀ u ∈ Z, HasDistinctCircumradii (insert u T)) →
    (∀ u ∈ Z, ∃ v ∈ Z, v ≠ u ∧
      ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ r : ℝ,
        OnCircleOfRadius (insert u B) r → ¬ OnCircleOfRadius (insert v C) r) →
    ∃ Y ⊆ T ∪ Z, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1.H1 := by
  intro localFace finish X hx gp _a _ha r _fan K sub _haK hk same sat _M _sub _size _pairs _away
  have hd : (X \ K).card = 33 := by rw [card_sdiff_of_subset sub, hx, hk]
  have two (u : ℝ²) (hu : u ∈ X \ K) :
      2 ≤ ((K.powersetCard 3).filter fun T => HasDistinctCircumradii (insert u T)).card := by
    obtain ⟨huX, huK⟩ := mem_sdiff.mp hu
    exact localFace K hk u huK (restrict_gp (insert_subset huX sub) gp)
      r same (fun B hB h2 => sat B hB h2 u hu)
  obtain ⟨T, hT, Z, hZ, hz, clean⟩ := many_extensions hk hd two
  obtain ⟨htK, ht⟩ := mem_powersetCard.mp hT
  have disj : Disjoint T Z :=
    disjoint_left.mpr fun _ ht' hz' => (mem_sdiff.mp (hZ hz')).2 (htK ht')
  have sub' : T ∪ Z ⊆ X := union_subset (htK.trans sub) (hZ.trans sdiff_subset)
  have gp' := restrict_gp sub' gp
  obtain ⟨Y, hY, size, rainbow⟩ :=
    finish T Z ht hz disj gp' clean (partner ht hz disj gp')
  exact ⟨Y, hY.trans sub', size, rainbow⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1
