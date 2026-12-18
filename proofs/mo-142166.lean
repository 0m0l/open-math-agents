import OMAStatements.S_mo_142166

open OMA.S_mo_142166
open scoped BigOperators

namespace OMA.P_mo_142166

private theorem closureGorenstein {n m : ℕ} (P : RootData n m) (b : P.Base) :
    ClosureGorenstein P b := by
  let s : WeightSpace n × WeightSpace n := (∑ i : b.support, P.root i, 0)
  have hs : InClosureMonoid P b s := by
    constructor
    · intro i
      exact ⟨0, by simp [s]⟩
    · intro w
      exact ⟨fun _ => 1, fun _ => by norm_num, by simp [s]⟩
  have addRootSum (c : b.support → ℤ) :
      (∑ i : b.support, (c i + 1) • P.root i) =
        (∑ i : b.support, c i • P.root i) + s.1 := by
    simp only [s, add_zsmul, one_zsmul, Finset.sum_add_distrib]
  refine ⟨s, hs, fun p => ?_⟩
  have second : (p - s).2 = p.2 := by
    change p.2 - 0 = p.2
    simp
  have shift (w : P.weylGroup) :
      (p - s).1 - RootPairing.Equiv.weightHom P w.val (p - s).2 =
        (p.1 - RootPairing.Equiv.weightHom P w.val p.2) - s.1 := by
    rw [second]
    change (p.1 - s.1) - _ = _
    abel
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨by simpa only [second] using hp, fun w => ?_⟩
    obtain ⟨c, hc, hsum⟩ := h w
    refine ⟨fun i => c i - 1, fun i => ?_, ?_⟩
    · change 0 ≤ c i - 1
      have := hc i
      omega
    rw [shift, hsum]
    have eq := addRootSum (fun i => c i - 1)
    rw [sub_eq_iff_eq_add]
    simpa only [sub_add_cancel] using eq
  · rintro ⟨hp, h⟩
    refine ⟨by simpa only [second] using hp, fun w => ?_⟩
    obtain ⟨c, hc, hsum⟩ := h w
    refine ⟨fun i => c i + 1, fun i => ?_, ?_⟩
    · change 0 < c i + 1
      have := hc i
      omega
    rw [addRootSum]
    rw [shift, sub_eq_iff_eq_add] at hsum
    exact hsum

private theorem degree_character (a : ExponentA2) :
    (a.degree : ℤ) = characterA2 a 0 + characterA2 a 1 := by
  simp only [characterA2, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, Nat.cast_sum,
    Finset.sum_apply, nsmul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : generatorsA2 i 0 + generatorsA2 i 1 = 1 := by
    fin_cases i <;> decide
  change (a i : ℤ) = (a i : ℤ) * generatorsA2 i 0 + (a i : ℤ) * generatorsA2 i 1
  rw [← mul_add, hi, mul_one]

private theorem degree_eq {a b : ExponentA2} (h : characterA2 a = characterA2 b) :
    a.degree = b.degree := by
  exact_mod_cast (degree_character a).trans (h.symm ▸ (degree_character b).symm)

private theorem eq_of_degree_le_one {a b : ExponentA2}
    (h : characterA2 a = characterA2 b) (hd : a.degree ≤ 1) : a = b := by
  have hb := degree_eq h
  by_cases hzero : a.degree = 0
  · have hz : b.degree = 0 := hb.symm.trans hzero
    exact ((Finsupp.degree_eq_zero_iff a).mp hzero).trans
      ((Finsupp.degree_eq_zero_iff b).mp hz).symm
  have ha : a.degree = 1 := by omega
  have hb' : b.degree = 1 := by omega
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff a).mp ha
  obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff b).mp hb'
  have hinj : Function.Injective generatorsA2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | rfl | exact False.elim ((by decide : _ ≠ _) hij))
  simp only [characterA2, Finsupp.weight_single, one_smul] at h
  rw [hinj h]

private theorem fiber_fixed_without_relation (r : Fin 4 → ExponentA2 × ExponentA2)
    (hr : ∀ i, characterA2 (r i).1 = characterA2 (r i).2)
    (d : Fin 4 → ℤ) (hd : d 0 + d 1 = 2)
    (hnone : ∀ i, characterA2 (r i).1 ≠ d)
    {a b : ExponentA2} (h : Relation.EqvGen (RelationStepA2 r) a b) :
    characterA2 a = characterA2 b ∧ (characterA2 a = d → a = b) := by
  induction h with
  | rel a b h =>
    obtain ⟨i, c, rfl, rfl⟩ := h
    refine ⟨by simp only [map_add, hr i], fun h => ?_⟩
    by_cases hc : c = 0
    · exact (hnone i (by simpa [hc] using h)).elim
    have hpos : 0 < c.degree := Nat.pos_of_ne_zero
      (fun hz => hc ((Finsupp.degree_eq_zero_iff c).mp hz))
    have hdegree := degree_character ((r i).1 + c)
    rw [h, hd, map_add] at hdegree
    have hsmall : (r i).1.degree ≤ 1 := by omega
    rw [eq_of_degree_le_one (hr i) hsmall]
  | refl a => exact ⟨rfl, fun _ => rfl⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.trans h)).symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun h => (ih₁.2 h).trans (ih₂.2 (ih₁.1.symm.trans h))⟩

private def leftIndices : Fin 5 → Fin 8 × Fin 8 :=
  ![(1, 2), (0, 2), (0, 1), (4, 5), (3, 5)]

private def rightIndices : Fin 5 → Fin 8 × Fin 8 :=
  ![(6, 3), (6, 4), (6, 5), (7, 0), (7, 1)]

private noncomputable def pairExponent (p : Fin 8 × Fin 8) : ExponentA2 :=
  Finsupp.single p.1 1 + Finsupp.single p.2 1

private def pairCharacter (p : Fin 8 × Fin 8) : Fin 4 → ℤ :=
  generatorsA2 p.1 + generatorsA2 p.2

private theorem pair_character (p : Fin 8 × Fin 8) :
    characterA2 (pairExponent p) = pairCharacter p := by
  simp [pairExponent, pairCharacter, characterA2, Finsupp.weight_single]

private theorem pair_same_character (i : Fin 5) :
    characterA2 (pairExponent (leftIndices i)) = characterA2 (pairExponent (rightIndices i)) := by
  rw [pair_character, pair_character]
  fin_cases i <;> decide

private theorem pair_degree (i : Fin 5) :
    pairCharacter (leftIndices i) 0 + pairCharacter (leftIndices i) 1 = 2 := by
  fin_cases i <;> decide

private theorem pair_distinct (i : Fin 5) :
    pairExponent (leftIndices i) ≠ pairExponent (rightIndices i) := by
  intro h
  have h' := congrArg (fun a : ExponentA2 => a (leftIndices i).1) h
  fin_cases i <;> simp [pairExponent, leftIndices, rightIndices] at h'

private theorem pair_distinct_characters :
    Function.Injective (fun i => pairCharacter (leftIndices i)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> (first | rfl | exact False.elim ((by decide : _ ≠ _) h))

private theorem notCompleteIntersectionA2 : ¬ ClosureA2CompleteIntersection := by
  rintro ⟨r, hr, connected⟩
  have hasRelation (i : Fin 5) : ∃ j : Fin 4, characterA2 (r j).1 =
      pairCharacter (leftIndices i) := by
    by_contra! hnone
    have h := connected _ _ (pair_same_character i)
    have fixed := fiber_fixed_without_relation r hr _ (pair_degree i) hnone h
    exact pair_distinct i (fixed.2 (pair_character (leftIndices i)))
  let f : Fin 5 → Fin 4 := fun i => Classical.choose (hasRelation i)
  have hf (i : Fin 5) : characterA2 (r (f i)).1 = pairCharacter (leftIndices i) :=
    Classical.choose_spec (hasRelation i)
  have hinj : Function.Injective f := by
    intro i j h
    apply pair_distinct_characters
    change pairCharacter (leftIndices i) = pairCharacter (leftIndices j)
    rw [← hf i, ← hf j, h]
  simpa using Fintype.card_le_of_injective f hinj

end OMA.P_mo_142166

theorem OMA.solution : type_of% @OMA.S_mo_142166.main :=
  ⟨fun P b _ _ _ => OMA.P_mo_142166.closureGorenstein P b,
    OMA.P_mo_142166.notCompleteIntersectionA2⟩
