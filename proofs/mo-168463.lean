import OMAStatements.S_mo_168463

open Set Cardinal OMA.S_mo_168463

universe u

section

variable {B : Type u} [CompleteBooleanAlgebra B]

private def Splits (b q : B) : Prop :=
  q ⊓ b ≠ ⊥ ∧ q ⊓ bᶜ ≠ ⊥

-- The residual family is countable. Its restriction to the current cone
-- cannot be dense there, so a new piece can leave every residual positive.
private theorem pickPiece {f : ℕ → B}
    (hsmall : ∀ p : B, p ≠ ⊥ → ∀ D : Set B, D.Countable → ¬ DenseBelow p D)
    {used : B} (hrest : ∀ j, f j \ used ≠ ⊥) (i : ℕ) :
    ∃ a : B, a ≠ ⊥ ∧ a ≤ f i \ used ∧ ∀ j, f j \ (used ⊔ a) ≠ ⊥ := by
  classical
  let p := f i \ used
  let D : Set B := range (fun j => f j \ used) ∩ {d | d ≠ ⊥ ∧ d ≤ p}
  have hD : D.Countable := (countable_range _).mono inter_subset_left
  have hcone : ∀ d ∈ D, d ≠ ⊥ ∧ d ≤ p := fun _ hd => hd.2
  have h := hsmall p (hrest i) D hD
  have hfail : ¬ (∀ q ≤ p, q ≠ ⊥ → ∃ d ∈ D, d ≤ q) := fun h' => h ⟨hcone, h'⟩
  push Not at hfail
  obtain ⟨a, hap, ha, havoid⟩ := hfail
  refine ⟨a, ha, hap, fun j => ?_⟩
  rw [← sdiff_sdiff_left, ne_eq, sdiff_eq_bot_iff]
  intro hle
  exact havoid _ ⟨mem_range_self j, hrest j, hle.trans hap⟩ hle

private theorem splitSequence (f : ℕ → B) (hf : ∀ i, f i ≠ ⊥)
    (hsmall : ∀ p : B, p ≠ ⊥ → ∀ D : Set B, D.Countable → ¬ DenseBelow p D) :
    ∃ b : B, ∀ i, Splits b (f i) := by
  classical
  let S := {uv : B × B // Disjoint uv.1 uv.2 ∧ ∀ j, f j \ (uv.1 ⊔ uv.2) ≠ ⊥}
  have extend (i : ℕ) (s : S) : ∃ t : S,
      s.val.1 ≤ t.val.1 ∧ s.val.2 ≤ t.val.2 ∧ f i ⊓ t.val.1 ≠ ⊥ ∧ f i ⊓ t.val.2 ≠ ⊥ := by
    obtain ⟨⟨x, y⟩, hxy, hrest⟩ := s
    obtain ⟨a, ha, ale, hresta⟩ := pickPiece hsmall hrest i
    obtain ⟨b, hb, ble, hrestb⟩ := pickPiece hsmall hresta i
    have da : Disjoint a (x ⊔ y) := disjoint_sdiff_self_left.mono_left ale
    have db : Disjoint b ((x ⊔ y) ⊔ a) := disjoint_sdiff_self_left.mono_left ble
    have hdis : Disjoint (x ⊔ a) (y ⊔ b) :=
      (hxy.sup_right (db.mono_right (le_sup_left.trans le_sup_left)).symm).sup_left
        ((da.mono_right le_sup_right).sup_right (db.mono_right le_sup_right).symm)
    refine ⟨⟨(x ⊔ a, y ⊔ b), hdis, fun j => ?_⟩, le_sup_left, le_sup_left, ?_, ?_⟩
    · simpa only [sup_assoc, sup_left_comm, sup_comm] using hrestb j
    · exact ne_bot_of_le_ne_bot ha (le_inf (ale.trans sdiff_le) le_sup_right)
    · exact ne_bot_of_le_ne_bot hb (le_inf (ble.trans sdiff_le) le_sup_right)
  let s : ℕ → S := Nat.rec ⟨(⊥, ⊥), disjoint_bot_left, by simpa using hf⟩
    (fun i t => (extend i t).choose)
  have hs (i : ℕ) := (extend i (s i)).choose_spec
  have hx : Monotone (fun i => (s i).val.1) := monotone_nat_of_le_succ (fun i => (hs i).1)
  have hy : Monotone (fun i => (s i).val.2) := monotone_nat_of_le_succ (fun i => (hs i).2.1)
  let x : B := ⨆ i, (s i).val.1
  -- Any two finite stages are both included in the later stage.
  have hdis (i : ℕ) : Disjoint x (s i).val.2 := by
    rw [disjoint_iff, iSup_inf_eq, iSup_eq_bot]
    intro j
    exact disjoint_iff.mp
      ((s (max j i)).property.1.mono (hx (le_max_left _ _)) (hy (le_max_right _ _)))
  refine ⟨x, fun i => ⟨?_, ?_⟩⟩
  · exact ne_bot_of_le_ne_bot (hs i).2.2.1
      (inf_le_inf_left _ (le_iSup (fun j => (s j).val.1) (i + 1)))
  · exact ne_bot_of_le_ne_bot (hs i).2.2.2
      (inf_le_inf_left _ (le_compl_iff_disjoint_left.mpr (hdis (i + 1))))

private theorem splitCountable {D : Set B} (hD : D.Countable)
    (hpositive : ∀ d ∈ D, d ≠ ⊥)
    (hsmall : ∀ p : B, p ≠ ⊥ → ∀ D : Set B, D.Countable → ¬ DenseBelow p D) :
    ∃ b : B, ∀ d ∈ D, Splits b d := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · exact ⟨⊥, by simp⟩
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hDne
  obtain ⟨b, hb⟩ := splitSequence f (fun i => hpositive _ (mem_range_self i)) hsmall
  refine ⟨b, ?_⟩
  rintro d ⟨i, rfl⟩
  exact hb i

private theorem join_eq_top_of_compatible {ι : Type*} (g : ι → B)
    (hg : ∀ p : B, p ≠ ⊥ → ∃ i, p ⊓ g i ≠ ⊥) :
    (⨆ i, g i) = ⊤ := by
  classical
  let z := ⨆ i, g i
  change z = ⊤
  by_contra h
  have hc : zᶜ ≠ ⊥ := by simpa using h
  obtain ⟨i, hi⟩ := hg zᶜ hc
  have hd : Disjoint zᶜ (g i) := disjoint_compl_left.mono_right (le_iSup g i)
  exact hi (disjoint_iff.mp hd)

end

theorem OMA.solution : type_of% @OMA.S_mo_168463.main := by
  classical
  intro B _ _ hdensity
  have hsmall (p : B) (hp : p ≠ ⊥) (D : Set B) (hc : D.Countable) :
      ¬ DenseBelow p D := by
    intro hD
    have hle : ℵ₁ ≤ Cardinal.mk D := (hdensity p hp).2 ⟨D, hD, rfl⟩
    exact (not_lt_of_ge hle) (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr hc))
  obtain ⟨D, hD, hcardD⟩ := (hdensity ⊤ top_ne_bot).1
  have hcard : Cardinal.mk OmegaOne = Cardinal.mk D := by rw [hcardD]; simp [OmegaOne]
  let e : OmegaOne ≃ D := Classical.choice (Cardinal.eq.mp hcard)
  let f : OmegaOne → B := fun i => (e i).val
  have hsplit (j : OmegaOne) : ∃ t : B, ∀ i ≤ j, Splits t (f i) := by
    have hinit : (Iio j).Countable := le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt j (by simp [OmegaOne])
      simpa [OmegaOne] using h))
    have hIic : (Iic j).Countable := by
      rw [← Iio_union_right]
      exact hinit.union (countable_singleton j)
    obtain ⟨t, ht⟩ := splitCountable (hIic.image f)
      (by rintro _ ⟨i, _, rfl⟩; exact (hD.1 _ (e i).property).1) hsmall
    exact ⟨t, fun i hi => ht _ ⟨i, hi, rfl⟩⟩
  choose b hb using hsplit
  have hcofinal (X : Set OmegaOne) (hX : IsCofinal X) :
      (⨆ j : X, b j) = ⊤ ∧ (⨆ j : X, (b j)ᶜ) = ⊤ := by
    have hboth (p : B) (hp : p ≠ ⊥) : ∃ j : X, Splits (b j) p := by
      obtain ⟨d, hd, hdp⟩ := hD.2 p le_top hp
      let i := e.symm ⟨d, hd⟩
      obtain ⟨j, hj, hij⟩ := hX i
      have hfi : f i = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, hd⟩)
      have hs := hb j i hij
      rw [hfi] at hs
      exact ⟨⟨j, hj⟩, ne_bot_of_le_ne_bot hs.1 (inf_le_inf_right _ hdp),
        ne_bot_of_le_ne_bot hs.2 (inf_le_inf_right _ hdp)⟩
    exact ⟨join_eq_top_of_compatible _ (fun p hp => (hboth p hp).imp (fun _ h => h.1)),
      join_eq_top_of_compatible _ (fun p hp => (hboth p hp).imp (fun _ h => h.2))⟩
  refine ⟨b, fun β => (hcofinal (Ioi β) ?_).1, hcofinal⟩
  have : NoMaxOrder (type_of% β) := Cardinal.noMaxOrder (by simp)
  intro i
  obtain ⟨j, hj⟩ := exists_gt (max i β)
  exact ⟨j, (le_max_right _ _).trans_lt hj, (le_max_left _ _).trans hj.le⟩
