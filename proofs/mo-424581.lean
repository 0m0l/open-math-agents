-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_424581

namespace MO424581

abbrev BetaN : Type := Ultrafilter ℕ
abbrev Cantor : Type := ℕ → ZMod 2
abbrev SpaceY : Type := BetaN ⊕ Cantor

section Half1

open MeasureTheory Set Filter Topology Function OMA.S_mo_424581
open scoped ENNReal



/-! ### Part 1: Fichtenholz-Kantorovich independent family and cardinality of βℕ -/

abbrev FKIndex : Type := Finset ℕ × Finset (Finset ℕ)

private def fkSet (A : Set ℕ) : Set FKIndex :=
  { p | ∃ T ∈ p.2, ∀ n, n ∈ T ↔ n ∈ p.1 ∧ n ∈ A }

private lemma fk_finite_inter_nonempty (f : Set ℕ → Bool) (s : Finset (Set ℕ)) :
    (⋂ A ∈ s, if f A = true then fkSet A else (fkSet A)ᶜ).Nonempty := by
  classical
  let sT := s.filter (fun A => f A = true)
  let sF := s.filter (fun A => f A = false)
  have hsep : ∀ p : Set ℕ × Set ℕ, p ∈ sT ×ˢ sF → ∃ n : ℕ, (n ∈ p.1) ↔ ¬ (n ∈ p.2) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, sT, sF] at hp
    have hne : p.1 ≠ p.2 := by
      intro h
      rw [h] at hp
      rw [hp.1.2] at hp
      exact Bool.noConfusion hp.2.2
    by_contra hall
    push Not at hall
    apply hne
    ext n
    rcases hall n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  let F : Finset ℕ := (sT ×ˢ sF).attach.image (fun p => Classical.choose (hsep p.1 p.2))
  let S : Finset (Finset ℕ) := sT.image (fun A => F.filter (fun n => n ∈ A))
  refine ⟨(F, S), ?_⟩
  simp only [mem_iInter]
  intro A hA
  cases hfA : f A
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_compl_iff, fkSet, mem_ofPred_eq, not_exists,
      not_and]
    intro T hTS hT
    simp only [S, Finset.mem_image] at hTS
    obtain ⟨B, hBT, rfl⟩ := hTS
    have hAF : A ∈ sF := Finset.mem_filter.mpr ⟨hA, hfA⟩
    have hmem : (B, A) ∈ sT ×ˢ sF := Finset.mem_product.mpr ⟨hBT, hAF⟩
    let n := Classical.choose (hsep (B, A) hmem)
    have hn_spec : (n ∈ B) ↔ ¬ (n ∈ A) := Classical.choose_spec (hsep (B, A) hmem)
    have hnF : n ∈ F := Finset.mem_image.mpr ⟨⟨(B, A), hmem⟩, Finset.mem_attach _ _, rfl⟩
    have hiff := hT n
    simp only [Finset.mem_filter, hnF, true_and] at hiff
    tauto
  · simp only [↓reduceIte, fkSet, mem_ofPred_eq]
    refine ⟨F.filter (fun n => n ∈ A), ?_, fun n => by simp⟩
    exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hfA⟩, rfl⟩

private lemma exists_inj_bool_betaN : Nonempty ((Set ℕ → Bool) ↪ BetaN) := by
  classical
  have hinf : Infinite FKIndex := by
    refine Infinite.of_injective (fun n : ℕ => ({n}, ∅)) ?_
    intro a b h
    have : ({a} : Finset ℕ) = {b} := congrArg Prod.fst h
    exact Finset.singleton_injective this
  let eIdx : FKIndex ≃ ℕ := @Denumerable.eqv FKIndex (Denumerable.ofEncodableOfInfinite FKIndex)
  let fam (f : Set ℕ → Bool) : Set (Set FKIndex) :=
    Set.range (fun A : Set ℕ => if f A = true then fkSet A else (fkSet A)ᶜ)
  have hnebot : ∀ f : Set ℕ → Bool, (Filter.generate (fam f)).NeBot := by
    intro f
    rw [Filter.generate_neBot_iff]
    intro t hsub ht
    have hA : ∀ u ∈ t, ∃ A : Set ℕ, (if f A = true then fkSet A else (fkSet A)ᶜ) = u :=
      fun u hu => hsub hu
    let s : Finset (Set ℕ) :=
      ht.toFinset.attach.image (fun u => Classical.choose (hA u.1 (ht.mem_toFinset.mp u.2)))
    obtain ⟨x, hx⟩ := fk_finite_inter_nonempty f s
    refine ⟨x, ?_⟩
    simp only [mem_sInter]
    intro u hu
    have hu' : u ∈ ht.toFinset := ht.mem_toFinset.mpr hu
    let A := Classical.choose (hA u hu)
    have hAspec : (if f A = true then fkSet A else (fkSet A)ᶜ) = u :=
      Classical.choose_spec (hA u hu)
    have hAs : A ∈ s := Finset.mem_image.mpr ⟨⟨u, hu'⟩, Finset.mem_attach _ _, rfl⟩
    have hxA := mem_iInter₂.mp hx A hAs
    rwa [hAspec] at hxA
  let g : (Set ℕ → Bool) → Ultrafilter FKIndex := fun f =>
    Classical.choose (Ultrafilter.exists_le (Filter.generate (fam f)))
  have hg_le : ∀ f, (g f : Filter FKIndex) ≤ Filter.generate (fam f) := fun f =>
    letI := hnebot f
    Classical.choose_spec (Ultrafilter.exists_le (Filter.generate (fam f)))
  have hg_inj : Function.Injective g := by
    intro f₁ f₂ hEq
    funext A
    have h1 : (if f₁ A = true then fkSet A else (fkSet A)ᶜ) ∈ g f₁ :=
      hg_le f₁ (Filter.mem_generate_of_mem ⟨A, rfl⟩)
    have h2 : (if f₂ A = true then fkSet A else (fkSet A)ᶜ) ∈ g f₂ :=
      hg_le f₂ (Filter.mem_generate_of_mem ⟨A, rfl⟩)
    rw [hEq] at h1
    cases hf1 : f₁ A <;> cases hf2 : f₂ A
    · rfl
    · simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact absurd h1 (Ultrafilter.compl_notMem_iff.mpr h2)
    · simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact absurd h2 (Ultrafilter.compl_notMem_iff.mpr h1)
    · rfl
  have hmap_inj : Function.Injective (fun u : Ultrafilter FKIndex => u.map eIdx) := by
    intro u v huv
    have h := congrArg (fun w : BetaN => w.map eIdx.symm) huv
    simpa [Ultrafilter.map_map] using h
  exact ⟨⟨fun f => (g f).map eIdx, hmap_inj.comp hg_inj⟩⟩

private lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma no_inj_betaN_cantor : ¬ Nonempty (BetaN ↪ Cantor) := by
  classical
  rintro ⟨j⟩
  obtain ⟨i⟩ := exists_inj_bool_betaN
  let eCS : Cantor ≃ Set ℕ :=
    { toFun := fun x => { n | x n = 1 }
      invFun := fun s n => if n ∈ s then 1 else 0
      left_inv := fun x => by
        funext n
        rcases zmod2_eq_zero_or_one (x n) with h0 | h1
        · simp [h0]
        · simp [h1]
      right_inv := fun s => by
        ext n
        by_cases hn : n ∈ s <;> simp [hn] }
  let k : (Set ℕ → Bool) ↪ Set ℕ := (i.trans j).trans eCS.toEmbedding
  let diag : Set ℕ → Bool := fun s =>
    if h : ∃ f, k f = s then !(Classical.choose h s) else false
  let s := k diag
  have h1 : ∃ f, k f = s := ⟨diag, rfl⟩
  have h2 : Classical.choose h1 = diag := k.injective (Classical.choose_spec h1)
  have h3 : diag s = !(diag s) := by
    change (if h : ∃ f, k f = s then !(Classical.choose h s) else false) = !(diag s)
    rw [dif_pos h1, h2]
  cases h : diag s <;> simp [h] at h3

/-! ### Part 2: Every infinite closed subset of βℕ contains a copy of βℕ -/

private structure SepState (K : Set BetaN) where
  rem : Set BetaN
  avail : Set ℕ
  hsub : rem ⊆ K
  hinf : rem.Infinite
  hmem : ∀ u ∈ rem, avail ∈ u

private structure SepResult {K : Set BetaN} (st : SepState K) where
  pt : BetaN
  piece : Set ℕ
  next : SepState K
  hpt_mem : pt ∈ st.rem
  hpiece_mem : piece ∈ pt
  hpiece_sub : piece ⊆ st.avail
  hnext_avail : next.avail ⊆ st.avail
  hdisj : Disjoint piece next.avail

private noncomputable def sepStep {K : Set BetaN} (st : SepState K) : SepResult st := by
  classical
  have hnt : st.rem.Nontrivial := st.hinf.nontrivial
  let a := Classical.choose hnt
  have ha : a ∈ st.rem := (Classical.choose_spec hnt).1
  let b := Classical.choose (Classical.choose_spec hnt).2
  have hb_spec := Classical.choose_spec (Classical.choose_spec hnt).2
  have hb : b ∈ st.rem := hb_spec.1
  have hab : a ≠ b := hb_spec.2
  have hex : ∃ S : Set ℕ, S ∈ a ∧ Sᶜ ∈ b := by
    by_contra h
    push Not at h
    apply hab
    ext S
    constructor
    · intro hSa
      by_contra hSb
      exact h S hSa (Ultrafilter.compl_mem_iff_notMem.mpr hSb)
    · intro hSb
      by_contra hSa
      have hSca : Sᶜ ∈ a := Ultrafilter.compl_mem_iff_notMem.mpr hSa
      have hScb : Sᶜᶜ ∈ b := by simpa using hSb
      exact h Sᶜ hSca hScb
  let S := Classical.choose hex
  have hSa : S ∈ a := (Classical.choose_spec hex).1
  have hSb : Sᶜ ∈ b := (Classical.choose_spec hex).2
  let rem1 := { u ∈ st.rem | S ∈ u }
  let rem2 := { u ∈ st.rem | Sᶜ ∈ u }
  have hunion : st.rem ⊆ rem1 ∪ rem2 := by
    intro u hu
    by_cases hSu : S ∈ u
    · exact Or.inl ⟨hu, hSu⟩
    · exact Or.inr ⟨hu, Ultrafilter.compl_mem_iff_notMem.mpr hSu⟩
  have hinf_or : rem1.Infinite ∨ rem2.Infinite := by
    by_contra h
    push Not at h
    exact st.hinf ((h.1.union h.2).subset hunion)
  exact if h1 : rem1.Infinite then
    { pt := b
      piece := Sᶜ ∩ st.avail
      next := ⟨rem1, S ∩ st.avail, fun _ hu => st.hsub hu.1, h1,
        fun u hu => Filter.inter_mem hu.2 (st.hmem u hu.1)⟩
      hpt_mem := hb
      hpiece_mem := Filter.inter_mem hSb (st.hmem b hb)
      hpiece_sub := inter_subset_right
      hnext_avail := inter_subset_right
      hdisj := disjoint_compl_left.mono inter_subset_left inter_subset_left }
  else
    have h2 : rem2.Infinite := hinf_or.resolve_left h1
    { pt := a
      piece := S ∩ st.avail
      next := ⟨rem2, Sᶜ ∩ st.avail, fun _ hu => st.hsub hu.1, h2,
        fun u hu => Filter.inter_mem hu.2 (st.hmem u hu.1)⟩
      hpt_mem := ha
      hpiece_mem := Filter.inter_mem hSa (st.hmem a ha)
      hpiece_sub := inter_subset_right
      hnext_avail := inter_subset_right
      hdisj := disjoint_compl_right.mono inter_subset_left inter_subset_left }

private lemma betaN_embeds_in_infinite_closed {K : Set BetaN} (hKc : IsClosed K)
    (hKinf : K.Infinite) : Nonempty (BetaN ↪ K) := by
  classical
  let init : SepState K := ⟨K, univ, Subset.rfl, hKinf, fun _ _ => Filter.univ_mem⟩
  let states : ℕ → SepState K := Nat.rec init (fun _ st => (sepStep st).next)
  let x : ℕ → BetaN := fun n => (sepStep (states n)).pt
  let A : ℕ → Set ℕ := fun n => (sepStep (states n)).piece
  have hxK : ∀ n, x n ∈ K := fun n => (states n).hsub (sepStep (states n)).hpt_mem
  have hAx : ∀ n, A n ∈ x n := fun n => (sepStep (states n)).hpiece_mem
  have havail_anti : ∀ m n, m ≤ n → (states n).avail ⊆ (states m).avail := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ((sepStep _).hnext_avail).trans ih
  have hA_disj : Pairwise (Disjoint on A) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    have h1 : Disjoint (A m) (states (m + 1)).avail := (sepStep (states m)).hdisj
    have h2 : A n ⊆ (states n).avail := (sepStep (states n)).hpiece_sub
    have h3 : (states n).avail ⊆ (states (m + 1)).avail := havail_anti (m + 1) n hlt
    exact h1.mono_right (h2.trans h3)
  let Φ : BetaN → BetaN := fun F => F.bind x
  have hΦ_mem : ∀ F : BetaN, Φ F ∈ K := by
    intro F
    have hconv : ((F.map x : Ultrafilter BetaN) : Filter BetaN) ≤ 𝓝 (Φ F) :=
      ultrafilter_converges_iff.mpr rfl
    have hKmem : K ∈ (F.map x : Filter BetaN) := by
      rw [Ultrafilter.coe_map, Filter.mem_map]
      exact Filter.mem_of_superset Filter.univ_mem (fun n _ => hxK n)
    exact hKc.mem_of_tendsto hconv (Filter.eventually_iff.mpr hKmem)
  have hΦ_inj : Function.Injective Φ := by
    intro F G hFG
    ext I
    let B : Set ℕ := ⋃ n ∈ I, A n
    have hpre : { n | B ∈ x n } = I := by
      ext n
      simp only [mem_ofPred_eq]
      constructor
      · intro hBn
        by_contra hnI
        have hdisj : Disjoint (A n) B := by
          rw [Set.disjoint_iUnion₂_right]
          intro m hm
          exact hA_disj (fun h => hnI (h ▸ hm))
        have hcomp : Bᶜ ∈ x n := Filter.mem_of_superset (hAx n) hdisj.subset_compl_right
        exact Ultrafilter.compl_notMem_iff.mpr hBn hcomp
      · intro hnI
        exact Filter.mem_of_superset (hAx n) (subset_biUnion_of_mem hnI)
    have hmemF : B ∈ Φ F ↔ I ∈ F := by
      change { n | B ∈ x n } ∈ F ↔ I ∈ F
      rw [hpre]
    have hmemG : B ∈ Φ G ↔ I ∈ G := by
      change { n | B ∈ x n } ∈ G ↔ I ∈ G
      rw [hpre]
    rw [← hmemF, ← hmemG, hFG]
  exact ⟨⟨fun F => ⟨Φ F, hΦ_mem F⟩, fun F G h => hΦ_inj (congrArg Subtype.val h)⟩⟩

private lemma finite_of_isCompact_of_embed_cantor {K : Set BetaN} (hKc : IsCompact K)
    (hEmb : Nonempty (K ↪ Cantor)) : K.Finite := by
  by_contra hinf
  obtain ⟨e1⟩ := betaN_embeds_in_infinite_closed hKc.isClosed hinf
  obtain ⟨e2⟩ := hEmb
  exact no_inj_betaN_cantor ⟨e1.trans e2⟩

/-! ### Part 3: Every universally measurable subset of βℕ of size ≤ |Cantor| is universally null -/

private lemma every_subset_univMeasurable_of_embed_cantor
    [MeasurableSpace BetaN] [BorelSpace BetaN]
    {W : Set BetaN} (hW : IsUniversallyMeasurable W)
    (hEmb : Nonempty (W ↪ Cantor)) (S : Set BetaN) (hSW : S ⊆ W) :
    IsUniversallyMeasurable S := by
  intro μ hfin hreg
  have : IsFiniteMeasure μ := hfin
  have : μ.Regular := hreg
  let P : Set BetaN := { x | μ {x} ≠ 0 }
  have hP_count : P.Countable := by
    have hEq : P = ⋃ n : ℕ, { x : BetaN | ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ {x} } := by
      ext x
      simp only [P, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
        refine ⟨n, ?_⟩
        exact le_trans (ENNReal.inv_le_inv.mpr (by norm_cast; omega)) hn.le
      · rintro ⟨n, hn⟩ h0
        rw [h0, nonpos_iff_eq_zero] at hn
        exact ENNReal.inv_ne_zero.mpr (by simp) hn
    rw [hEq]
    refine Set.countable_iUnion (fun n => ?_)
    by_contra hinf
    have h_inf : ({ x : BetaN | ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ {x} }).Infinite :=
      Set.not_finite.mp (fun hf => hinf hf.countable)
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (measure_ne_top μ univ)
    obtain ⟨F, hFsub, hFcard⟩ := h_inf.exists_subset_card_eq ((n + 1) * M)
    have hsum_le : ∑ x ∈ F, μ {x} ≤ μ univ := by
      have hdisj : (F : Set BetaN).PairwiseDisjoint (fun x => ({x} : Set BetaN)) := by
        intro a _ b _ hab
        exact Set.disjoint_singleton.mpr hab
      have hbi : (⋃ x ∈ F, ({x} : Set BetaN)) = (F : Set BetaN) := by
        ext y; simp
      rw [← measure_biUnion_finset hdisj (fun x _ => measurableSet_singleton x), hbi]
      exact measure_mono (subset_univ _)
    have hle_sum : (M : ℝ≥0∞) ≤ ∑ x ∈ F, μ {x} := by
      calc (M : ℝ≥0∞) = ((n + 1 : ℝ≥0∞) * (M : ℝ≥0∞)) * ((n + 1 : ℝ≥0∞)⁻¹) := by
            rw [mul_comm (n + 1 : ℝ≥0∞) (M : ℝ≥0∞), mul_assoc,
              ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
        _ = (F.card : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹) := by
            rw [hFcard, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        _ = ∑ _x ∈ F, ((n + 1 : ℝ≥0∞)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ F, μ {x} := Finset.sum_le_sum (fun x hx => hFsub hx)
    exact not_lt_of_ge (hle_sum.trans hsum_le) hM
  have hP_meas : MeasurableSet P := hP_count.measurableSet
  have hW_nullmeas : NullMeasurableSet W μ := hW μ hfin hreg
  have hWP_nullmeas : NullMeasurableSet (W \ P) μ := hW_nullmeas.diff hP_meas.nullMeasurableSet
  obtain ⟨B₀, hB₀_meas, hB₀_ae⟩ := hWP_nullmeas
  have hdiff_null : μ (B₀ \ (W \ P)) = 0 := (ae_eq_set.mp hB₀_ae).2
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hdiff_null
  let B : Set BetaN := B₀ \ N
  have hB_meas : MeasurableSet B := hB₀_meas.diff hN_meas
  have hB_sub : B ⊆ W \ P := by
    intro x hx
    by_contra hnot
    exact hx.2 (hN_sub ⟨hx.1, hnot⟩)
  have hB_zero : μ B = 0 := by
    rw [hB_meas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ B)]
    refine le_antisymm (iSup_le fun K => iSup_le fun hKB => iSup_le fun hKc => ?_) zero_le
    have hKW : K ⊆ W := hKB.trans (hB_sub.trans sdiff_subset)
    obtain ⟨eW⟩ := hEmb
    have hKfin : K.Finite :=
      finite_of_isCompact_of_embed_cantor hKc
        ⟨⟨fun x => eW ⟨x.1, hKW x.2⟩,
          fun a b h => Subtype.ext (congrArg (Subtype.val : W → BetaN) (eW.injective h))⟩⟩
    have hKzero : ∀ x ∈ K, μ {x} = 0 := by
      intro x hx
      have hxnotP : x ∉ P := (hB_sub (hKB hx)).2
      simpa [P] using hxnotP
    rw [← Set.biUnion_of_singleton K]
    exact ((measure_biUnion_null_iff hKfin.countable).mpr hKzero).le
  have hWP_zero : μ (W \ P) = 0 := by
    have h1 : μ (W \ P) = μ B₀ := measure_congr hB₀_ae
    have h2 : μ B₀ ≤ μ B + μ N := by
      calc μ B₀ ≤ μ (B ∪ N) := measure_mono (fun x hx => by
              by_cases hxN : x ∈ N
              · exact Or.inr hxN
              · exact Or.inl ⟨hx, hxN⟩)
        _ ≤ μ B + μ N := measure_union_le _ _
    rw [h1]
    exact le_antisymm (h2.trans (by simp [hB_zero, hN_null])) zero_le
  have hS_eq : S = (S ∩ P) ∪ (S \ P) := (Set.inter_union_sdiff S P).symm
  rw [hS_eq]
  have hSP_meas : MeasurableSet (S ∩ P) := (hP_count.mono inter_subset_right).measurableSet
  have hSmP_null : μ (S \ P) = 0 := measure_mono_null (sdiff_subset_sdiff_left hSW) hWP_zero
  exact hSP_meas.nullMeasurableSet.union (NullMeasurableSet.of_null hSmP_null)

/-! ### Part 4: Vitali non-measurable set on Cantor space and non-existence of φ -/

private lemma exists_not_nullMeasurable_addHaar_cantor :
    ∃ V : Set Cantor, ¬ NullMeasurableSet V (Measure.addHaar : Measure Cantor) := by
  classical
  let H : AddSubgroup Cantor :=
    { carrier := { x | { n | x n ≠ 0 }.Finite }
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        refine (ha.union hb).subset (fun n hn => ?_)
        by_contra h
        simp only [mem_union, mem_ofPred_eq, not_or, not_ne_iff] at h
        exact hn (by simp [h.1, h.2])
      neg_mem' := by
        intro a ha
        refine ha.subset (fun n hn => ?_)
        intro h0
        exact hn (by simp [h0]) }
  have hH_count : Countable H := by
    let f : H → Finset ℕ := fun x => x.2.toFinset
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      funext n
      have hmem : n ∈ f x ↔ n ∈ f y := by rw [hxy]
      simp only [f, Set.Finite.mem_toFinset, mem_ofPred_eq] at hmem
      rcases zmod2_eq_zero_or_one (x.1 n) with hx0 | hx1 <;>
        rcases zmod2_eq_zero_or_one (y.1 n) with hy0 | hy1
      · rw [hx0, hy0]
      · exfalso; exact (hmem.mpr (by simp [hy1])) hx0
      · exfalso; exact (hmem.mp (by simp [hx1])) hy0
      · rw [hx1, hy1]
    exact Function.Injective.countable hf
  have hH_inf : Infinite H := by
    let g : ℕ → H := fun n =>
      ⟨Pi.single n (1 : ZMod 2), (Set.finite_singleton n).subset (fun m hm => by
        by_contra hmn
        exact hm (Pi.single_eq_of_ne hmn _))⟩
    refine Infinite.of_injective g (fun a b hab => ?_)
    have hval := congrFun (congrArg Subtype.val hab) a
    by_contra hne
    simp [g, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  let V : Set Cantor := Set.range (Quotient.out : Cantor ⧸ H → Cantor)
  refine ⟨V, fun hV => ?_⟩
  let μ : Measure Cantor := Measure.addHaar
  have hdisj : Pairwise (Disjoint on fun h : H => (fun x => h.1 + x) '' V) := by
    intro h₁ h₂ hne
    change Disjoint ((fun x => h₁.1 + x) '' V) ((fun x => h₂.1 + x) '' V)
    rw [Set.disjoint_left]
    rintro y ⟨x₁, ⟨q₁, rfl⟩, rfl⟩ ⟨x₂, ⟨q₂, rfl⟩, hEq⟩
    have hquot : q₁ = q₂ := by
      have h1 : (q₁.out : Cantor) - q₂.out ∈ H := by
        have hsub : q₁.out - q₂.out = h₂.1 - h₁.1 := by
          dsimp only at hEq
          rw [sub_eq_sub_iff_add_eq_add, add_comm q₁.out, ← hEq, add_comm]
        rw [hsub]
        exact H.sub_mem h₂.2 h₁.2
      have hmk : QuotientAddGroup.mk q₁.out = (QuotientAddGroup.mk q₂.out : Cantor ⧸ H) := by
        rw [QuotientAddGroup.eq]
        have : -q₁.out + q₂.out = -(q₁.out - q₂.out) := by abel
        rw [this]
        exact H.neg_mem h1
      simpa using hmk
    subst hquot
    apply hne
    apply Subtype.ext
    have := congrArg (fun z => z - q₁.out) hEq
    simpa using this.symm
  have hunion : (⋃ h : H, (fun x => h.1 + x) '' V) = univ := by
    ext x
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    let q : Cantor ⧸ H := QuotientAddGroup.mk x
    have hdiff : x - q.out ∈ H := by
      have hmk : QuotientAddGroup.mk q.out = (QuotientAddGroup.mk x : Cantor ⧸ H) := by
        simp [q]
      rw [QuotientAddGroup.eq] at hmk
      have : x - q.out = -q.out + x := by abel
      rw [this]
      exact hmk
    exact ⟨⟨x - q.out, hdiff⟩, q.out, ⟨q, rfl⟩, sub_add_cancel x q.out⟩
  have htrans_meas : ∀ h : H, NullMeasurableSet ((fun x => h.1 + x) '' V) μ := by
    intro h
    have hEq : (fun x => h.1 + x) '' V = (fun x => -h.1 + x) ⁻¹' V := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨-h.1 + y, hy, by abel⟩
    rw [hEq]
    exact hV.preimage (measurePreserving_add_left μ (-h.1)).quasiMeasurePreserving
  have htrans_val : ∀ h : H, μ ((fun x => h.1 + x) '' V) = μ V := by
    intro h
    have hEq : (fun x => h.1 + x) '' V = (fun x => -h.1 + x) ⁻¹' V := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨-h.1 + y, hy, by abel⟩
    rw [hEq, measure_preimage_add]
  have hsum : μ univ = ∑' _h : H, μ V := by
    rw [← hunion, measure_iUnion₀ hdisj.aedisjoint htrans_meas]
    simp_rw [htrans_val]
  rcases eq_or_ne (μ V) 0 with h0 | hpos
  · rw [h0, tsum_zero] at hsum
    exact IsOpen.measure_ne_zero μ isOpen_univ univ_nonempty hsum
  · have htop : (∑' _h : H, μ V) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hpos
    rw [htop] at hsum
    exact measure_ne_top μ univ hsum

theorem no_univMeasurable_equiv
    [MeasurableSpace BetaN] [BorelSpace BetaN]
    [MeasurableSpace SpaceY] [BorelSpace SpaceY] :
    ¬ ∃ φ : BetaN ≃ SpaceY, ∀ M : Set BetaN,
      IsUniversallyMeasurable M ↔ IsUniversallyMeasurable (φ '' M) := by
  rintro ⟨φ, hφ⟩
  let A : Set SpaceY := Set.range (Sum.inr : Cantor → SpaceY)
  have hA_open : IsOpen A := isOpen_range_inr
  have hA_um : IsUniversallyMeasurable A := fun μ _ _ => hA_open.measurableSet.nullMeasurableSet
  let W : Set BetaN := φ.symm '' A
  have hφW : φ '' W = A := by
    ext y
    simp only [W, mem_image]
    constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy'
    · intro hy; exact ⟨φ.symm y, ⟨y, hy, rfl⟩, by simp⟩
  have hW_um : IsUniversallyMeasurable W := (hφ W).mpr (hφW ▸ hA_um)
  have hEmb : Nonempty (W ↪ Cantor) := by
    have hfun : ∀ x : W, ∃ z : Cantor, φ x.1 = Sum.inr z := by
      intro x
      have hxA : φ x.1 ∈ A := by rw [← hφW]; exact mem_image_of_mem φ x.2
      rcases hxA with ⟨z, hz⟩
      exact ⟨z, hz.symm⟩
    refine ⟨⟨fun x => Classical.choose (hfun x), fun a b h => ?_⟩⟩
    have ha : φ a.1 = Sum.inr (Classical.choose (hfun a)) := Classical.choose_spec (hfun a)
    have hb : φ b.1 = Sum.inr (Classical.choose (hfun b)) := Classical.choose_spec (hfun b)
    apply Subtype.ext
    apply φ.injective
    dsimp only at h
    rw [ha, hb, h]
  obtain ⟨V, hV⟩ := exists_not_nullMeasurable_addHaar_cantor
  let S₀ : Set SpaceY := Sum.inr '' V
  let S : Set BetaN := φ.symm '' S₀
  have hSW : S ⊆ W := image_mono (image_subset_range Sum.inr V)
  have hS_um : IsUniversallyMeasurable S := every_subset_univMeasurable_of_embed_cantor hW_um hEmb S hSW
  have hφS : φ '' S = S₀ := by
    ext y
    simp only [S, mem_image]
    constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy'
    · intro hy; exact ⟨φ.symm y, ⟨y, hy, rfl⟩, by simp⟩
  have hS₀_um : IsUniversallyMeasurable S₀ := hφS ▸ (hφ S).mp hS_um
  let μZ : Measure Cantor := Measure.addHaar
  let μY : Measure SpaceY := μZ.map Sum.inr
  have hμY_fin : IsFiniteMeasure μY := Measure.isFiniteMeasure_map μZ Sum.inr
  have hμY_inner : μY.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_inr
  have hμY_reg : μY.Regular := inferInstance
  have hS₀_nm : NullMeasurableSet S₀ μY := hS₀_um μY hμY_fin hμY_reg
  have hqmp : Measure.QuasiMeasurePreserving (Sum.inr : Cantor → SpaceY) μZ μY :=
    ⟨continuous_inr.measurable, Measure.AbsolutelyContinuous.rfl⟩
  have hV_nm : NullMeasurableSet V μZ := by
    have hpre : Sum.inr ⁻¹' S₀ = V := preimage_image_eq V Sum.inr_injective
    rw [← hpre]
    exact hS₀_nm.preimage hqmp
  exact hV hV_nm

end Half1

section Half2C

open MeasureTheory Set Filter Topology Function OMA.S_mo_424581
open scoped ENNReal NNReal CompactlySupported



/-! ### Part A: Continuous surjection q : BetaN → Cantor -/

private lemma zmod2_cases (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def finsetEquivNat : Finset ℕ ≃ ℕ := by
  have hinf : Infinite (Finset ℕ) :=
    Infinite.of_injective (fun n : ℕ => ({n} : Finset ℕ)) Finset.singleton_injective
  exact @Denumerable.eqv (Finset ℕ) (Denumerable.ofEncodableOfInfinite (Finset ℕ))

private noncomputable def denseSeq (n : ℕ) : Cantor :=
  fun k => if k ∈ finsetEquivNat.symm n then 1 else 0

private lemma denseRange_denseSeq : DenseRange denseSeq := by
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hU
  classical
  let F : Finset ℕ := hIfin.toFinset
  let S : Finset ℕ := F.filter (fun k => x k = 1)
  let n : ℕ := finsetEquivNat S
  refine ⟨denseSeq n, ?_, ⟨n, rfl⟩⟩
  apply hsub
  intro k hk
  have hkF : k ∈ F := hIfin.mem_toFinset.mpr hk
  have hval : denseSeq n k = x k := by
    simp only [denseSeq, n, Equiv.symm_apply_apply, S, Finset.mem_filter, hkF, true_and]
    rcases zmod2_cases (x k) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hval]
  exact mem_of_mem_nhds (ht k)

private noncomputable def qSurj : C(BetaN, Cantor) where
  toFun u k := by classical exact if { n : ℕ | denseSeq n k = 1 } ∈ u then 1 else 0
  continuous_toFun := by
    classical
    refine continuous_pi (fun k => ?_)
    let clp : Set BetaN := { u : BetaN | { n : ℕ | denseSeq n k = 1 } ∈ u }
    have hcl : IsClopen clp :=
      ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩
    exact continuous_if
      (fun u hu => by
        have hfr : frontier clp = ∅ := hcl.frontier_eq
        change u ∈ frontier clp at hu
        rw [hfr] at hu
        exact False.elim hu)
      continuous_const.continuousOn continuous_const.continuousOn

private lemma qSurj_pure (n : ℕ) : qSurj (pure n) = denseSeq n := by
  classical
  funext k
  change (if { m : ℕ | denseSeq m k = 1 } ∈ (pure n : Ultrafilter ℕ) then (1 : ZMod 2) else 0) =
    denseSeq n k
  simp only [Ultrafilter.mem_pure, mem_ofPred_eq]
  rcases zmod2_cases (denseSeq n k) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma qSurj_surjective : Function.Surjective qSurj := by
  have hcl : IsClosed (Set.range qSurj) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image qSurj.continuous).isClosed
  have hsub : Set.range denseSeq ⊆ Set.range qSurj := by
    rintro _ ⟨n, rfl⟩
    exact ⟨pure n, qSurj_pure n⟩
  have hcov : univ ⊆ Set.range qSurj := by
    rw [← denseRange_denseSeq.closure_eq]
    exact closure_minimal hsub hcl
  intro z
  exact hcov (mem_univ z)

/-! ### Part B: Jordan decomposition for StrongDual ℝ C(X, ℝ) -/

section Jordan

variable {X : Type*} [TopologicalSpace X]

def IsPosDual [CompactSpace X] (g : StrongDual ℝ C(X, ℝ)) : Prop :=
  ∀ a : C(X, ℝ), (∀ x, 0 ≤ a x) → 0 ≤ g a

private lemma isPosDual_mono [CompactSpace X] {g : StrongDual ℝ C(X, ℝ)} (hg : IsPosDual g)
    {a b : C(X, ℝ)} (hab : ∀ x, a x ≤ b x) : g a ≤ g b := by
  have h : 0 ≤ g (b - a) := hg (b - a) (fun x => sub_nonneg.mpr (hab x))
  rw [map_sub] at h
  linarith

private lemma isPosDual_opNorm_le [CompactSpace X] {g : StrongDual ℝ C(X, ℝ)} (hg : IsPosDual g) :
    ‖g‖ ≤ g 1 := by
  have h1 : 0 ≤ g 1 := hg 1 (fun _ => zero_le_one)
  refine ContinuousLinearMap.opNorm_le_bound _ h1 (fun a => ?_)
  have hle : ∀ x, a x ≤ (‖a‖ • (1 : C(X, ℝ))) x := fun x => by
    simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    exact (le_abs_self (a x)).trans (ContinuousMap.norm_coe_le_norm a x)
  have hge : ∀ x, (-(‖a‖ • (1 : C(X, ℝ)))) x ≤ a x := fun x => by
    simp only [ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    exact neg_le_of_abs_le (ContinuousMap.norm_coe_le_norm a x)
  have hu : g a ≤ g 1 * ‖a‖ := by
    have := isPosDual_mono hg hle
    rw [map_smul, smul_eq_mul, mul_comm] at this
    exact this
  have hl : -(g 1 * ‖a‖) ≤ g a := by
    have := isPosDual_mono hg hge
    rw [map_neg, map_smul, smul_eq_mul, mul_comm] at this
    exact this
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hl, hu⟩

private lemma isPosDual_of_opNorm_le_apply_one [CompactSpace X] {g : StrongDual ℝ C(X, ℝ)}
    (h : ‖g‖ ≤ g 1) : IsPosDual g := by
  intro a ha
  let M : ℝ := ‖a‖
  have hM : 0 ≤ M := norm_nonneg a
  have hnorm : ‖M • (1 : C(X, ℝ)) - a‖ ≤ M := by
    rw [ContinuousMap.norm_le _ hM]
    intro x
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Real.norm_eq_abs, abs_le]
    have hax : a x ≤ M := (le_abs_self (a x)).trans (ContinuousMap.norm_coe_le_norm a x)
    constructor <;> linarith [ha x]
  have h1 : g (M • 1 - a) ≤ ‖g‖ * M :=
    (le_abs_self _).trans ((g.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg g)))
  have h2 : ‖g‖ * M ≤ g 1 * M := mul_le_mul_of_nonneg_right h hM
  rw [map_sub, map_smul, smul_eq_mul] at h1
  linarith

private noncomputable def cPos (a : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (a x) 0, a.continuous.max continuous_const⟩

private noncomputable def cNeg (a : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (-a x) 0, a.continuous.neg.max continuous_const⟩

private lemma cPos_nonneg (a : C(X, ℝ)) (x : X) : 0 ≤ cPos a x := le_max_right _ _
private lemma cNeg_nonneg (a : C(X, ℝ)) (x : X) : 0 ≤ cNeg a x := le_max_right _ _

private lemma cPos_sub_cNeg (a : C(X, ℝ)) : cPos a - cNeg a = a := by
  ext x
  change max (a x) 0 - max (-a x) 0 = a x
  rcases le_total 0 (a x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

variable [CompactSpace X]

private noncomputable def posPartAux (g : StrongDual ℝ C(X, ℝ)) (a : C(X, ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ b : C(X, ℝ), (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ a x) ∧ g b = r }

omit [CompactSpace X] in
private lemma posPartAux_nonempty (g : StrongDual ℝ C(X, ℝ)) {a : C(X, ℝ)} (ha : ∀ x, 0 ≤ a x) :
    { r : ℝ | ∃ b : C(X, ℝ), (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ a x) ∧ g b = r }.Nonempty :=
  ⟨0, 0, fun _ => le_rfl, ha, map_zero g⟩

private lemma posPartAux_bddAbove (g : StrongDual ℝ C(X, ℝ)) (a : C(X, ℝ)) :
    BddAbove { r : ℝ | ∃ b : C(X, ℝ), (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ a x) ∧ g b = r } := by
  refine ⟨‖g‖ * ‖a‖, ?_⟩
  rintro r ⟨b, hb0, hba, rfl⟩
  have hbnorm : ‖b‖ ≤ ‖a‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg a)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb0 x)]
    exact (hba x).trans ((le_abs_self (a x)).trans (ContinuousMap.norm_coe_le_norm a x))
  exact (le_abs_self _).trans ((g.le_opNorm b).trans (mul_le_mul_of_nonneg_left hbnorm (norm_nonneg g)))

private lemma posPartAux_nonneg (g : StrongDual ℝ C(X, ℝ)) {a : C(X, ℝ)} (ha : ∀ x, 0 ≤ a x) :
    0 ≤ posPartAux g a :=
  le_csSup (posPartAux_bddAbove g a) ⟨0, fun _ => le_rfl, ha, map_zero g⟩

private lemma le_posPartAux (g : StrongDual ℝ C(X, ℝ)) {a : C(X, ℝ)} (ha : ∀ x, 0 ≤ a x) :
    g a ≤ posPartAux g a :=
  le_csSup (posPartAux_bddAbove g a) ⟨a, ha, fun _ => le_rfl, rfl⟩

private lemma posPartAux_le (g : StrongDual ℝ C(X, ℝ)) {a : C(X, ℝ)} (ha : ∀ x, 0 ≤ a x) :
    posPartAux g a ≤ ‖g‖ * ‖a‖ :=
  csSup_le (posPartAux_nonempty g ha) (fun r ⟨b, hb0, hba, hr⟩ => by
    subst hr
    have hbnorm : ‖b‖ ≤ ‖a‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg a)]
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hb0 x)]
      exact (hba x).trans ((le_abs_self (a x)).trans (ContinuousMap.norm_coe_le_norm a x))
    exact (le_abs_self _).trans ((g.le_opNorm b).trans (mul_le_mul_of_nonneg_left hbnorm (norm_nonneg g))))

private lemma posPartAux_add (g : StrongDual ℝ C(X, ℝ)) {a₁ a₂ : C(X, ℝ)}
    (ha₁ : ∀ x, 0 ≤ a₁ x) (ha₂ : ∀ x, 0 ≤ a₂ x) :
    posPartAux g (a₁ + a₂) = posPartAux g a₁ + posPartAux g a₂ := by
  have ha12 : ∀ x, 0 ≤ (a₁ + a₂) x := fun x => add_nonneg (ha₁ x) (ha₂ x)
  apply le_antisymm
  · refine csSup_le (posPartAux_nonempty g ha12) ?_
    rintro r ⟨b, hb0, hba, rfl⟩
    let b₁ : C(X, ℝ) := ⟨fun x => min (b x) (a₁ x), b.continuous.min a₁.continuous⟩
    let b₂ : C(X, ℝ) := b - b₁
    have hb1_0 : ∀ x, 0 ≤ b₁ x := fun x => le_min (hb0 x) (ha₁ x)
    have hb1_le : ∀ x, b₁ x ≤ a₁ x := fun x => min_le_right _ _
    have hb2_0 : ∀ x, 0 ≤ b₂ x := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hb2_le : ∀ x, b₂ x ≤ a₂ x := fun x => by
      change b x - min (b x) (a₁ x) ≤ a₂ x
      have hx : b x ≤ a₁ x + a₂ x := hba x
      rcases le_total (b x) (a₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact ha₂ x
      · rw [min_eq_right h]; linarith
    have hsum : b = b₁ + b₂ := by ext x; simp [b₂]
    rw [hsum, map_add]
    exact add_le_add (le_csSup (posPartAux_bddAbove g a₁) ⟨b₁, hb1_0, hb1_le, rfl⟩)
      (le_csSup (posPartAux_bddAbove g a₂) ⟨b₂, hb2_0, hb2_le, rfl⟩)
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨r₁, ⟨b₁, hb1_0, hb1_le, rfl⟩, hr₁⟩ :=
      exists_lt_of_lt_csSup (posPartAux_nonempty g ha₁)
        (by linarith : posPartAux g a₁ - ε / 2 < posPartAux g a₁)
    obtain ⟨r₂, ⟨b₂, hb2_0, hb2_le, rfl⟩, hr₂⟩ :=
      exists_lt_of_lt_csSup (posPartAux_nonempty g ha₂)
        (by linarith : posPartAux g a₂ - ε / 2 < posPartAux g a₂)
    have hmem : g (b₁ + b₂) ≤ posPartAux g (a₁ + a₂) :=
      le_csSup (posPartAux_bddAbove g (a₁ + a₂))
        ⟨b₁ + b₂, fun x => add_nonneg (hb1_0 x) (hb2_0 x),
         fun x => add_le_add (hb1_le x) (hb2_le x), rfl⟩
    rw [map_add] at hmem
    linarith

private lemma posPartAux_smul (g : StrongDual ℝ C(X, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {a : C(X, ℝ)} (ha : ∀ x, 0 ≤ a x) :
    posPartAux g (c • a) = c * posPartAux g a := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine (posPartAux_le g (fun _ => le_rfl)).trans ?_; simp
    · exact posPartAux_nonneg g (fun _ => le_rfl)
  · have hca : ∀ x, 0 ≤ (c • a) x := fun x => mul_nonneg hpos.le (ha x)
    apply le_antisymm
    · refine csSup_le (posPartAux_nonempty g hca) ?_
      rintro r ⟨b, hb0, hbc, rfl⟩
      let b' : C(X, ℝ) := c⁻¹ • b
      have hb'0 : ∀ x, 0 ≤ b' x := fun x => mul_nonneg (inv_nonneg.mpr hpos.le) (hb0 x)
      have hb'le : ∀ x, b' x ≤ a x := fun x => by
        change c⁻¹ * b x ≤ a x
        exact (inv_mul_le_iff₀ hpos).mpr (hbc x)
      have hgb : g b = c * g b' := by
        have : b = c • b' := by ext x; simp [b', hpos.ne']
        conv_lhs => rw [this, map_smul, smul_eq_mul]
      rw [hgb]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (posPartAux_bddAbove g a) ⟨b', hb'0, hb'le, rfl⟩) hpos.le
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (posPartAux_nonempty g ha) ?_
      rintro r ⟨b, hb0, hba, rfl⟩
      rw [le_div_iff₀' hpos]
      have hmem : g (c • b) ≤ posPartAux g (c • a) :=
        le_csSup (posPartAux_bddAbove g (c • a))
          ⟨c • b, fun x => mul_nonneg hpos.le (hb0 x),
           fun x => mul_le_mul_of_nonneg_left (hba x) hpos.le, rfl⟩
      simpa [map_smul, smul_eq_mul] using hmem

private lemma posPartAux_sub_eq (g : StrongDual ℝ C(X, ℝ))
    (a₁ a₂ b₁ b₂ : C(X, ℝ)) (ha₁ : ∀ x, 0 ≤ a₁ x) (ha₂ : ∀ x, 0 ≤ a₂ x)
    (hb₁ : ∀ x, 0 ≤ b₁ x) (hb₂ : ∀ x, 0 ≤ b₂ x) (h : a₁ - a₂ = b₁ - b₂) :
    posPartAux g a₁ - posPartAux g a₂ = posPartAux g b₁ - posPartAux g b₂ := by
  have heq : a₁ + b₂ = b₁ + a₂ := by
    ext x
    have hx := congrArg (fun f : C(X, ℝ) => f x) h
    change a₁ x - a₂ x = b₁ x - b₂ x at hx
    change a₁ x + b₂ x = b₁ x + a₂ x
    linarith
  have h1 := posPartAux_add g ha₁ hb₂
  have h2 := posPartAux_add g hb₁ ha₂
  rw [heq] at h1
  linarith

noncomputable def jordanPos (g : StrongDual ℝ C(X, ℝ)) : StrongDual ℝ C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun a => posPartAux g (cPos a) - posPartAux g (cNeg a)
      map_add' := fun a b => by
        have h := posPartAux_sub_eq g (cPos (a + b)) (cNeg (a + b))
          (cPos a + cPos b) (cNeg a + cNeg b)
          (cPos_nonneg (a + b)) (cNeg_nonneg (a + b))
          (fun x => add_nonneg (cPos_nonneg a x) (cPos_nonneg b x))
          (fun x => add_nonneg (cNeg_nonneg a x) (cNeg_nonneg b x))
          (by
            rw [cPos_sub_cNeg]
            ext x
            have ha := congrArg (fun f : C(X, ℝ) => f x) (cPos_sub_cNeg a)
            have hb := congrArg (fun f : C(X, ℝ) => f x) (cPos_sub_cNeg b)
            change a x + b x = (cPos a x + cPos b x) - (cNeg a x + cNeg b x)
            change cPos a x - cNeg a x = a x at ha
            change cPos b x - cNeg b x = b x at hb
            linarith)
        rw [h, posPartAux_add g (cPos_nonneg a) (cPos_nonneg b),
          posPartAux_add g (cNeg_nonneg a) (cNeg_nonneg b)]
        ring
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · have h := posPartAux_sub_eq g (cPos (c • a)) (cNeg (c • a))
            (c • cPos a) (c • cNeg a)
            (cPos_nonneg (c • a)) (cNeg_nonneg (c • a))
            (fun x => mul_nonneg hc (cPos_nonneg a x))
            (fun x => mul_nonneg hc (cNeg_nonneg a x))
            (by rw [cPos_sub_cNeg, ← smul_sub, cPos_sub_cNeg])
          rw [h, posPartAux_smul g hc (cPos_nonneg a), posPartAux_smul g hc (cNeg_nonneg a)]
          ring
        · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
          have h := posPartAux_sub_eq g (cPos (c • a)) (cNeg (c • a))
            ((-c) • cNeg a) ((-c) • cPos a)
            (cPos_nonneg (c • a)) (cNeg_nonneg (c • a))
            (fun x => mul_nonneg hc' (cNeg_nonneg a x))
            (fun x => mul_nonneg hc' (cPos_nonneg a x))
            (by
              rw [cPos_sub_cNeg]
              ext x
              have ha := congrArg (fun f : C(X, ℝ) => f x) (cPos_sub_cNeg a)
              change c * a x = (-c) * cNeg a x - (-c) * cPos a x
              change cPos a x - cNeg a x = a x at ha
              rw [← ha]; ring)
          rw [h, posPartAux_smul g hc' (cNeg_nonneg a), posPartAux_smul g hc' (cPos_nonneg a)]
          ring }
    (2 * ‖g‖)
    (fun a => by
      have h1 : ‖cPos a‖ ≤ ‖a‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg a)]
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (cPos_nonneg a x)]
        exact max_le ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm a x)) (norm_nonneg a)
      have h2 : ‖cNeg a‖ ≤ ‖a‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg a)]
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (cNeg_nonneg a x)]
        exact max_le ((neg_le_abs _).trans (ContinuousMap.norm_coe_le_norm a x)) (norm_nonneg a)
      have hp1 := posPartAux_nonneg g (cPos_nonneg a)
      have hp2 := posPartAux_nonneg g (cNeg_nonneg a)
      have hq1 := (posPartAux_le g (cPos_nonneg a)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg g))
      have hq2 := (posPartAux_le g (cNeg_nonneg a)).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg g))
      change ‖posPartAux g (cPos a) - posPartAux g (cNeg a)‖ ≤ 2 * ‖g‖ * ‖a‖
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith)

noncomputable def jordanNeg (g : StrongDual ℝ C(X, ℝ)) : StrongDual ℝ C(X, ℝ) :=
  jordanPos g - g

lemma jordanPos_apply_nonneg (g : StrongDual ℝ C(X, ℝ)) {a : C(X, ℝ)} (ha : ∀ x, 0 ≤ a x) :
    jordanPos g a = posPartAux g a := by
  change posPartAux g (cPos a) - posPartAux g (cNeg a) = posPartAux g a
  have h1 : cPos a = a := by ext x; exact max_eq_left (ha x)
  have h2 : cNeg a = 0 := by ext x; exact max_eq_right (neg_nonpos.mpr (ha x))
  rw [h1, h2]
  have h0 : posPartAux g (0 : C(X, ℝ)) = 0 := by
    apply le_antisymm
    · exact (posPartAux_le g (fun _ => le_rfl)).trans (by simp)
    · exact posPartAux_nonneg g (fun _ => le_rfl)
  rw [h0, sub_zero]

lemma isPosDual_jordanPos (g : StrongDual ℝ C(X, ℝ)) : IsPosDual (jordanPos g) :=
  fun a ha => by rw [jordanPos_apply_nonneg g ha]; exact posPartAux_nonneg g ha

lemma isPosDual_jordanNeg (g : StrongDual ℝ C(X, ℝ)) : IsPosDual (jordanNeg g) := by
  intro a ha
  change jordanPos g a - g a ≥ 0
  rw [jordanPos_apply_nonneg g ha]
  linarith [le_posPartAux g ha]

lemma jordanPos_sub_jordanNeg (g : StrongDual ℝ C(X, ℝ)) :
    jordanPos g - jordanNeg g = g := by
  ext a
  change jordanPos g a - (jordanPos g a - g a) = g a
  ring

lemma jordanPos_opNorm_le (g : StrongDual ℝ C(X, ℝ)) : ‖jordanPos g‖ ≤ ‖g‖ := by
  calc ‖jordanPos g‖ ≤ jordanPos g 1 := isPosDual_opNorm_le (isPosDual_jordanPos g)
    _ = posPartAux g 1 := jordanPos_apply_nonneg g (fun _ => zero_le_one)
    _ ≤ ‖g‖ * ‖(1 : C(X, ℝ))‖ := posPartAux_le g (fun _ => zero_le_one)
    _ ≤ ‖g‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg g)
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x; simp
    _ = ‖g‖ := mul_one _

lemma jordanNeg_opNorm_le (g : StrongDual ℝ C(X, ℝ)) : ‖jordanNeg g‖ ≤ 2 * ‖g‖ := by
  have h1 := norm_sub_le (jordanPos g) g
  have h2 := jordanPos_opNorm_le g
  change ‖jordanPos g - g‖ ≤ 2 * ‖g‖
  linarith

end Jordan

/-! ### Part C: Riesz-Markov-Kakutani correspondence and regularity helpers -/

section RMKHelpers

private lemma integrable_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (a : C(X, ℝ)) :
    Integrable a μ :=
  a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)

noncomputable def measureToDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    StrongDual ℝ C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun a => ∫ x, a x ∂μ
      map_add' := fun a b => integral_add (integrable_continuousMap μ a)
        (integrable_continuousMap μ b)
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] }
    (μ univ).toReal
    (fun a => by
      have hle : ∀ x, ‖a x‖ ≤ ‖a‖ := fun x => ContinuousMap.norm_coe_le_norm a x
      calc ‖∫ x, a x ∂μ‖ ≤ ∫ x, ‖a x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ‖a‖ ∂μ := integral_mono (integrable_continuousMap μ a).norm
            (integrable_const _) hle
        _ = (μ univ).toReal * ‖a‖ := by simp [Measure.real, mul_comm])

noncomputable def measureToDualOf {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (h : IsFiniteMeasure μ) :
    StrongDual ℝ C(X, ℝ) :=
  letI := h
  measureToDual μ

lemma isPosDual_measureToDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsPosDual (measureToDual μ) := fun _ ha => integral_nonneg ha

lemma measureToDual_add {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    measureToDual (μ₁ + μ₂) = measureToDual μ₁ + measureToDual μ₂ := by
  ext a
  exact integral_add_measure (integrable_continuousMap μ₁ a) (integrable_continuousMap μ₂ a)

lemma isFiniteMeasure_smul_nnreal {X : Type*} [MeasurableSpace X] (c : ℝ≥0)
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure ((c : ℝ≥0∞) • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ univ)⟩

lemma measureToDual_smul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    measureToDualOf ((c : ℝ≥0∞) • μ) (isFiniteMeasure_smul_nnreal c μ) =
      (c : ℝ) • measureToDual μ := by
  ext a
  change ∫ x, a x ∂((c : ℝ≥0∞) • μ) = (c : ℝ) * ∫ x, a x ∂μ
  rw [integral_smul_measure]
  simp [ENNReal.coe_toReal]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

noncomputable def posDualToPLM (g : StrongDual ℝ C(X, ℝ)) (hg : IsPosDual g) :
    C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := g f.toContinuousMap
  map_add' _ _ := map_add g _ _
  map_smul' c _ := map_smul g c _
  monotone' _ _ h := isPosDual_mono hg h

noncomputable def posDualToMeasure (g : StrongDual ℝ C(X, ℝ)) (hg : IsPosDual g) : Measure X :=
  RealRMK.rieszMeasure (posDualToPLM g hg)

lemma posDualToMeasure_isFinite (g : StrongDual ℝ C(X, ℝ)) (hg : IsPosDual g) :
    IsFiniteMeasure (posDualToMeasure g hg) := by
  dsimp only [posDualToMeasure]; infer_instance

lemma posDualToMeasure_regular (g : StrongDual ℝ C(X, ℝ)) (hg : IsPosDual g) :
    (posDualToMeasure g hg).Regular := by
  dsimp only [posDualToMeasure]; infer_instance

lemma integral_posDualToMeasure (g : StrongDual ℝ C(X, ℝ)) (hg : IsPosDual g) (a : C(X, ℝ)) :
    ∫ x, a x ∂(posDualToMeasure g hg) = g a := by
  let a' : C_c(X, ℝ) := ⟨a, HasCompactSupport.of_compactSpace a⟩
  exact RealRMK.integral_rieszMeasure (posDualToPLM g hg) a'

lemma measureToDualOf_posDualToMeasure (g : StrongDual ℝ C(X, ℝ)) (hg : IsPosDual g) :
    measureToDualOf (posDualToMeasure g hg) (posDualToMeasure_isFinite g hg) = g := by
  ext a
  exact integral_posDualToMeasure g hg a

omit [CompactSpace X] in
lemma regular_of_le {μ ρ : Measure X} [IsFiniteMeasure μ] [μ.Regular] (h : ρ ≤ μ) :
    ρ.Regular := by
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ h
  have : ρ.InnerRegular := by
    constructor
    intro s hs r hr
    have hε : ρ s - r ≠ 0 := (tsub_pos_of_lt hr).ne'
    obtain ⟨K, hKs, hKc, hμdiff⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s) hε
    refine ⟨K, hKs, hKc, ?_⟩
    have hρdiff : ρ (s \ K) < ρ s - r := (h (s \ K)).trans_lt hμdiff
    have hsplit : ρ s = ρ K + ρ (s \ K) := by
      have h1 := measure_add_measure_compl (μ := ρ.restrict s) hKc.measurableSet
      rw [Measure.restrict_apply hKc.measurableSet, inter_eq_left.mpr hKs,
        Measure.restrict_apply hKc.measurableSet.compl,
        show Kᶜ ∩ s = s \ K by ext x; simp [and_comm],
        Measure.restrict_apply_univ] at h1
      exact h1.symm
    by_contra hle
    push Not at hle
    have hlt : ρ s < ρ s := calc
      ρ s = ρ K + ρ (s \ K) := hsplit
      _ < ρ K + (ρ s - r) := ENNReal.add_lt_add_left (measure_ne_top ρ K) hρdiff
      _ ≤ r + (ρ s - r) := add_le_add_left hle _
      _ = ρ s := add_tsub_cancel_of_le hr.le
    exact lt_irrefl _ hlt
  infer_instance

lemma ennreal_eq_tsum_min_one_sub (t : ℝ≥0∞) :
    t = ∑' n : ℕ, min (1 : ℝ≥0∞) (t - (n : ℝ≥0∞)) := by
  by_cases htop : t = ⊤
  · subst htop
    have hterm : ∀ n : ℕ, min (1 : ℝ≥0∞) (⊤ - (n : ℝ≥0∞)) = 1 := fun n => by
      rw [ENNReal.top_sub (ENNReal.natCast_ne_top n), min_eq_left le_top]
    simp_rw [hterm]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  · lift t to ℝ≥0 using htop
    let k : ℕ := ⌊(t : ℝ)⌋₊
    have hk_le : (k : ℝ≥0) ≤ t := by exact_mod_cast Nat.floor_le t.coe_nonneg
    have ht_lt : t < (k + 1 : ℝ≥0) := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    have hterm_lt : ∀ n < k, min (1 : ℝ≥0∞) ((t : ℝ≥0∞) - n) = 1 := by
      intro n hn
      apply min_eq_left
      have h1 : (n : ℝ≥0) + 1 ≤ k := by exact_mod_cast (show n + 1 ≤ k from hn)
      have h2 : (n : ℝ≥0) + 1 ≤ t := h1.trans hk_le
      have h3 : (n : ℝ≥0∞) + 1 ≤ (t : ℝ≥0∞) := by exact_mod_cast h2
      rw [add_comm] at h3
      exact ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top n) h3
    have hterm_eq : min (1 : ℝ≥0∞) ((t : ℝ≥0∞) - k) = (t : ℝ≥0∞) - k := by
      apply min_eq_right
      refine tsub_le_iff_right.mpr ?_
      have h2 : t ≤ (k : ℝ≥0) + 1 := ht_lt.le
      have h3 : (t : ℝ≥0∞) ≤ (k : ℝ≥0∞) + 1 := by exact_mod_cast h2
      simpa [add_comm] using h3
    have hterm_gt : ∀ n > k, min (1 : ℝ≥0∞) ((t : ℝ≥0∞) - n) = 0 := by
      intro n hn
      have h1 : (k + 1 : ℝ≥0) ≤ n := by exact_mod_cast (show k + 1 ≤ n from hn)
      have h2 : t ≤ n := ht_lt.le.trans h1
      have h3 : (t : ℝ≥0∞) ≤ n := by exact_mod_cast h2
      rw [tsub_eq_zero_of_le h3, min_eq_right zero_le]
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · rw [Finset.sum_range_succ, hterm_eq]
      have hsum_k : ∑ n ∈ Finset.range k, min (1 : ℝ≥0∞) ((t : ℝ≥0∞) - n) = k := by
        rw [Finset.sum_congr rfl (fun n hn => hterm_lt n (Finset.mem_range.mp hn)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hsum_k]
      have hk_le' : (k : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast hk_le
      exact (add_tsub_cancel_of_le hk_le').symm
    · intro n hn
      exact hterm_gt n (by simp only [Finset.mem_range, not_lt] at hn; omega)

private lemma withDensity_tsum_apply {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {f : ℕ → Y → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    μ.withDensity (fun x => ∑' n, f n x) = Measure.sum (fun n => μ.withDensity (f n)) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.sum_apply _ hs,
    lintegral_tsum (fun n => (hf n).aemeasurable)]
  congr 1; funext n; exact (withDensity_apply (f n) hs).symm

private lemma withDensity_add_apply {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {f g : Y → ℝ≥0∞} (hf : Measurable f) :
    μ.withDensity (fun x => f x + g x) = μ.withDensity f + μ.withDensity g := by
  ext s hs
  rw [Measure.add_apply, withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
    lintegral_add_left hf]

lemma regular_withDensity {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : IsFiniteMeasure (μ.withDensity f)) :
    (μ.withDensity f).Regular := by
  let fn : ℕ → X → ℝ≥0∞ := fun n x => min 1 (f x - n)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    measurable_const.min (hf.sub measurable_const)
  have hfn_eq : f = fun x => ∑' n : ℕ, fn n x := by
    funext x
    exact ennreal_eq_tsum_min_one_sub (f x)
  have hsum_eq : μ.withDensity f = Measure.sum (fun n => μ.withDensity (fn n)) := by
    conv_lhs => rw [hfn_eq]
    exact withDensity_tsum_apply μ hfn_meas
  have hinner : ∀ n, (μ.withDensity (fn n)).InnerRegular := by
    intro n
    have hle : μ.withDensity (fn n) ≤ μ := by
      intro s
      calc (μ.withDensity (fn n)) s
          ≤ (μ.withDensity (fun _ => 1)) s :=
            withDensity_mono (ae_of_all μ fun x => min_le_left _ _) s
        _ = μ s := by simp
    have : (μ.withDensity (fn n)).Regular := regular_of_le hle
    have : IsFiniteMeasure (μ.withDensity (fn n)) := isFiniteMeasure_of_le μ hle
    infer_instance
  have : (μ.withDensity f).InnerRegular := by
    rw [hsum_eq]
    infer_instance
  infer_instance

end RMKHelpers

/-! ### Part D: Extreme lifts and Douglas's Theorem -/

section ExtremeLifts

private noncomputable def compQReal : C(Cantor, ℝ) →L[ℝ] C(BetaN, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp qSurj
      map_add' := fun _ _ => by ext u; rfl
      map_smul' := fun _ _ => by ext u; rfl }
    1
    (fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro u
      exact ContinuousMap.norm_coe_le_norm g (qSurj u))

private lemma compQReal_isometry (g : C(Cantor, ℝ)) : ‖compQReal g‖ = ‖g‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
    intro u
    exact ContinuousMap.norm_coe_le_norm g (qSurj u)
  · rw [ContinuousMap.norm_le _ (norm_nonneg (compQReal g))]
    intro z
    obtain ⟨u, rfl⟩ := qSurj_surjective z
    exact ContinuousMap.norm_coe_le_norm (compQReal g) u

private def liftFiber (ν : Measure Cantor) [IsFiniteMeasure ν] :
    Set (WeakDual ℝ C(BetaN, ℝ)) :=
  { Λ | IsPosDual (WeakDual.toStrongDual Λ) ∧
      ∀ g : C(Cantor, ℝ), Λ (compQReal g) = ∫ z, g z ∂ν }

private lemma liftFiber_nonempty (ν : Measure Cantor) [IsFiniteMeasure ν] :
    (liftFiber ν).Nonempty := by
  let p : Submodule ℝ C(BetaN, ℝ) := LinearMap.range compQReal.toLinearMap
  have huniq : ∀ g₁ g₂ : C(Cantor, ℝ), compQReal g₁ = compQReal g₂ → g₁ = g₂ := by
    intro g₁ g₂ h
    ext z
    obtain ⟨u, rfl⟩ := qSurj_surjective z
    exact congrArg (fun f : C(BetaN, ℝ) => f u) h
  let toG : p → C(Cantor, ℝ) := fun y => Classical.choose y.2
  have htoG : ∀ y : p, compQReal (toG y) = y.1 := fun y => Classical.choose_spec y.2
  have htoG_add : ∀ y₁ y₂ : p, toG (y₁ + y₂) = toG y₁ + toG y₂ := fun y₁ y₂ =>
    huniq _ _ (by rw [htoG, map_add, htoG, htoG]; rfl)
  have htoG_smul : ∀ (c : ℝ) (y : p), toG (c • y) = c • toG y := fun c y =>
    huniq _ _ (by rw [htoG, map_smul, htoG]; rfl)
  let f₀ : StrongDual ℝ p :=
    LinearMap.mkContinuous
      { toFun := fun y => ∫ z, toG y z ∂ν
        map_add' := fun y₁ y₂ => by
          rw [htoG_add]
          exact integral_add (integrable_continuousMap ν (toG y₁))
            (integrable_continuousMap ν (toG y₂))
        map_smul' := fun c y => by
          rw [htoG_smul]
          simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] }
      (ν univ).toReal
      (fun y => by
        have hle : ∀ z, ‖toG y z‖ ≤ ‖toG y‖ := fun z => ContinuousMap.norm_coe_le_norm (toG y) z
        calc ‖∫ z, toG y z ∂ν‖ ≤ ∫ z, ‖toG y z‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _z, ‖toG y‖ ∂ν := integral_mono (integrable_continuousMap ν (toG y)).norm
              (integrable_const _) hle
          _ = (ν univ).toReal * ‖toG y‖ := by simp [Measure.real, mul_comm]
          _ = (ν univ).toReal * ‖compQReal (toG y)‖ := by rw [compQReal_isometry]
          _ = (ν univ).toReal * ‖y‖ := by rw [htoG]; rfl)
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq p f₀
  have hΛ_comp : ∀ g : C(Cantor, ℝ), Λ (compQReal g) = ∫ z, g z ∂ν := by
    intro g
    let y : p := ⟨compQReal g, ⟨g, rfl⟩⟩
    have hy : toG y = g := huniq _ _ (htoG y)
    have := hΛ_ext y
    change Λ (compQReal g) = ∫ z, toG y z ∂ν at this
    rw [hy] at this
    exact this
  have hΛ_one : Λ 1 = (ν univ).toReal := by
    have h1 : compQReal (1 : C(Cantor, ℝ)) = 1 := by ext u; rfl
    rw [← h1, hΛ_comp 1]
    simp [Measure.real]
  have hΛ_pos : IsPosDual Λ := by
    apply isPosDual_of_opNorm_le_apply_one
    rw [hΛ_norm, hΛ_one]
    exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
  refine ⟨StrongDual.toWeakDual Λ, hΛ_pos, hΛ_comp⟩

private lemma liftFiber_isCompact (ν : Measure Cantor) [IsFiniteMeasure ν] :
    IsCompact (liftFiber ν) := by
  have hclosed : IsClosed (liftFiber ν) := by
    have hEq : liftFiber ν =
        (⋂ a : { a : C(BetaN, ℝ) // ∀ x, 0 ≤ a x },
          (fun Λ : WeakDual ℝ C(BetaN, ℝ) => Λ a.1) ⁻¹' Ici 0) ∩
        (⋂ g : C(Cantor, ℝ),
          (fun Λ : WeakDual ℝ C(BetaN, ℝ) => Λ (compQReal g)) ⁻¹' {∫ z, g z ∂ν}) := by
      ext Λ
      simp only [liftFiber, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici,
        mem_singleton_iff, IsPosDual, Subtype.forall]
      rfl
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter fun a => isClosed_Ici.preimage (WeakDual.eval_continuous a.1))
      (isClosed_iInter fun g => isClosed_singleton.preimage (WeakDual.eval_continuous (compQReal g)))
  have hsub : liftFiber ν ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (ν univ).toReal := by
    intro Λ hΛ
    rw [mem_preimage]
    refine (mem_closedBall_zero_iff (a := WeakDual.toStrongDual Λ)).mpr ?_
    have h1 : WeakDual.toStrongDual Λ 1 = (ν univ).toReal := by
      have hc : compQReal (1 : C(Cantor, ℝ)) = 1 := by ext u; rfl
      change Λ 1 = (ν univ).toReal
      rw [← hc, hΛ.2 1]
      simp [Measure.real]
    exact (isPosDual_opNorm_le hΛ.1).trans_eq h1
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(BetaN, ℝ))
    (ν univ).toReal).of_isClosed_subset hclosed hsub

variable [MeasurableSpace BetaN] [BorelSpace BetaN]

private structure ExtremeLift (ν : Measure Cantor) [IsFiniteMeasure ν] where
  meas : Measure BetaN
  isFin : IsFiniteMeasure meas
  isReg : meas.Regular
  map_eq : meas.map qSurj = ν
  isExtreme : StrongDual.toWeakDual (measureToDualOf meas isFin) ∈
    (liftFiber ν).extremePoints ℝ

private noncomputable def chooseExtremeLift (ν : Measure Cantor) [IsFiniteMeasure ν] [ν.Regular] :
    ExtremeLift ν := by
  letI : LocallyConvexSpace ℝ (WeakDual ℝ C(BetaN, ℝ)) :=
    (topDualPairing ℝ C(BetaN, ℝ)).weakBilin_withSeminorms.toLocallyConvexSpace
  have hne := (liftFiber_isCompact ν).extremePoints_nonempty (liftFiber_nonempty ν)
  let Λ₀ : WeakDual ℝ C(BetaN, ℝ) := Classical.choose hne
  have hΛ₀_ext : Λ₀ ∈ (liftFiber ν).extremePoints ℝ := Classical.choose_spec hne
  have hΛ₀_mem : Λ₀ ∈ liftFiber ν := extremePoints_subset hΛ₀_ext
  let μ : Measure BetaN := posDualToMeasure (WeakDual.toStrongDual Λ₀) hΛ₀_mem.1
  letI hμ_fin : IsFiniteMeasure μ := posDualToMeasure_isFinite _ _
  letI hμ_reg : μ.Regular := posDualToMeasure_regular _ _
  have hmap : μ.map qSurj = ν := by
    have : IsFiniteMeasure (μ.map qSurj) := Measure.isFiniteMeasure_map μ qSurj
    have : (μ.map qSurj).InnerRegular := Measure.InnerRegular.map_of_continuous qSurj.continuous
    have : (μ.map qSurj).Regular := inferInstance
    refine Measure.ext_of_integral_eq_on_compactlySupported (fun f => ?_)
    change ∫ x, f.toContinuousMap x ∂(μ.map qSurj) = ∫ x, f.toContinuousMap x ∂ν
    rw [integral_map qSurj.continuous.aemeasurable f.toContinuousMap.continuous.aestronglyMeasurable]
    have hi := integral_posDualToMeasure (WeakDual.toStrongDual Λ₀) hΛ₀_mem.1
      (compQReal f.toContinuousMap)
    change ∫ x, compQReal f.toContinuousMap x ∂μ = ∫ x, f.toContinuousMap x ∂ν
    rw [hi]
    exact hΛ₀_mem.2 f.toContinuousMap
  have hdual : measureToDualOf μ hμ_fin = WeakDual.toStrongDual Λ₀ :=
    measureToDualOf_posDualToMeasure _ _
  refine ⟨μ, hμ_fin, hμ_reg, hmap, ?_⟩
  rw [hdual]
  exact hΛ₀_ext

private lemma douglas_of_le {ν : Measure Cantor} [IsFiniteMeasure ν] [ν.Regular]
    (L : ExtremeLift ν) {ρ : Measure BetaN} (hρμ : ρ ≤ L.meas) :
    ρ = L.meas.withDensity (fun y => (ρ.map qSurj).rnDeriv ν (qSurj y)) := by
  have : IsFiniteMeasure L.meas := L.isFin
  have : L.meas.Regular := L.isReg
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le L.meas hρμ
  have : ρ.Regular := regular_of_le hρμ
  let σ : Measure Cantor := ρ.map qSurj
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_map ρ qSurj
  have hσν : σ ≤ ν := by
    rw [← L.map_eq]
    intro s
    exact Measure.map_mono hρμ qSurj.continuous.measurable s
  have hσac : σ ≪ ν := Measure.absolutelyContinuous_of_le hσν
  let g : Cantor → ℝ≥0∞ := fun z => min 1 (σ.rnDeriv ν z)
  have hg_meas : Measurable g := measurable_const.min (Measure.measurable_rnDeriv σ ν)
  have hg_ae : g =ᵐ[ν] σ.rnDeriv ν := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hσν] with z hz
    exact min_eq_right hz
  let ρ' : Measure BetaN := L.meas.withDensity (g ∘ qSurj)
  have hρ'μ : ρ' ≤ L.meas := by
    intro s
    calc ρ' s ≤ (L.meas.withDensity (fun _ => 1)) s :=
          withDensity_mono (ae_of_all L.meas fun y => min_le_left _ _) s
      _ = L.meas s := by simp
  have : IsFiniteMeasure ρ' := isFiniteMeasure_of_le L.meas hρ'μ
  have : ρ'.Regular := regular_of_le hρ'μ
  have hρ'_map : ρ'.map qSurj = σ := by
    ext s hs
    rw [Measure.map_apply qSurj.continuous.measurable hs,
      withDensity_apply _ (qSurj.continuous.measurable hs)]
    change ∫⁻ y in qSurj ⁻¹' s, g (qSurj y) ∂L.meas = σ s
    rw [← setLIntegral_map hs hg_meas qSurj.continuous.measurable,
      L.map_eq, lintegral_congr_ae (ae_restrict_of_ae hg_ae),
      ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq σ ν hσac]
  let Λμ : StrongDual ℝ C(BetaN, ℝ) := measureToDualOf L.meas L.isFin
  let Λρ : StrongDual ℝ C(BetaN, ℝ) := measureToDual ρ
  let Λρ' : StrongDual ℝ C(BetaN, ℝ) := measureToDual ρ'
  let Λ₁ : StrongDual ℝ C(BetaN, ℝ) := Λμ + ((1 / 2 : ℝ) • (Λρ - Λρ'))
  let Λ₂ : StrongDual ℝ C(BetaN, ℝ) := Λμ - ((1 / 2 : ℝ) • (Λρ - Λρ'))
  have hρ_le_dual : ∀ a : C(BetaN, ℝ), (∀ y, 0 ≤ a y) → Λρ a ≤ Λμ a := fun a ha =>
    integral_mono_measure hρμ (ae_of_all _ ha) (integrable_continuousMap L.meas a)
  have hρ'_le_dual : ∀ a : C(BetaN, ℝ), (∀ y, 0 ≤ a y) → Λρ' a ≤ Λμ a := fun a ha =>
    integral_mono_measure hρ'μ (ae_of_all _ ha) (integrable_continuousMap L.meas a)
  have hΛ₁_pos : IsPosDual Λ₁ := by
    intro a ha
    have h1 := isPosDual_measureToDual ρ a ha
    have h2 := hρ'_le_dual a ha
    have h3 := isPosDual_measureToDual L.meas a ha
    change 0 ≤ Λρ a at h1
    change 0 ≤ Λμ a at h3
    change Λμ a + (1 / 2 : ℝ) * (Λρ a - Λρ' a) ≥ 0
    linarith
  have hΛ₂_pos : IsPosDual Λ₂ := by
    intro a ha
    have h1 := isPosDual_measureToDual ρ' a ha
    have h2 := hρ_le_dual a ha
    have h3 := isPosDual_measureToDual L.meas a ha
    change 0 ≤ Λρ' a at h1
    change 0 ≤ Λμ a at h3
    change Λμ a - (1 / 2 : ℝ) * (Λρ a - Λρ' a) ≥ 0
    linarith
  have hρ_eq_ρ'_comp : ∀ h : C(Cantor, ℝ), Λρ (compQReal h) = Λρ' (compQReal h) := by
    intro h
    change ∫ y, h (qSurj y) ∂ρ = ∫ y, h (qSurj y) ∂ρ'
    rw [← integral_map qSurj.continuous.aemeasurable h.continuous.aestronglyMeasurable,
      ← integral_map qSurj.continuous.aemeasurable h.continuous.aestronglyMeasurable,
      hρ'_map]
  have hΛ₁_mem : StrongDual.toWeakDual Λ₁ ∈ liftFiber ν := by
    refine ⟨hΛ₁_pos, fun h => ?_⟩
    change Λμ (compQReal h) + (1 / 2 : ℝ) * (Λρ (compQReal h) - Λρ' (compQReal h)) = ∫ z, h z ∂ν
    rw [hρ_eq_ρ'_comp h, sub_self, mul_zero, add_zero]
    change ∫ y, h (qSurj y) ∂L.meas = ∫ z, h z ∂ν
    rw [← integral_map qSurj.continuous.aemeasurable h.continuous.aestronglyMeasurable, L.map_eq]
  have hΛ₂_mem : StrongDual.toWeakDual Λ₂ ∈ liftFiber ν := by
    refine ⟨hΛ₂_pos, fun h => ?_⟩
    change Λμ (compQReal h) - (1 / 2 : ℝ) * (Λρ (compQReal h) - Λρ' (compQReal h)) = ∫ z, h z ∂ν
    rw [hρ_eq_ρ'_comp h, sub_self, mul_zero, sub_zero]
    change ∫ y, h (qSurj y) ∂L.meas = ∫ z, h z ∂ν
    rw [← integral_map qSurj.continuous.aemeasurable h.continuous.aestronglyMeasurable, L.map_eq]
  have hseg : StrongDual.toWeakDual Λμ ∈
      openSegment ℝ (StrongDual.toWeakDual Λ₁) (StrongDual.toWeakDual Λ₂) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply WeakDual.toStrongDual.injective
    ext a
    change (1 / 2 : ℝ) * (Λμ a + (1 / 2 : ℝ) * (Λρ a - Λρ' a)) +
      (1 / 2 : ℝ) * (Λμ a - (1 / 2 : ℝ) * (Λρ a - Λρ' a)) = Λμ a
    ring
  have hEq1 : StrongDual.toWeakDual Λ₁ = StrongDual.toWeakDual Λμ :=
    L.isExtreme.2 hΛ₁_mem hΛ₂_mem hseg
  have hdual_eq : Λρ = Λρ' := by
    ext a
    have h1 := congrArg (fun f : WeakDual ℝ C(BetaN, ℝ) => f a) hEq1
    change Λμ a + (1 / 2 : ℝ) * (Λρ a - Λρ' a) = Λμ a at h1
    linarith
  have hmeas_eq : ρ = ρ' := by
    refine Measure.ext_of_integral_eq_on_compactlySupported (fun f => ?_)
    exact congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ f.toContinuousMap) hdual_eq
  have hpull : (g ∘ qSurj) =ᵐ[L.meas] (fun y => σ.rnDeriv ν (qSurj y)) := by
    have hqmp : Measure.QuasiMeasurePreserving qSurj L.meas ν :=
      ⟨qSurj.continuous.measurable, by rw [L.map_eq]⟩
    exact hqmp.ae_eq_comp hg_ae
  exact hmeas_eq.trans (withDensity_congr_ae hpull)

private lemma douglas_of_ac {ν : Measure Cantor} [IsFiniteMeasure ν] [ν.Regular]
    (L : ExtremeLift ν) {ρ : Measure BetaN} [IsFiniteMeasure ρ] (hρac : ρ ≪ L.meas) :
    ρ = L.meas.withDensity (fun y => (ρ.map qSurj).rnDeriv ν (qSurj y)) := by
  have : IsFiniteMeasure L.meas := L.isFin
  have : L.meas.Regular := L.isReg
  let h : BetaN → ℝ≥0∞ := ρ.rnDeriv L.meas
  let fn : ℕ → BetaN → ℝ≥0∞ := fun n y => min 1 (h y - n)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    measurable_const.min ((Measure.measurable_rnDeriv ρ L.meas).sub measurable_const)
  have hfn_sum : h = fun y => ∑' n : ℕ, fn n y := by
    funext y; exact ennreal_eq_tsum_min_one_sub (h y)
  let ρn : ℕ → Measure BetaN := fun n => L.meas.withDensity (fn n)
  have hρn_le : ∀ n, ρn n ≤ L.meas := by
    intro n s
    calc ρn n s ≤ (L.meas.withDensity (fun _ => 1)) s :=
          withDensity_mono (ae_of_all L.meas fun y => min_le_left _ _) s
      _ = L.meas s := by simp
  have hρ_sum : ρ = Measure.sum ρn := by
    rw [← Measure.withDensity_rnDeriv_eq ρ L.meas hρac]
    change L.meas.withDensity h = Measure.sum (fun n => L.meas.withDensity (fn n))
    conv_lhs => rw [hfn_sum]
    exact withDensity_tsum_apply L.meas hfn_meas
  have hρn_eq : ∀ n, ρn n = L.meas.withDensity (fun y => ((ρn n).map qSurj).rnDeriv ν (qSurj y)) :=
    fun n => douglas_of_le L (hρn_le n)
  have hmap_sum : ρ.map qSurj = Measure.sum (fun n => (ρn n).map qSurj) := by
    rw [hρ_sum, Measure.map_sum qSurj.continuous.aemeasurable]
  have hρ_map_ac : ρ.map qSurj ≪ ν := by
    rw [← L.map_eq]
    exact Measure.AbsolutelyContinuous.map hρac qSurj.continuous.measurable
  have hρn_map_ac : ∀ n, (ρn n).map qSurj ≪ ν := by
    intro n
    rw [← L.map_eq]
    exact Measure.AbsolutelyContinuous.map (Measure.absolutelyContinuous_of_le (hρn_le n))
      qSurj.continuous.measurable
  have hsum_dens_eq :
      ν.withDensity (fun z => ∑' n : ℕ, ((ρn n).map qSurj).rnDeriv ν z) =
      ν.withDensity ((ρ.map qSurj).rnDeriv ν) := by
    rw [withDensity_tsum_apply ν (fun n => Measure.measurable_rnDeriv _ _)]
    have hterm : ∀ n, ν.withDensity (((ρn n).map qSurj).rnDeriv ν) = (ρn n).map qSurj :=
      fun n => Measure.withDensity_rnDeriv_eq _ _ (hρn_map_ac n)
    simp_rw [hterm]
    rw [← hmap_sum, Measure.withDensity_rnDeriv_eq _ _ hρ_map_ac]
  have hae_z : (fun z => ∑' n : ℕ, ((ρn n).map qSurj).rnDeriv ν z) =ᵐ[ν]
      (ρ.map qSurj).rnDeriv ν := by
    have h1 := Measure.rnDeriv_withDensity ν
      (Measurable.tsum (L := SummationFilter.unconditional ℕ)
        (fun n => Measure.measurable_rnDeriv ((ρn n).map qSurj) ν))
    have h2 := Measure.rnDeriv_withDensity ν (Measure.measurable_rnDeriv (ρ.map qSurj) ν)
    rw [hsum_dens_eq] at h1
    exact h1.symm.trans h2
  have hae_y : (fun y => ∑' n : ℕ, ((ρn n).map qSurj).rnDeriv ν (qSurj y)) =ᵐ[L.meas]
      (fun y => (ρ.map qSurj).rnDeriv ν (qSurj y)) := by
    have hqmp : Measure.QuasiMeasurePreserving qSurj L.meas ν :=
      ⟨qSurj.continuous.measurable, by rw [L.map_eq]⟩
    exact hqmp.ae_eq_comp hae_z
  have h1 : Measure.sum ρn = Measure.sum (fun n =>
      L.meas.withDensity (fun y => ((ρn n).map qSurj).rnDeriv ν (qSurj y))) := by
    congr 1; funext n; exact hρn_eq n
  have h2 := (withDensity_tsum_apply L.meas
    (fun n => (Measure.measurable_rnDeriv ((ρn n).map qSurj) ν).comp qSurj.continuous.measurable)).symm
  exact hρ_sum.trans (h1.trans (h2.trans (withDensity_congr_ae hae_y)))

end ExtremeLifts

/-! ### Part E: Maximal singular family and the positive measure projection (PPlus, JPlus) -/

section ACGeneric

private noncomputable def acPart {X : Type*} [MeasurableSpace X] (σ ν : Measure X) : Measure X :=
  ν.withDensity (σ.rnDeriv ν)

private lemma acPart_le {X : Type*} [MeasurableSpace X] (σ ν : Measure X) :
    acPart σ ν ≤ σ := Measure.withDensity_rnDeriv_le σ ν

private lemma acPart_ac {X : Type*} [MeasurableSpace X] (σ ν : Measure X) :
    acPart σ ν ≪ ν := withDensity_absolutelyContinuous ν _

private lemma withDensity_const_mul {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (c : ℝ≥0∞) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ν.withDensity (fun x => c * f x) = c • ν.withDensity f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.smul_apply, withDensity_apply _ hs,
    lintegral_const_mul _ hf, smul_eq_mul]

private lemma mutuallySingular_smul_left {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : μ ⟂ₘ ν) (c : ℝ≥0∞) : (c • μ) ⟂ₘ ν := by
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs, by simp [h1], h2⟩

private lemma acPart_add {X : Type*} [MeasurableSpace X] (σ₁ σ₂ ν : Measure X)
    [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] [IsFiniteMeasure ν] :
    acPart (σ₁ + σ₂) ν = acPart σ₁ ν + acPart σ₂ ν := by
  dsimp only [acPart]
  rw [withDensity_congr_ae (Measure.rnDeriv_add σ₁ σ₂ ν)]
  change ν.withDensity (fun x => σ₁.rnDeriv ν x + σ₂.rnDeriv ν x) = _
  exact withDensity_add_apply ν (Measure.measurable_rnDeriv σ₁ ν)

private lemma acPart_smul {X : Type*} [MeasurableSpace X] (c : ℝ≥0) (σ ν : Measure X)
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] :
    acPart ((c : ℝ≥0∞) • σ) ν = (c : ℝ≥0∞) • acPart σ ν := by
  have hdec : (c : ℝ≥0∞) • σ = (c : ℝ≥0∞) • σ.singularPart ν +
      ν.withDensity (fun x => (c : ℝ≥0∞) * σ.rnDeriv ν x) := by
    rw [withDensity_const_mul ν (c : ℝ≥0∞) (Measure.measurable_rnDeriv σ ν), ← smul_add,
      Measure.singularPart_add_rnDeriv]
  have hsing : (c : ℝ≥0∞) • σ.singularPart ν ⟂ₘ ν :=
    mutuallySingular_smul_left (Measure.mutuallySingular_singularPart σ ν) (c : ℝ≥0∞)
  have hrn : ((c : ℝ≥0∞) • σ).rnDeriv ν =ᵐ[ν] fun x => (c : ℝ≥0∞) * σ.rnDeriv ν x :=
    (Measure.eq_rnDeriv (measurable_const.mul (Measure.measurable_rnDeriv σ ν)) hsing hdec).symm
  dsimp only [acPart]
  rw [withDensity_congr_ae hrn, withDensity_const_mul ν (c : ℝ≥0∞) (Measure.measurable_rnDeriv σ ν)]

private lemma acPart_of_ac {X : Type*} [MeasurableSpace X] {σ ν : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] (h : σ ≪ ν) :
    acPart σ ν = σ := Measure.withDensity_rnDeriv_eq σ ν h

private lemma acPart_of_mutuallySingular {X : Type*} [MeasurableSpace X] {σ ν : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] (h : σ ⟂ₘ ν) :
    acPart σ ν = 0 := by
  dsimp only [acPart]
  have hrn : σ.rnDeriv ν =ᵐ[ν] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular h Measure.AbsolutelyContinuous.rfl
  rw [withDensity_congr_ae hrn, withDensity_zero]

private lemma sum_acPart_le_of_pairwise {X ι : Type*} [MeasurableSpace X]
    {μ : ι → Measure X} (hpair : Pairwise (fun i j => μ i ⟂ₘ μ j))
    (σ : Measure X) (S : Finset ι) :
    ∑ i ∈ S, acPart σ (μ i) ≤ σ := by
  classical
  have hex : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ D : Set X, MeasurableSet D ∧ μ p.1 Dᶜ = 0 ∧ μ p.2 D = 0 := by
    intro p hne
    obtain ⟨s, hs, h1, h2⟩ := hpair hne
    exact ⟨sᶜ, hs.compl, by simpa using h1, h2⟩
  let D (i j : ι) : Set X := if h : i ≠ j then Classical.choose (hex (i, j) h) else univ
  have hD_meas : ∀ i j, MeasurableSet (D i j) := by
    intro i j
    dsimp only [D]
    split_ifs with h
    · exact (Classical.choose_spec (hex (i, j) h)).1
    · exact MeasurableSet.univ
  have hD_compl : ∀ i j, i ≠ j → μ i (D i j)ᶜ = 0 := by
    intro i j h
    dsimp only [D]
    rw [dif_pos h]
    exact (Classical.choose_spec (hex (i, j) h)).2.1
  have hD_zero : ∀ i j, i ≠ j → μ j (D i j) = 0 := by
    intro i j h
    dsimp only [D]
    rw [dif_pos h]
    exact (Classical.choose_spec (hex (i, j) h)).2.2
  let A (i : ι) : Set X :=
    (⋂ j ∈ S.erase i, D i j) \ (⋃ j ∈ S.erase i, D j i)
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
    (MeasurableSet.biInter (S.erase i).countable_toSet (fun j _ => hD_meas i j)).diff
      (MeasurableSet.biUnion (S.erase i).countable_toSet (fun j _ => hD_meas j i))
  have hA_disj : (S : Set ι).PairwiseDisjoint A := by
    intro i hi j hj hij
    change Disjoint (A i) (A j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : x ∈ D i j := mem_iInter₂.mp hxi.1 j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
    have h2 : x ∉ ⋃ k ∈ S.erase j, D k j := hxj.2
    exact h2 (mem_biUnion (Finset.mem_erase.mpr ⟨hij, hi⟩) h1)
  have hA_compl : ∀ i ∈ S, μ i (A i)ᶜ = 0 := by
    intro i _
    have hsub : (A i)ᶜ ⊆ (⋃ j ∈ S.erase i, (D i j)ᶜ) ∪ (⋃ j ∈ S.erase i, D j i) := by
      intro x hx
      by_cases h1 : x ∈ ⋂ j ∈ S.erase i, D i j
      · refine Or.inr ?_
        by_contra h2
        exact hx ⟨h1, h2⟩
      · refine Or.inl ?_
        simp only [mem_iInter, not_forall] at h1
        obtain ⟨j, hj, hnot⟩ := h1
        exact mem_biUnion hj hnot
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · change μ i (⋃ j ∈ (S.erase i : Set ι), (D i j)ᶜ) = 0
      rw [measure_biUnion_null_iff (S.erase i).countable_toSet]
      intro j hj
      exact hD_compl i j (Finset.ne_of_mem_erase hj).symm
    · change μ i (⋃ j ∈ (S.erase i : Set ι), D j i) = 0
      rw [measure_biUnion_null_iff (S.erase i).countable_toSet]
      intro j hj
      exact hD_zero j i (Finset.ne_of_mem_erase hj)
  intro s
  have hle_ind : ∀ i ∈ S, acPart σ (μ i) s ≤ σ (s ∩ A i) := by
    intro i hi
    have hcompl_zero : acPart σ (μ i) (A i)ᶜ = 0 := acPart_ac σ (μ i) (hA_compl i hi)
    have h1 : acPart σ (μ i) s ≤ acPart σ (μ i) (s ∩ A i) + acPart σ (μ i) (A i)ᶜ := by
      calc acPart σ (μ i) s ≤ acPart σ (μ i) ((s ∩ A i) ∪ (A i)ᶜ) :=
            measure_mono (fun x hx => by by_cases h : x ∈ A i <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr h])
        _ ≤ acPart σ (μ i) (s ∩ A i) + acPart σ (μ i) (A i)ᶜ := measure_union_le _ _
    rw [hcompl_zero, add_zero] at h1
    exact h1.trans (acPart_le σ (μ i) (s ∩ A i))
  calc (∑ i ∈ S, acPart σ (μ i)) s = ∑ i ∈ S, acPart σ (μ i) s := by simp
    _ ≤ ∑ i ∈ S, σ (s ∩ A i) := Finset.sum_le_sum hle_ind
    _ = ∑ i ∈ S, (σ.restrict s) (A i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Measure.restrict_apply (hA_meas i), inter_comm]
    _ = (σ.restrict s) (⋃ i ∈ S, A i) :=
        (measure_biUnion_finset hA_disj (fun i _ => hA_meas i)).symm
    _ ≤ (σ.restrict s) univ := measure_mono (subset_univ _)
    _ = σ s := Measure.restrict_apply_univ s

private lemma countable_acSupp {X ι : Type*} [MeasurableSpace X]
    {μ : ι → Measure X} (hpair : Pairwise (fun i j => μ i ⟂ₘ μ j))
    (σ : Measure X) [IsFiniteMeasure σ] :
    { i : ι | acPart σ (μ i) ≠ 0 }.Countable := by
  have hEq : { i : ι | acPart σ (μ i) ≠ 0 } =
      ⋃ n : ℕ, { i : ι | ((n + 1 : ℝ≥0∞)⁻¹) ≤ acPart σ (μ i) univ } := by
    ext i
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hi
      have hpos : acPart σ (μ i) univ ≠ 0 := by
        intro h0
        exact hi (Measure.measure_univ_eq_zero.mp h0)
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos
      exact ⟨n, le_trans (ENNReal.inv_le_inv.mpr (by norm_cast; omega)) hn.le⟩
    · rintro ⟨n, hn⟩ h0
      rw [h0] at hn
      simp only [Measure.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero] at hn
      exact ENNReal.inv_ne_zero.mpr (by simp) hn
  rw [hEq]
  refine Set.countable_iUnion (fun n => ?_)
  by_contra hinf
  have h_inf : ({ i : ι | ((n + 1 : ℝ≥0∞)⁻¹) ≤ acPart σ (μ i) univ }).Infinite :=
    Set.not_finite.mp (fun hf => hinf hf.countable)
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (measure_ne_top σ univ)
  obtain ⟨F, hFsub, hFcard⟩ := h_inf.exists_subset_card_eq ((n + 1) * M)
  have hsum_le : ∑ i ∈ F, acPart σ (μ i) univ ≤ σ univ := by
    have := sum_acPart_le_of_pairwise hpair σ F univ
    simpa using this
  have hle_sum : (M : ℝ≥0∞) ≤ ∑ i ∈ F, acPart σ (μ i) univ := by
    calc (M : ℝ≥0∞) = ((n + 1 : ℝ≥0∞) * (M : ℝ≥0∞)) * ((n + 1 : ℝ≥0∞)⁻¹) := by
          rw [mul_comm (n + 1 : ℝ≥0∞) (M : ℝ≥0∞), mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      _ = (F.card : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹) := by
          rw [hFcard, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      _ = ∑ _i ∈ F, ((n + 1 : ℝ≥0∞)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, acPart σ (μ i) univ := Finset.sum_le_sum (fun i hi => hFsub hi)
  exact not_lt_of_ge (hle_sum.trans hsum_le) hM

private noncomputable def acSum {X ι : Type*} [MeasurableSpace X]
    (μ : ι → Measure X) (σ : Measure X) : Measure X :=
  Measure.sum (fun i : { i : ι // acPart σ (μ i) ≠ 0 } => acPart σ (μ i.1))

private lemma acSum_eq_sum_of_subset {X ι : Type*} [MeasurableSpace X]
    (μ : ι → Measure X) (σ : Measure X) {C : Set ι}
    (hsub : { i : ι | acPart σ (μ i) ≠ 0 } ⊆ C) :
    acSum μ σ = Measure.sum (fun i : C => acPart σ (μ i.1)) := by
  ext s hs
  rw [acSum, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let f : ι → ℝ≥0∞ := fun i => acPart σ (μ i) s
  have h1 : (∑' i : { i : ι // acPart σ (μ i) ≠ 0 }, f i.1) = ∑' i : ι, f i := by
    refine tsum_subtype_eq_of_support_subset ?_
    intro i hi
    simp only [Function.mem_support, f] at hi
    intro h0
    rw [h0] at hi
    exact hi rfl
  have h2 : (∑' i : C, f i.1) = ∑' i : ι, f i := by
    refine tsum_subtype_eq_of_support_subset ?_
    intro i hi
    apply hsub
    simp only [Function.mem_support, f] at hi
    intro h0
    rw [h0] at hi
    exact hi rfl
  exact h1.trans h2.symm

private lemma acSum_le {X ι : Type*} [MeasurableSpace X]
    {μ : ι → Measure X} (hpair : Pairwise (fun i j => μ i ⟂ₘ μ j))
    (σ : Measure X) : acSum μ σ ≤ σ := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [acSum, Measure.sum_apply _ hs]
  refine ENNReal.summable.tsum_le_of_sum_le (fun F => ?_)
  classical
  let S : Finset ι := F.image Subtype.val
  have h1 : ∑ i ∈ S, acPart σ (μ i) s = ∑ i ∈ F, acPart σ (μ i.1) s :=
    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
  rw [← h1]
  have := sum_acPart_le_of_pairwise hpair σ S s
  simpa using this

private lemma acSum_add {X ι : Type*} [MeasurableSpace X]
    {μ : ι → Measure X} (hfin : ∀ i, IsFiniteMeasure (μ i))
    (σ₁ σ₂ : Measure X) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] :
    acSum μ (σ₁ + σ₂) = acSum μ σ₁ + acSum μ σ₂ := by
  let C : Set ι := { i | acPart σ₁ (μ i) ≠ 0 } ∪ { i | acPart σ₂ (μ i) ≠ 0 }
  have hsub1 : { i | acPart σ₁ (μ i) ≠ 0 } ⊆ C := subset_union_left
  have hsub2 : { i | acPart σ₂ (μ i) ≠ 0 } ⊆ C := subset_union_right
  have hsub12 : { i | acPart (σ₁ + σ₂) (μ i) ≠ 0 } ⊆ C := by
    intro i hi
    by_contra hnot
    simp only [C, mem_union, mem_ofPred_eq, not_or, not_ne_iff] at hnot
    simp only [mem_ofPred_eq] at hi
    have := hfin i
    rw [acPart_add σ₁ σ₂ (μ i), hnot.1, hnot.2, add_zero] at hi
    exact hi rfl
  rw [acSum_eq_sum_of_subset μ (σ₁ + σ₂) hsub12, acSum_eq_sum_of_subset μ σ₁ hsub1,
    acSum_eq_sum_of_subset μ σ₂ hsub2, Measure.sum_add_sum]
  congr 1
  funext i
  have := hfin i.1
  exact acPart_add σ₁ σ₂ (μ i.1)

private lemma acSum_smul {X ι : Type*} [MeasurableSpace X]
    {μ : ι → Measure X} (hfin : ∀ i, IsFiniteMeasure (μ i))
    (c : ℝ≥0) (σ : Measure X) [IsFiniteMeasure σ] :
    acSum μ ((c : ℝ≥0∞) • σ) = (c : ℝ≥0∞) • acSum μ σ := by
  let C : Set ι := { i | acPart σ (μ i) ≠ 0 }
  have hsub : { i | acPart ((c : ℝ≥0∞) • σ) (μ i) ≠ 0 } ⊆ C := by
    intro i hi
    by_contra hnot
    simp only [C, mem_ofPred_eq, not_ne_iff] at hnot
    simp only [mem_ofPred_eq] at hi
    have := hfin i
    rw [acPart_smul c σ (μ i), hnot, smul_zero] at hi
    exact hi rfl
  rw [acSum_eq_sum_of_subset μ ((c : ℝ≥0∞) • σ) hsub, acSum_eq_sum_of_subset μ σ Subset.rfl]
  ext s hs
  rw [Measure.smul_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, smul_eq_mul]
  change ∑' i : C, (acPart ((c : ℝ≥0∞) • σ) (μ i.1)) s =
    (c : ℝ≥0∞) * ∑' i : C, (acPart σ (μ i.1)) s
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext i
  have := hfin i.1
  rw [acPart_smul c σ (μ i.1), Measure.smul_apply, smul_eq_mul]

private lemma acPart_sum_of_mutuallySingular {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {f : ι → Measure X} {ν : Measure X} [IsFiniteMeasure (Measure.sum f)] [IsFiniteMeasure ν]
    (i₀ : ι) (hac : f i₀ ≪ ν) (hsing : ∀ i, i ≠ i₀ → f i ⟂ₘ ν) :
    acPart (Measure.sum f) ν = f i₀ := by
  classical
  let rest : Measure X := Measure.sum (fun i : { i : ι // i ≠ i₀ } => f i.1)
  have hsplit : Measure.sum f = f i₀ + rest := by
    ext s hs
    rw [Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    have h1 := ENNReal.tsum_eq_add_tsum_ite (f := fun i => f i s) i₀
    rw [h1]
    congr 1
    let g : ι → ℝ≥0∞ := fun i => if i = i₀ then 0 else f i s
    have h2 : (∑' i : { i : ι // i ≠ i₀ }, f i.1 s) = ∑' i : { i : ι // i ≠ i₀ }, g i.1 := by
      congr 1; funext i; simp [g, i.2]
    rw [h2]
    refine (tsum_subtype_eq_of_support_subset (s := { i | i ≠ i₀ }) (f := g) ?_).symm
    intro i hi
    simp only [Function.mem_support, g] at hi
    intro heq
    rw [if_pos heq] at hi
    exact hi rfl
  have : IsFiniteMeasure (f i₀) :=
    isFiniteMeasure_of_le (Measure.sum f) (hsplit ▸ Measure.le_add_right le_rfl)
  have : IsFiniteMeasure rest :=
    isFiniteMeasure_of_le (Measure.sum f) (hsplit ▸ Measure.le_add_left le_rfl)
  have hrest_sing : rest ⟂ₘ ν := Measure.MutuallySingular.sum_left.mpr (fun i => hsing i.1 i.2)
  rw [hsplit, acPart_add (f i₀) rest ν, acPart_of_ac hac, acPart_of_mutuallySingular hrest_sing,
    add_zero]

private lemma acPart_sum_eq_zero_of_mutuallySingular {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {f : ι → Measure X} {ν : Measure X} [IsFiniteMeasure (Measure.sum f)] [IsFiniteMeasure ν]
    (hsing : ∀ i, f i ⟂ₘ ν) :
    acPart (Measure.sum f) ν = 0 :=
  acPart_of_mutuallySingular (Measure.MutuallySingular.sum_left.mpr hsing)

private def IsSingularFamily (ℱ : Set (Measure Cantor)) : Prop :=
  (∀ ν ∈ ℱ, IsFiniteMeasure ν ∧ ν.Regular ∧ ν ≠ 0) ∧
    ℱ.Pairwise Measure.MutuallySingular

private lemma exists_maximal_singular_family :
    ∃ ℱ : Set (Measure Cantor), IsSingularFamily ℱ ∧
      ∀ 𝒢 : Set (Measure Cantor), IsSingularFamily 𝒢 → ℱ ⊆ 𝒢 → ℱ = 𝒢 := by
  have hzorn := zorn_subset { ℱ : Set (Measure Cantor) | IsSingularFamily ℱ } (fun c hc hchain => ?_)
  · obtain ⟨ℱ, hmax⟩ := hzorn
    exact ⟨ℱ, hmax.prop, fun 𝒢 h𝒢 hsub => hmax.eq_of_subset h𝒢 hsub⟩
  · refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro ν hν
      obtain ⟨s, hsc, hνs⟩ := mem_sUnion.mp hν
      exact (hc hsc).1 ν hνs
    · intro ν₁ hν₁ ν₂ hν₂ hne
      obtain ⟨s₁, hs₁c, hν₁s⟩ := mem_sUnion.mp hν₁
      obtain ⟨s₂, hs₂c, hν₂s⟩ := mem_sUnion.mp hν₂
      rcases hchain.total hs₁c hs₂c with h12 | h21
      · exact (hc hs₂c).2 (h12 hν₁s) hν₂s hne
      · exact (hc hs₁c).2 hν₁s (h21 hν₂s) hne

end ACGeneric

section MeasureProjection

variable [MeasurableSpace BetaN] [BorelSpace BetaN]

private structure MeasureProjData [MeasurableSpace BetaN] [BorelSpace BetaN] where
  PPlus : Measure BetaN → Measure BetaN
  JPlus : Measure Cantor → Measure BetaN
  PPlus_le : ∀ μ, PPlus μ ≤ μ
  PPlus_fin : ∀ μ, IsFiniteMeasure μ → IsFiniteMeasure (PPlus μ)
  PPlus_reg : ∀ μ, IsFiniteMeasure μ → μ.Regular → (PPlus μ).Regular
  PPlus_add : ∀ μ₁ μ₂, IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ →
    PPlus (μ₁ + μ₂) = PPlus μ₁ + PPlus μ₂
  PPlus_smul : ∀ (c : ℝ≥0) μ, IsFiniteMeasure μ →
    PPlus ((c : ℝ≥0∞) • μ) = (c : ℝ≥0∞) • PPlus μ
  JPlus_fin : ∀ σ, IsFiniteMeasure σ → IsFiniteMeasure (JPlus σ)
  JPlus_reg : ∀ σ, IsFiniteMeasure σ → σ.Regular → (JPlus σ).Regular
  JPlus_add : ∀ σ₁ σ₂, IsFiniteMeasure σ₁ → IsFiniteMeasure σ₂ →
    JPlus (σ₁ + σ₂) = JPlus σ₁ + JPlus σ₂
  JPlus_smul : ∀ (c : ℝ≥0) σ, IsFiniteMeasure σ →
    JPlus ((c : ℝ≥0∞) • σ) = (c : ℝ≥0∞) • JPlus σ
  map_JPlus : ∀ σ, IsFiniteMeasure σ → σ.Regular → (JPlus σ).map qSurj = σ
  PPlus_JPlus : ∀ σ, IsFiniteMeasure σ → σ.Regular → PPlus (JPlus σ) = JPlus σ
  JPlus_map_PPlus : ∀ μ, IsFiniteMeasure μ → μ.Regular → JPlus ((PPlus μ).map qSurj) = PPlus μ

private noncomputable def buildMeasureProjData : MeasureProjData := by
  classical
  let ℱ : Set (Measure Cantor) := Classical.choose exists_maximal_singular_family
  have hℱ_spec := Classical.choose_spec exists_maximal_singular_family
  have hℱ_sing : IsSingularFamily ℱ := hℱ_spec.1
  have hℱ_max : ∀ 𝒢 : Set (Measure Cantor), IsSingularFamily 𝒢 → ℱ ⊆ 𝒢 → ℱ = 𝒢 := hℱ_spec.2
  have hℱ_fin : ∀ ν : ↥ℱ, IsFiniteMeasure ν.1 := fun ν => (hℱ_sing.1 ν.1 ν.2).1
  have hℱ_reg : ∀ ν : ↥ℱ, ν.1.Regular := fun ν => (hℱ_sing.1 ν.1 ν.2).2.1
  have hℱ_pair : Pairwise (fun (ν₁ ν₂ : ↥ℱ) => ν₁.1 ⟂ₘ ν₂.1) := fun a b hab =>
    hℱ_sing.2 a.2 b.2 (fun h => hab (Subtype.ext h))
  have hacSum_eq : ∀ σ : Measure Cantor, IsFiniteMeasure σ → σ.Regular →
      acSum (fun ν : ↥ℱ => ν.1) σ = σ := by
    intro σ hσfin hσreg
    have : IsFiniteMeasure σ := hσfin
    have : σ.Regular := hσreg
    have hle : acSum (fun ν : ↥ℱ => ν.1) σ ≤ σ := acSum_le hℱ_pair σ
    have : IsFiniteMeasure (acSum (fun ν : ↥ℱ => ν.1) σ) := isFiniteMeasure_of_le σ hle
    let ρ : Measure Cantor := σ - acSum (fun ν : ↥ℱ => ν.1) σ
    have hadd : ρ + acSum (fun ν : ↥ℱ => ν.1) σ = σ := Measure.sub_add_cancel_of_le hle
    have hρle : ρ ≤ σ := hadd ▸ Measure.le_add_right le_rfl
    have hρfin : IsFiniteMeasure ρ := isFiniteMeasure_of_le σ hρle
    have hρreg : ρ.Regular := regular_of_le hρle
    have hρ_sing : ∀ ν ∈ ℱ, ρ ⟂ₘ ν := by
      intro ν hν
      have : IsFiniteMeasure ν := hℱ_fin ⟨ν, hν⟩
      have : σ.HaveLebesgueDecomposition ν :=
        @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ σ ν hσfin (hℱ_fin ⟨ν, hν⟩)
      by_cases h0 : acPart σ ν = 0
      · have hσs : σ = σ.singularPart ν := by
          have := Measure.singularPart_add_rnDeriv σ ν
          change σ.singularPart ν + acPart σ ν = σ at this
          rw [h0, add_zero] at this
          exact this.symm
        exact (Measure.mutuallySingular_singularPart σ ν).mono_ac
          (Measure.absolutelyContinuous_of_le (hσs ▸ hρle)) Measure.AbsolutelyContinuous.rfl
      · have hac_le_sum : acPart σ ν ≤ acSum (fun x : ↥ℱ => x.1) σ := by
          refine Measure.le_iff.mpr (fun s hs => ?_)
          rw [acSum, Measure.sum_apply _ hs]
          exact ENNReal.le_tsum (⟨⟨ν, hν⟩, h0⟩ : { i : ↥ℱ // acPart σ i.1 ≠ 0 })
        have hρle_sing : ρ ≤ σ.singularPart ν := by
          intro s
          have h1 : ρ s + acPart σ ν s ≤ σ.singularPart ν s + acPart σ ν s := by
            calc ρ s + acPart σ ν s ≤ ρ s + acSum (fun x : ↥ℱ => x.1) σ s :=
                  add_le_add_right (hac_le_sum s) _
              _ = (ρ + acSum (fun x : ↥ℱ => x.1) σ) s := (Measure.add_apply _ _ _).symm
              _ = σ s := by rw [hadd]
              _ = σ.singularPart ν s + acPart σ ν s := by
                  have hdec := congrArg (fun m : Measure Cantor => m s)
                    (Measure.singularPart_add_rnDeriv σ ν)
                  rw [Measure.add_apply] at hdec
                  exact hdec.symm
          have : IsFiniteMeasure (acPart σ ν) := isFiniteMeasure_of_le σ (acPart_le σ ν)
          exact ENNReal.le_of_add_le_add_right (measure_ne_top (acPart σ ν) s) h1
        exact (Measure.mutuallySingular_singularPart σ ν).mono_ac
          (Measure.absolutelyContinuous_of_le hρle_sing) Measure.AbsolutelyContinuous.rfl
    have hρ0 : ρ = 0 := by
      by_contra hne
      have hρ_not_mem : ρ ∉ ℱ := by
        intro hmem
        obtain ⟨s, hs, h1, h2⟩ := hρ_sing ρ hmem
        have huniv : ρ univ = 0 := by
          rw [← union_compl_self s, measure_union disjoint_compl_right hs.compl, h1, h2, add_zero]
        exact hne (Measure.measure_univ_eq_zero.mp huniv)
      have h𝒢_sing : IsSingularFamily (insert ρ ℱ) := by
        refine ⟨?_, ?_⟩
        · rintro μ (rfl | hμ)
          · exact ⟨hρfin, hρreg, hne⟩
          · exact hℱ_sing.1 μ hμ
        · intro μ₁ h₁ μ₂ h₂ h12
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · exact absurd rfl h12
          · exact hρ_sing μ₂ h₂
          · exact (hρ_sing μ₁ h₁).symm
          · exact hℱ_sing.2 h₁ h₂ h12
      have hEq := hℱ_max (insert ρ ℱ) h𝒢_sing (subset_insert ρ ℱ)
      exact hρ_not_mem (hEq ▸ mem_insert ρ ℱ)
    rw [hρ0, zero_add] at hadd
    exact hadd
  let L : ∀ ν : ↥ℱ, ExtremeLift ν.1 := fun ν =>
    letI := hℱ_fin ν
    letI := hℱ_reg ν
    chooseExtremeLift ν.1
  let lift : ↥ℱ → Measure BetaN := fun ν => (L ν).meas
  have hlift_fin : ∀ ν : ↥ℱ, IsFiniteMeasure (lift ν) := fun ν => (L ν).isFin
  have hlift_reg : ∀ ν : ↥ℱ, (lift ν).Regular := fun ν => (L ν).isReg
  have hlift_map : ∀ ν : ↥ℱ, (lift ν).map qSurj = ν.1 := fun ν => (L ν).map_eq
  have hlift_pair : Pairwise (fun (ν₁ ν₂ : ↥ℱ) => lift ν₁ ⟂ₘ lift ν₂) := by
    intro a b hab
    obtain ⟨s, hs, h1, h2⟩ := hℱ_pair hab
    refine ⟨qSurj ⁻¹' s, qSurj.continuous.measurable hs, ?_, ?_⟩
    · rw [← Measure.map_apply qSurj.continuous.measurable hs, hlift_map a]; exact h1
    · rw [← preimage_compl, ← Measure.map_apply qSurj.continuous.measurable hs.compl, hlift_map b]
      exact h2
  let PPlus : Measure BetaN → Measure BetaN := acSum lift
  let JTerm (σ : Measure Cantor) (ν : ↥ℱ) : Measure BetaN :=
    (lift ν).withDensity (fun y => σ.rnDeriv ν.1 (qSurj y))
  have hJTerm_map : ∀ (σ : Measure Cantor) (ν : ↥ℱ),
      (JTerm σ ν).map qSurj = acPart σ ν.1 := by
    intro σ ν
    ext s hs
    rw [Measure.map_apply qSurj.continuous.measurable hs,
      withDensity_apply _ (qSurj.continuous.measurable hs),
      ← setLIntegral_map hs (Measure.measurable_rnDeriv σ ν.1) qSurj.continuous.measurable,
      hlift_map ν, ← withDensity_apply _ hs]
    rfl
  have hJTerm_zero : ∀ (σ : Measure Cantor) (ν : ↥ℱ),
      acPart σ ν.1 = 0 → JTerm σ ν = 0 := by
    intro σ ν h0
    have hmap0 : (JTerm σ ν).map qSurj = 0 := by rw [hJTerm_map, h0]
    have huniv : JTerm σ ν univ = 0 := by
      have := congrArg (fun m : Measure Cantor => m univ) hmap0
      rw [Measure.map_apply qSurj.continuous.measurable MeasurableSet.univ, preimage_univ] at this
      exact this
    exact Measure.measure_univ_eq_zero.mp huniv
  let JPlus (σ : Measure Cantor) : Measure BetaN :=
    Measure.sum (fun ν : { ν : ↥ℱ // acPart σ ν.1 ≠ 0 } => JTerm σ ν.1)
  have hJPlus_eq_sum : ∀ (σ : Measure Cantor) {C : Set ↥ℱ},
      { ν : ↥ℱ | acPart σ ν.1 ≠ 0 } ⊆ C →
      JPlus σ = Measure.sum (fun ν : C => JTerm σ ν.1) := by
    intro σ C hsub
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    let f : ↥ℱ → ℝ≥0∞ := fun ν => JTerm σ ν s
    have h1 : (∑' ν : { ν : ↥ℱ // acPart σ ν.1 ≠ 0 }, f ν.1) = ∑' ν : ↥ℱ, f ν := by
      refine tsum_subtype_eq_of_support_subset ?_
      intro ν hν
      simp only [Function.mem_support, f] at hν
      intro h0
      rw [hJTerm_zero σ ν h0] at hν
      exact hν rfl
    have h2 : (∑' ν : C, f ν.1) = ∑' ν : ↥ℱ, f ν := by
      refine tsum_subtype_eq_of_support_subset ?_
      intro ν hν
      apply hsub
      simp only [Function.mem_support, f] at hν
      intro h0
      rw [hJTerm_zero σ ν h0] at hν
      exact hν rfl
    exact h1.trans h2.symm
  have hmap_JPlus : ∀ σ : Measure Cantor, IsFiniteMeasure σ → σ.Regular →
      (JPlus σ).map qSurj = σ := by
    intro σ hσfin hσreg
    have : IsFiniteMeasure σ := hσfin
    have : Countable { ν : ↥ℱ // acPart σ ν.1 ≠ 0 } := (countable_acSupp hℱ_pair σ).to_subtype
    rw [Measure.map_sum qSurj.continuous.aemeasurable]
    have hterm : (fun ν : { ν : ↥ℱ // acPart σ ν.1 ≠ 0 } => (JTerm σ ν.1).map qSurj) =
        (fun ν : { ν : ↥ℱ // acPart σ ν.1 ≠ 0 } => acPart σ ν.1) := by
      funext ν; exact hJTerm_map σ ν.1
    rw [hterm]
    exact hacSum_eq σ hσfin hσreg
  have hJPlus_fin : ∀ σ : Measure Cantor, IsFiniteMeasure σ → IsFiniteMeasure (JPlus σ) := by
    intro σ hσfin
    have : IsFiniteMeasure σ := hσfin
    constructor
    have huniv : JPlus σ univ = acSum (fun ν : ↥ℱ => ν.1) σ univ := by
      rw [Measure.sum_apply _ MeasurableSet.univ, acSum, Measure.sum_apply _ MeasurableSet.univ]
      congr 1; funext ν
      have := congrArg (fun m : Measure Cantor => m univ) (hJTerm_map σ ν.1)
      rw [Measure.map_apply qSurj.continuous.measurable MeasurableSet.univ, preimage_univ] at this
      exact this
    rw [huniv]
    exact (acSum_le hℱ_pair σ univ).trans_lt (measure_lt_top σ univ)
  have hJPlus_reg : ∀ σ : Measure Cantor, IsFiniteMeasure σ → σ.Regular → (JPlus σ).Regular := by
    intro σ hσfin _
    have : IsFiniteMeasure σ := hσfin
    have : IsFiniteMeasure (JPlus σ) := hJPlus_fin σ hσfin
    have : ∀ ν : { ν : ↥ℱ // acPart σ ν.1 ≠ 0 }, (JTerm σ ν.1).InnerRegular := by
      intro ν
      have := hlift_fin ν.1
      have := hlift_reg ν.1
      have hfin_term : IsFiniteMeasure (JTerm σ ν.1) := by
        constructor
        have := congrArg (fun m : Measure Cantor => m univ) (hJTerm_map σ ν.1)
        rw [Measure.map_apply qSurj.continuous.measurable MeasurableSet.univ, preimage_univ] at this
        rw [this]
        exact (acPart_le σ ν.1 univ).trans_lt (measure_lt_top σ univ)
      have : (JTerm σ ν.1).Regular :=
        regular_withDensity ((Measure.measurable_rnDeriv σ ν.1).comp qSurj.continuous.measurable)
          hfin_term
      infer_instance
    have : (JPlus σ).InnerRegular := inferInstance
    infer_instance
  have hJTerm_add : ∀ (σ₁ σ₂ : Measure Cantor), IsFiniteMeasure σ₁ → IsFiniteMeasure σ₂ →
      ∀ (ν : ↥ℱ), JTerm (σ₁ + σ₂) ν = JTerm σ₁ ν + JTerm σ₂ ν := by
    intro σ₁ σ₂ h1 h2 ν
    have : IsFiniteMeasure σ₁ := h1
    have : IsFiniteMeasure σ₂ := h2
    have : IsFiniteMeasure ν.1 := hℱ_fin ν
    have : σ₁.HaveLebesgueDecomposition ν.1 :=
      @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ σ₁ ν.1 h1 (hℱ_fin ν)
    have : σ₂.HaveLebesgueDecomposition ν.1 :=
      @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ σ₂ ν.1 h2 (hℱ_fin ν)
    have hae_z : (fun z => (σ₁ + σ₂).rnDeriv ν.1 z) =ᵐ[ν.1]
        (fun z => σ₁.rnDeriv ν.1 z + σ₂.rnDeriv ν.1 z) :=
      (Measure.rnDeriv_add σ₁ σ₂ ν.1).mono (fun _ hz => hz)
    have hqmp : Measure.QuasiMeasurePreserving qSurj (lift ν) ν.1 :=
      ⟨qSurj.continuous.measurable, by rw [hlift_map ν]⟩
    have hae_y : (fun y => (σ₁ + σ₂).rnDeriv ν.1 (qSurj y)) =ᵐ[lift ν]
        (fun y => σ₁.rnDeriv ν.1 (qSurj y) + σ₂.rnDeriv ν.1 (qSurj y)) :=
      (hqmp.ae_eq_comp hae_z).mono (fun _ hy => hy)
    dsimp only [JTerm]
    rw [withDensity_congr_ae hae_y]
    exact withDensity_add_apply (lift ν)
      (f := fun y => σ₁.rnDeriv ν.1 (qSurj y)) (g := fun y => σ₂.rnDeriv ν.1 (qSurj y))
      ((Measure.measurable_rnDeriv σ₁ ν.1).comp qSurj.continuous.measurable)
  have hJTerm_smul : ∀ (c : ℝ≥0) (σ : Measure Cantor), IsFiniteMeasure σ →
      ∀ (ν : ↥ℱ), JTerm ((c : ℝ≥0∞) • σ) ν = (c : ℝ≥0∞) • JTerm σ ν := by
    intro c σ hσ ν
    have : IsFiniteMeasure σ := hσ
    have : IsFiniteMeasure ν.1 := hℱ_fin ν
    have : σ.HaveLebesgueDecomposition ν.1 :=
      @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ σ ν.1 hσ (hℱ_fin ν)
    have : ((c : ℝ≥0∞) • σ).HaveLebesgueDecomposition ν.1 :=
      @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ _ _
        (isFiniteMeasure_smul_nnreal c σ) (hℱ_fin ν)
    have hdec : (c : ℝ≥0∞) • σ = (c : ℝ≥0∞) • σ.singularPart ν.1 +
        ν.1.withDensity (fun x => (c : ℝ≥0∞) * σ.rnDeriv ν.1 x) := by
      rw [withDensity_const_mul ν.1 (c : ℝ≥0∞) (Measure.measurable_rnDeriv σ ν.1), ← smul_add,
        Measure.singularPart_add_rnDeriv]
    have hsing : (c : ℝ≥0∞) • σ.singularPart ν.1 ⟂ₘ ν.1 :=
      mutuallySingular_smul_left (Measure.mutuallySingular_singularPart σ ν.1) (c : ℝ≥0∞)
    have hae_z : ((c : ℝ≥0∞) • σ).rnDeriv ν.1 =ᵐ[ν.1] fun x => (c : ℝ≥0∞) * σ.rnDeriv ν.1 x :=
      (Measure.eq_rnDeriv (measurable_const.mul (Measure.measurable_rnDeriv σ ν.1)) hsing hdec).symm
    have hqmp : Measure.QuasiMeasurePreserving qSurj (lift ν) ν.1 :=
      ⟨qSurj.continuous.measurable, by rw [hlift_map ν]⟩
    have hae_y : (fun y => ((c : ℝ≥0∞) • σ).rnDeriv ν.1 (qSurj y)) =ᵐ[lift ν]
        (fun y => (c : ℝ≥0∞) * σ.rnDeriv ν.1 (qSurj y)) :=
      (hqmp.ae_eq_comp hae_z).mono (fun _ hy => hy)
    dsimp only [JTerm]
    rw [withDensity_congr_ae hae_y]
    exact withDensity_const_mul (lift ν) (c : ℝ≥0∞)
      (f := fun y => σ.rnDeriv ν.1 (qSurj y))
      ((Measure.measurable_rnDeriv σ ν.1).comp qSurj.continuous.measurable)
  have hJPlus_add : ∀ σ₁ σ₂, IsFiniteMeasure σ₁ → IsFiniteMeasure σ₂ →
      JPlus (σ₁ + σ₂) = JPlus σ₁ + JPlus σ₂ := by
    intro σ₁ σ₂ h1 h2
    have : IsFiniteMeasure σ₁ := h1
    have : IsFiniteMeasure σ₂ := h2
    let C : Set ↥ℱ := { ν | acPart σ₁ ν.1 ≠ 0 } ∪ { ν | acPart σ₂ ν.1 ≠ 0 }
    have hsub12 : { ν : ↥ℱ | acPart (σ₁ + σ₂) ν.1 ≠ 0 } ⊆ C := by
      intro ν hν
      by_contra hnot
      simp only [C, mem_union, mem_ofPred_eq, not_or, not_ne_iff] at hnot
      simp only [mem_ofPred_eq] at hν
      have : IsFiniteMeasure ν.1 := hℱ_fin ν
      rw [acPart_add σ₁ σ₂ ν.1, hnot.1, hnot.2, add_zero] at hν
      exact hν rfl
    rw [hJPlus_eq_sum (σ₁ + σ₂) hsub12, hJPlus_eq_sum σ₁ subset_union_left,
      hJPlus_eq_sum σ₂ subset_union_right, Measure.sum_add_sum]
    congr 1; funext ν
    exact hJTerm_add σ₁ σ₂ h1 h2 ν.1
  have hJPlus_smul : ∀ (c : ℝ≥0) σ, IsFiniteMeasure σ →
      JPlus ((c : ℝ≥0∞) • σ) = (c : ℝ≥0∞) • JPlus σ := by
    intro c σ hσ
    have : IsFiniteMeasure σ := hσ
    let C : Set ↥ℱ := { ν | acPart σ ν.1 ≠ 0 }
    have hsub : { ν : ↥ℱ | acPart ((c : ℝ≥0∞) • σ) ν.1 ≠ 0 } ⊆ C := by
      intro ν hν
      by_contra hnot
      simp only [C, mem_ofPred_eq, not_ne_iff] at hnot
      simp only [mem_ofPred_eq] at hν
      have : IsFiniteMeasure ν.1 := hℱ_fin ν
      rw [acPart_smul c σ ν.1, hnot, smul_zero] at hν
      exact hν rfl
    rw [hJPlus_eq_sum ((c : ℝ≥0∞) • σ) hsub, hJPlus_eq_sum σ Subset.rfl]
    ext s hs
    rw [Measure.smul_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, smul_eq_mul]
    change ∑' ν : C, JTerm ((c : ℝ≥0∞) • σ) ν.1 s = (c : ℝ≥0∞) * ∑' ν : C, JTerm σ ν.1 s
    rw [← ENNReal.tsum_mul_left]
    congr 1; funext ν
    rw [hJTerm_smul c σ hσ ν.1, Measure.smul_apply, smul_eq_mul]
  have hPPlus_JPlus : ∀ σ, IsFiniteMeasure σ → σ.Regular → PPlus (JPlus σ) = JPlus σ := by
    intro σ hσfin _
    have : IsFiniteMeasure σ := hσfin
    have : IsFiniteMeasure (JPlus σ) := hJPlus_fin σ hσfin
    have : Countable { ν : ↥ℱ // acPart σ ν.1 ≠ 0 } := (countable_acSupp hℱ_pair σ).to_subtype
    have hac_eval : ∀ ν₀ : ↥ℱ, acPart (JPlus σ) (lift ν₀) = JTerm σ ν₀ := by
      intro ν₀
      have : IsFiniteMeasure (lift ν₀) := hlift_fin ν₀
      let fJ : { ν : ↥ℱ // acPart σ ν.1 ≠ 0 } → Measure BetaN := fun ν => JTerm σ ν.1
      have : IsFiniteMeasure (Measure.sum fJ) := hJPlus_fin σ hσfin
      change acPart (Measure.sum fJ) (lift ν₀) = JTerm σ ν₀
      by_cases hmem : acPart σ ν₀.1 ≠ 0
      · exact acPart_sum_of_mutuallySingular (f := fJ) (ν := lift ν₀) (i₀ := ⟨ν₀, hmem⟩)
          (withDensity_absolutelyContinuous (lift ν₀) _)
          (fun i hi => (hlift_pair (fun h => hi (Subtype.ext h))).mono_ac
            (withDensity_absolutelyContinuous (lift i.1) _) Measure.AbsolutelyContinuous.rfl)
      · push Not at hmem
        rw [hJTerm_zero σ ν₀ hmem]
        exact acPart_sum_eq_zero_of_mutuallySingular (f := fJ) (ν := lift ν₀) (fun i =>
          (hlift_pair (show i.1 ≠ ν₀ from fun h => i.2 (h ▸ hmem))).mono_ac
            (withDensity_absolutelyContinuous (lift i.1) _) Measure.AbsolutelyContinuous.rfl)
    have hsub : { ν : ↥ℱ | acPart (JPlus σ) (lift ν) ≠ 0 } ⊆ { ν : ↥ℱ | acPart σ ν.1 ≠ 0 } := by
      intro ν hν h0
      simp only [mem_ofPred_eq] at hν
      rw [hac_eval ν, hJTerm_zero σ ν h0] at hν
      exact hν rfl
    dsimp only [PPlus]
    rw [acSum_eq_sum_of_subset lift (JPlus σ) hsub]
    congr 1; funext ν
    exact hac_eval ν.1
  have hJPlus_map_PPlus : ∀ μ, IsFiniteMeasure μ → μ.Regular →
      JPlus ((PPlus μ).map qSurj) = PPlus μ := by
    intro μ hμfin _
    have : IsFiniteMeasure μ := hμfin
    have : IsFiniteMeasure (PPlus μ) := isFiniteMeasure_of_le μ (acSum_le hlift_pair μ)
    have : Countable { ν : ↥ℱ // acPart μ (lift ν) ≠ 0 } :=
      (countable_acSupp hlift_pair μ).to_subtype
    let σ : Measure Cantor := (PPlus μ).map qSurj
    have : IsFiniteMeasure σ := Measure.isFiniteMeasure_map (PPlus μ) qSurj
    let fM : { ν : ↥ℱ // acPart μ (lift ν) ≠ 0 } → Measure Cantor :=
      fun ν => (acPart μ (lift ν.1)).map qSurj
    have hσ_sum : σ = Measure.sum fM := by
      dsimp only [σ, PPlus, acSum, fM]
      exact Measure.map_sum qSurj.continuous.aemeasurable
    have : IsFiniteMeasure (Measure.sum fM) := by rw [← hσ_sum]; infer_instance
    have hac_eval : ∀ ν₀ : ↥ℱ, acPart σ ν₀.1 = (acPart μ (lift ν₀)).map qSurj := by
      intro ν₀
      have : IsFiniteMeasure ν₀.1 := hℱ_fin ν₀
      rw [hσ_sum]
      by_cases hmem : acPart μ (lift ν₀) ≠ 0
      · refine acPart_sum_of_mutuallySingular (f := fM) (ν := ν₀.1) (i₀ := ⟨ν₀, hmem⟩) ?_ ?_
        · rw [← hlift_map ν₀]
          exact Measure.AbsolutelyContinuous.map (acPart_ac μ (lift ν₀)) qSurj.continuous.measurable
        · intro i hi
          have hac_i : (acPart μ (lift i.1)).map qSurj ≪ i.1.1 := by
            rw [← hlift_map i.1]
            exact Measure.AbsolutelyContinuous.map (acPart_ac μ (lift i.1)) qSurj.continuous.measurable
          exact (hℱ_pair (fun h => hi (Subtype.ext h))).mono_ac hac_i Measure.AbsolutelyContinuous.rfl
      · push Not at hmem
        rw [hmem, Measure.map_zero]
        refine acPart_sum_eq_zero_of_mutuallySingular (f := fM) (ν := ν₀.1) (fun i => ?_)
        have hac_i : (acPart μ (lift i.1)).map qSurj ≪ i.1.1 := by
          rw [← hlift_map i.1]
          exact Measure.AbsolutelyContinuous.map (acPart_ac μ (lift i.1)) qSurj.continuous.measurable
        exact (hℱ_pair (show i.1 ≠ ν₀ from fun h => i.2 (h ▸ hmem))).mono_ac hac_i
          Measure.AbsolutelyContinuous.rfl
    have hsub : { ν : ↥ℱ | acPart σ ν.1 ≠ 0 } ⊆ { ν : ↥ℱ | acPart μ (lift ν) ≠ 0 } := by
      intro ν hν h0
      simp only [mem_ofPred_eq] at hν
      rw [hac_eval ν, h0, Measure.map_zero] at hν
      exact hν rfl
    rw [hJPlus_eq_sum σ hsub]
    dsimp only [PPlus, acSum]
    congr 1; funext ν
    have : IsFiniteMeasure ν.1.1 := hℱ_fin ν.1
    have : ν.1.1.Regular := hℱ_reg ν.1
    have : IsFiniteMeasure (lift ν.1) := hlift_fin ν.1
    have : IsFiniteMeasure (acPart μ (lift ν.1)) := isFiniteMeasure_of_le μ (acPart_le μ (lift ν.1))
    have hdoug := douglas_of_ac (L ν.1) (acPart_ac μ (lift ν.1))
    have hrn_eq : σ.rnDeriv ν.1.1 =ᵐ[ν.1.1] ((acPart μ (lift ν.1)).map qSurj).rnDeriv ν.1.1 := by
      rw [← hac_eval ν.1]
      exact (Measure.rnDeriv_withDensity ν.1.1 (Measure.measurable_rnDeriv σ ν.1.1)).symm
    have hqmp : Measure.QuasiMeasurePreserving qSurj (lift ν.1) ν.1.1 :=
      ⟨qSurj.continuous.measurable, by rw [hlift_map ν.1]⟩
    have hae_y : (fun y => σ.rnDeriv ν.1.1 (qSurj y)) =ᵐ[lift ν.1]
        (fun y => ((acPart μ (lift ν.1)).map qSurj).rnDeriv ν.1.1 (qSurj y)) :=
      (hqmp.ae_eq_comp hrn_eq).mono (fun _ hy => hy)
    dsimp only [JTerm]
    rw [withDensity_congr_ae hae_y]
    exact hdoug.symm
  exact
    { PPlus := PPlus
      JPlus := JPlus
      PPlus_le := fun μ => acSum_le hlift_pair μ
      PPlus_fin := fun μ hμ => by
        have : IsFiniteMeasure μ := hμ
        exact isFiniteMeasure_of_le μ (acSum_le hlift_pair μ)
      PPlus_reg := fun μ hμ hreg => by
        have : IsFiniteMeasure μ := hμ
        have : μ.Regular := hreg
        exact regular_of_le (acSum_le hlift_pair μ)
      PPlus_add := fun μ₁ μ₂ h1 h2 => by
        have : IsFiniteMeasure μ₁ := h1
        have : IsFiniteMeasure μ₂ := h2
        exact acSum_add hlift_fin μ₁ μ₂
      PPlus_smul := fun c μ hμ => by
        have : IsFiniteMeasure μ := hμ
        exact acSum_smul hlift_fin c μ
      JPlus_fin := hJPlus_fin
      JPlus_reg := hJPlus_reg
      JPlus_add := hJPlus_add
      JPlus_smul := hJPlus_smul
      map_JPlus := hmap_JPlus
      PPlus_JPlus := hPPlus_JPlus
      JPlus_map_PPlus := hJPlus_map_PPlus }

end MeasureProjection

/-! ### Part F: Lifting (PPlus, JPlus) to Real Duals -/

section RealDualProjection

private noncomputable def realMulAct {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : StrongDual ℝ C(X, ℝ)) (b : C(X, ℝ)) : StrongDual ℝ C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun a => g (b * a)
      map_add' := fun a₁ a₂ => by rw [mul_add, map_add]
      map_smul' := fun c a => by simp }
    (‖g‖ * ‖b‖)
    (fun a => by
      calc ‖g (b * a)‖ ≤ ‖g‖ * ‖b * a‖ := g.le_opNorm _
        _ ≤ ‖g‖ * (‖b‖ * ‖a‖) := mul_le_mul_of_nonneg_left (norm_mul_le b a) (norm_nonneg g)
        _ = ‖g‖ * ‖b‖ * ‖a‖ := by ring)

variable [MeasurableSpace BetaN] [BorelSpace BetaN]

private structure RealDualProj [MeasurableSpace BetaN] [BorelSpace BetaN] where
  PReal : StrongDual ℝ C(BetaN, ℝ) →L[ℝ] StrongDual ℝ C(BetaN, ℝ)
  JReal : StrongDual ℝ C(Cantor, ℝ) →L[ℝ] StrongDual ℝ C(BetaN, ℝ)
  PReal_norm : ∀ g, ‖PReal g‖ ≤ 3 * ‖g‖
  JReal_norm : ∀ h, ‖JReal h‖ ≤ 3 * ‖h‖
  PReal_pos : ∀ g, IsPosDual g → IsPosDual (PReal g)
  PReal_le_self : ∀ g, IsPosDual g → ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → PReal g a ≤ g a
  PReal_PReal : ∀ g, PReal (PReal g) = PReal g
  JReal_comp : ∀ h, (JReal h).comp compQReal = h
  PReal_JReal : ∀ h, PReal (JReal h) = JReal h
  JReal_comp_PReal : ∀ g, JReal ((PReal g).comp compQReal) = PReal g

private lemma PReal_well (D : MeasureProjData) (μ₁ μ₂ ν₁ ν₂ : Measure BetaN)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    [μ₁.Regular] [μ₂.Regular] [ν₁.Regular] [ν₂.Regular]
    (hEq : measureToDual μ₁ - measureToDual μ₂ = measureToDual ν₁ - measureToDual ν₂) :
    measureToDualOf (D.PPlus μ₁) (D.PPlus_fin μ₁ inferInstance) -
      measureToDualOf (D.PPlus μ₂) (D.PPlus_fin μ₂ inferInstance) =
    measureToDualOf (D.PPlus ν₁) (D.PPlus_fin ν₁ inferInstance) -
      measureToDualOf (D.PPlus ν₂) (D.PPlus_fin ν₂ inferInstance) := by
  have hsum_dual : measureToDual (μ₁ + ν₂) = measureToDual (ν₁ + μ₂) := by
    rw [measureToDual_add, measureToDual_add]
    ext a
    have := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) hEq
    change measureToDual μ₁ a - measureToDual μ₂ a = measureToDual ν₁ a - measureToDual ν₂ a at this
    change measureToDual μ₁ a + measureToDual ν₂ a = measureToDual ν₁ a + measureToDual μ₂ a
    linarith
  have : (μ₁ + ν₂).Regular := inferInstance
  have : (ν₁ + μ₂).Regular := inferInstance
  have hmeas_eq : μ₁ + ν₂ = ν₁ + μ₂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported (fun f => ?_)
    exact congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ f.toContinuousMap) hsum_dual
  have hP_eq : D.PPlus μ₁ + D.PPlus ν₂ = D.PPlus ν₁ + D.PPlus μ₂ := by
    rw [← D.PPlus_add μ₁ ν₂ inferInstance inferInstance,
      ← D.PPlus_add ν₁ μ₂ inferInstance inferInstance, hmeas_eq]
  have := D.PPlus_fin μ₁ inferInstance
  have := D.PPlus_fin μ₂ inferInstance
  have := D.PPlus_fin ν₁ inferInstance
  have := D.PPlus_fin ν₂ inferInstance
  have hP_dual : measureToDual (D.PPlus μ₁) + measureToDual (D.PPlus ν₂) =
      measureToDual (D.PPlus ν₁) + measureToDual (D.PPlus μ₂) := by
    rw [← measureToDual_add, ← measureToDual_add]
    ext a
    change ∫ x, a x ∂(D.PPlus μ₁ + D.PPlus ν₂) = ∫ x, a x ∂(D.PPlus ν₁ + D.PPlus μ₂)
    rw [hP_eq]
  ext a
  have := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) hP_dual
  change measureToDual (D.PPlus μ₁) a + measureToDual (D.PPlus ν₂) a =
    measureToDual (D.PPlus ν₁) a + measureToDual (D.PPlus μ₂) a at this
  change measureToDual (D.PPlus μ₁) a - measureToDual (D.PPlus μ₂) a =
    measureToDual (D.PPlus ν₁) a - measureToDual (D.PPlus ν₂) a
  linarith

private lemma JReal_well (D : MeasureProjData) (σ₁ σ₂ τ₁ τ₂ : Measure Cantor)
    [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] [IsFiniteMeasure τ₁] [IsFiniteMeasure τ₂]
    [σ₁.Regular] [σ₂.Regular] [τ₁.Regular] [τ₂.Regular]
    (hEq : measureToDual σ₁ - measureToDual σ₂ = measureToDual τ₁ - measureToDual τ₂) :
    measureToDualOf (D.JPlus σ₁) (D.JPlus_fin σ₁ inferInstance) -
      measureToDualOf (D.JPlus σ₂) (D.JPlus_fin σ₂ inferInstance) =
    measureToDualOf (D.JPlus τ₁) (D.JPlus_fin τ₁ inferInstance) -
      measureToDualOf (D.JPlus τ₂) (D.JPlus_fin τ₂ inferInstance) := by
  have hsum_dual : measureToDual (σ₁ + τ₂) = measureToDual (τ₁ + σ₂) := by
    rw [measureToDual_add, measureToDual_add]
    ext a
    have := congrArg (fun f : StrongDual ℝ C(Cantor, ℝ) => f a) hEq
    change measureToDual σ₁ a - measureToDual σ₂ a = measureToDual τ₁ a - measureToDual τ₂ a at this
    change measureToDual σ₁ a + measureToDual τ₂ a = measureToDual τ₁ a + measureToDual σ₂ a
    linarith
  have : (σ₁ + τ₂).Regular := inferInstance
  have : (τ₁ + σ₂).Regular := inferInstance
  have hmeas_eq : σ₁ + τ₂ = τ₁ + σ₂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported (fun f => ?_)
    exact congrArg (fun φ : StrongDual ℝ C(Cantor, ℝ) => φ f.toContinuousMap) hsum_dual
  have hJ_eq : D.JPlus σ₁ + D.JPlus τ₂ = D.JPlus τ₁ + D.JPlus σ₂ := by
    rw [← D.JPlus_add σ₁ τ₂ inferInstance inferInstance,
      ← D.JPlus_add τ₁ σ₂ inferInstance inferInstance, hmeas_eq]
  have := D.JPlus_fin σ₁ inferInstance
  have := D.JPlus_fin σ₂ inferInstance
  have := D.JPlus_fin τ₁ inferInstance
  have := D.JPlus_fin τ₂ inferInstance
  have hJ_dual : measureToDual (D.JPlus σ₁) + measureToDual (D.JPlus τ₂) =
      measureToDual (D.JPlus τ₁) + measureToDual (D.JPlus σ₂) := by
    rw [← measureToDual_add, ← measureToDual_add]
    ext a
    change ∫ x, a x ∂(D.JPlus σ₁ + D.JPlus τ₂) = ∫ x, a x ∂(D.JPlus τ₁ + D.JPlus σ₂)
    rw [hJ_eq]
  ext a
  have := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) hJ_dual
  change measureToDual (D.JPlus σ₁) a + measureToDual (D.JPlus τ₂) a =
    measureToDual (D.JPlus τ₁) a + measureToDual (D.JPlus σ₂) a at this
  change measureToDual (D.JPlus σ₁) a - measureToDual (D.JPlus σ₂) a =
    measureToDual (D.JPlus τ₁) a - measureToDual (D.JPlus τ₂) a
  linarith

private noncomputable def PFunOf (D : MeasureProjData) (g : StrongDual ℝ C(BetaN, ℝ)) :
    StrongDual ℝ C(BetaN, ℝ) :=
  let μ₁ := posDualToMeasure (jordanPos g) (isPosDual_jordanPos g)
  let μ₂ := posDualToMeasure (jordanNeg g) (isPosDual_jordanNeg g)
  measureToDualOf (D.PPlus μ₁) (D.PPlus_fin μ₁ (posDualToMeasure_isFinite _ _)) -
    measureToDualOf (D.PPlus μ₂) (D.PPlus_fin μ₂ (posDualToMeasure_isFinite _ _))

private lemma PFunOf_sub (D : MeasureProjData) (g : StrongDual ℝ C(BetaN, ℝ))
    (ν₁ ν₂ : Measure BetaN) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    [ν₁.Regular] [ν₂.Regular] (hg : g = measureToDual ν₁ - measureToDual ν₂) :
    PFunOf D g = measureToDualOf (D.PPlus ν₁) (D.PPlus_fin ν₁ inferInstance) -
      measureToDualOf (D.PPlus ν₂) (D.PPlus_fin ν₂ inferInstance) := by
  have := posDualToMeasure_isFinite (jordanPos g) (isPosDual_jordanPos g)
  have := posDualToMeasure_isFinite (jordanNeg g) (isPosDual_jordanNeg g)
  have := posDualToMeasure_regular (jordanPos g) (isPosDual_jordanPos g)
  have := posDualToMeasure_regular (jordanNeg g) (isPosDual_jordanNeg g)
  apply PReal_well D
  have h1 : measureToDual (posDualToMeasure (jordanPos g) (isPosDual_jordanPos g)) = jordanPos g :=
    measureToDualOf_posDualToMeasure _ _
  have h2 : measureToDual (posDualToMeasure (jordanNeg g) (isPosDual_jordanNeg g)) = jordanNeg g :=
    measureToDualOf_posDualToMeasure _ _
  rw [h1, h2, jordanPos_sub_jordanNeg, hg]

private lemma PFunOf_meas (D : MeasureProjData) (μ : Measure BetaN)
    [IsFiniteMeasure μ] [μ.Regular] :
    PFunOf D (measureToDual μ) = measureToDualOf (D.PPlus μ) (D.PPlus_fin μ inferInstance) := by
  have h0 : D.PPlus (0 : Measure BetaN) = 0 := le_antisymm (D.PPlus_le 0) (Measure.zero_le _)
  have h1 := PFunOf_sub D (measureToDual μ) μ 0 (by ext a; simp [measureToDual])
  rw [h1]
  ext a
  change ∫ x, a x ∂(D.PPlus μ) - ∫ x, a x ∂(D.PPlus 0) = ∫ x, a x ∂(D.PPlus μ)
  simp [h0]

private noncomputable def JFunOf (D : MeasureProjData) (h : StrongDual ℝ C(Cantor, ℝ)) :
    StrongDual ℝ C(BetaN, ℝ) :=
  let σ₁ := posDualToMeasure (jordanPos h) (isPosDual_jordanPos h)
  let σ₂ := posDualToMeasure (jordanNeg h) (isPosDual_jordanNeg h)
  measureToDualOf (D.JPlus σ₁) (D.JPlus_fin σ₁ (posDualToMeasure_isFinite _ _)) -
    measureToDualOf (D.JPlus σ₂) (D.JPlus_fin σ₂ (posDualToMeasure_isFinite _ _))

private lemma JFunOf_sub (D : MeasureProjData) (h : StrongDual ℝ C(Cantor, ℝ))
    (τ₁ τ₂ : Measure Cantor) [IsFiniteMeasure τ₁] [IsFiniteMeasure τ₂]
    [τ₁.Regular] [τ₂.Regular] (hh : h = measureToDual τ₁ - measureToDual τ₂) :
    JFunOf D h = measureToDualOf (D.JPlus τ₁) (D.JPlus_fin τ₁ inferInstance) -
      measureToDualOf (D.JPlus τ₂) (D.JPlus_fin τ₂ inferInstance) := by
  have := posDualToMeasure_isFinite (jordanPos h) (isPosDual_jordanPos h)
  have := posDualToMeasure_isFinite (jordanNeg h) (isPosDual_jordanNeg h)
  have := posDualToMeasure_regular (jordanPos h) (isPosDual_jordanPos h)
  have := posDualToMeasure_regular (jordanNeg h) (isPosDual_jordanNeg h)
  apply JReal_well D
  have h1 : measureToDual (posDualToMeasure (jordanPos h) (isPosDual_jordanPos h)) = jordanPos h :=
    measureToDualOf_posDualToMeasure _ _
  have h2 : measureToDual (posDualToMeasure (jordanNeg h) (isPosDual_jordanNeg h)) = jordanNeg h :=
    measureToDualOf_posDualToMeasure _ _
  rw [h1, h2, jordanPos_sub_jordanNeg, hh]

private lemma JFunOf_meas (D : MeasureProjData) (σ : Measure Cantor)
    [IsFiniteMeasure σ] [σ.Regular] :
    JFunOf D (measureToDual σ) = measureToDualOf (D.JPlus σ) (D.JPlus_fin σ inferInstance) := by
  have h0 : D.JPlus (0 : Measure Cantor) = 0 := by
    have hm := D.map_JPlus 0 inferInstance inferInstance
    have huniv : D.JPlus 0 univ = 0 := by
      have := congrArg (fun m : Measure Cantor => m univ) hm
      rw [Measure.map_apply qSurj.continuous.measurable MeasurableSet.univ, preimage_univ] at this
      exact this
    exact Measure.measure_univ_eq_zero.mp huniv
  have h1 := JFunOf_sub D (measureToDual σ) σ 0 (by ext a; simp [measureToDual])
  rw [h1]
  ext a
  change ∫ x, a x ∂(D.JPlus σ) - ∫ x, a x ∂(D.JPlus 0) = ∫ x, a x ∂(D.JPlus σ)
  simp [h0]

private lemma PFunOf_norm_le (D : MeasureProjData) (g : StrongDual ℝ C(BetaN, ℝ)) :
    ‖PFunOf D g‖ ≤ 3 * ‖g‖ := by
  let μ₁ := posDualToMeasure (jordanPos g) (isPosDual_jordanPos g)
  let μ₂ := posDualToMeasure (jordanNeg g) (isPosDual_jordanNeg g)
  have := posDualToMeasure_isFinite (jordanPos g) (isPosDual_jordanPos g)
  have := posDualToMeasure_isFinite (jordanNeg g) (isPosDual_jordanNeg g)
  have := D.PPlus_fin μ₁ inferInstance
  have := D.PPlus_fin μ₂ inferInstance
  have h1 : ‖measureToDual (D.PPlus μ₁)‖ ≤ ‖jordanPos g‖ := by
    calc ‖measureToDual (D.PPlus μ₁)‖ ≤ measureToDual (D.PPlus μ₁) 1 :=
          isPosDual_opNorm_le (isPosDual_measureToDual _)
      _ ≤ measureToDual μ₁ 1 :=
          integral_mono_measure (D.PPlus_le μ₁) (ae_of_all _ (fun _ => zero_le_one))
            (integrable_const _)
      _ = jordanPos g 1 := integral_posDualToMeasure _ _ 1
      _ ≤ ‖jordanPos g‖ * ‖(1 : C(BetaN, ℝ))‖ := (le_abs_self _).trans ((jordanPos g).le_opNorm 1)
      _ ≤ ‖jordanPos g‖ * 1 := mul_le_mul_of_nonneg_left
          (by rw [ContinuousMap.norm_le _ zero_le_one]; intro x; simp)
          (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖jordanPos g‖ := mul_one _
  have h2 : ‖measureToDual (D.PPlus μ₂)‖ ≤ ‖jordanNeg g‖ := by
    calc ‖measureToDual (D.PPlus μ₂)‖ ≤ measureToDual (D.PPlus μ₂) 1 :=
          isPosDual_opNorm_le (isPosDual_measureToDual _)
      _ ≤ measureToDual μ₂ 1 :=
          integral_mono_measure (D.PPlus_le μ₂) (ae_of_all _ (fun _ => zero_le_one))
            (integrable_const _)
      _ = jordanNeg g 1 := integral_posDualToMeasure _ _ 1
      _ ≤ ‖jordanNeg g‖ * ‖(1 : C(BetaN, ℝ))‖ := (le_abs_self _).trans ((jordanNeg g).le_opNorm 1)
      _ ≤ ‖jordanNeg g‖ * 1 := mul_le_mul_of_nonneg_left
          (by rw [ContinuousMap.norm_le _ zero_le_one]; intro x; simp)
          (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖jordanNeg g‖ := mul_one _
  change ‖measureToDual (D.PPlus μ₁) - measureToDual (D.PPlus μ₂)‖ ≤ 3 * ‖g‖
  have htri := norm_sub_le (measureToDual (D.PPlus μ₁)) (measureToDual (D.PPlus μ₂))
  linarith [jordanPos_opNorm_le g, jordanNeg_opNorm_le g]

private lemma JFunOf_norm_le (D : MeasureProjData) (h : StrongDual ℝ C(Cantor, ℝ)) :
    ‖JFunOf D h‖ ≤ 3 * ‖h‖ := by
  let σ₁ := posDualToMeasure (jordanPos h) (isPosDual_jordanPos h)
  let σ₂ := posDualToMeasure (jordanNeg h) (isPosDual_jordanNeg h)
  have := posDualToMeasure_isFinite (jordanPos h) (isPosDual_jordanPos h)
  have := posDualToMeasure_isFinite (jordanNeg h) (isPosDual_jordanNeg h)
  have := posDualToMeasure_regular (jordanPos h) (isPosDual_jordanPos h)
  have := posDualToMeasure_regular (jordanNeg h) (isPosDual_jordanNeg h)
  have := D.JPlus_fin σ₁ inferInstance
  have := D.JPlus_fin σ₂ inferInstance
  have h1 : ‖measureToDual (D.JPlus σ₁)‖ ≤ ‖jordanPos h‖ := by
    have h1eq : measureToDual (D.JPlus σ₁) 1 = jordanPos h 1 := by
      have hcomp1 : (1 : C(BetaN, ℝ)) = compQReal 1 := by ext y; rfl
      rw [hcomp1]
      change ∫ y, (1 : C(Cantor, ℝ)) (qSurj y) ∂(D.JPlus σ₁) = jordanPos h 1
      rw [← integral_map qSurj.continuous.aemeasurable
        (1 : C(Cantor, ℝ)).continuous.aestronglyMeasurable,
        D.map_JPlus σ₁ inferInstance inferInstance]
      exact integral_posDualToMeasure _ _ 1
    calc ‖measureToDual (D.JPlus σ₁)‖ ≤ measureToDual (D.JPlus σ₁) 1 :=
          isPosDual_opNorm_le (isPosDual_measureToDual _)
      _ = jordanPos h 1 := h1eq
      _ ≤ ‖jordanPos h‖ * ‖(1 : C(Cantor, ℝ))‖ := (le_abs_self _).trans ((jordanPos h).le_opNorm 1)
      _ ≤ ‖jordanPos h‖ * 1 := mul_le_mul_of_nonneg_left
          (by rw [ContinuousMap.norm_le _ zero_le_one]; intro x; simp)
          (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖jordanPos h‖ := mul_one _
  have h2 : ‖measureToDual (D.JPlus σ₂)‖ ≤ ‖jordanNeg h‖ := by
    have h2eq : measureToDual (D.JPlus σ₂) 1 = jordanNeg h 1 := by
      have hcomp1 : (1 : C(BetaN, ℝ)) = compQReal 1 := by ext y; rfl
      rw [hcomp1]
      change ∫ y, (1 : C(Cantor, ℝ)) (qSurj y) ∂(D.JPlus σ₂) = jordanNeg h 1
      rw [← integral_map qSurj.continuous.aemeasurable
        (1 : C(Cantor, ℝ)).continuous.aestronglyMeasurable,
        D.map_JPlus σ₂ inferInstance inferInstance]
      exact integral_posDualToMeasure _ _ 1
    calc ‖measureToDual (D.JPlus σ₂)‖ ≤ measureToDual (D.JPlus σ₂) 1 :=
          isPosDual_opNorm_le (isPosDual_measureToDual _)
      _ = jordanNeg h 1 := h2eq
      _ ≤ ‖jordanNeg h‖ * ‖(1 : C(Cantor, ℝ))‖ := (le_abs_self _).trans ((jordanNeg h).le_opNorm 1)
      _ ≤ ‖jordanNeg h‖ * 1 := mul_le_mul_of_nonneg_left
          (by rw [ContinuousMap.norm_le _ zero_le_one]; intro x; simp)
          (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖jordanNeg h‖ := mul_one _
  change ‖measureToDual (D.JPlus σ₁) - measureToDual (D.JPlus σ₂)‖ ≤ 3 * ‖h‖
  have htri := norm_sub_le (measureToDual (D.JPlus σ₁)) (measureToDual (D.JPlus σ₂))
  linarith [jordanPos_opNorm_le h, jordanNeg_opNorm_le h]

private noncomputable def buildPReal (D : MeasureProjData) :
    StrongDual ℝ C(BetaN, ℝ) →L[ℝ] StrongDual ℝ C(BetaN, ℝ) :=
  LinearMap.mkContinuous
    { toFun := PFunOf D
      map_add' := fun g₁ g₂ => by
        have := posDualToMeasure_isFinite (jordanPos g₁) (isPosDual_jordanPos g₁)
        have := posDualToMeasure_isFinite (jordanNeg g₁) (isPosDual_jordanNeg g₁)
        have := posDualToMeasure_isFinite (jordanPos g₂) (isPosDual_jordanPos g₂)
        have := posDualToMeasure_isFinite (jordanNeg g₂) (isPosDual_jordanNeg g₂)
        have := posDualToMeasure_regular (jordanPos g₁) (isPosDual_jordanPos g₁)
        have := posDualToMeasure_regular (jordanNeg g₁) (isPosDual_jordanNeg g₁)
        have := posDualToMeasure_regular (jordanPos g₂) (isPosDual_jordanPos g₂)
        have := posDualToMeasure_regular (jordanNeg g₂) (isPosDual_jordanNeg g₂)
        let μ₁ := posDualToMeasure (jordanPos g₁) (isPosDual_jordanPos g₁)
        let ν₁ := posDualToMeasure (jordanNeg g₁) (isPosDual_jordanNeg g₁)
        let μ₂ := posDualToMeasure (jordanPos g₂) (isPosDual_jordanPos g₂)
        let ν₂ := posDualToMeasure (jordanNeg g₂) (isPosDual_jordanNeg g₂)
        have : (μ₁ + μ₂).Regular := inferInstance
        have : (ν₁ + ν₂).Regular := inferInstance
        have hsum : g₁ + g₂ = measureToDual (μ₁ + μ₂) - measureToDual (ν₁ + ν₂) := by
          rw [measureToDual_add, measureToDual_add]
          have hm1 : measureToDual μ₁ = jordanPos g₁ := measureToDualOf_posDualToMeasure _ _
          have hn1 : measureToDual ν₁ = jordanNeg g₁ := measureToDualOf_posDualToMeasure _ _
          have hm2 : measureToDual μ₂ = jordanPos g₂ := measureToDualOf_posDualToMeasure _ _
          have hn2 : measureToDual ν₂ = jordanNeg g₂ := measureToDualOf_posDualToMeasure _ _
          rw [hm1, hn1, hm2, hn2]
          calc g₁ + g₂ = (jordanPos g₁ - jordanNeg g₁) + (jordanPos g₂ - jordanNeg g₂) := by
                rw [jordanPos_sub_jordanNeg, jordanPos_sub_jordanNeg]
            _ = (jordanPos g₁ + jordanPos g₂) - (jordanNeg g₁ + jordanNeg g₂) := by abel
        rw [PFunOf_sub D (g₁ + g₂) (μ₁ + μ₂) (ν₁ + ν₂) hsum]
        have := D.PPlus_fin μ₁ inferInstance
        have := D.PPlus_fin ν₁ inferInstance
        have := D.PPlus_fin μ₂ inferInstance
        have := D.PPlus_fin ν₂ inferInstance
        have hA : measureToDualOf (D.PPlus (μ₁ + μ₂)) (D.PPlus_fin _ inferInstance) =
            measureToDual (D.PPlus μ₁) + measureToDual (D.PPlus μ₂) := by
          ext a
          change ∫ x, a x ∂(D.PPlus (μ₁ + μ₂)) = ∫ x, a x ∂(D.PPlus μ₁) + ∫ x, a x ∂(D.PPlus μ₂)
          rw [D.PPlus_add μ₁ μ₂ inferInstance inferInstance]
          exact integral_add_measure (integrable_continuousMap _ a) (integrable_continuousMap _ a)
        have hB : measureToDualOf (D.PPlus (ν₁ + ν₂)) (D.PPlus_fin _ inferInstance) =
            measureToDual (D.PPlus ν₁) + measureToDual (D.PPlus ν₂) := by
          ext a
          change ∫ x, a x ∂(D.PPlus (ν₁ + ν₂)) = ∫ x, a x ∂(D.PPlus ν₁) + ∫ x, a x ∂(D.PPlus ν₂)
          rw [D.PPlus_add ν₁ ν₂ inferInstance inferInstance]
          exact integral_add_measure (integrable_continuousMap _ a) (integrable_continuousMap _ a)
        rw [hA, hB]
        change (measureToDual (D.PPlus μ₁) + measureToDual (D.PPlus μ₂)) -
          (measureToDual (D.PPlus ν₁) + measureToDual (D.PPlus ν₂)) =
          (measureToDual (D.PPlus μ₁) - measureToDual (D.PPlus ν₁)) +
          (measureToDual (D.PPlus μ₂) - measureToDual (D.PPlus ν₂))
        abel
      map_smul' := fun c g => by
        have := posDualToMeasure_isFinite (jordanPos g) (isPosDual_jordanPos g)
        have := posDualToMeasure_isFinite (jordanNeg g) (isPosDual_jordanNeg g)
        have := posDualToMeasure_regular (jordanPos g) (isPosDual_jordanPos g)
        have := posDualToMeasure_regular (jordanNeg g) (isPosDual_jordanNeg g)
        let μ₁ := posDualToMeasure (jordanPos g) (isPosDual_jordanPos g)
        let μ₂ := posDualToMeasure (jordanNeg g) (isPosDual_jordanNeg g)
        have := D.PPlus_fin μ₁ inferInstance
        have := D.PPlus_fin μ₂ inferInstance
        simp only [RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · let r : ℝ≥0 := ⟨c, hc⟩
          have : IsFiniteMeasure ((r : ℝ≥0∞) • μ₁) := isFiniteMeasure_smul_nnreal r μ₁
          have : IsFiniteMeasure ((r : ℝ≥0∞) • μ₂) := isFiniteMeasure_smul_nnreal r μ₂
          have : ((r : ℝ≥0∞) • μ₁).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have : ((r : ℝ≥0∞) • μ₂).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have hsm : c • g = measureToDual ((r : ℝ≥0∞) • μ₁) - measureToDual ((r : ℝ≥0∞) • μ₂) := by
            ext a
            change c * g a = ∫ x, a x ∂((r : ℝ≥0∞) • μ₁) - ∫ x, a x ∂((r : ℝ≥0∞) • μ₂)
            rw [integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal]
            have h1 : ∫ x, a x ∂μ₁ = jordanPos g a := integral_posDualToMeasure _ _ a
            have h2 : ∫ x, a x ∂μ₂ = jordanNeg g a := integral_posDualToMeasure _ _ a
            have h3 := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) (jordanPos_sub_jordanNeg g)
            change jordanPos g a - jordanNeg g a = g a at h3
            rw [h1, h2]
            change c * g a = c * jordanPos g a - c * jordanNeg g a
            rw [← h3]; ring
          rw [PFunOf_sub D (c • g) ((r : ℝ≥0∞) • μ₁) ((r : ℝ≥0∞) • μ₂) hsm]
          have hA : measureToDualOf (D.PPlus ((r : ℝ≥0∞) • μ₁)) (D.PPlus_fin _ inferInstance) =
              c • measureToDual (D.PPlus μ₁) := by
            ext a
            change ∫ x, a x ∂(D.PPlus ((r : ℝ≥0∞) • μ₁)) = c * ∫ x, a x ∂(D.PPlus μ₁)
            rw [D.PPlus_smul r μ₁ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          have hB : measureToDualOf (D.PPlus ((r : ℝ≥0∞) • μ₂)) (D.PPlus_fin _ inferInstance) =
              c • measureToDual (D.PPlus μ₂) := by
            ext a
            change ∫ x, a x ∂(D.PPlus ((r : ℝ≥0∞) • μ₂)) = c * ∫ x, a x ∂(D.PPlus μ₂)
            rw [D.PPlus_smul r μ₂ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          rw [hA, hB]
          ext a
          change c * measureToDual (D.PPlus μ₁) a - c * measureToDual (D.PPlus μ₂) a =
            c * (measureToDual (D.PPlus μ₁) a - measureToDual (D.PPlus μ₂) a)
          ring
        · let r : ℝ≥0 := ⟨-c, neg_nonneg.mpr hc⟩
          have : IsFiniteMeasure ((r : ℝ≥0∞) • μ₁) := isFiniteMeasure_smul_nnreal r μ₁
          have : IsFiniteMeasure ((r : ℝ≥0∞) • μ₂) := isFiniteMeasure_smul_nnreal r μ₂
          have : ((r : ℝ≥0∞) • μ₁).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have : ((r : ℝ≥0∞) • μ₂).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have hsm : c • g = measureToDual ((r : ℝ≥0∞) • μ₂) - measureToDual ((r : ℝ≥0∞) • μ₁) := by
            ext a
            change c * g a = ∫ x, a x ∂((r : ℝ≥0∞) • μ₂) - ∫ x, a x ∂((r : ℝ≥0∞) • μ₁)
            rw [integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal]
            have h1 : ∫ x, a x ∂μ₁ = jordanPos g a := integral_posDualToMeasure _ _ a
            have h2 : ∫ x, a x ∂μ₂ = jordanNeg g a := integral_posDualToMeasure _ _ a
            have h3 := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) (jordanPos_sub_jordanNeg g)
            change jordanPos g a - jordanNeg g a = g a at h3
            rw [h1, h2]
            change c * g a = (-c) * jordanNeg g a - (-c) * jordanPos g a
            rw [← h3]; ring
          rw [PFunOf_sub D (c • g) ((r : ℝ≥0∞) • μ₂) ((r : ℝ≥0∞) • μ₁) hsm]
          have hA : measureToDualOf (D.PPlus ((r : ℝ≥0∞) • μ₂)) (D.PPlus_fin _ inferInstance) =
              (-c) • measureToDual (D.PPlus μ₂) := by
            ext a
            change ∫ x, a x ∂(D.PPlus ((r : ℝ≥0∞) • μ₂)) = (-c) * ∫ x, a x ∂(D.PPlus μ₂)
            rw [D.PPlus_smul r μ₂ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          have hB : measureToDualOf (D.PPlus ((r : ℝ≥0∞) • μ₁)) (D.PPlus_fin _ inferInstance) =
              (-c) • measureToDual (D.PPlus μ₁) := by
            ext a
            change ∫ x, a x ∂(D.PPlus ((r : ℝ≥0∞) • μ₁)) = (-c) * ∫ x, a x ∂(D.PPlus μ₁)
            rw [D.PPlus_smul r μ₁ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          rw [hA, hB]
          ext a
          change (-c) * measureToDual (D.PPlus μ₂) a - (-c) * measureToDual (D.PPlus μ₁) a =
            c * (measureToDual (D.PPlus μ₁) a - measureToDual (D.PPlus μ₂) a)
          ring }
    3
    (PFunOf_norm_le D)

private noncomputable def buildJReal (D : MeasureProjData) :
    StrongDual ℝ C(Cantor, ℝ) →L[ℝ] StrongDual ℝ C(BetaN, ℝ) :=
  LinearMap.mkContinuous
    { toFun := JFunOf D
      map_add' := fun h₁ h₂ => by
        have := posDualToMeasure_isFinite (jordanPos h₁) (isPosDual_jordanPos h₁)
        have := posDualToMeasure_isFinite (jordanNeg h₁) (isPosDual_jordanNeg h₁)
        have := posDualToMeasure_isFinite (jordanPos h₂) (isPosDual_jordanPos h₂)
        have := posDualToMeasure_isFinite (jordanNeg h₂) (isPosDual_jordanNeg h₂)
        have := posDualToMeasure_regular (jordanPos h₁) (isPosDual_jordanPos h₁)
        have := posDualToMeasure_regular (jordanNeg h₁) (isPosDual_jordanNeg h₁)
        have := posDualToMeasure_regular (jordanPos h₂) (isPosDual_jordanPos h₂)
        have := posDualToMeasure_regular (jordanNeg h₂) (isPosDual_jordanNeg h₂)
        let σ₁ := posDualToMeasure (jordanPos h₁) (isPosDual_jordanPos h₁)
        let τ₁ := posDualToMeasure (jordanNeg h₁) (isPosDual_jordanNeg h₁)
        let σ₂ := posDualToMeasure (jordanPos h₂) (isPosDual_jordanPos h₂)
        let τ₂ := posDualToMeasure (jordanNeg h₂) (isPosDual_jordanNeg h₂)
        have : (σ₁ + σ₂).Regular := inferInstance
        have : (τ₁ + τ₂).Regular := inferInstance
        have hsum : h₁ + h₂ = measureToDual (σ₁ + σ₂) - measureToDual (τ₁ + τ₂) := by
          rw [measureToDual_add, measureToDual_add]
          have hs1 : measureToDual σ₁ = jordanPos h₁ := measureToDualOf_posDualToMeasure _ _
          have ht1 : measureToDual τ₁ = jordanNeg h₁ := measureToDualOf_posDualToMeasure _ _
          have hs2 : measureToDual σ₂ = jordanPos h₂ := measureToDualOf_posDualToMeasure _ _
          have ht2 : measureToDual τ₂ = jordanNeg h₂ := measureToDualOf_posDualToMeasure _ _
          rw [hs1, ht1, hs2, ht2]
          calc h₁ + h₂ = (jordanPos h₁ - jordanNeg h₁) + (jordanPos h₂ - jordanNeg h₂) := by
                rw [jordanPos_sub_jordanNeg, jordanPos_sub_jordanNeg]
            _ = (jordanPos h₁ + jordanPos h₂) - (jordanNeg h₁ + jordanNeg h₂) := by abel
        rw [JFunOf_sub D (h₁ + h₂) (σ₁ + σ₂) (τ₁ + τ₂) hsum]
        have := D.JPlus_fin σ₁ inferInstance
        have := D.JPlus_fin τ₁ inferInstance
        have := D.JPlus_fin σ₂ inferInstance
        have := D.JPlus_fin τ₂ inferInstance
        have hA : measureToDualOf (D.JPlus (σ₁ + σ₂)) (D.JPlus_fin _ inferInstance) =
            measureToDual (D.JPlus σ₁) + measureToDual (D.JPlus σ₂) := by
          ext a
          change ∫ x, a x ∂(D.JPlus (σ₁ + σ₂)) = ∫ x, a x ∂(D.JPlus σ₁) + ∫ x, a x ∂(D.JPlus σ₂)
          rw [D.JPlus_add σ₁ σ₂ inferInstance inferInstance]
          exact integral_add_measure (integrable_continuousMap _ a) (integrable_continuousMap _ a)
        have hB : measureToDualOf (D.JPlus (τ₁ + τ₂)) (D.JPlus_fin _ inferInstance) =
            measureToDual (D.JPlus τ₁) + measureToDual (D.JPlus τ₂) := by
          ext a
          change ∫ x, a x ∂(D.JPlus (τ₁ + τ₂)) = ∫ x, a x ∂(D.JPlus τ₁) + ∫ x, a x ∂(D.JPlus τ₂)
          rw [D.JPlus_add τ₁ τ₂ inferInstance inferInstance]
          exact integral_add_measure (integrable_continuousMap _ a) (integrable_continuousMap _ a)
        rw [hA, hB]
        change (measureToDual (D.JPlus σ₁) + measureToDual (D.JPlus σ₂)) -
          (measureToDual (D.JPlus τ₁) + measureToDual (D.JPlus τ₂)) =
          (measureToDual (D.JPlus σ₁) - measureToDual (D.JPlus τ₁)) +
          (measureToDual (D.JPlus σ₂) - measureToDual (D.JPlus τ₂))
        abel
      map_smul' := fun c h => by
        have := posDualToMeasure_isFinite (jordanPos h) (isPosDual_jordanPos h)
        have := posDualToMeasure_isFinite (jordanNeg h) (isPosDual_jordanNeg h)
        have := posDualToMeasure_regular (jordanPos h) (isPosDual_jordanPos h)
        have := posDualToMeasure_regular (jordanNeg h) (isPosDual_jordanNeg h)
        let σ₁ := posDualToMeasure (jordanPos h) (isPosDual_jordanPos h)
        let σ₂ := posDualToMeasure (jordanNeg h) (isPosDual_jordanNeg h)
        have := D.JPlus_fin σ₁ inferInstance
        have := D.JPlus_fin σ₂ inferInstance
        simp only [RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · let r : ℝ≥0 := ⟨c, hc⟩
          have : IsFiniteMeasure ((r : ℝ≥0∞) • σ₁) := isFiniteMeasure_smul_nnreal r σ₁
          have : IsFiniteMeasure ((r : ℝ≥0∞) • σ₂) := isFiniteMeasure_smul_nnreal r σ₂
          have : ((r : ℝ≥0∞) • σ₁).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have : ((r : ℝ≥0∞) • σ₂).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have hsm : c • h = measureToDual ((r : ℝ≥0∞) • σ₁) - measureToDual ((r : ℝ≥0∞) • σ₂) := by
            ext a
            change c * h a = ∫ x, a x ∂((r : ℝ≥0∞) • σ₁) - ∫ x, a x ∂((r : ℝ≥0∞) • σ₂)
            rw [integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal]
            have h1 : ∫ x, a x ∂σ₁ = jordanPos h a := integral_posDualToMeasure _ _ a
            have h2 : ∫ x, a x ∂σ₂ = jordanNeg h a := integral_posDualToMeasure _ _ a
            have h3 := congrArg (fun f : StrongDual ℝ C(Cantor, ℝ) => f a) (jordanPos_sub_jordanNeg h)
            change jordanPos h a - jordanNeg h a = h a at h3
            rw [h1, h2]
            change c * h a = c * jordanPos h a - c * jordanNeg h a
            rw [← h3]; ring
          rw [JFunOf_sub D (c • h) ((r : ℝ≥0∞) • σ₁) ((r : ℝ≥0∞) • σ₂) hsm]
          have hA : measureToDualOf (D.JPlus ((r : ℝ≥0∞) • σ₁)) (D.JPlus_fin _ inferInstance) =
              c • measureToDual (D.JPlus σ₁) := by
            ext a
            change ∫ x, a x ∂(D.JPlus ((r : ℝ≥0∞) • σ₁)) = c * ∫ x, a x ∂(D.JPlus σ₁)
            rw [D.JPlus_smul r σ₁ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          have hB : measureToDualOf (D.JPlus ((r : ℝ≥0∞) • σ₂)) (D.JPlus_fin _ inferInstance) =
              c • measureToDual (D.JPlus σ₂) := by
            ext a
            change ∫ x, a x ∂(D.JPlus ((r : ℝ≥0∞) • σ₂)) = c * ∫ x, a x ∂(D.JPlus σ₂)
            rw [D.JPlus_smul r σ₂ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          rw [hA, hB]
          ext a
          change c * measureToDual (D.JPlus σ₁) a - c * measureToDual (D.JPlus σ₂) a =
            c * (measureToDual (D.JPlus σ₁) a - measureToDual (D.JPlus σ₂) a)
          ring
        · let r : ℝ≥0 := ⟨-c, neg_nonneg.mpr hc⟩
          have : IsFiniteMeasure ((r : ℝ≥0∞) • σ₁) := isFiniteMeasure_smul_nnreal r σ₁
          have : IsFiniteMeasure ((r : ℝ≥0∞) • σ₂) := isFiniteMeasure_smul_nnreal r σ₂
          have : ((r : ℝ≥0∞) • σ₁).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have : ((r : ℝ≥0∞) • σ₂).Regular := Measure.Regular.smul ENNReal.coe_ne_top
          have hsm : c • h = measureToDual ((r : ℝ≥0∞) • σ₂) - measureToDual ((r : ℝ≥0∞) • σ₁) := by
            ext a
            change c * h a = ∫ x, a x ∂((r : ℝ≥0∞) • σ₂) - ∫ x, a x ∂((r : ℝ≥0∞) • σ₁)
            rw [integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal]
            have h1 : ∫ x, a x ∂σ₁ = jordanPos h a := integral_posDualToMeasure _ _ a
            have h2 : ∫ x, a x ∂σ₂ = jordanNeg h a := integral_posDualToMeasure _ _ a
            have h3 := congrArg (fun f : StrongDual ℝ C(Cantor, ℝ) => f a) (jordanPos_sub_jordanNeg h)
            change jordanPos h a - jordanNeg h a = h a at h3
            rw [h1, h2]
            change c * h a = (-c) * jordanNeg h a - (-c) * jordanPos h a
            rw [← h3]; ring
          rw [JFunOf_sub D (c • h) ((r : ℝ≥0∞) • σ₂) ((r : ℝ≥0∞) • σ₁) hsm]
          have hA : measureToDualOf (D.JPlus ((r : ℝ≥0∞) • σ₂)) (D.JPlus_fin _ inferInstance) =
              (-c) • measureToDual (D.JPlus σ₂) := by
            ext a
            change ∫ x, a x ∂(D.JPlus ((r : ℝ≥0∞) • σ₂)) = (-c) * ∫ x, a x ∂(D.JPlus σ₂)
            rw [D.JPlus_smul r σ₂ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          have hB : measureToDualOf (D.JPlus ((r : ℝ≥0∞) • σ₁)) (D.JPlus_fin _ inferInstance) =
              (-c) • measureToDual (D.JPlus σ₁) := by
            ext a
            change ∫ x, a x ∂(D.JPlus ((r : ℝ≥0∞) • σ₁)) = (-c) * ∫ x, a x ∂(D.JPlus σ₁)
            rw [D.JPlus_smul r σ₁ inferInstance, integral_smul_measure, ENNReal.coe_toReal]
            rfl
          rw [hA, hB]
          ext a
          change (-c) * measureToDual (D.JPlus σ₂) a - (-c) * measureToDual (D.JPlus σ₁) a =
            c * (measureToDual (D.JPlus σ₁) a - measureToDual (D.JPlus σ₂) a)
          ring }
    3
    (JFunOf_norm_le D)

private noncomputable def buildRealDualProj : RealDualProj := by
  let D : MeasureProjData := buildMeasureProjData
  let PReal := buildPReal D
  let JReal := buildJReal D
  have hcomp_meas : ∀ (μ : Measure BetaN) [IsFiniteMeasure μ],
      (measureToDual μ).comp compQReal =
        measureToDualOf (μ.map qSurj) (Measure.isFiniteMeasure_map μ qSurj) := by
    intro μ _
    ext g
    change ∫ y, g (qSurj y) ∂μ = ∫ z, g z ∂(μ.map qSurj)
    exact (integral_map qSurj.continuous.aemeasurable g.continuous.aestronglyMeasurable).symm
  have hPReal_pos : ∀ g, IsPosDual g → IsPosDual (PReal g) := by
    intro g hg
    have := posDualToMeasure_isFinite g hg
    have := posDualToMeasure_regular g hg
    have heq : PReal g = measureToDualOf (D.PPlus (posDualToMeasure g hg))
        (D.PPlus_fin _ inferInstance) := by
      have hg' : g = measureToDual (posDualToMeasure g hg) :=
        (measureToDualOf_posDualToMeasure g hg).symm
      change PFunOf D g = _
      conv_lhs => rw [hg']
      exact PFunOf_meas D (posDualToMeasure g hg)
    rw [heq]
    have := D.PPlus_fin (posDualToMeasure g hg) inferInstance
    exact isPosDual_measureToDual _
  have hPReal_le : ∀ g, IsPosDual g → ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → PReal g a ≤ g a := by
    intro g hg a ha
    have := posDualToMeasure_isFinite g hg
    have := posDualToMeasure_regular g hg
    have heq : PReal g = measureToDualOf (D.PPlus (posDualToMeasure g hg))
        (D.PPlus_fin _ inferInstance) := by
      have hg' : g = measureToDual (posDualToMeasure g hg) :=
        (measureToDualOf_posDualToMeasure g hg).symm
      change PFunOf D g = _
      conv_lhs => rw [hg']
      exact PFunOf_meas D (posDualToMeasure g hg)
    rw [heq, ← integral_posDualToMeasure g hg a]
    exact integral_mono_measure (D.PPlus_le _) (ae_of_all _ ha) (integrable_continuousMap _ a)
  have hJReal_comp : ∀ h, (JReal h).comp compQReal = h := by
    intro h
    have := posDualToMeasure_isFinite (jordanPos h) (isPosDual_jordanPos h)
    have := posDualToMeasure_isFinite (jordanNeg h) (isPosDual_jordanNeg h)
    have := posDualToMeasure_regular (jordanPos h) (isPosDual_jordanPos h)
    have := posDualToMeasure_regular (jordanNeg h) (isPosDual_jordanNeg h)
    let σ₁ := posDualToMeasure (jordanPos h) (isPosDual_jordanPos h)
    let σ₂ := posDualToMeasure (jordanNeg h) (isPosDual_jordanNeg h)
    have := D.JPlus_fin σ₁ inferInstance
    have := D.JPlus_fin σ₂ inferInstance
    change (measureToDual (D.JPlus σ₁) - measureToDual (D.JPlus σ₂)).comp compQReal = h
    rw [ContinuousLinearMap.sub_comp, hcomp_meas (D.JPlus σ₁), hcomp_meas (D.JPlus σ₂)]
    ext g
    have h1 : (D.JPlus σ₁).map qSurj = σ₁ := D.map_JPlus σ₁ inferInstance inferInstance
    have h2 : (D.JPlus σ₂).map qSurj = σ₂ := D.map_JPlus σ₂ inferInstance inferInstance
    change ∫ z, g z ∂((D.JPlus σ₁).map qSurj) - ∫ z, g z ∂((D.JPlus σ₂).map qSurj) = h g
    rw [h1, h2, integral_posDualToMeasure, integral_posDualToMeasure]
    exact congrArg (fun f : StrongDual ℝ C(Cantor, ℝ) => f g) (jordanPos_sub_jordanNeg h)
  have hPReal_JReal : ∀ h, PReal (JReal h) = JReal h := by
    intro h
    have := posDualToMeasure_isFinite (jordanPos h) (isPosDual_jordanPos h)
    have := posDualToMeasure_isFinite (jordanNeg h) (isPosDual_jordanNeg h)
    have := posDualToMeasure_regular (jordanPos h) (isPosDual_jordanPos h)
    have := posDualToMeasure_regular (jordanNeg h) (isPosDual_jordanNeg h)
    let σ₁ := posDualToMeasure (jordanPos h) (isPosDual_jordanPos h)
    let σ₂ := posDualToMeasure (jordanNeg h) (isPosDual_jordanNeg h)
    have := D.JPlus_fin σ₁ inferInstance
    have := D.JPlus_fin σ₂ inferInstance
    have := D.JPlus_reg σ₁ inferInstance inferInstance
    have := D.JPlus_reg σ₂ inferInstance inferInstance
    change PReal (measureToDual (D.JPlus σ₁) - measureToDual (D.JPlus σ₂)) =
      measureToDual (D.JPlus σ₁) - measureToDual (D.JPlus σ₂)
    rw [map_sub]
    have h1 : PReal (measureToDual (D.JPlus σ₁)) =
        measureToDualOf (D.PPlus (D.JPlus σ₁)) (D.PPlus_fin _ inferInstance) :=
      PFunOf_meas D (D.JPlus σ₁)
    have h2 : PReal (measureToDual (D.JPlus σ₂)) =
        measureToDualOf (D.PPlus (D.JPlus σ₂)) (D.PPlus_fin _ inferInstance) :=
      PFunOf_meas D (D.JPlus σ₂)
    rw [h1, h2]
    ext a
    change ∫ y, a y ∂(D.PPlus (D.JPlus σ₁)) - ∫ y, a y ∂(D.PPlus (D.JPlus σ₂)) =
      ∫ y, a y ∂(D.JPlus σ₁) - ∫ y, a y ∂(D.JPlus σ₂)
    rw [D.PPlus_JPlus σ₁ inferInstance inferInstance, D.PPlus_JPlus σ₂ inferInstance inferInstance]
  have hJReal_comp_PReal : ∀ g, JReal ((PReal g).comp compQReal) = PReal g := by
    intro g
    have := posDualToMeasure_isFinite (jordanPos g) (isPosDual_jordanPos g)
    have := posDualToMeasure_isFinite (jordanNeg g) (isPosDual_jordanNeg g)
    have := posDualToMeasure_regular (jordanPos g) (isPosDual_jordanPos g)
    have := posDualToMeasure_regular (jordanNeg g) (isPosDual_jordanNeg g)
    let μ₁ := posDualToMeasure (jordanPos g) (isPosDual_jordanPos g)
    let μ₂ := posDualToMeasure (jordanNeg g) (isPosDual_jordanNeg g)
    have := D.PPlus_fin μ₁ inferInstance
    have := D.PPlus_fin μ₂ inferInstance
    have := D.PPlus_reg μ₁ inferInstance inferInstance
    have := D.PPlus_reg μ₂ inferInstance inferInstance
    have : IsFiniteMeasure ((D.PPlus μ₁).map qSurj) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((D.PPlus μ₂).map qSurj) := Measure.isFiniteMeasure_map _ _
    have : ((D.PPlus μ₁).map qSurj).InnerRegular :=
      Measure.InnerRegular.map_of_continuous qSurj.continuous
    have : ((D.PPlus μ₂).map qSurj).InnerRegular :=
      Measure.InnerRegular.map_of_continuous qSurj.continuous
    have : ((D.PPlus μ₁).map qSurj).Regular := inferInstance
    have : ((D.PPlus μ₂).map qSurj).Regular := inferInstance
    change JReal ((measureToDual (D.PPlus μ₁) - measureToDual (D.PPlus μ₂)).comp compQReal) =
      measureToDual (D.PPlus μ₁) - measureToDual (D.PPlus μ₂)
    rw [ContinuousLinearMap.sub_comp, hcomp_meas (D.PPlus μ₁), hcomp_meas (D.PPlus μ₂), map_sub]
    have h1 : JReal (measureToDual ((D.PPlus μ₁).map qSurj)) =
        measureToDualOf (D.JPlus ((D.PPlus μ₁).map qSurj)) (D.JPlus_fin _ inferInstance) :=
      JFunOf_meas D ((D.PPlus μ₁).map qSurj)
    have h2 : JReal (measureToDual ((D.PPlus μ₂).map qSurj)) =
        measureToDualOf (D.JPlus ((D.PPlus μ₂).map qSurj)) (D.JPlus_fin _ inferInstance) :=
      JFunOf_meas D ((D.PPlus μ₂).map qSurj)
    change JReal (measureToDual ((D.PPlus μ₁).map qSurj)) -
      JReal (measureToDual ((D.PPlus μ₂).map qSurj)) = _
    rw [h1, h2]
    ext a
    change ∫ y, a y ∂(D.JPlus ((D.PPlus μ₁).map qSurj)) -
        ∫ y, a y ∂(D.JPlus ((D.PPlus μ₂).map qSurj)) =
      ∫ y, a y ∂(D.PPlus μ₁) - ∫ y, a y ∂(D.PPlus μ₂)
    rw [D.JPlus_map_PPlus μ₁ inferInstance inferInstance,
      D.JPlus_map_PPlus μ₂ inferInstance inferInstance]
  have hPReal_PReal : ∀ g, PReal (PReal g) = PReal g := fun g => by
    rw [← hJReal_comp_PReal g, hPReal_JReal]
  have hPReal_norm : ∀ g, ‖PReal g‖ ≤ 3 * ‖g‖ := PFunOf_norm_le D
  have hJReal_norm : ∀ h, ‖JReal h‖ ≤ 3 * ‖h‖ := JFunOf_norm_le D
  exact ⟨PReal, JReal, hPReal_norm, hJReal_norm, hPReal_pos, hPReal_le, hPReal_PReal,
    hJReal_comp, hPReal_JReal, hJReal_comp_PReal⟩

end RealDualProjection

/-! ### Part G: Complexification of the projection -/

section ComplexHelpers

private noncomputable def ofRealC {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    C(X, ℝ) →L[ℝ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b => ⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩
      map_add' := fun a b => by ext x; simp
      map_smul' := fun c a => by ext x; simp }
    1
    (fun b => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg b)]
      intro x
      change ‖(b x : ℂ)‖ ≤ ‖b‖
      rw [Complex.norm_real]
      exact ContinuousMap.norm_coe_le_norm b x)

private noncomputable def rePartC {X : Type*} [TopologicalSpace X] (a : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x => (a x).re, Complex.continuous_re.comp a.continuous⟩

private noncomputable def imPartC {X : Type*} [TopologicalSpace X] (a : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x => (a x).im, Complex.continuous_im.comp a.continuous⟩

private lemma norm_rePartC_le {X : Type*} [TopologicalSpace X] [CompactSpace X] (a : C(X, ℂ)) :
    ‖rePartC a‖ ≤ ‖a‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg a)]
  intro x
  change ‖(a x).re‖ ≤ ‖a‖
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (a x)).trans (ContinuousMap.norm_coe_le_norm a x)

private lemma norm_imPartC_le {X : Type*} [TopologicalSpace X] [CompactSpace X] (a : C(X, ℂ)) :
    ‖imPartC a‖ ≤ ‖a‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg a)]
  intro x
  change ‖(a x).im‖ ≤ ‖a‖
  rw [Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm (a x)).trans (ContinuousMap.norm_coe_le_norm a x)

private lemma eq_ofRealC_re_add_I_im {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : C(X, ℂ)) :
    a = ofRealC (rePartC a) + Complex.I • ofRealC (imPartC a) := by
  ext x
  change a x = ((a x).re : ℂ) + Complex.I * ((a x).im : ℂ)
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (a x)).symm

private noncomputable def dualRe {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) : StrongDual ℝ C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun b => (f (ofRealC b)).re
      map_add' := fun a b => by rw [map_add, map_add, Complex.add_re]
      map_smul' := fun c a => by
        rw [map_smul]
        change (f ((c : ℂ) • ofRealC a)).re = c * (f (ofRealC a)).re
        rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring }
    ‖f‖
    (fun b => by
      rw [Real.norm_eq_abs]
      calc |(f (ofRealC b)).re| ≤ ‖f (ofRealC b)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖f‖ * ‖ofRealC b‖ := f.le_opNorm _
        _ ≤ ‖f‖ * ‖b‖ := mul_le_mul_of_nonneg_left
            (by
              rw [ContinuousMap.norm_le _ (norm_nonneg b)]
              intro x; change ‖(b x : ℂ)‖ ≤ ‖b‖
              rw [Complex.norm_real]; exact ContinuousMap.norm_coe_le_norm b x) (norm_nonneg f))

private noncomputable def dualIm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) : StrongDual ℝ C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun b => (f (ofRealC b)).im
      map_add' := fun a b => by rw [map_add, map_add, Complex.add_im]
      map_smul' := fun c a => by
        rw [map_smul]
        change (f ((c : ℂ) • ofRealC a)).im = c * (f (ofRealC a)).im
        rw [map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring }
    ‖f‖
    (fun b => by
      rw [Real.norm_eq_abs]
      calc |(f (ofRealC b)).im| ≤ ‖f (ofRealC b)‖ := Complex.abs_im_le_norm _
        _ ≤ ‖f‖ * ‖ofRealC b‖ := f.le_opNorm _
        _ ≤ ‖f‖ * ‖b‖ := mul_le_mul_of_nonneg_left
            (by
              rw [ContinuousMap.norm_le _ (norm_nonneg b)]
              intro x; change ‖(b x : ℂ)‖ ≤ ‖b‖
              rw [Complex.norm_real]; exact ContinuousMap.norm_coe_le_norm b x) (norm_nonneg f))

private lemma dualRe_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) : ‖dualRe f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

private lemma dualIm_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) : ‖dualIm f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

private noncomputable def ofRealDuals {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g₁ g₂ : StrongDual ℝ C(X, ℝ)) : StrongDual ℂ C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        ((g₁ (rePartC a) - g₂ (imPartC a) : ℝ) : ℂ) +
          Complex.I * ((g₂ (rePartC a) + g₁ (imPartC a) : ℝ) : ℂ)
      map_add' := fun a b => by
        have hre : rePartC (a + b) = rePartC a + rePartC b := by ext x; simp [rePartC]
        have him : imPartC (a + b) = imPartC a + imPartC b := by ext x; simp [imPartC]
        rw [hre, him, map_add, map_add, map_add, map_add]
        apply Complex.ext <;> (simp; ring)
      map_smul' := fun c a => by
        have hre : rePartC (c • a) = c.re • rePartC a - c.im • imPartC a := by
          ext x; simp [rePartC, imPartC, Complex.mul_re]
        have him : imPartC (c • a) = c.im • rePartC a + c.re • imPartC a := by
          ext x; simp [rePartC, imPartC, Complex.mul_im]; ring
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
          map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [RingHom.id_apply, smul_eq_mul]
        apply Complex.ext <;> (simp; ring) }
    (2 * (‖g₁‖ + ‖g₂‖))
    (fun a => by
      let z : ℂ := ((g₁ (rePartC a) - g₂ (imPartC a) : ℝ) : ℂ) +
        Complex.I * ((g₂ (rePartC a) + g₁ (imPartC a) : ℝ) : ℂ)
      change ‖z‖ ≤ 2 * (‖g₁‖ + ‖g₂‖) * ‖a‖
      have h1 : ‖((g₁ (rePartC a) - g₂ (imPartC a) : ℝ) : ℂ)‖ ≤ (‖g₁‖ + ‖g₂‖) * ‖a‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have ha1 : |g₁ (rePartC a)| ≤ ‖g₁‖ * ‖a‖ :=
          (g₁.le_opNorm (rePartC a)).trans
            (mul_le_mul_of_nonneg_left (norm_rePartC_le a) (norm_nonneg g₁))
        have ha2 : |g₂ (imPartC a)| ≤ ‖g₂‖ * ‖a‖ :=
          (g₂.le_opNorm (imPartC a)).trans
            (mul_le_mul_of_nonneg_left (norm_imPartC_le a) (norm_nonneg g₂))
        have htri := abs_sub (g₁ (rePartC a)) (g₂ (imPartC a))
        linarith
      have h2 : ‖Complex.I * ((g₂ (rePartC a) + g₁ (imPartC a) : ℝ) : ℂ)‖ ≤ (‖g₁‖ + ‖g₂‖) * ‖a‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have ha1 : |g₂ (rePartC a)| ≤ ‖g₂‖ * ‖a‖ :=
          (g₂.le_opNorm (rePartC a)).trans
            (mul_le_mul_of_nonneg_left (norm_rePartC_le a) (norm_nonneg g₂))
        have ha2 : |g₁ (imPartC a)| ≤ ‖g₁‖ * ‖a‖ :=
          (g₁.le_opNorm (imPartC a)).trans
            (mul_le_mul_of_nonneg_left (norm_imPartC_le a) (norm_nonneg g₁))
        have htri := abs_add_le (g₂ (rePartC a)) (g₁ (imPartC a))
        linarith
      have htri := norm_add_le ((g₁ (rePartC a) - g₂ (imPartC a) : ℝ) : ℂ)
        (Complex.I * ((g₂ (rePartC a) + g₁ (imPartC a) : ℝ) : ℂ))
      linarith)

private lemma ofRealDuals_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g₁ g₂ : StrongDual ℝ C(X, ℝ)) : ‖ofRealDuals g₁ g₂‖ ≤ 2 * (‖g₁‖ + ‖g₂‖) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma ofRealDuals_dualRe_dualIm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) :
    ofRealDuals (dualRe f) (dualIm f) = f := by
  ext a
  conv_rhs => rw [eq_ofRealC_re_add_I_im a, map_add, map_smul, smul_eq_mul]
  change (((f (ofRealC (rePartC a))).re - (f (ofRealC (imPartC a))).im : ℝ) : ℂ) +
      Complex.I * (((f (ofRealC (rePartC a))).im + (f (ofRealC (imPartC a))).re : ℝ) : ℂ) =
    f (ofRealC (rePartC a)) + Complex.I * f (ofRealC (imPartC a))
  apply Complex.ext <;> (simp; try ring)

private lemma dualRe_ofRealDuals {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g₁ g₂ : StrongDual ℝ C(X, ℝ)) :
    dualRe (ofRealDuals g₁ g₂) = g₁ := by
  ext b
  have hre : rePartC (ofRealC b) = b := by ext x; simp [rePartC, ofRealC]
  have him : imPartC (ofRealC b) = 0 := by ext x; simp [imPartC, ofRealC]
  change (((g₁ (rePartC (ofRealC b)) - g₂ (imPartC (ofRealC b)) : ℝ) : ℂ) +
      Complex.I * ((g₂ (rePartC (ofRealC b)) + g₁ (imPartC (ofRealC b)) : ℝ) : ℂ)).re = g₁ b
  rw [hre, him, map_zero, map_zero]
  simp

private lemma dualIm_ofRealDuals {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g₁ g₂ : StrongDual ℝ C(X, ℝ)) :
    dualIm (ofRealDuals g₁ g₂) = g₂ := by
  ext b
  have hre : rePartC (ofRealC b) = b := by ext x; simp [rePartC, ofRealC]
  have him : imPartC (ofRealC b) = 0 := by ext x; simp [imPartC, ofRealC]
  change (((g₁ (rePartC (ofRealC b)) - g₂ (imPartC (ofRealC b)) : ℝ) : ℂ) +
      Complex.I * ((g₂ (rePartC (ofRealC b)) + g₁ (imPartC (ofRealC b)) : ℝ) : ℂ)).im = g₂ b
  rw [hre, him, map_zero, map_zero]
  simp

private lemma dualRe_add {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f₁ f₂ : StrongDual ℂ C(X, ℂ)) : dualRe (f₁ + f₂) = dualRe f₁ + dualRe f₂ := by
  ext b; change (f₁ (ofRealC b) + f₂ (ofRealC b)).re = _; simp [dualRe]

private lemma dualIm_add {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f₁ f₂ : StrongDual ℂ C(X, ℂ)) : dualIm (f₁ + f₂) = dualIm f₁ + dualIm f₂ := by
  ext b; change (f₁ (ofRealC b) + f₂ (ofRealC b)).im = _; simp [dualIm]

private lemma dualRe_smul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : ℂ) (f : StrongDual ℂ C(X, ℂ)) :
    dualRe (c • f) = c.re • dualRe f - c.im • dualIm f := by
  ext b
  change (c * f (ofRealC b)).re = c.re * (f (ofRealC b)).re - c.im * (f (ofRealC b)).im
  exact Complex.mul_re _ _

private lemma dualIm_smul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : ℂ) (f : StrongDual ℂ C(X, ℂ)) :
    dualIm (c • f) = c.im • dualRe f + c.re • dualIm f := by
  ext b
  change (c * f (ofRealC b)).im = c.im * (f (ofRealC b)).re + c.re * (f (ofRealC b)).im
  rw [Complex.mul_im]; ring

private lemma dualRe_dualStar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) : dualRe (dualStar f) = dualRe f := by
  ext b
  have hs : star (ofRealC b) = ofRealC b := by ext x; simp [ofRealC]
  change (star (f (star (ofRealC b)))).re = (f (ofRealC b)).re
  rw [hs]
  exact Complex.conj_re _

private lemma dualIm_dualStar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) : dualIm (dualStar f) = -dualIm f := by
  ext b
  have hs : star (ofRealC b) = ofRealC b := by ext x; simp [ofRealC]
  change (star (f (star (ofRealC b)))).im = -(f (ofRealC b)).im
  rw [hs]
  exact Complex.conj_im _

private lemma ofRealC_mul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a b : C(X, ℝ)) : ofRealC (a * b) = ofRealC a * ofRealC b := by
  ext x; simp [ofRealC]

private lemma dualRe_dualActLL_ofRealC {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) (b : C(X, ℝ)) :
    dualRe (dualActLL f (ofRealC b)) = realMulAct (dualRe f) b := by
  ext a
  change (f (ofRealC b * ofRealC a)).re = (f (ofRealC (b * a))).re
  rw [ofRealC_mul]

private lemma dualIm_dualActLL_ofRealC {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : StrongDual ℂ C(X, ℂ)) (b : C(X, ℝ)) :
    dualIm (dualActLL f (ofRealC b)) = realMulAct (dualIm f) b := by
  ext a
  change (f (ofRealC b * ofRealC a)).im = (f (ofRealC (b * a))).im
  rw [ofRealC_mul]

private noncomputable def compQCpx : C(Cantor, ℂ) →L[ℂ] C(BetaN, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp qSurj
      map_add' := fun _ _ => by ext u; rfl
      map_smul' := fun _ _ => by ext u; rfl }
    1
    (fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro u
      exact ContinuousMap.norm_coe_le_norm g (qSurj u))

private lemma dualActLL_bound_pos (f : StrongDual ℂ C(BetaN, ℂ))
    (μ₁ μ₂ μ₃ μ₄ : StrongDual ℝ C(BetaN, ℝ))
    (h1 : IsPosDual μ₁) (h2 : IsPosDual μ₂) (h3 : IsPosDual μ₃) (h4 : IsPosDual μ₄)
    (hre : dualRe f = μ₁ - μ₂) (him : dualIm f = μ₃ - μ₄)
    (b : C(BetaN, ℝ)) (hb : ∀ x, 0 ≤ b x) :
    ‖dualActLL f (ofRealC b)‖ ≤ 4 * (μ₁ + μ₂ + μ₃ + μ₄) b := by
  have hμ_pos : 0 ≤ μ₁ b + μ₂ b + μ₃ b + μ₄ b := by
    linarith [h1 b hb, h2 b hb, h3 b hb, h4 b hb]
  refine ContinuousLinearMap.opNorm_le_bound _ (by change 0 ≤ 4 * (μ₁ b + μ₂ b + μ₃ b + μ₄ b); linarith) (fun a => ?_)
  have hv_bound : ∀ (ν : StrongDual ℝ C(BetaN, ℝ)) (_ : IsPosDual ν) (v : C(BetaN, ℝ)),
      ‖v‖ ≤ ‖a‖ → |ν (b * v)| ≤ ν b * ‖a‖ := by
    intro ν hν v hv
    have hu : ν (b * v) ≤ ν b * ‖a‖ := by
      have hsm : ν b * ‖a‖ = ν (‖a‖ • b) := by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsm]
      refine isPosDual_mono hν (fun x => ?_)
      change b x * v x ≤ ‖a‖ * b x
      have hvx : v x ≤ ‖a‖ :=
        ((le_abs_self (v x)).trans (ContinuousMap.norm_coe_le_norm v x)).trans hv
      nlinarith [hb x]
    have hl : -(ν b * ‖a‖) ≤ ν (b * v) := by
      have hsm : -(ν b * ‖a‖) = ν (-(‖a‖ • b)) := by rw [map_neg, map_smul, smul_eq_mul, mul_comm]
      rw [hsm]
      refine isPosDual_mono hν (fun x => ?_)
      change -(‖a‖ * b x) ≤ b x * v x
      have hvx : -‖a‖ ≤ v x := by
        have := (neg_le_abs (v x)).trans ((ContinuousMap.norm_coe_le_norm v x).trans hv)
        linarith
      nlinarith [hb x]
    exact abs_le.mpr ⟨hl, hu⟩
  have hre_bv : ∀ v : C(BetaN, ℝ), ‖v‖ ≤ ‖a‖ → |dualRe f (b * v)| ≤ (μ₁ b + μ₂ b) * ‖a‖ := by
    intro v hv
    rw [hre]
    change |μ₁ (b * v) - μ₂ (b * v)| ≤ (μ₁ b + μ₂ b) * ‖a‖
    have ha1 := hv_bound μ₁ h1 v hv
    have ha2 := hv_bound μ₂ h2 v hv
    have htri := abs_sub (μ₁ (b * v)) (μ₂ (b * v))
    linarith
  have him_bv : ∀ v : C(BetaN, ℝ), ‖v‖ ≤ ‖a‖ → |dualIm f (b * v)| ≤ (μ₃ b + μ₄ b) * ‖a‖ := by
    intro v hv
    rw [him]
    change |μ₃ (b * v) - μ₄ (b * v)| ≤ (μ₃ b + μ₄ b) * ‖a‖
    have ha1 := hv_bound μ₃ h3 v hv
    have ha2 := hv_bound μ₄ h4 v hv
    have htri := abs_sub (μ₃ (b * v)) (μ₄ (b * v))
    linarith
  have hfba : dualActLL f (ofRealC b) a =
      ((dualRe f (b * rePartC a) - dualIm f (b * imPartC a) : ℝ) : ℂ) +
      Complex.I * ((dualIm f (b * rePartC a) + dualRe f (b * imPartC a) : ℝ) : ℂ) := by
    have hdecomp : ofRealC b * a = ofRealC (b * rePartC a) + Complex.I • ofRealC (b * imPartC a) := by
      ext x
      change (b x : ℂ) * a x = ((b x * (a x).re : ℝ) : ℂ) + Complex.I * ((b x * (a x).im : ℝ) : ℂ)
      apply Complex.ext <;> simp
    change f (ofRealC b * a) = _
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
    apply Complex.ext <;> (simp [dualRe, dualIm]; try ring)
  rw [hfba]
  have hA1 := hre_bv (rePartC a) (norm_rePartC_le a)
  have hA2 := him_bv (imPartC a) (norm_imPartC_le a)
  have hB1 := him_bv (rePartC a) (norm_rePartC_le a)
  have hB2 := hre_bv (imPartC a) (norm_imPartC_le a)
  have hnorm1 : ‖((dualRe f (b * rePartC a) - dualIm f (b * imPartC a) : ℝ) : ℂ)‖ ≤
      (μ₁ b + μ₂ b + μ₃ b + μ₄ b) * ‖a‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have htri := abs_sub (dualRe f (b * rePartC a)) (dualIm f (b * imPartC a))
    linarith
  have hnorm2 : ‖Complex.I * ((dualIm f (b * rePartC a) + dualRe f (b * imPartC a) : ℝ) : ℂ)‖ ≤
      (μ₁ b + μ₂ b + μ₃ b + μ₄ b) * ‖a‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have htri := abs_add_le (dualIm f (b * rePartC a)) (dualRe f (b * imPartC a))
    linarith
  have htri := norm_add_le ((dualRe f (b * rePartC a) - dualIm f (b * imPartC a) : ℝ) : ℂ)
    (Complex.I * ((dualIm f (b * rePartC a) + dualRe f (b * imPartC a) : ℝ) : ℂ))
  have hnonneg : 0 ≤ (μ₁ b + μ₂ b + μ₃ b + μ₄ b) * ‖a‖ := mul_nonneg hμ_pos (norm_nonneg a)
  change ‖_‖ ≤ 4 * (μ₁ b + μ₂ b + μ₃ b + μ₄ b) * ‖a‖
  linarith

end ComplexHelpers

section ComplexProjection

variable [MeasurableSpace BetaN] [BorelSpace BetaN]

private lemma PReal_solid_im (R : RealDualProj) {g h : StrongDual ℝ C(BetaN, ℝ)}
    (hh : IsPosDual h) (hle : ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → h a ≤ g a)
    (hfix : R.PReal g = g) : R.PReal h = h := by
  have hdiff_pos : IsPosDual (g - h) := fun a ha => by
    change g a - h a ≥ 0; linarith [hle a ha]
  have hpos_eq : ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → R.PReal h a = h a := by
    intro a ha
    have h1 := R.PReal_le_self h hh a ha
    have h2 := R.PReal_le_self (g - h) hdiff_pos a ha
    have hsum : R.PReal h a + R.PReal (g - h) a = g a := by
      have : R.PReal h + R.PReal (g - h) = R.PReal g := by rw [← map_add, add_sub_cancel]
      have hx := congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ a) this
      rw [hfix] at hx
      exact hx
    change g a - h a ≥ R.PReal (g - h) a at h2
    linarith
  ext a
  rw [← cPos_sub_cNeg a, map_sub, map_sub, hpos_eq (cPos a) (cPos_nonneg a),
    hpos_eq (cNeg a) (cNeg_nonneg a)]

private lemma PReal_solid_ker (R : RealDualProj) {g h : StrongDual ℝ C(BetaN, ℝ)}
    (hh : IsPosDual h) (hle : ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → h a ≤ g a)
    (hzero : R.PReal g = 0) : R.PReal h = 0 := by
  have hdiff_pos : IsPosDual (g - h) := fun a ha => by
    change g a - h a ≥ 0; linarith [hle a ha]
  have hpos_eq : ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → R.PReal h a = 0 := by
    intro a ha
    have h1 : 0 ≤ R.PReal h a := R.PReal_pos h hh a ha
    have h2 : 0 ≤ R.PReal (g - h) a := R.PReal_pos (g - h) hdiff_pos a ha
    have hsum : R.PReal h a + R.PReal (g - h) a = 0 := by
      have : R.PReal h + R.PReal (g - h) = R.PReal g := by rw [← map_add, add_sub_cancel]
      have hx := congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ a) this
      rw [hzero] at hx
      exact hx
    linarith
  ext a
  rw [← cPos_sub_cNeg a, map_sub, hpos_eq (cPos a) (cPos_nonneg a),
    hpos_eq (cNeg a) (cNeg_nonneg a), sub_self]
  rfl

private lemma PReal_realMulAct (R : RealDualProj) (g : StrongDual ℝ C(BetaN, ℝ))
    (b : C(BetaN, ℝ)) :
    R.PReal (realMulAct g b) = realMulAct (R.PReal g) b := by
  have hpos_nonneg : ∀ (μ : StrongDual ℝ C(BetaN, ℝ)) (b₀ : C(BetaN, ℝ)),
      IsPosDual μ → (∀ x, 0 ≤ b₀ x) →
      (R.PReal μ = μ → R.PReal (realMulAct μ b₀) = realMulAct μ b₀) ∧
      (R.PReal μ = 0 → R.PReal (realMulAct μ b₀) = 0) := by
    intro μ b₀ hμ hb₀
    have hmul_pos : IsPosDual (realMulAct μ b₀) := fun a ha =>
      hμ (b₀ * a) (fun x => mul_nonneg (hb₀ x) (ha x))
    have hmul_le : ∀ a : C(BetaN, ℝ), (∀ x, 0 ≤ a x) → realMulAct μ b₀ a ≤ (‖b₀‖ • μ) a := by
      intro a ha
      change μ (b₀ * a) ≤ ‖b₀‖ * μ a
      have hsm : ‖b₀‖ * μ a = μ (‖b₀‖ • a) := by rw [map_smul, smul_eq_mul]
      rw [hsm]
      refine isPosDual_mono hμ (fun x => ?_)
      change b₀ x * a x ≤ ‖b₀‖ * a x
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self (b₀ x)).trans (ContinuousMap.norm_coe_le_norm b₀ x)) (ha x)
    constructor
    · intro hfix
      exact PReal_solid_im R hmul_pos hmul_le (by rw [map_smul, hfix])
    · intro hzero
      exact PReal_solid_ker R hmul_pos hmul_le (by rw [map_smul, hzero, smul_zero])
  have hnonneg : ∀ (g₀ : StrongDual ℝ C(BetaN, ℝ)) (b₀ : C(BetaN, ℝ)), (∀ x, 0 ≤ b₀ x) →
      R.PReal (realMulAct g₀ b₀) = realMulAct (R.PReal g₀) b₀ := by
    intro g₀ b₀ hb₀
    let g1 := R.PReal g₀
    let g2 := g₀ - R.PReal g₀
    have hg1_fix : R.PReal g1 = g1 := R.PReal_PReal g₀
    have hg2_zero : R.PReal g2 = 0 := by rw [map_sub, R.PReal_PReal, sub_self]
    have h1 : R.PReal (realMulAct g1 b₀) = realMulAct g1 b₀ := by
      let μ₁ := R.PReal (jordanPos g1)
      let μ₂ := R.PReal (jordanNeg g1)
      have hsub : g1 = μ₁ - μ₂ := by rw [← map_sub, jordanPos_sub_jordanNeg, hg1_fix]
      have hmul_sub : realMulAct g1 b₀ = realMulAct μ₁ b₀ - realMulAct μ₂ b₀ := by
        ext a; change g1 (b₀ * a) = μ₁ (b₀ * a) - μ₂ (b₀ * a); rw [hsub]; rfl
      rw [hmul_sub, map_sub,
        (hpos_nonneg μ₁ b₀ (R.PReal_pos _ (isPosDual_jordanPos g1)) hb₀).1 (R.PReal_PReal _),
        (hpos_nonneg μ₂ b₀ (R.PReal_pos _ (isPosDual_jordanNeg g1)) hb₀).1 (R.PReal_PReal _)]
    have h2 : R.PReal (realMulAct g2 b₀) = 0 := by
      let ν₁ := jordanPos g2 - R.PReal (jordanPos g2)
      let ν₂ := jordanNeg g2 - R.PReal (jordanNeg g2)
      have hν₁_pos : IsPosDual ν₁ := fun a ha => by
        change jordanPos g2 a - R.PReal (jordanPos g2) a ≥ 0
        linarith [R.PReal_le_self (jordanPos g2) (isPosDual_jordanPos g2) a ha]
      have hν₂_pos : IsPosDual ν₂ := fun a ha => by
        change jordanNeg g2 a - R.PReal (jordanNeg g2) a ≥ 0
        linarith [R.PReal_le_self (jordanNeg g2) (isPosDual_jordanNeg g2) a ha]
      have hsub : g2 = ν₁ - ν₂ := by
        have h3 : R.PReal (jordanPos g2) - R.PReal (jordanNeg g2) = 0 := by
          rw [← map_sub, jordanPos_sub_jordanNeg, hg2_zero]
        ext a
        have h3a := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) h3
        have hja := congrArg (fun f : StrongDual ℝ C(BetaN, ℝ) => f a) (jordanPos_sub_jordanNeg g2)
        change R.PReal (jordanPos g2) a - R.PReal (jordanNeg g2) a = 0 at h3a
        change jordanPos g2 a - jordanNeg g2 a = g2 a at hja
        change g2 a = (jordanPos g2 a - R.PReal (jordanPos g2) a) -
          (jordanNeg g2 a - R.PReal (jordanNeg g2) a)
        linarith
      have hmul_sub : realMulAct g2 b₀ = realMulAct ν₁ b₀ - realMulAct ν₂ b₀ := by
        ext a; change g2 (b₀ * a) = ν₁ (b₀ * a) - ν₂ (b₀ * a); rw [hsub]; rfl
      rw [hmul_sub, map_sub,
        (hpos_nonneg ν₁ b₀ hν₁_pos hb₀).2 (by rw [map_sub, R.PReal_PReal, sub_self]),
        (hpos_nonneg ν₂ b₀ hν₂_pos hb₀).2 (by rw [map_sub, R.PReal_PReal, sub_self]), sub_self]
    have hg0 : g₀ = g1 + g2 := by simp [g1, g2]
    have hmul_add : realMulAct g₀ b₀ = realMulAct g1 b₀ + realMulAct g2 b₀ := by
      ext a; change g₀ (b₀ * a) = g1 (b₀ * a) + g2 (b₀ * a); rw [hg0]; rfl
    rw [hmul_add, map_add, h1, h2, add_zero]
  have hmul_b : realMulAct g b = realMulAct g (cPos b) - realMulAct g (cNeg b) := by
    ext a
    change g (b * a) = g (cPos b * a) - g (cNeg b * a)
    rw [← map_sub, ← sub_mul, cPos_sub_cNeg]
  have hmul_Pb : realMulAct (R.PReal g) b =
      realMulAct (R.PReal g) (cPos b) - realMulAct (R.PReal g) (cNeg b) := by
    ext a
    change R.PReal g (b * a) = R.PReal g (cPos b * a) - R.PReal g (cNeg b * a)
    rw [← map_sub, ← sub_mul, cPos_sub_cNeg]
  rw [hmul_b, hmul_Pb, map_sub, hnonneg g (cPos b) (cPos_nonneg b),
    hnonneg g (cNeg b) (cNeg_nonneg b)]

private noncomputable def PCpxOf (R : RealDualProj) :
    StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ofRealDuals (R.PReal (dualRe f)) (R.PReal (dualIm f))
      map_add' := fun f₁ f₂ => by
        rw [dualRe_add, dualIm_add, map_add, map_add]
        ext a
        simp only [ofRealDuals, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        apply Complex.ext <;> (simp; ring)
      map_smul' := fun c f => by
        rw [dualRe_smul, dualIm_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        ext a
        simp only [ofRealDuals, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply, sub_apply, add_apply, smul_eq_mul]
        apply Complex.ext <;> (simp; ring) }
    12
    (fun f => by
      have h1 := ofRealDuals_norm_le (R.PReal (dualRe f)) (R.PReal (dualIm f))
      have h2 : ‖R.PReal (dualRe f)‖ ≤ 3 * ‖f‖ :=
        (R.PReal_norm (dualRe f)).trans (mul_le_mul_of_nonneg_left (dualRe_norm_le f) (by norm_num))
      have h3 : ‖R.PReal (dualIm f)‖ ≤ 3 * ‖f‖ :=
        (R.PReal_norm (dualIm f)).trans (mul_le_mul_of_nonneg_left (dualIm_norm_le f) (by norm_num))
      change ‖ofRealDuals (R.PReal (dualRe f)) (R.PReal (dualIm f))‖ ≤ 12 * ‖f‖
      linarith)

private noncomputable def JCpxOf (R : RealDualProj) :
    StrongDual ℂ C(Cantor, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h => ofRealDuals (R.JReal (dualRe h)) (R.JReal (dualIm h))
      map_add' := fun h₁ h₂ => by
        rw [dualRe_add, dualIm_add, map_add, map_add]
        ext a
        simp only [ofRealDuals, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        apply Complex.ext <;> (simp; ring)
      map_smul' := fun c h => by
        rw [dualRe_smul, dualIm_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        ext a
        simp only [ofRealDuals, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply, sub_apply, add_apply, smul_eq_mul]
        apply Complex.ext <;> (simp; ring) }
    12
    (fun h => by
      have h1 := ofRealDuals_norm_le (R.JReal (dualRe h)) (R.JReal (dualIm h))
      have h2 : ‖R.JReal (dualRe h)‖ ≤ 3 * ‖h‖ :=
        (R.JReal_norm (dualRe h)).trans (mul_le_mul_of_nonneg_left (dualRe_norm_le h) (by norm_num))
      have h3 : ‖R.JReal (dualIm h)‖ ≤ 3 * ‖h‖ :=
        (R.JReal_norm (dualIm h)).trans (mul_le_mul_of_nonneg_left (dualIm_norm_le h) (by norm_num))
      change ‖ofRealDuals (R.JReal (dualRe h)) (R.JReal (dualIm h))‖ ≤ 12 * ‖h‖
      linarith)

private lemma PCpxOf_apply (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PCpxOf R f = ofRealDuals (R.PReal (dualRe f)) (R.PReal (dualIm f)) := rfl

private lemma JCpxOf_apply (R : RealDualProj) (h : StrongDual ℂ C(Cantor, ℂ)) :
    JCpxOf R h = ofRealDuals (R.JReal (dualRe h)) (R.JReal (dualIm h)) := rfl

private lemma dualRe_PCpxOf (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    dualRe (PCpxOf R f) = R.PReal (dualRe f) := dualRe_ofRealDuals _ _

private lemma dualIm_PCpxOf (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    dualIm (PCpxOf R f) = R.PReal (dualIm f) := dualIm_ofRealDuals _ _

private lemma dualRe_JCpxOf (R : RealDualProj) (h : StrongDual ℂ C(Cantor, ℂ)) :
    dualRe (JCpxOf R h) = R.JReal (dualRe h) := dualRe_ofRealDuals _ _

private lemma dualIm_JCpxOf (R : RealDualProj) (h : StrongDual ℂ C(Cantor, ℂ)) :
    dualIm (JCpxOf R h) = R.JReal (dualIm h) := dualIm_ofRealDuals _ _

private lemma PCpxOf_PCpxOf (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PCpxOf R (PCpxOf R f) = PCpxOf R f := by
  rw [PCpxOf_apply, dualRe_PCpxOf, dualIm_PCpxOf, R.PReal_PReal, R.PReal_PReal, ← PCpxOf_apply]

private lemma PCpxOf_dualStar (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PCpxOf R (dualStar f) = dualStar (PCpxOf R f) := by
  rw [← ofRealDuals_dualRe_dualIm (dualStar (PCpxOf R f)), dualRe_dualStar, dualIm_dualStar,
    dualRe_PCpxOf, dualIm_PCpxOf, PCpxOf_apply, dualRe_dualStar, dualIm_dualStar, map_neg]

private lemma PCpxOf_dualActLL (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ))
    (a : C(BetaN, ℂ)) :
    PCpxOf R (dualActLL f a) = dualActLL (PCpxOf R f) a := by
  have hofReal : ∀ b : C(BetaN, ℝ),
      PCpxOf R (dualActLL f (ofRealC b)) = dualActLL (PCpxOf R f) (ofRealC b) := by
    intro b
    rw [← ofRealDuals_dualRe_dualIm (dualActLL (PCpxOf R f) (ofRealC b)),
      dualRe_dualActLL_ofRealC, dualIm_dualActLL_ofRealC, dualRe_PCpxOf, dualIm_PCpxOf,
      PCpxOf_apply, dualRe_dualActLL_ofRealC, dualIm_dualActLL_ofRealC,
      PReal_realMulAct, PReal_realMulAct]
  conv_lhs => rw [eq_ofRealC_re_add_I_im a]
  conv_rhs => rw [eq_ofRealC_re_add_I_im a]
  rw [map_add, map_smul, map_add, map_smul, map_add, map_smul, hofReal, hofReal]

private lemma JCpxOf_comp (R : RealDualProj) (h : StrongDual ℂ C(Cantor, ℂ)) :
    (JCpxOf R h).comp compQCpx = h := by
  have hre : dualRe ((JCpxOf R h).comp compQCpx) = dualRe h := by
    change (dualRe (JCpxOf R h)).comp compQReal = dualRe h
    rw [dualRe_JCpxOf, R.JReal_comp]
  have him : dualIm ((JCpxOf R h).comp compQCpx) = dualIm h := by
    change (dualIm (JCpxOf R h)).comp compQReal = dualIm h
    rw [dualIm_JCpxOf, R.JReal_comp]
  calc (JCpxOf R h).comp compQCpx
      = ofRealDuals (dualRe ((JCpxOf R h).comp compQCpx)) (dualIm ((JCpxOf R h).comp compQCpx)) :=
        (ofRealDuals_dualRe_dualIm _).symm
    _ = ofRealDuals (dualRe h) (dualIm h) := by rw [hre, him]
    _ = h := ofRealDuals_dualRe_dualIm h

private lemma PCpxOf_JCpxOf (R : RealDualProj) (h : StrongDual ℂ C(Cantor, ℂ)) :
    PCpxOf R (JCpxOf R h) = JCpxOf R h := by
  rw [PCpxOf_apply, dualRe_JCpxOf, dualIm_JCpxOf, R.PReal_JReal, R.PReal_JReal, ← JCpxOf_apply]

private lemma JCpxOf_comp_PCpxOf (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    JCpxOf R ((PCpxOf R f).comp compQCpx) = PCpxOf R f := by
  have hre : dualRe ((PCpxOf R f).comp compQCpx) = (R.PReal (dualRe f)).comp compQReal := by
    change (dualRe (PCpxOf R f)).comp compQReal = _
    rw [dualRe_PCpxOf]
  have him : dualIm ((PCpxOf R f).comp compQCpx) = (R.PReal (dualIm f)).comp compQReal := by
    change (dualIm (PCpxOf R f)).comp compQReal = _
    rw [dualIm_PCpxOf]
  rw [JCpxOf_apply, hre, him, R.JReal_comp_PReal, R.JReal_comp_PReal, ← PCpxOf_apply]

private lemma PCpxOf_leftAct_im (R : RealDualProj) (Ψ : Bidual BetaN)
    (g : StrongDual ℂ C(BetaN, ℂ)) (hg : PCpxOf R g = g) :
    PCpxOf R (((ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp
      dualActLL) g) =
      ((ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp
        dualActLL) g := by
  let L : StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
    (ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp dualActLL
  have hre_fix : R.PReal (dualRe g) = dualRe g := by rw [← dualRe_PCpxOf R g, hg]
  have him_fix : R.PReal (dualIm g) = dualIm g := by rw [← dualIm_PCpxOf R g, hg]
  let μ₁ := R.PReal (jordanPos (dualRe g))
  let μ₂ := R.PReal (jordanNeg (dualRe g))
  let μ₃ := R.PReal (jordanPos (dualIm g))
  let μ₄ := R.PReal (jordanNeg (dualIm g))
  have hμ₁ : IsPosDual μ₁ := R.PReal_pos _ (isPosDual_jordanPos _)
  have hμ₂ : IsPosDual μ₂ := R.PReal_pos _ (isPosDual_jordanNeg _)
  have hμ₃ : IsPosDual μ₃ := R.PReal_pos _ (isPosDual_jordanPos _)
  have hμ₄ : IsPosDual μ₄ := R.PReal_pos _ (isPosDual_jordanNeg _)
  have hre_eq : dualRe g = μ₁ - μ₂ := by rw [← map_sub, jordanPos_sub_jordanNeg, hre_fix]
  have him_eq : dualIm g = μ₃ - μ₄ := by rw [← map_sub, jordanPos_sub_jordanNeg, him_fix]
  let μ := μ₁ + μ₂ + μ₃ + μ₄
  let M : StrongDual ℝ C(BetaN, ℝ) := (4 * ‖Ψ‖) • μ
  have hM_fix : R.PReal M = M := by
    dsimp only [M, μ]
    rw [map_smul, map_add, map_add, map_add, R.PReal_PReal, R.PReal_PReal, R.PReal_PReal,
      R.PReal_PReal]
  have hLg_re_le : ∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → |dualRe (L g) b| ≤ M b := by
    intro b hb
    change |(Ψ (dualActLL g (ofRealC b))).re| ≤ (4 * ‖Ψ‖) * μ b
    calc |(Ψ (dualActLL g (ofRealC b))).re|
        ≤ ‖Ψ (dualActLL g (ofRealC b))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Ψ‖ * ‖dualActLL g (ofRealC b)‖ := Ψ.le_opNorm _
      _ ≤ ‖Ψ‖ * (4 * μ b) := mul_le_mul_of_nonneg_left
          (dualActLL_bound_pos g μ₁ μ₂ μ₃ μ₄ hμ₁ hμ₂ hμ₃ hμ₄ hre_eq him_eq b hb) (norm_nonneg Ψ)
      _ = (4 * ‖Ψ‖) * μ b := by ring
  have hLg_im_le : ∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → |dualIm (L g) b| ≤ M b := by
    intro b hb
    change |(Ψ (dualActLL g (ofRealC b))).im| ≤ (4 * ‖Ψ‖) * μ b
    calc |(Ψ (dualActLL g (ofRealC b))).im|
        ≤ ‖Ψ (dualActLL g (ofRealC b))‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Ψ‖ * ‖dualActLL g (ofRealC b)‖ := Ψ.le_opNorm _
      _ ≤ ‖Ψ‖ * (4 * μ b) := mul_le_mul_of_nonneg_left
          (dualActLL_bound_pos g μ₁ μ₂ μ₃ μ₄ hμ₁ hμ₂ hμ₃ hμ₄ hre_eq him_eq b hb) (norm_nonneg Ψ)
      _ = (4 * ‖Ψ‖) * μ b := by ring
  have hfix_from_le : ∀ φ : StrongDual ℝ C(BetaN, ℝ),
      (∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → |φ b| ≤ M b) → R.PReal φ = φ := by
    intro φ hφ
    have hp1 : IsPosDual (M + φ) := fun b hb => by
      have := (abs_le.mp (hφ b hb)).1; change M b + φ b ≥ 0; linarith
    have hp2 : ∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → (M + φ) b ≤ ((2 : ℝ) • M) b := fun b hb => by
      have := (abs_le.mp (hφ b hb)).2; change M b + φ b ≤ 2 * M b; linarith
    have h2M_fix : R.PReal ((2 : ℝ) • M) = (2 : ℝ) • M := by rw [map_smul, hM_fix]
    have hsum_fix := PReal_solid_im R hp1 hp2 h2M_fix
    rw [map_add, hM_fix] at hsum_fix
    exact add_left_cancel hsum_fix
  change PCpxOf R (L g) = L g
  rw [PCpxOf_apply, hfix_from_le (dualRe (L g)) hLg_re_le, hfix_from_le (dualIm (L g)) hLg_im_le,
    ofRealDuals_dualRe_dualIm]

private lemma PCpxOf_leftAct_ker (R : RealDualProj) (Ψ : Bidual BetaN)
    (g : StrongDual ℂ C(BetaN, ℂ)) (hg : PCpxOf R g = 0) :
    PCpxOf R (((ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp
      dualActLL) g) = 0 := by
  let L : StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
    (ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp dualActLL
  have hre_z : R.PReal (dualRe g) = 0 := by rw [← dualRe_PCpxOf R g, hg]; ext b; simp [dualRe]
  have him_z : R.PReal (dualIm g) = 0 := by rw [← dualIm_PCpxOf R g, hg]; ext b; simp [dualIm]
  let μ₁ := jordanPos (dualRe g) - R.PReal (jordanPos (dualRe g))
  let μ₂ := jordanNeg (dualRe g) - R.PReal (jordanNeg (dualRe g))
  let μ₃ := jordanPos (dualIm g) - R.PReal (jordanPos (dualIm g))
  let μ₄ := jordanNeg (dualIm g) - R.PReal (jordanNeg (dualIm g))
  have hμ₁ : IsPosDual μ₁ := fun b hb => by
    change jordanPos (dualRe g) b - R.PReal (jordanPos (dualRe g)) b ≥ 0
    linarith [R.PReal_le_self _ (isPosDual_jordanPos (dualRe g)) b hb]
  have hμ₂ : IsPosDual μ₂ := fun b hb => by
    change jordanNeg (dualRe g) b - R.PReal (jordanNeg (dualRe g)) b ≥ 0
    linarith [R.PReal_le_self _ (isPosDual_jordanNeg (dualRe g)) b hb]
  have hμ₃ : IsPosDual μ₃ := fun b hb => by
    change jordanPos (dualIm g) b - R.PReal (jordanPos (dualIm g)) b ≥ 0
    linarith [R.PReal_le_self _ (isPosDual_jordanPos (dualIm g)) b hb]
  have hμ₄ : IsPosDual μ₄ := fun b hb => by
    change jordanNeg (dualIm g) b - R.PReal (jordanNeg (dualIm g)) b ≥ 0
    linarith [R.PReal_le_self _ (isPosDual_jordanNeg (dualIm g)) b hb]
  have hre_eq : dualRe g = μ₁ - μ₂ := by
    have h3 : R.PReal (jordanPos (dualRe g)) - R.PReal (jordanNeg (dualRe g)) = 0 := by
      rw [← map_sub, jordanPos_sub_jordanNeg, hre_z]
    ext b
    have h3b := congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ b) h3
    have hjb := congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ b) (jordanPos_sub_jordanNeg (dualRe g))
    change R.PReal (jordanPos (dualRe g)) b - R.PReal (jordanNeg (dualRe g)) b = 0 at h3b
    change jordanPos (dualRe g) b - jordanNeg (dualRe g) b = dualRe g b at hjb
    change dualRe g b = (jordanPos (dualRe g) b - R.PReal (jordanPos (dualRe g)) b) -
      (jordanNeg (dualRe g) b - R.PReal (jordanNeg (dualRe g)) b)
    linarith
  have him_eq : dualIm g = μ₃ - μ₄ := by
    have h3 : R.PReal (jordanPos (dualIm g)) - R.PReal (jordanNeg (dualIm g)) = 0 := by
      rw [← map_sub, jordanPos_sub_jordanNeg, him_z]
    ext b
    have h3b := congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ b) h3
    have hjb := congrArg (fun φ : StrongDual ℝ C(BetaN, ℝ) => φ b) (jordanPos_sub_jordanNeg (dualIm g))
    change R.PReal (jordanPos (dualIm g)) b - R.PReal (jordanNeg (dualIm g)) b = 0 at h3b
    change jordanPos (dualIm g) b - jordanNeg (dualIm g) b = dualIm g b at hjb
    change dualIm g b = (jordanPos (dualIm g) b - R.PReal (jordanPos (dualIm g)) b) -
      (jordanNeg (dualIm g) b - R.PReal (jordanNeg (dualIm g)) b)
    linarith
  let μ := μ₁ + μ₂ + μ₃ + μ₄
  let M : StrongDual ℝ C(BetaN, ℝ) := (4 * ‖Ψ‖) • μ
  have hM_z : R.PReal M = 0 := by
    dsimp only [M, μ, μ₁, μ₂, μ₃, μ₄]
    simp [map_smul, map_add, map_sub, R.PReal_PReal]
  have hLg_re_le : ∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → |dualRe (L g) b| ≤ M b := by
    intro b hb
    change |(Ψ (dualActLL g (ofRealC b))).re| ≤ (4 * ‖Ψ‖) * μ b
    calc |(Ψ (dualActLL g (ofRealC b))).re|
        ≤ ‖Ψ (dualActLL g (ofRealC b))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Ψ‖ * ‖dualActLL g (ofRealC b)‖ := Ψ.le_opNorm _
      _ ≤ ‖Ψ‖ * (4 * μ b) := mul_le_mul_of_nonneg_left
          (dualActLL_bound_pos g μ₁ μ₂ μ₃ μ₄ hμ₁ hμ₂ hμ₃ hμ₄ hre_eq him_eq b hb) (norm_nonneg Ψ)
      _ = (4 * ‖Ψ‖) * μ b := by ring
  have hLg_im_le : ∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → |dualIm (L g) b| ≤ M b := by
    intro b hb
    change |(Ψ (dualActLL g (ofRealC b))).im| ≤ (4 * ‖Ψ‖) * μ b
    calc |(Ψ (dualActLL g (ofRealC b))).im|
        ≤ ‖Ψ (dualActLL g (ofRealC b))‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Ψ‖ * ‖dualActLL g (ofRealC b)‖ := Ψ.le_opNorm _
      _ ≤ ‖Ψ‖ * (4 * μ b) := mul_le_mul_of_nonneg_left
          (dualActLL_bound_pos g μ₁ μ₂ μ₃ μ₄ hμ₁ hμ₂ hμ₃ hμ₄ hre_eq him_eq b hb) (norm_nonneg Ψ)
      _ = (4 * ‖Ψ‖) * μ b := by ring
  have hzero_from_le : ∀ φ : StrongDual ℝ C(BetaN, ℝ),
      (∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → |φ b| ≤ M b) → R.PReal φ = 0 := by
    intro φ hφ
    have hp1 : IsPosDual (M + φ) := fun b hb => by
      have := (abs_le.mp (hφ b hb)).1; change M b + φ b ≥ 0; linarith
    have hp2 : ∀ b : C(BetaN, ℝ), (∀ x, 0 ≤ b x) → (M + φ) b ≤ ((2 : ℝ) • M) b := fun b hb => by
      have := (abs_le.mp (hφ b hb)).2; change M b + φ b ≤ 2 * M b; linarith
    have h2M_z : R.PReal ((2 : ℝ) • M) = 0 := by rw [map_smul, hM_z, smul_zero]
    have hsum_z := PReal_solid_ker R hp1 hp2 h2M_z
    rw [map_add, hM_z, zero_add] at hsum_z
    exact hsum_z
  change PCpxOf R (L g) = 0
  rw [PCpxOf_apply, hzero_from_le (dualRe (L g)) hLg_re_le, hzero_from_le (dualIm (L g)) hLg_im_le]
  ext a; simp [ofRealDuals]

private lemma PCpxOf_leftAct (R : RealDualProj) (Ψ : Bidual BetaN)
    (f : StrongDual ℂ C(BetaN, ℂ)) :
    PCpxOf R (((ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp
      dualActLL) f) =
      ((ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp
        dualActLL) (PCpxOf R f) := by
  let L : StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
    (ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp dualActLL
  have hf_split : f = PCpxOf R f + (f - PCpxOf R f) := by abel
  change PCpxOf R (L f) = L (PCpxOf R f)
  conv_lhs => rw [hf_split, map_add, map_add]
  rw [PCpxOf_leftAct_im R Ψ (PCpxOf R f) (PCpxOf_PCpxOf R f),
    PCpxOf_leftAct_ker R Ψ (f - PCpxOf R f) (by rw [map_sub, PCpxOf_PCpxOf, sub_self]), add_zero]

end ComplexProjection

end Half2C

section Half2AB

open MeasureTheory Set Filter Topology OMA.S_mo_424581



/-! ### General bidual algebra helpers -/

section BidualHelpers

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

noncomputable def leftAct (Ψ : StrongDual ℂ (StrongDual ℂ A)) (f : StrongDual ℂ A) :
    StrongDual ℂ A :=
  ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ Ψ).comp dualActLL) f

@[simp] lemma arensMul_apply (Φ Ψ : StrongDual ℂ (StrongDual ℂ A)) (f : StrongDual ℂ A) :
    arensMul Φ Ψ f = Φ (leftAct Ψ f) := rfl

@[simp] lemma leftAct_apply (Ψ : StrongDual ℂ (StrongDual ℂ A)) (f : StrongDual ℂ A) (a : A) :
    leftAct Ψ f a = Ψ (dualActLL f a) := rfl

@[simp] lemma dualActLL_apply (f : StrongDual ℂ A) (a b : A) :
    dualActLL f a b = f (a * b) := rfl

@[simp] lemma dualStar_apply (f : StrongDual ℂ A) (a : A) :
    dualStar f a = star (f (star a)) := rfl

@[simp] lemma bidualStar_apply (Φ : StrongDual ℂ (StrongDual ℂ A)) (f : StrongDual ℂ A) :
    bidualStar Φ f = star (Φ (dualStar f)) := rfl

lemma dualActLL_comp (u : A →L[ℂ] B) (hmul : ∀ x y, u (x * y) = u x * u y)
    (f : StrongDual ℂ B) (a : A) :
    dualActLL (f.comp u) a = (dualActLL f (u a)).comp u := by
  ext b
  simp [hmul]

lemma dualStar_comp (u : A →L[ℂ] B) (hstar : ∀ x, u (star x) = star (u x))
    (f : StrongDual ℂ B) :
    dualStar (f.comp u) = (dualStar f).comp u := by
  ext a
  simp [hstar]

noncomputable def precompDual (u : A →L[ℂ] B) : StrongDual ℂ B →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A B ℂ).flip u

@[simp] lemma precompDual_apply (u : A →L[ℂ] B) (f : StrongDual ℂ B) :
    precompDual u f = f.comp u := rfl

noncomputable def bidualMap (u : A →L[ℂ] B) :
    StrongDual ℂ (StrongDual ℂ A) →L[ℂ] StrongDual ℂ (StrongDual ℂ B) :=
  (ContinuousLinearMap.compL ℂ (StrongDual ℂ B) (StrongDual ℂ A) ℂ).flip (precompDual u)

@[simp] lemma bidualMap_apply (u : A →L[ℂ] B) (Φ : StrongDual ℂ (StrongDual ℂ A))
    (f : StrongDual ℂ B) :
    bidualMap u Φ f = Φ (f.comp u) := rfl

lemma leftAct_bidualMap_comp (u : A →L[ℂ] B) (hmul : ∀ x y, u (x * y) = u x * u y)
    (Ψ : StrongDual ℂ (StrongDual ℂ A)) (f : StrongDual ℂ B) :
    (leftAct (bidualMap u Ψ) f).comp u = leftAct Ψ (f.comp u) := by
  ext a
  simp [dualActLL_comp u hmul]

lemma bidualMap_arensMul (u : A →L[ℂ] B) (hmul : ∀ x y, u (x * y) = u x * u y)
    (Φ Ψ : StrongDual ℂ (StrongDual ℂ A)) :
    bidualMap u (arensMul Φ Ψ) = arensMul (bidualMap u Φ) (bidualMap u Ψ) := by
  ext f
  simp [leftAct_bidualMap_comp u hmul]

lemma bidualMap_bidualStar (u : A →L[ℂ] B) (hstar : ∀ x, u (star x) = star (u x))
    (Φ : StrongDual ℂ (StrongDual ℂ A)) :
    bidualMap u (bidualStar Φ) = bidualStar (bidualMap u Φ) := by
  ext f
  simp [dualStar_comp u hstar]

end BidualHelpers

/-! ### Step 2A: Bidual of a disjoint union X ⊕ Z -/

section SumBidual

variable {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]

noncomputable def inlExt : C(X, ℂ) →L[ℂ] C(X ⊕ Z, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨Sum.elim a 0, a.continuous.sumElim continuous_const⟩
      map_add' := fun a b => by ext p; cases p <;> simp
      map_smul' := fun c a => by ext p; cases p <;> simp }
    1
    (fun a => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg a)]
      intro p
      cases p with
      | inl x => exact ContinuousMap.norm_coe_le_norm a x
      | inr z => simp)

noncomputable def inrExt : C(Z, ℂ) →L[ℂ] C(X ⊕ Z, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b => ⟨Sum.elim 0 b, continuous_const.sumElim b.continuous⟩
      map_add' := fun a b => by ext p; cases p <;> simp
      map_smul' := fun c a => by ext p; cases p <;> simp }
    1
    (fun b => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg b)]
      intro p
      cases p with
      | inl x => simp
      | inr z => exact ContinuousMap.norm_coe_le_norm b z)

noncomputable def fstRes : C(X ⊕ Z, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h => h.comp ⟨Sum.inl, continuous_inl⟩
      map_add' := fun a b => by ext x; rfl
      map_smul' := fun c a => by ext x; rfl }
    1
    (fun h => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg h)]
      intro x
      exact ContinuousMap.norm_coe_le_norm h (Sum.inl x))

noncomputable def sndRes : C(X ⊕ Z, ℂ) →L[ℂ] C(Z, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h => h.comp ⟨Sum.inr, continuous_inr⟩
      map_add' := fun a b => by ext z; rfl
      map_smul' := fun c a => by ext z; rfl }
    1
    (fun h => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg h)]
      intro z
      exact ContinuousMap.norm_coe_le_norm h (Sum.inr z))

lemma inlExt_mul (a b : C(X, ℂ)) : inlExt (Z := Z) (a * b) = inlExt a * inlExt b := by
  ext p; cases p <;> simp [inlExt]

lemma inlExt_star (a : C(X, ℂ)) : inlExt (Z := Z) (star a) = star (inlExt a) := by
  ext p; cases p <;> simp [inlExt]

lemma inrExt_mul (a b : C(Z, ℂ)) : inrExt (X := X) (a * b) = inrExt a * inrExt b := by
  ext p; cases p <;> simp [inrExt]

lemma inrExt_star (a : C(Z, ℂ)) : inrExt (X := X) (star a) = star (inrExt a) := by
  ext p; cases p <;> simp [inrExt]

lemma fstRes_mul (a b : C(X ⊕ Z, ℂ)) : fstRes (a * b) = fstRes a * fstRes b := by
  ext x; rfl

lemma fstRes_star (a : C(X ⊕ Z, ℂ)) : fstRes (star a) = star (fstRes a) := by
  ext x; rfl

lemma sndRes_mul (a b : C(X ⊕ Z, ℂ)) : sndRes (a * b) = sndRes a * sndRes b := by
  ext z; rfl

lemma sndRes_star (a : C(X ⊕ Z, ℂ)) : sndRes (star a) = star (sndRes a) := by
  ext z; rfl

lemma fstRes_inlExt (a : C(X, ℂ)) : fstRes (inlExt (Z := Z) a) = a := by ext x; rfl
lemma sndRes_inrExt (b : C(Z, ℂ)) : sndRes (inrExt (X := X) b) = b := by ext z; rfl
lemma fstRes_inrExt (b : C(Z, ℂ)) : fstRes (inrExt (X := X) b) = 0 := by ext x; rfl
lemma sndRes_inlExt (a : C(X, ℂ)) : sndRes (inlExt (Z := Z) a) = 0 := by ext z; rfl
lemma inlExt_fstRes_add_inrExt_sndRes (h : C(X ⊕ Z, ℂ)) :
    inlExt (fstRes h) + inrExt (sndRes h) = h := by
  ext p; cases p <;> simp [inlExt, inrExt, fstRes, sndRes]

noncomputable def bidualSumEquiv : Bidual (X ⊕ Z) ≃ₗ[ℂ] Bidual X × Bidual Z where
  toFun Φ := (bidualMap fstRes Φ, bidualMap sndRes Φ)
  invFun p := bidualMap inlExt p.1 + bidualMap inrExt p.2
  map_add' Φ Ψ := by ext f <;> simp
  map_smul' c Φ := by ext f <;> simp
  left_inv Φ := by
    ext f
    simp only [add_apply, bidualMap_apply]
    rw [← map_add]
    congr 1
    ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    rw [← map_add, inlExt_fstRes_add_inrExt_sndRes]
  right_inv p := by
    apply Prod.ext
    · ext f
      simp only [add_apply, bidualMap_apply]
      have h1 : (f.comp (fstRes (X := X) (Z := Z))).comp (inlExt (X := X) (Z := Z)) = f := by
        ext a; simp [fstRes_inlExt]
      have h2 : (f.comp (fstRes (X := X) (Z := Z))).comp (inrExt (X := X) (Z := Z)) = 0 := by
        ext b; simp [fstRes_inrExt]
      rw [h1, h2, map_zero, add_zero]
    · ext f
      simp only [add_apply, bidualMap_apply]
      have h1 : (f.comp (sndRes (X := X) (Z := Z))).comp (inlExt (X := X) (Z := Z)) = 0 := by
        ext a; simp [sndRes_inlExt]
      have h2 : (f.comp (sndRes (X := X) (Z := Z))).comp (inrExt (X := X) (Z := Z)) = f := by
        ext b; simp [sndRes_inrExt]
      rw [h1, h2, map_zero, zero_add]

lemma bidualSumEquiv_arensMul (Φ Ψ : Bidual (X ⊕ Z)) :
    bidualSumEquiv (arensMul Φ Ψ) =
      (arensMul (bidualSumEquiv Φ).1 (bidualSumEquiv Ψ).1,
       arensMul (bidualSumEquiv Φ).2 (bidualSumEquiv Ψ).2) := by
  have h1 := bidualMap_arensMul (fstRes (X := X) (Z := Z)) fstRes_mul Φ Ψ
  have h2 := bidualMap_arensMul (sndRes (X := X) (Z := Z)) sndRes_mul Φ Ψ
  exact Prod.ext h1 h2

lemma bidualSumEquiv_bidualStar (Φ : Bidual (X ⊕ Z)) :
    bidualSumEquiv (bidualStar Φ) =
      (bidualStar (bidualSumEquiv Φ).1, bidualStar (bidualSumEquiv Φ).2) := by
  have h1 := bidualMap_bidualStar (fstRes (X := X) (Z := Z)) fstRes_star Φ
  have h2 := bidualMap_bidualStar (sndRes (X := X) (Z := Z)) sndRes_star Φ
  exact Prod.ext h1 h2

end SumBidual

/-! ### Step 2B: Splitting Bidual(βℕ) into R_∞ × ℓ^∞(ℕ, Bidual(βℕ)) -/

section BetaNSplit

private def sliceSet (k : ℕ) : Set ℕ := Set.range (fun m : ℕ => Nat.pair k m)

private def sliceClopen (k : ℕ) : Set BetaN := { u : BetaN | sliceSet k ∈ u }

private lemma isClopen_sliceClopen (k : ℕ) : IsClopen (sliceClopen k) :=
  ⟨ultrafilter_isClosed_basic (sliceSet k), ultrafilter_isOpen_basic (sliceSet k)⟩

private lemma sliceSet_disjoint {j k : ℕ} (hjk : j ≠ k) : Disjoint (sliceSet j) (sliceSet k) := by
  rw [Set.disjoint_left]
  rintro n ⟨m₁, rfl⟩ ⟨m₂, hEq⟩
  have := congrArg (fun x => (Nat.unpair x).1) hEq
  simp only [Nat.unpair_pair] at this
  exact hjk this.symm

private lemma sliceClopen_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (sliceClopen j) (sliceClopen k) := by
  rw [Set.disjoint_left]
  intro u huj huk
  have hmem : sliceSet j ∩ sliceSet k ∈ u := Filter.inter_mem huj huk
  rw [(sliceSet_disjoint hjk).inter_eq] at hmem
  exact u.empty_notMem hmem

private noncomputable def eSlice (k : ℕ) : C(BetaN, ℂ) := by
  classical
  refine ⟨fun u => if u ∈ sliceClopen k then 1 else 0, ?_⟩
  exact continuous_if
    (fun u hu => by
      have hfr : frontier (sliceClopen k) = ∅ := (isClopen_sliceClopen k).frontier_eq
      change u ∈ frontier (sliceClopen k) at hu
      rw [hfr] at hu
      exact False.elim hu)
    continuous_const.continuousOn continuous_const.continuousOn

private lemma eSlice_apply (k : ℕ) (u : BetaN) :
    eSlice k u = by classical exact if u ∈ sliceClopen k then 1 else 0 := rfl

private lemma eSlice_mul_self (k : ℕ) : eSlice k * eSlice k = eSlice k := by
  classical
  ext u
  simp only [ContinuousMap.mul_apply, eSlice_apply]
  split_ifs <;> simp

private lemma eSlice_mul_of_ne {j k : ℕ} (hjk : j ≠ k) : eSlice j * eSlice k = 0 := by
  classical
  ext u
  simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, eSlice_apply]
  split_ifs with hj hk
  · exact False.elim (Set.disjoint_left.mp (sliceClopen_disjoint hjk) hj hk)
  · simp
  · simp
  · simp

private lemma eSlice_star (k : ℕ) : star (eSlice k) = eSlice k := by
  classical
  ext u
  simp only [ContinuousMap.star_apply, eSlice_apply]
  split_ifs <;> simp

private lemma eSlice_norm_le (k : ℕ) : ‖eSlice k‖ ≤ 1 := by
  classical
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro u
  simp only [eSlice_apply]
  split_ifs <;> simp

private noncomputable def sliceEmb (k : ℕ) : C(BetaN, BetaN) where
  toFun u := u.map (Nat.pair k)
  continuous_toFun := by
    rw [ultrafilterBasis_is_basis.continuous_iff]
    rintro _ ⟨s, rfl⟩
    change IsOpen { u : BetaN | (Nat.pair k ⁻¹' s) ∈ u }
    exact ultrafilter_isOpen_basic (Nat.pair k ⁻¹' s)

private noncomputable def sliceRetr : C(BetaN, BetaN) where
  toFun v := v.map (fun n => (Nat.unpair n).2)
  continuous_toFun := by
    rw [ultrafilterBasis_is_basis.continuous_iff]
    rintro _ ⟨s, rfl⟩
    change IsOpen { v : BetaN | ((fun n => (Nat.unpair n).2) ⁻¹' s) ∈ v }
    exact ultrafilter_isOpen_basic _

private lemma sliceEmb_mem_sliceClopen (k : ℕ) (u : BetaN) :
    sliceEmb k u ∈ sliceClopen k := by
  change (Nat.pair k ⁻¹' sliceSet k) ∈ u
  have hEq : Nat.pair k ⁻¹' sliceSet k = univ := by
    ext m
    simp [sliceSet]
  rw [hEq]
  exact Filter.univ_mem

private lemma sliceRetr_sliceEmb (k : ℕ) (u : BetaN) :
    sliceRetr (sliceEmb k u) = u := by
  ext s
  change ((fun m => (Nat.unpair (Nat.pair k m)).2) ⁻¹' s) ∈ u ↔ s ∈ u
  simp

private lemma sliceEmb_sliceRetr_of_mem {k : ℕ} {v : BetaN} (hv : v ∈ sliceClopen k) :
    sliceEmb k (sliceRetr v) = v := by
  ext s
  change ((fun n => Nat.pair k (Nat.unpair n).2) ⁻¹' s) ∈ v ↔ s ∈ v
  have hEq : ((fun n => Nat.pair k (Nat.unpair n).2) ⁻¹' s) ∩ sliceSet k = s ∩ sliceSet k := by
    ext n
    simp only [mem_inter_iff, mem_preimage, sliceSet, mem_range]
    constructor
    · rintro ⟨h1, m, rfl⟩
      simp only [Nat.unpair_pair] at h1
      exact ⟨h1, m, rfl⟩
    · rintro ⟨h1, m, rfl⟩
      simp only [Nat.unpair_pair]
      exact ⟨h1, m, rfl⟩
  constructor
  · intro h
    have hi : ((fun n => Nat.pair k (Nat.unpair n).2) ⁻¹' s) ∩ sliceSet k ∈ v :=
      Filter.inter_mem h hv
    rw [hEq] at hi
    exact Filter.mem_of_superset hi inter_subset_left
  · intro h
    have hi : s ∩ sliceSet k ∈ v := Filter.inter_mem h hv
    rw [← hEq] at hi
    exact Filter.mem_of_superset hi inter_subset_left

private noncomputable def rSlice (k : ℕ) : C(BetaN, ℂ) →L[ℂ] C(BetaN, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a => a.comp (sliceEmb k)
      map_add' := fun a b => by ext u; rfl
      map_smul' := fun c a => by ext u; rfl }
    1
    (fun a => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg a)]
      intro u
      exact ContinuousMap.norm_coe_le_norm a (sliceEmb k u))

private noncomputable def jSlice (k : ℕ) : C(BetaN, ℂ) →L[ℂ] C(BetaN, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b => eSlice k * b.comp sliceRetr
      map_add' := fun a b => by ext u; simp [mul_add]
      map_smul' := fun c a => by ext u; simp }
    1
    (fun b => by
      classical
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg b)]
      intro u
      change ‖eSlice k u * b (sliceRetr u)‖ ≤ ‖b‖
      rw [eSlice_apply]
      split_ifs
      · rw [one_mul]
        exact ContinuousMap.norm_coe_le_norm b (sliceRetr u)
      · rw [zero_mul, norm_zero]
        exact norm_nonneg b)

private lemma rSlice_mul (k : ℕ) (a b : C(BetaN, ℂ)) :
    rSlice k (a * b) = rSlice k a * rSlice k b := by ext u; rfl

private lemma rSlice_star (k : ℕ) (a : C(BetaN, ℂ)) :
    rSlice k (star a) = star (rSlice k a) := by ext u; rfl

private lemma jSlice_mul (k : ℕ) (a b : C(BetaN, ℂ)) :
    jSlice k (a * b) = jSlice k a * jSlice k b := by
  ext u
  change eSlice k u * (a (sliceRetr u) * b (sliceRetr u)) =
    (eSlice k u * a (sliceRetr u)) * (eSlice k u * b (sliceRetr u))
  have he : eSlice k u * eSlice k u = eSlice k u :=
    congrArg (fun g : C(BetaN, ℂ) => g u) (eSlice_mul_self k)
  calc eSlice k u * (a (sliceRetr u) * b (sliceRetr u))
      = (eSlice k u * eSlice k u) * (a (sliceRetr u) * b (sliceRetr u)) := by rw [he]
    _ = (eSlice k u * a (sliceRetr u)) * (eSlice k u * b (sliceRetr u)) := by ring

private lemma jSlice_star (k : ℕ) (a : C(BetaN, ℂ)) :
    jSlice k (star a) = star (jSlice k a) := by
  ext u
  change eSlice k u * star (a (sliceRetr u)) = star (eSlice k u * a (sliceRetr u))
  have he : star (eSlice k u) = eSlice k u :=
    congrArg (fun g : C(BetaN, ℂ) => g u) (eSlice_star k)
  rw [star_mul', he]

private lemma rSlice_jSlice (k : ℕ) (b : C(BetaN, ℂ)) : rSlice k (jSlice k b) = b := by
  classical
  ext u
  change eSlice k (sliceEmb k u) * b (sliceRetr (sliceEmb k u)) = b u
  rw [eSlice_apply, if_pos (sliceEmb_mem_sliceClopen k u), one_mul, sliceRetr_sliceEmb]

private lemma jSlice_rSlice (k : ℕ) (a : C(BetaN, ℂ)) :
    jSlice k (rSlice k a) = eSlice k * a := by
  classical
  ext v
  change eSlice k v * a (sliceEmb k (sliceRetr v)) = eSlice k v * a v
  by_cases hv : v ∈ sliceClopen k
  · rw [sliceEmb_sliceRetr_of_mem hv]
  · simp [eSlice_apply, hv]

private lemma rSlice_opNorm_le (k : ℕ) : ‖rSlice k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma jSlice_opNorm_le (k : ℕ) : ‖jSlice k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def PSlice (k : ℕ) :
    StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
  dualActLL.flip (eSlice k)

@[simp] private lemma PSlice_apply (k : ℕ) (f : StrongDual ℂ C(BetaN, ℂ)) (a : C(BetaN, ℂ)) :
    PSlice k f a = f (eSlice k * a) := rfl

private lemma PSlice_PSlice_self (k : ℕ) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PSlice k (PSlice k f) = PSlice k f := by
  ext a
  simp only [PSlice_apply, ← mul_assoc, eSlice_mul_self]

private lemma PSlice_PSlice_of_ne {j k : ℕ} (hjk : j ≠ k) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PSlice j (PSlice k f) = 0 := by
  ext a
  simp only [PSlice_apply, zero_apply, ← mul_assoc,
    eSlice_mul_of_ne hjk.symm, zero_mul, map_zero]

private lemma PSlice_dualActLL (k : ℕ) (f : StrongDual ℂ C(BetaN, ℂ)) (a : C(BetaN, ℂ)) :
    PSlice k (dualActLL f a) = dualActLL (PSlice k f) a := by
  ext b
  simp only [PSlice_apply, dualActLL_apply]
  congr 1; ring

private lemma PSlice_dualStar (k : ℕ) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PSlice k (dualStar f) = dualStar (PSlice k f) := by
  ext a
  simp only [PSlice_apply, dualStar_apply]
  rw [star_mul', eSlice_star]

private lemma PSlice_leftAct (k : ℕ) (Ψ : Bidual BetaN) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PSlice k (leftAct Ψ f) = leftAct Ψ (PSlice k f) := by
  ext a
  simp only [PSlice_apply, leftAct_apply]
  congr 1
  ext b
  simp only [dualActLL_apply, PSlice_apply]
  congr 1; ring

private lemma sum_norm_PSlice_le (f : StrongDual ℂ C(BetaN, ℂ)) (F : Finset ℕ) :
    ∑ k ∈ F, ‖PSlice k f‖ ≤ ‖f‖ := by
  classical
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hpick : ∀ k ∈ F, ∃ a : C(BetaN, ℂ), ‖a‖ ≤ 1 ∧
      ‖PSlice k f‖ - ε / (F.card + 1 : ℝ) ≤ (PSlice k f a).re := by
    intro k _
    by_cases h0 : ‖PSlice k f‖ = 0
    · refine ⟨0, by simp, ?_⟩
      simp only [h0, map_zero, Complex.zero_re, zero_sub]
      exact neg_nonpos.mpr (div_nonneg hε.le (by positivity))
    · have hpos : 0 < ‖PSlice k f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlt : ‖PSlice k f‖ - ε / (F.card + 1 : ℝ) < ‖PSlice k f‖ := by
        linarith [div_pos hε (by positivity : (0 : ℝ) < F.card + 1)]
      have hlt_max : max 0 (‖PSlice k f‖ - ε / (F.card + 1 : ℝ)) < ‖PSlice k f‖ :=
        max_lt hpos hlt
      obtain ⟨a, ha_norm, ha_gt⟩ :
          ∃ a : C(BetaN, ℂ), ‖a‖ ≤ 1 ∧
            max 0 (‖PSlice k f‖ - ε / (F.card + 1 : ℝ)) < ‖PSlice k f a‖ := by
        by_contra hno
        push Not at hno
        have hle : ‖PSlice k f‖ ≤ max 0 (‖PSlice k f‖ - ε / (F.card + 1 : ℝ)) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) (fun x => ?_)
          by_cases hx : x = 0
          · simp [hx]
          · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            let y : C(BetaN, ℂ) := ((‖x‖ : ℂ)⁻¹) • x
            have hy_norm : ‖y‖ ≤ 1 := by
              simp [y, norm_smul, hxpos.ne']
            have hy_le := hno y hy_norm
            rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hxpos.le] at hy_le
            exact (inv_mul_le_iff₀ hxpos).mp hy_le |>.trans_eq (mul_comm _ _)
        exact not_lt_of_ge hle hlt_max
      have hfa_pos : 0 < ‖PSlice k f a‖ := lt_of_le_of_lt (le_max_left _ _) ha_gt
      let z : ℂ := PSlice k f a
      let c : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
      have hz_pos : 0 < ‖z‖ := hfa_pos
      have hc_norm : ‖c‖ = 1 := by
        dsimp only [c]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
          div_self hz_pos.ne']
      refine ⟨c • a, ?_, ?_⟩
      · rw [norm_smul, hc_norm, one_mul]; exact ha_norm
      · rw [map_smul, smul_eq_mul]
        have hval : c * z = (‖z‖ : ℂ) := by
          dsimp only [c]
          rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
          have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
          field_simp [hne]
        change (c * z).re ≥ ‖PSlice k f‖ - ε / (F.card + 1 : ℝ)
        rw [hval, Complex.ofReal_re]
        exact le_trans (le_max_right _ _) ha_gt.le
  choose a ha_norm ha_re using hpick
  let g : C(BetaN, ℂ) := ∑ k ∈ F, if hk : k ∈ F then eSlice k * a k hk else 0
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro u
    have hgu : g u = ∑ k ∈ F, (if hk : k ∈ F then eSlice k * a k hk else 0) u := by
      simp [g]
    rw [hgu]
    by_cases hex : ∃ k ∈ F, u ∈ sliceClopen k
    · obtain ⟨k₀, hk₀F, hu₀⟩ := hex
      have hsum_eq : ∑ k ∈ F, (if hk : k ∈ F then eSlice k * a k hk else 0) u =
          a k₀ hk₀F u := by
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀F, eSlice_apply, hu₀]
        · intro k hkF hk_ne
          have hu_not : u ∉ sliceClopen k := fun huk =>
            Set.disjoint_left.mp (sliceClopen_disjoint hk_ne) huk hu₀
          simp [hkF, eSlice_apply, hu_not]
        · intro h; exact absurd hk₀F h
      rw [hsum_eq]
      exact (ContinuousMap.norm_coe_le_norm (a k₀ hk₀F) u).trans (ha_norm k₀ hk₀F)
    · push Not at hex
      have hsum_eq : ∑ k ∈ F, (if hk : k ∈ F then eSlice k * a k hk else 0) u = 0 :=
        Finset.sum_eq_zero (fun k hkF => by simp [hkF, eSlice_apply, hex k hkF])
      rw [hsum_eq, norm_zero]
      exact zero_le_one
  have hfg : (f g).re = ∑ k ∈ F, (if hk : k ∈ F then (PSlice k f (a k hk)).re else 0) := by
    simp only [g, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp [hk, PSlice_apply]
  have h1 : ∑ k ∈ F, (‖PSlice k f‖ - ε / (F.card + 1 : ℝ)) ≤ (f g).re := by
    rw [hfg]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [dif_pos hk]
    exact ha_re k hk
  have h2 : (f g).re ≤ ‖f‖ :=
    (Complex.re_le_norm (f g)).trans
      ((f.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg f) hg_norm))
  have h3 : ∑ k ∈ F, (‖PSlice k f‖ - ε / (F.card + 1 : ℝ)) =
      (∑ k ∈ F, ‖PSlice k f‖) - (F.card : ℝ) * (ε / (F.card + 1 : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h4 : (F.card : ℝ) * (ε / (F.card + 1 : ℝ)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < F.card + 1)]
    nlinarith
  linarith

private lemma summable_norm_PSlice (f : StrongDual ℂ C(BetaN, ℂ)) :
    Summable (fun k : ℕ => ‖PSlice k f‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_PSlice_le f)

private lemma tsum_norm_PSlice_le (f : StrongDual ℂ C(BetaN, ℂ)) :
    ∑' k : ℕ, ‖PSlice k f‖ ≤ ‖f‖ :=
  (summable_norm_PSlice f).tsum_le_of_sum_le (sum_norm_PSlice_le f)

private lemma summable_PSlice (f : StrongDual ℂ C(BetaN, ℂ)) :
    Summable (fun k : ℕ => PSlice k f) :=
  (summable_norm_PSlice f).of_norm

private noncomputable def PInf :
    StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f - ∑' k : ℕ, PSlice k f
      map_add' := fun f g => by
        have h := (summable_PSlice f).tsum_add (summable_PSlice g)
        simp only [map_add]
        rw [h]
        abel
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply]
        have h := ((summable_PSlice f).hasSum.const_smul c).tsum_eq
        rw [h, smul_sub] }
    2
    (fun f => by
      change ‖f - ∑' k : ℕ, PSlice k f‖ ≤ 2 * ‖f‖
      have h1 : ‖∑' k : ℕ, PSlice k f‖ ≤ ∑' k : ℕ, ‖PSlice k f‖ :=
        norm_tsum_le_tsum_norm (summable_norm_PSlice f)
      have h2 : ∑' k : ℕ, ‖PSlice k f‖ ≤ ‖f‖ := tsum_norm_PSlice_le f
      have h3 : ‖f - ∑' k : ℕ, PSlice k f‖ ≤ ‖f‖ + ‖∑' k : ℕ, PSlice k f‖ := norm_sub_le _ _
      linarith)

private lemma PInf_opNorm_le : ‖PInf‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

private lemma PSlice_PInf (k : ℕ) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PSlice k (PInf f) = 0 := by
  change PSlice k (f - ∑' j : ℕ, PSlice j f) = 0
  rw [map_sub, (PSlice k).map_tsum (summable_PSlice f)]
  have htsum : (∑' j : ℕ, PSlice k (PSlice j f)) = PSlice k f := by
    rw [tsum_eq_single k]
    · exact PSlice_PSlice_self k f
    · intro j hjk
      exact PSlice_PSlice_of_ne (Ne.symm hjk) f
  rw [htsum, sub_self]

private lemma PInf_PSlice (k : ℕ) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PInf (PSlice k f) = 0 := by
  change PSlice k f - ∑' j : ℕ, PSlice j (PSlice k f) = 0
  have htsum : (∑' j : ℕ, PSlice j (PSlice k f)) = PSlice k f := by
    rw [tsum_eq_single k]
    · exact PSlice_PSlice_self k f
    · intro j hjk
      exact PSlice_PSlice_of_ne hjk f
  rw [htsum, sub_self]

private lemma PInf_PInf (f : StrongDual ℂ C(BetaN, ℂ)) : PInf (PInf f) = PInf f := by
  change PInf f - ∑' j : ℕ, PSlice j (PInf f) = PInf f
  simp [PSlice_PInf]

private lemma PInf_dualActLL (f : StrongDual ℂ C(BetaN, ℂ)) (a : C(BetaN, ℂ)) :
    PInf (dualActLL f a) = dualActLL (PInf f) a := by
  change dualActLL f a - ∑' k : ℕ, PSlice k (dualActLL f a) =
    dualActLL (f - ∑' k : ℕ, PSlice k f) a
  have hmap : dualActLL (∑' k : ℕ, PSlice k f) a = ∑' k : ℕ, dualActLL (PSlice k f) a :=
    ((ContinuousLinearMap.apply ℂ (StrongDual ℂ C(BetaN, ℂ)) a).comp dualActLL).map_tsum
      (summable_PSlice f)
  simp only [map_sub, sub_apply, hmap, PSlice_dualActLL]

private lemma PInf_dualStar (f : StrongDual ℂ C(BetaN, ℂ)) :
    PInf (dualStar f) = dualStar (PInf f) := by
  change dualStar f - ∑' k : ℕ, PSlice k (dualStar f) =
    dualStar (f - ∑' k : ℕ, PSlice k f)
  have hcont : Continuous (dualStarAdd (A := C(BetaN, ℂ))) := by
    refine AddMonoidHomClass.continuous_of_bound dualStarAdd 1 (fun g => ?_)
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) (fun a => ?_)
    change ‖star (g (star a))‖ ≤ ‖g‖ * ‖a‖
    rw [norm_star]
    calc ‖g (star a)‖ ≤ ‖g‖ * ‖star a‖ := g.le_opNorm _
      _ = ‖g‖ * ‖a‖ := by rw [norm_star]
  have hmap : dualStar (∑' k : ℕ, PSlice k f) = ∑' k : ℕ, dualStar (PSlice k f) :=
    ((summable_PSlice f).hasSum.map dualStarAdd hcont).tsum_eq.symm
  have hsub : dualStar (f - ∑' k : ℕ, PSlice k f) =
      dualStar f - dualStar (∑' k : ℕ, PSlice k f) := by
    ext a
    change star ((f - ∑' k : ℕ, PSlice k f) (star a)) =
      star (f (star a)) - star ((∑' k : ℕ, PSlice k f) (star a))
    rw [sub_apply, star_sub]
  rw [hsub, hmap]
  simp_rw [PSlice_dualStar]

private lemma PInf_leftAct (Ψ : Bidual BetaN) (f : StrongDual ℂ C(BetaN, ℂ)) :
    PInf (leftAct Ψ f) = leftAct Ψ (PInf f) := by
  let L : StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
    (ContinuousLinearMap.compL ℂ C(BetaN, ℂ) (StrongDual ℂ C(BetaN, ℂ)) ℂ Ψ).comp dualActLL
  have hmap : L (∑' k : ℕ, PSlice k f) = ∑' k : ℕ, L (PSlice k f) := L.map_tsum (summable_PSlice f)
  change L f - ∑' k : ℕ, PSlice k (L f) = L (f - ∑' k : ℕ, PSlice k f)
  rw [map_sub, hmap]
  change L f - ∑' k : ℕ, PSlice k (leftAct Ψ f) = L f - ∑' k : ℕ, leftAct Ψ (PSlice k f)
  simp_rw [PSlice_leftAct]

/-- Bounded sequences of elements in a seminormed group. -/
structure BoundedSeq (E : Type*) [SeminormedAddCommGroup E] : Type _ where
  seq : ℕ → E
  bdd : ∃ C : ℝ, ∀ n, ‖seq n‖ ≤ C

section BoundedSeqInst

variable {E : Type*} [SeminormedAddCommGroup E]

lemma BoundedSeq.ext {x y : BoundedSeq E} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x; cases y; congr; funext n; exact h n

instance : Zero (BoundedSeq E) := ⟨⟨0, 0, fun _ => by simp⟩⟩

instance : Add (BoundedSeq E) :=
  ⟨fun x y => ⟨x.seq + y.seq,
    let ⟨Cx, hx⟩ := x.bdd
    let ⟨Cy, hy⟩ := y.bdd
    ⟨Cx + Cy, fun n => (norm_add_le _ _).trans (add_le_add (hx n) (hy n))⟩⟩⟩

instance : Neg (BoundedSeq E) :=
  ⟨fun x => ⟨-x.seq, let ⟨Cx, hx⟩ := x.bdd; ⟨Cx, fun n => by simpa using hx n⟩⟩⟩

instance : Sub (BoundedSeq E) :=
  ⟨fun x y => ⟨x.seq - y.seq,
    let ⟨Cx, hx⟩ := x.bdd
    let ⟨Cy, hy⟩ := y.bdd
    ⟨Cx + Cy, fun n => (norm_sub_le _ _).trans (add_le_add (hx n) (hy n))⟩⟩⟩

instance : AddCommGroup (BoundedSeq E) where
  add_assoc a b c := BoundedSeq.ext (fun n => add_assoc (a.seq n) (b.seq n) (c.seq n))
  zero_add a := BoundedSeq.ext (fun n => zero_add (a.seq n))
  add_zero a := BoundedSeq.ext (fun n => add_zero (a.seq n))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := BoundedSeq.ext (fun n => neg_add_cancel (a.seq n))
  add_comm a b := BoundedSeq.ext (fun n => add_comm (a.seq n) (b.seq n))
  sub_eq_add_neg a b := BoundedSeq.ext (fun n => sub_eq_add_neg (a.seq n) (b.seq n))

instance [NormedSpace ℂ E] : SMul ℂ (BoundedSeq E) :=
  ⟨fun c x => ⟨c • x.seq,
    let ⟨Cx, hx⟩ := x.bdd
    ⟨‖c‖ * Cx, fun n => by
      simp only [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg c)⟩⟩⟩

instance [NormedSpace ℂ E] : Module ℂ (BoundedSeq E) where
  one_smul a := BoundedSeq.ext (fun n => one_smul ℂ (a.seq n))
  mul_smul c d a := BoundedSeq.ext (fun n => mul_smul c d (a.seq n))
  smul_zero c := BoundedSeq.ext (fun _ => smul_zero c)
  smul_add c a b := BoundedSeq.ext (fun n => smul_add c (a.seq n) (b.seq n))
  add_smul c d a := BoundedSeq.ext (fun n => add_smul c d (a.seq n))
  zero_smul a := BoundedSeq.ext (fun n => zero_smul ℂ (a.seq n))

end BoundedSeqInst

/-- The remainder subspace of `Bidual BetaN` supported on `PInf`. -/
def RemInf : Submodule ℂ (Bidual BetaN) where
  carrier := { Φ | ∀ f, Φ (PInf f) = Φ f }
  add_mem' {a b} ha hb f := by simp [ha f, hb f]
  zero_mem' f := by simp
  smul_mem' c {a} ha f := by simp [ha f]

private noncomputable def betaNSplitToFun (Φ : Bidual BetaN) :
    RemInf × BoundedSeq (Bidual BetaN) :=
  (⟨Φ.comp PInf, fun f => by simp [PInf_PInf]⟩,
   ⟨fun k => bidualMap (rSlice k) Φ,
    ⟨‖Φ‖, fun k => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) (fun g => ?_)
      change ‖Φ (g.comp (rSlice k))‖ ≤ ‖Φ‖ * ‖g‖
      calc ‖Φ (g.comp (rSlice k))‖ ≤ ‖Φ‖ * ‖g.comp (rSlice k)‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * (‖g‖ * ‖rSlice k‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg Φ)
        _ ≤ ‖Φ‖ * (‖g‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (rSlice_opNorm_le k) (norm_nonneg g)) (norm_nonneg Φ)
        _ = ‖Φ‖ * ‖g‖ := by rw [mul_one]⟩⟩)

private noncomputable def betaNSplitInvFun (p : RemInf × BoundedSeq (Bidual BetaN)) :
    Bidual BetaN :=
  let C : ℝ := max 0 (Classical.choose p.2.bdd)
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC : ∀ k, ‖p.2.seq k‖ ≤ C := fun k => (Classical.choose_spec p.2.bdd k).trans (le_max_right _ _)
  have hterm_le : ∀ (f : StrongDual ℂ C(BetaN, ℂ)) (k : ℕ),
      ‖p.2.seq k ((PSlice k f).comp (jSlice k))‖ ≤ C * ‖PSlice k f‖ := by
    intro f k
    calc ‖p.2.seq k ((PSlice k f).comp (jSlice k))‖
        ≤ ‖p.2.seq k‖ * ‖(PSlice k f).comp (jSlice k)‖ := (p.2.seq k).le_opNorm _
      _ ≤ C * (‖PSlice k f‖ * ‖jSlice k‖) :=
          mul_le_mul (hC k) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) hC0
      _ ≤ C * (‖PSlice k f‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (jSlice_opNorm_le k) (norm_nonneg _)) hC0
      _ = C * ‖PSlice k f‖ := by rw [mul_one]
  have hsum : ∀ f : StrongDual ℂ C(BetaN, ℂ),
      Summable (fun k : ℕ => p.2.seq k ((PSlice k f).comp (jSlice k))) :=
    fun f => Summable.of_norm_bounded ((summable_norm_PSlice f).mul_left C) (hterm_le f)
  LinearMap.mkContinuous
    { toFun := fun f => p.1.1 (PInf f) + ∑' k : ℕ, p.2.seq k ((PSlice k f).comp (jSlice k))
      map_add' := fun f g => by
        have h1 : ∀ k, p.2.seq k ((PSlice k (f + g)).comp (jSlice k)) =
            p.2.seq k ((PSlice k f).comp (jSlice k)) + p.2.seq k ((PSlice k g).comp (jSlice k)) := by
          intro k
          rw [map_add, ContinuousLinearMap.add_comp, map_add]
        simp_rw [h1]
        rw [(hsum f).tsum_add (hsum g), map_add, map_add]
        ring
      map_smul' := fun c f => by
        have h1 : ∀ k, p.2.seq k ((PSlice k (c • f)).comp (jSlice k)) =
            c * p.2.seq k ((PSlice k f).comp (jSlice k)) := by
          intro k
          rw [map_smul, ContinuousLinearMap.smul_comp, map_smul, smul_eq_mul]
        simp_rw [h1]
        rw [tsum_mul_left, map_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_add] }
    (2 * ‖p.1.1‖ + C)
    (fun f => by
      have hA : ‖p.1.1 (PInf f)‖ ≤ 2 * ‖p.1.1‖ * ‖f‖ := by
        calc ‖p.1.1 (PInf f)‖ ≤ ‖p.1.1‖ * ‖PInf f‖ := p.1.1.le_opNorm _
          _ ≤ ‖p.1.1‖ * (‖PInf‖ * ‖f‖) :=
              mul_le_mul_of_nonneg_left (PInf.le_opNorm f) (norm_nonneg p.1.1)
          _ ≤ ‖p.1.1‖ * (2 * ‖f‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right PInf_opNorm_le (norm_nonneg f)) (norm_nonneg p.1.1)
          _ = 2 * ‖p.1.1‖ * ‖f‖ := by ring
      have hB : ‖∑' k : ℕ, p.2.seq k ((PSlice k f).comp (jSlice k))‖ ≤ C * ‖f‖ := by
        calc ‖∑' k : ℕ, p.2.seq k ((PSlice k f).comp (jSlice k))‖
            ≤ ∑' k : ℕ, ‖p.2.seq k ((PSlice k f).comp (jSlice k))‖ :=
              norm_tsum_le_tsum_norm (hsum f).norm
          _ ≤ ∑' k : ℕ, C * ‖PSlice k f‖ :=
              Summable.tsum_le_tsum (hterm_le f) (hsum f).norm ((summable_norm_PSlice f).mul_left C)
          _ = C * ∑' k : ℕ, ‖PSlice k f‖ := tsum_mul_left
          _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (tsum_norm_PSlice_le f) hC0
      change ‖p.1.1 (PInf f) + ∑' k : ℕ, p.2.seq k ((PSlice k f).comp (jSlice k))‖ ≤
        (2 * ‖p.1.1‖ + C) * ‖f‖
      have hC_tri := norm_add_le (p.1.1 (PInf f)) (∑' k : ℕ, p.2.seq k ((PSlice k f).comp (jSlice k)))
      linarith)

private lemma betaNSplit_left_inv (Φ : Bidual BetaN) :
    betaNSplitInvFun (betaNSplitToFun Φ) = Φ := by
  ext f
  change Φ (PInf (PInf f)) + ∑' k : ℕ, Φ (((PSlice k f).comp (jSlice k)).comp (rSlice k)) = Φ f
  rw [PInf_PInf]
  have hterm : ∀ k, ((PSlice k f).comp (jSlice k)).comp (rSlice k) = PSlice k f := by
    intro k
    ext a
    simp only [ContinuousLinearMap.comp_apply, PSlice_apply, jSlice_rSlice, ← mul_assoc,
      eSlice_mul_self]
  simp_rw [hterm]
  rw [← Φ.map_tsum (summable_PSlice f), ← map_add]
  congr 1
  change (f - ∑' k : ℕ, PSlice k f) + ∑' k : ℕ, PSlice k f = f
  exact sub_add_cancel _ _

private lemma betaNSplit_right_inv (p : RemInf × BoundedSeq (Bidual BetaN)) :
    betaNSplitToFun (betaNSplitInvFun p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    ext f
    change p.1.1 (PInf (PInf f)) + ∑' k : ℕ, p.2.seq k ((PSlice k (PInf f)).comp (jSlice k)) =
      p.1.1 f
    simp [PInf_PInf, PSlice_PInf, p.1.2 f]
  · apply BoundedSeq.ext
    intro k
    ext f
    change p.1.1 (PInf (f.comp (rSlice k))) +
      ∑' j : ℕ, p.2.seq j ((PSlice j (f.comp (rSlice k))).comp (jSlice j)) = p.2.seq k f
    have hcomp : f.comp (rSlice k) = PSlice k (f.comp (rSlice k)) := by
      ext a
      simp only [ContinuousLinearMap.comp_apply, PSlice_apply]
      congr 1
      ext u
      change a (sliceEmb k u) = eSlice k (sliceEmb k u) * a (sliceEmb k u)
      classical
      rw [eSlice_apply, if_pos (sliceEmb_mem_sliceClopen k u), one_mul]
    have hinf0 : PInf (f.comp (rSlice k)) = 0 := by
      rw [hcomp, PInf_PSlice]
    rw [hinf0, map_zero, zero_add, tsum_eq_single k]
    · congr 1
      ext b
      simp only [ContinuousLinearMap.comp_apply, PSlice_apply]
      congr 1
      calc rSlice k (eSlice k * jSlice k b)
          = rSlice k (eSlice k) * rSlice k (jSlice k b) := rSlice_mul k _ _
        _ = 1 * b := by
            rw [rSlice_jSlice]
            congr 1
            classical
            ext u
            change eSlice k (sliceEmb k u) = 1
            rw [eSlice_apply, if_pos (sliceEmb_mem_sliceClopen k u)]
        _ = b := one_mul b
    · intro j hjk
      have h0 : PSlice j (f.comp (rSlice k)) = 0 := by
        rw [hcomp, PSlice_PSlice_of_ne hjk]
      simp [h0]

noncomputable def betaNSplitEquiv :
    Bidual BetaN ≃ₗ[ℂ] RemInf × BoundedSeq (Bidual BetaN) where
  toFun := betaNSplitToFun
  invFun := betaNSplitInvFun
  map_add' Φ Ψ := by
    apply Prod.ext
    · apply Subtype.ext; ext f; simp [betaNSplitToFun]
    · apply BoundedSeq.ext; intro k; ext f; rfl
  map_smul' c Φ := by
    apply Prod.ext
    · apply Subtype.ext; ext f; simp [betaNSplitToFun]
    · apply BoundedSeq.ext; intro k; ext f; rfl
  left_inv := betaNSplit_left_inv
  right_inv := betaNSplit_right_inv

lemma betaNSplitEquiv_arensMul (Φ Ψ : Bidual BetaN) :
    (betaNSplitEquiv (arensMul Φ Ψ)).1.1 =
      arensMul (betaNSplitEquiv Φ).1.1 (betaNSplitEquiv Ψ).1.1 ∧
    ∀ k, (betaNSplitEquiv (arensMul Φ Ψ)).2.seq k =
      arensMul ((betaNSplitEquiv Φ).2.seq k) ((betaNSplitEquiv Ψ).2.seq k) := by
  constructor
  · ext f
    change Φ (leftAct Ψ (PInf f)) = Φ (PInf (leftAct (Ψ.comp PInf) f))
    have hL : leftAct (Ψ.comp PInf) f = PInf (leftAct Ψ f) := by
      ext a
      simp only [leftAct_apply, ContinuousLinearMap.comp_apply, PInf_dualActLL]
      rw [PInf_leftAct]
      rfl
    rw [hL, PInf_PInf, PInf_leftAct]
  · intro k
    exact bidualMap_arensMul (rSlice k) (rSlice_mul k) Φ Ψ

lemma betaNSplitEquiv_bidualStar (Φ : Bidual BetaN) :
    (betaNSplitEquiv (bidualStar Φ)).1.1 =
      bidualStar (betaNSplitEquiv Φ).1.1 ∧
    ∀ k, (betaNSplitEquiv (bidualStar Φ)).2.seq k =
      bidualStar ((betaNSplitEquiv Φ).2.seq k) := by
  constructor
  · ext f
    change star (Φ (dualStar (PInf f))) = star (Φ (PInf (dualStar f)))
    rw [PInf_dualStar]
  · intro k
    exact bidualMap_bidualStar (rSlice k) (rSlice_star k) Φ

end BetaNSplit

end Half2AB

section Swindle

open MeasureTheory Set Filter Topology OMA.S_mo_424581

private lemma compQCpx_mul (a b : C(Cantor, ℂ)) :
    compQCpx (a * b) = compQCpx a * compQCpx b := by
  ext u; rfl

private lemma compQCpx_star (a : C(Cantor, ℂ)) :
    compQCpx (star a) = star (compQCpx a) := by
  ext u; rfl

private lemma compQCpx_norm_le (g : C(Cantor, ℂ)) : ‖compQCpx g‖ ≤ ‖g‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg g)]
  intro u
  exact ContinuousMap.norm_coe_le_norm g (qSurj u)

private lemma precompDual_compQCpx_norm_le (f : StrongDual ℂ C(BetaN, ℂ)) :
    ‖precompDual compQCpx f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (fun g => ?_)
  change ‖f (compQCpx g)‖ ≤ ‖f‖ * ‖g‖
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (compQCpx_norm_le g) (norm_nonneg f))

private lemma PCpxOf_norm_le [MeasurableSpace BetaN] [BorelSpace BetaN]
    (R : RealDualProj) (f : StrongDual ℂ C(BetaN, ℂ)) :
    ‖PCpxOf R f‖ ≤ 12 * ‖f‖ := by
  have h1 := ofRealDuals_norm_le (R.PReal (dualRe f)) (R.PReal (dualIm f))
  have h2 : ‖R.PReal (dualRe f)‖ ≤ 3 * ‖f‖ :=
    (R.PReal_norm (dualRe f)).trans (mul_le_mul_of_nonneg_left (dualRe_norm_le f) (by norm_num))
  have h3 : ‖R.PReal (dualIm f)‖ ≤ 3 * ‖f‖ :=
    (R.PReal_norm (dualIm f)).trans (mul_le_mul_of_nonneg_left (dualIm_norm_le f) (by norm_num))
  change ‖ofRealDuals (R.PReal (dualRe f)) (R.PReal (dualIm f))‖ ≤ 12 * ‖f‖
  linarith

private lemma JCpxOf_norm_le [MeasurableSpace BetaN] [BorelSpace BetaN]
    (R : RealDualProj) (h : StrongDual ℂ C(Cantor, ℂ)) :
    ‖JCpxOf R h‖ ≤ 12 * ‖h‖ := by
  have h1 := ofRealDuals_norm_le (R.JReal (dualRe h)) (R.JReal (dualIm h))
  have h2 : ‖R.JReal (dualRe h)‖ ≤ 3 * ‖h‖ :=
    (R.JReal_norm (dualRe h)).trans (mul_le_mul_of_nonneg_left (dualRe_norm_le h) (by norm_num))
  have h3 : ‖R.JReal (dualIm h)‖ ≤ 3 * ‖h‖ :=
    (R.JReal_norm (dualIm h)).trans (mul_le_mul_of_nonneg_left (dualIm_norm_le h) (by norm_num))
  change ‖ofRealDuals (R.JReal (dualRe h)) (R.JReal (dualIm h))‖ ≤ 12 * ‖h‖
  linarith

private structure CantorSplitData where
  KerP : Submodule ℂ (Bidual BetaN)
  splitTo : Bidual BetaN →ₗ[ℂ] Bidual Cantor × KerP
  splitInv : Bidual Cantor × KerP →ₗ[ℂ] Bidual BetaN
  left_inv : ∀ Φ, splitInv (splitTo Φ) = Φ
  right_inv : ∀ p, splitTo (splitInv p) = p
  norm_to_fst : ∀ Φ, ‖(splitTo Φ).1‖ ≤ 12 * ‖Φ‖
  norm_to_snd : ∀ Φ, ‖(splitTo Φ).2.1‖ ≤ 13 * ‖Φ‖
  norm_inv : ∀ p, ‖splitInv p‖ ≤ 12 * ‖p.1‖ + ‖p.2.1‖
  splitTo_arensMul : ∀ Φ Ψ,
    (splitTo (arensMul Φ Ψ)).1 = arensMul (splitTo Φ).1 (splitTo Ψ).1 ∧
    (splitTo (arensMul Φ Ψ)).2.1 = arensMul (splitTo Φ).2.1 (splitTo Ψ).2.1
  splitTo_bidualStar : ∀ Φ,
    (splitTo (bidualStar Φ)).1 = bidualStar (splitTo Φ).1 ∧
    (splitTo (bidualStar Φ)).2.1 = bidualStar (splitTo Φ).2.1

private noncomputable def buildCantorSplitData : CantorSplitData := by
  let _ : MeasurableSpace BetaN := borel BetaN
  have _ : BorelSpace BetaN := ⟨rfl⟩
  let R : RealDualProj := buildRealDualProj
  let P : StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) := PCpxOf R
  let J : StrongDual ℂ C(Cantor, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) := JCpxOf R
  let Q : StrongDual ℂ C(BetaN, ℂ) →L[ℂ] StrongDual ℂ C(BetaN, ℂ) :=
    ContinuousLinearMap.id ℂ (StrongDual ℂ C(BetaN, ℂ)) - P
  have hP_left : ∀ (Ψ : Bidual BetaN) (f : StrongDual ℂ C(BetaN, ℂ)),
      P (leftAct Ψ f) = leftAct Ψ (P f) := PCpxOf_leftAct R
  have hJ_star : ∀ h : StrongDual ℂ C(Cantor, ℂ), J (dualStar h) = dualStar (J h) := by
    intro h
    calc J (dualStar h)
        = J (dualStar ((J h).comp compQCpx)) := by rw [JCpxOf_comp R h]
      _ = J ((dualStar (J h)).comp compQCpx) := by rw [dualStar_comp compQCpx compQCpx_star]
      _ = J ((dualStar (P (J h))).comp compQCpx) := by rw [PCpxOf_JCpxOf R h]
      _ = J ((P (dualStar (J h))).comp compQCpx) := by rw [PCpxOf_dualStar R (J h)]
      _ = P (dualStar (J h)) := JCpxOf_comp_PCpxOf R (dualStar (J h))
      _ = dualStar (P (J h)) := PCpxOf_dualStar R (J h)
      _ = dualStar (J h) := by rw [PCpxOf_JCpxOf R h]
  have hJ_act : ∀ (h : StrongDual ℂ C(Cantor, ℂ)) (g : C(Cantor, ℂ)),
      J (dualActLL h g) = dualActLL (J h) (compQCpx g) := by
    intro h g
    calc J (dualActLL h g)
        = J (dualActLL ((J h).comp compQCpx) g) := by rw [JCpxOf_comp R h]
      _ = J ((dualActLL (J h) (compQCpx g)).comp compQCpx) := by
            rw [dualActLL_comp compQCpx compQCpx_mul]
      _ = J ((dualActLL (P (J h)) (compQCpx g)).comp compQCpx) := by rw [PCpxOf_JCpxOf R h]
      _ = J ((P (dualActLL (J h) (compQCpx g))).comp compQCpx) := by
            rw [PCpxOf_dualActLL R (J h) (compQCpx g)]
      _ = P (dualActLL (J h) (compQCpx g)) := JCpxOf_comp_PCpxOf R _
      _ = dualActLL (P (J h)) (compQCpx g) := PCpxOf_dualActLL R (J h) (compQCpx g)
      _ = dualActLL (J h) (compQCpx g) := by rw [PCpxOf_JCpxOf R h]
  have hJ_leftAct : ∀ (Ψ : Bidual BetaN) (h : StrongDual ℂ C(Cantor, ℂ)),
      J (leftAct (Ψ.comp J) h) = leftAct Ψ (J h) := by
    intro Ψ h
    have hcomp : (leftAct Ψ (J h)).comp compQCpx = leftAct (Ψ.comp J) h := by
      ext g
      simp only [ContinuousLinearMap.comp_apply, leftAct_apply]
      rw [← hJ_act h g]
    calc J (leftAct (Ψ.comp J) h)
        = J ((leftAct Ψ (J h)).comp compQCpx) := by rw [hcomp]
      _ = J ((leftAct Ψ (P (J h))).comp compQCpx) := by rw [PCpxOf_JCpxOf R h]
      _ = J ((P (leftAct Ψ (J h))).comp compQCpx) := by rw [hP_left Ψ (J h)]
      _ = P (leftAct Ψ (J h)) := JCpxOf_comp_PCpxOf R _
      _ = leftAct Ψ (P (J h)) := hP_left Ψ (J h)
      _ = leftAct Ψ (J h) := by rw [PCpxOf_JCpxOf R h]
  have hQ_Q : ∀ f : StrongDual ℂ C(BetaN, ℂ), Q (Q f) = Q f := by
    intro f
    change (f - P f) - P (f - P f) = f - P f
    rw [map_sub, PCpxOf_PCpxOf R f, sub_self, sub_zero]
  have hP_Q : ∀ f : StrongDual ℂ C(BetaN, ℂ), P (Q f) = 0 := by
    intro f
    change P (f - P f) = 0
    rw [map_sub, PCpxOf_PCpxOf R f, sub_self]
  have hQ_P : ∀ f : StrongDual ℂ C(BetaN, ℂ), Q (P f) = 0 := by
    intro f
    change P f - P (P f) = 0
    rw [PCpxOf_PCpxOf R f, sub_self]
  have hQ_star : ∀ f : StrongDual ℂ C(BetaN, ℂ), Q (dualStar f) = dualStar (Q f) := by
    intro f
    change dualStar f - P (dualStar f) = dualStar (f - P f)
    rw [PCpxOf_dualStar R f]
    ext a
    simp [P, dualStar_apply]
  have hQ_act : ∀ (f : StrongDual ℂ C(BetaN, ℂ)) (a : C(BetaN, ℂ)),
      Q (dualActLL f a) = dualActLL (Q f) a := by
    intro f a
    change dualActLL f a - P (dualActLL f a) = dualActLL (f - P f) a
    rw [PCpxOf_dualActLL R f a]
    ext b
    simp [P, dualActLL_apply]
  have hQ_left : ∀ (Ψ : Bidual BetaN) (f : StrongDual ℂ C(BetaN, ℂ)),
      Q (leftAct Ψ f) = leftAct Ψ (Q f) := by
    intro Ψ f
    change leftAct Ψ f - P (leftAct Ψ f) = leftAct Ψ (f - P f)
    rw [hP_left Ψ f]
    ext a
    change Ψ (dualActLL f a) - Ψ (dualActLL (P f) a) = Ψ (dualActLL (f - P f) a)
    have hd : dualActLL (f - P f) a = dualActLL f a - dualActLL (P f) a := by
      ext b; simp [dualActLL_apply]
    rw [hd, map_sub]
  have hleft_Q : ∀ (Ψ : Bidual BetaN) (f : StrongDual ℂ C(BetaN, ℂ)),
      leftAct (Ψ.comp Q) f = Q (leftAct Ψ f) := by
    intro Ψ f
    rw [hQ_left Ψ f]
    ext a
    simp only [leftAct_apply, ContinuousLinearMap.comp_apply, hQ_act f a]
  let KerP : Submodule ℂ (Bidual BetaN) :=
    { carrier := { Ψ | ∀ f, Ψ (P f) = 0 }
      add_mem' := fun {a b} ha hb f => by simp [ha f, hb f]
      zero_mem' := fun f => by simp
      smul_mem' := fun c {a} ha f => by simp [ha f] }
  let splitTo : Bidual BetaN →ₗ[ℂ] Bidual Cantor × KerP :=
    { toFun := fun Φ => (Φ.comp J, ⟨Φ.comp Q, fun f => by
        change Φ (Q (P f)) = 0; rw [hQ_P f, map_zero]⟩)
      map_add' := fun Φ Ψ => by
        apply Prod.ext
        · ext h; rfl
        · apply Subtype.ext; ext f; rfl
      map_smul' := fun c Φ => by
        apply Prod.ext
        · ext h; rfl
        · apply Subtype.ext; ext f; rfl }
  let splitInv : Bidual Cantor × KerP →ₗ[ℂ] Bidual BetaN :=
    { toFun := fun p => p.1.comp ((precompDual compQCpx).comp P) + p.2.1
      map_add' := fun p q => by
        ext f
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_apply,
          ContinuousLinearMap.comp_apply]
        ring
      map_smul' := fun c p => by
        ext f
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_apply, add_apply,
          ContinuousLinearMap.comp_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  refine
    { KerP := KerP
      splitTo := splitTo
      splitInv := splitInv
      left_inv := fun Φ => by
        ext f
        change Φ (J ((P f).comp compQCpx)) + Φ (f - P f) = Φ f
        rw [JCpxOf_comp_PCpxOf R f, map_sub]
        ring
      right_inv := fun p => by
        apply Prod.ext
        · ext h
          change p.1 ((P (J h)).comp compQCpx) + p.2.1 (J h) = p.1 h
          rw [PCpxOf_JCpxOf R h, JCpxOf_comp R h]
          have h0 : p.2.1 (J h) = 0 := by rw [← PCpxOf_JCpxOf R h]; exact p.2.2 (J h)
          rw [h0, add_zero]
        · apply Subtype.ext
          ext f
          change p.1 ((P (Q f)).comp compQCpx) + p.2.1 (f - P f) = p.2.1 f
          rw [hP_Q f, ContinuousLinearMap.zero_comp, map_zero, zero_add, map_sub, p.2.2 f, sub_zero]
      norm_to_fst := fun Φ => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
        change ‖Φ (J h)‖ ≤ 12 * ‖Φ‖ * ‖h‖
        calc ‖Φ (J h)‖ ≤ ‖Φ‖ * ‖J h‖ := Φ.le_opNorm _
          _ ≤ ‖Φ‖ * (12 * ‖h‖) := mul_le_mul_of_nonneg_left (JCpxOf_norm_le R h) (norm_nonneg Φ)
          _ = 12 * ‖Φ‖ * ‖h‖ := by ring
      norm_to_snd := fun Φ => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
        change ‖Φ (Q f)‖ ≤ 13 * ‖Φ‖ * ‖f‖
        have hQ_norm : ‖Q f‖ ≤ 13 * ‖f‖ := by
          change ‖f - P f‖ ≤ 13 * ‖f‖
          have htri := norm_sub_le f (P f)
          linarith [PCpxOf_norm_le R f]
        calc ‖Φ (Q f)‖ ≤ ‖Φ‖ * ‖Q f‖ := Φ.le_opNorm _
          _ ≤ ‖Φ‖ * (13 * ‖f‖) := mul_le_mul_of_nonneg_left hQ_norm (norm_nonneg Φ)
          _ = 13 * ‖Φ‖ * ‖f‖ := by ring
      norm_inv := fun p => by
        have h1 : ‖p.1.comp ((precompDual compQCpx).comp P)‖ ≤ 12 * ‖p.1‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
          change ‖p.1 (precompDual compQCpx (P f))‖ ≤ 12 * ‖p.1‖ * ‖f‖
          calc ‖p.1 (precompDual compQCpx (P f))‖
              ≤ ‖p.1‖ * ‖precompDual compQCpx (P f)‖ := p.1.le_opNorm _
            _ ≤ ‖p.1‖ * ‖P f‖ :=
                mul_le_mul_of_nonneg_left (precompDual_compQCpx_norm_le _) (norm_nonneg p.1)
            _ ≤ ‖p.1‖ * (12 * ‖f‖) :=
                mul_le_mul_of_nonneg_left (PCpxOf_norm_le R f) (norm_nonneg p.1)
            _ = 12 * ‖p.1‖ * ‖f‖ := by ring
        have htri := norm_add_le (p.1.comp ((precompDual compQCpx).comp P)) p.2.1
        change ‖p.1.comp ((precompDual compQCpx).comp P) + p.2.1‖ ≤ 12 * ‖p.1‖ + ‖p.2.1‖
        linarith
      splitTo_arensMul := fun Φ Ψ => by
        constructor
        · ext h
          change Φ (leftAct Ψ (J h)) = Φ (J (leftAct (Ψ.comp J) h))
          rw [hJ_leftAct Ψ h]
        · ext f
          change Φ (leftAct Ψ (Q f)) = Φ (Q (leftAct (Ψ.comp Q) f))
          rw [hleft_Q Ψ f, hQ_Q, hQ_left Ψ f]
      splitTo_bidualStar := fun Φ => by
        constructor
        · ext h
          change star (Φ (dualStar (J h))) = star (Φ (J (dualStar h)))
          rw [hJ_star h]
        · ext f
          change star (Φ (dualStar (Q f))) = star (Φ (Q (dualStar f)))
          rw [hQ_star f] }

private lemma splitInv_arensMul_eq (D : CantorSplitData)
    (a₁ a₂ : Bidual Cantor) (Ψ₁ Ψ₂ : Bidual BetaN) :
    D.splitInv (arensMul a₁ a₂, (D.splitTo (arensMul Ψ₁ Ψ₂)).2) =
      arensMul (D.splitInv (a₁, (D.splitTo Ψ₁).2)) (D.splitInv (a₂, (D.splitTo Ψ₂).2)) := by
  have hL : D.splitTo (arensMul (D.splitInv (a₁, (D.splitTo Ψ₁).2))
      (D.splitInv (a₂, (D.splitTo Ψ₂).2))) =
      (arensMul a₁ a₂, (D.splitTo (arensMul Ψ₁ Ψ₂)).2) := by
    apply Prod.ext
    · rw [(D.splitTo_arensMul _ _).1, D.right_inv, D.right_inv]
    · apply Subtype.ext
      rw [(D.splitTo_arensMul _ _).2, (D.splitTo_arensMul Ψ₁ Ψ₂).2, D.right_inv, D.right_inv]
  rw [← hL, D.left_inv]

private lemma splitInv_bidualStar_eq (D : CantorSplitData)
    (a : Bidual Cantor) (Ψ : Bidual BetaN) :
    D.splitInv (bidualStar a, (D.splitTo (bidualStar Ψ)).2) =
      bidualStar (D.splitInv (a, (D.splitTo Ψ).2)) := by
  have hL : D.splitTo (bidualStar (D.splitInv (a, (D.splitTo Ψ).2))) =
      (bidualStar a, (D.splitTo (bidualStar Ψ)).2) := by
    apply Prod.ext
    · rw [(D.splitTo_bidualStar _).1, D.right_inv]
    · apply Subtype.ext
      rw [(D.splitTo_bidualStar _).2, (D.splitTo_bidualStar Ψ).2, D.right_inv]
  rw [← hL, D.left_inv]

private noncomputable def shiftToFun (D : CantorSplitData)
    (p : BoundedSeq (Bidual BetaN) × Bidual Cantor) : BoundedSeq (Bidual BetaN) where
  seq
    | 0 => D.splitInv (p.2, (D.splitTo (p.1.seq 0)).2)
    | m + 1 => D.splitInv ((D.splitTo (p.1.seq m)).1, (D.splitTo (p.1.seq (m + 1))).2)
  bdd := by
    obtain ⟨C, hC⟩ := p.1.bdd
    let C₀ : ℝ := max C 0
    have hC₀ : ∀ k, ‖p.1.seq k‖ ≤ C₀ := fun k => (hC k).trans (le_max_left _ _)
    refine ⟨max (12 * ‖p.2‖ + 13 * C₀) (157 * C₀), fun n => ?_⟩
    cases n with
    | zero =>
      have h1 := D.norm_inv (p.2, (D.splitTo (p.1.seq 0)).2)
      have h2 := D.norm_to_snd (p.1.seq 0)
      have h3 := hC₀ 0
      exact (show ‖D.splitInv (p.2, (D.splitTo (p.1.seq 0)).2)‖ ≤ 12 * ‖p.2‖ + 13 * C₀ by
        linarith).trans (le_max_left _ _)
    | succ m =>
      have h1 := D.norm_inv ((D.splitTo (p.1.seq m)).1, (D.splitTo (p.1.seq (m + 1))).2)
      have h2 := D.norm_to_fst (p.1.seq m)
      have h3 := D.norm_to_snd (p.1.seq (m + 1))
      have h4 := hC₀ m
      have h5 := hC₀ (m + 1)
      exact (show ‖D.splitInv ((D.splitTo (p.1.seq m)).1, (D.splitTo (p.1.seq (m + 1))).2)‖ ≤
        157 * C₀ by linarith).trans (le_max_right _ _)

private noncomputable def shiftInvFun (D : CantorSplitData)
    (t : BoundedSeq (Bidual BetaN)) : BoundedSeq (Bidual BetaN) × Bidual Cantor :=
  (⟨fun n => D.splitInv ((D.splitTo (t.seq (n + 1))).1, (D.splitTo (t.seq n)).2), by
      obtain ⟨C, hC⟩ := t.bdd
      let C₀ : ℝ := max C 0
      have hC₀ : ∀ k, ‖t.seq k‖ ≤ C₀ := fun k => (hC k).trans (le_max_left _ _)
      refine ⟨157 * C₀, fun n => ?_⟩
      have h1 := D.norm_inv ((D.splitTo (t.seq (n + 1))).1, (D.splitTo (t.seq n)).2)
      have h2 := D.norm_to_fst (t.seq (n + 1))
      have h3 := D.norm_to_snd (t.seq n)
      have h4 := hC₀ (n + 1)
      have h5 := hC₀ n
      linarith⟩,
   (D.splitTo (t.seq 0)).1)

private noncomputable def shiftEquiv (D : CantorSplitData) :
    (BoundedSeq (Bidual BetaN) × Bidual Cantor) ≃ₗ[ℂ] BoundedSeq (Bidual BetaN) where
  toFun := shiftToFun D
  invFun := shiftInvFun D
  map_add' p q := by
    apply BoundedSeq.ext
    intro n
    cases n with
    | zero =>
      change D.splitInv (p.2 + q.2, (D.splitTo (p.1.seq 0 + q.1.seq 0)).2) =
        D.splitInv (p.2, (D.splitTo (p.1.seq 0)).2) +
          D.splitInv (q.2, (D.splitTo (q.1.seq 0)).2)
      rw [map_add, Prod.snd_add, ← Prod.mk_add_mk, map_add]
    | succ m =>
      change D.splitInv ((D.splitTo (p.1.seq m + q.1.seq m)).1,
          (D.splitTo (p.1.seq (m + 1) + q.1.seq (m + 1))).2) =
        D.splitInv ((D.splitTo (p.1.seq m)).1, (D.splitTo (p.1.seq (m + 1))).2) +
          D.splitInv ((D.splitTo (q.1.seq m)).1, (D.splitTo (q.1.seq (m + 1))).2)
      rw [map_add, map_add, Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, map_add]
  map_smul' c p := by
    apply BoundedSeq.ext
    intro n
    cases n with
    | zero =>
      change D.splitInv (c • p.2, (D.splitTo (c • p.1.seq 0)).2) =
        c • D.splitInv (p.2, (D.splitTo (p.1.seq 0)).2)
      rw [map_smul, Prod.smul_snd, ← Prod.smul_mk, map_smul]
    | succ m =>
      change D.splitInv ((D.splitTo (c • p.1.seq m)).1, (D.splitTo (c • p.1.seq (m + 1))).2) =
        c • D.splitInv ((D.splitTo (p.1.seq m)).1, (D.splitTo (p.1.seq (m + 1))).2)
      rw [map_smul, map_smul, Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, map_smul]
  left_inv p := by
    apply Prod.ext
    · apply BoundedSeq.ext
      intro n
      cases n with
      | zero =>
        change D.splitInv ((D.splitTo (D.splitInv ((D.splitTo (p.1.seq 0)).1,
            (D.splitTo (p.1.seq 1)).2))).1,
          (D.splitTo (D.splitInv (p.2, (D.splitTo (p.1.seq 0)).2))).2) = p.1.seq 0
        rw [D.right_inv, D.right_inv]
        dsimp only
        rw [Prod.mk.eta, D.left_inv]
      | succ m =>
        change D.splitInv ((D.splitTo (D.splitInv ((D.splitTo (p.1.seq (m + 1))).1,
            (D.splitTo (p.1.seq (m + 2))).2))).1,
          (D.splitTo (D.splitInv ((D.splitTo (p.1.seq m)).1,
            (D.splitTo (p.1.seq (m + 1))).2))).2) = p.1.seq (m + 1)
        rw [D.right_inv, D.right_inv]
        dsimp only
        rw [Prod.mk.eta, D.left_inv]
    · change (D.splitTo (D.splitInv (p.2, (D.splitTo (p.1.seq 0)).2))).1 = p.2
      rw [D.right_inv]
  right_inv t := by
    apply BoundedSeq.ext
    intro n
    cases n with
    | zero =>
      change D.splitInv ((D.splitTo (t.seq 0)).1,
        (D.splitTo (D.splitInv ((D.splitTo (t.seq 1)).1, (D.splitTo (t.seq 0)).2))).2) = t.seq 0
      rw [D.right_inv, Prod.mk.eta, D.left_inv]
    | succ m =>
      change D.splitInv ((D.splitTo (D.splitInv ((D.splitTo (t.seq (m + 1))).1,
          (D.splitTo (t.seq m)).2))).1,
        (D.splitTo (D.splitInv ((D.splitTo (t.seq (m + 2))).1,
          (D.splitTo (t.seq (m + 1))).2))).2) = t.seq (m + 1)
      rw [D.right_inv, D.right_inv]
      dsimp only
      rw [Prod.mk.eta, D.left_inv]

private lemma shiftEquiv_arensMul (D : CantorSplitData)
    (s₁ s₂ s₁₂ : BoundedSeq (Bidual BetaN)) (hs : ∀ k, s₁₂.seq k = arensMul (s₁.seq k) (s₂.seq k))
    (Θ₁ Θ₂ : Bidual Cantor) (k : ℕ) :
    (shiftEquiv D (s₁₂, arensMul Θ₁ Θ₂)).seq k =
      arensMul ((shiftEquiv D (s₁, Θ₁)).seq k) ((shiftEquiv D (s₂, Θ₂)).seq k) := by
  cases k with
  | zero =>
    change D.splitInv (arensMul Θ₁ Θ₂, (D.splitTo (s₁₂.seq 0)).2) =
      arensMul (D.splitInv (Θ₁, (D.splitTo (s₁.seq 0)).2))
        (D.splitInv (Θ₂, (D.splitTo (s₂.seq 0)).2))
    rw [hs 0]
    exact splitInv_arensMul_eq D Θ₁ Θ₂ (s₁.seq 0) (s₂.seq 0)
  | succ m =>
    change D.splitInv ((D.splitTo (s₁₂.seq m)).1, (D.splitTo (s₁₂.seq (m + 1))).2) =
      arensMul (D.splitInv ((D.splitTo (s₁.seq m)).1, (D.splitTo (s₁.seq (m + 1))).2))
        (D.splitInv ((D.splitTo (s₂.seq m)).1, (D.splitTo (s₂.seq (m + 1))).2))
    rw [hs m, hs (m + 1), (D.splitTo_arensMul (s₁.seq m) (s₂.seq m)).1]
    exact splitInv_arensMul_eq D (D.splitTo (s₁.seq m)).1 (D.splitTo (s₂.seq m)).1
      (s₁.seq (m + 1)) (s₂.seq (m + 1))

private lemma shiftEquiv_bidualStar (D : CantorSplitData)
    (s sStar : BoundedSeq (Bidual BetaN)) (hs : ∀ k, sStar.seq k = bidualStar (s.seq k))
    (Θ : Bidual Cantor) (k : ℕ) :
    (shiftEquiv D (sStar, bidualStar Θ)).seq k = bidualStar ((shiftEquiv D (s, Θ)).seq k) := by
  cases k with
  | zero =>
    change D.splitInv (bidualStar Θ, (D.splitTo (sStar.seq 0)).2) =
      bidualStar (D.splitInv (Θ, (D.splitTo (s.seq 0)).2))
    rw [hs 0]
    exact splitInv_bidualStar_eq D Θ (s.seq 0)
  | succ m =>
    change D.splitInv ((D.splitTo (sStar.seq m)).1, (D.splitTo (sStar.seq (m + 1))).2) =
      bidualStar (D.splitInv ((D.splitTo (s.seq m)).1, (D.splitTo (s.seq (m + 1))).2))
    rw [hs m, hs (m + 1), (D.splitTo_bidualStar (s.seq m)).1]
    exact splitInv_bidualStar_eq D (D.splitTo (s.seq m)).1 (s.seq (m + 1))

private noncomputable def bidualEquivYToX (D : CantorSplitData) :
    Bidual SpaceY ≃ₗ[ℂ] Bidual BetaN where
  toFun Ω :=
    betaNSplitEquiv.symm
      ((betaNSplitEquiv (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).1).1,
       shiftEquiv D ((betaNSplitEquiv (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).1).2,
         (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).2))
  invFun Φ :=
    (bidualSumEquiv (X := BetaN) (Z := Cantor)).symm
      (betaNSplitEquiv.symm
        ((betaNSplitEquiv Φ).1, ((shiftEquiv D).symm (betaNSplitEquiv Φ).2).1),
       ((shiftEquiv D).symm (betaNSplitEquiv Φ).2).2)
  map_add' Ω₁ Ω₂ := by
    rw [← map_add betaNSplitEquiv.symm]
    congr 1
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    rw [Prod.mk_add_mk]
    congr 1
    rw [← Prod.mk_add_mk, map_add]
  map_smul' c Ω := by
    rw [RingHom.id_apply, ← map_smul betaNSplitEquiv.symm]
    congr 1
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd]
    rw [Prod.smul_mk]
    congr 1
    rw [← Prod.smul_mk, map_smul]
  left_inv Ω := by
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]
  right_inv Φ := by
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]

private lemma betaNSplit_bidualEquivYToX (D : CantorSplitData) (Ω : Bidual SpaceY) :
    betaNSplitEquiv (bidualEquivYToX D Ω) =
      ((betaNSplitEquiv (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).1).1,
       shiftEquiv D ((betaNSplitEquiv (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).1).2,
         (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).2)) :=
  betaNSplitEquiv.apply_symm_apply _

private lemma bidualEquivYToX_arensMul (D : CantorSplitData) (Ω₁ Ω₂ : Bidual SpaceY) :
    bidualEquivYToX D (arensMul Ω₁ Ω₂) =
      arensMul (bidualEquivYToX D Ω₁) (bidualEquivYToX D Ω₂) := by
  apply betaNSplitEquiv.injective
  have hSum := bidualSumEquiv_arensMul (X := BetaN) (Z := Cantor) Ω₁ Ω₂
  have hSum1 : (bidualSumEquiv (X := BetaN) (Z := Cantor) (arensMul Ω₁ Ω₂)).1 =
      arensMul (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω₁).1
        (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω₂).1 := congrArg Prod.fst hSum
  have hSum2 : (bidualSumEquiv (X := BetaN) (Z := Cantor) (arensMul Ω₁ Ω₂)).2 =
      arensMul (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω₁).2
        (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω₂).2 := congrArg Prod.snd hSum
  have hSplit := betaNSplitEquiv_arensMul
    (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω₁).1
    (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω₂).1
  have hRHS := betaNSplitEquiv_arensMul (bidualEquivYToX D Ω₁) (bidualEquivYToX D Ω₂)
  apply Prod.ext
  · apply Subtype.ext
    change (betaNSplitEquiv (bidualEquivYToX D (arensMul Ω₁ Ω₂))).1.1 =
      (betaNSplitEquiv (arensMul (bidualEquivYToX D Ω₁) (bidualEquivYToX D Ω₂))).1.1
    rw [hRHS.1, betaNSplit_bidualEquivYToX, betaNSplit_bidualEquivYToX, betaNSplit_bidualEquivYToX,
      hSum1, hSplit.1]
  · apply BoundedSeq.ext
    intro k
    change (betaNSplitEquiv (bidualEquivYToX D (arensMul Ω₁ Ω₂))).2.seq k =
      (betaNSplitEquiv (arensMul (bidualEquivYToX D Ω₁) (bidualEquivYToX D Ω₂))).2.seq k
    rw [hRHS.2 k, betaNSplit_bidualEquivYToX, betaNSplit_bidualEquivYToX, betaNSplit_bidualEquivYToX,
      hSum1, hSum2]
    exact shiftEquiv_arensMul D _ _ _ hSplit.2 _ _ k

private lemma bidualEquivYToX_bidualStar (D : CantorSplitData) (Ω : Bidual SpaceY) :
    bidualEquivYToX D (bidualStar Ω) = bidualStar (bidualEquivYToX D Ω) := by
  apply betaNSplitEquiv.injective
  have hSum := bidualSumEquiv_bidualStar (X := BetaN) (Z := Cantor) Ω
  have hSum1 : (bidualSumEquiv (X := BetaN) (Z := Cantor) (bidualStar Ω)).1 =
      bidualStar (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).1 := congrArg Prod.fst hSum
  have hSum2 : (bidualSumEquiv (X := BetaN) (Z := Cantor) (bidualStar Ω)).2 =
      bidualStar (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).2 := congrArg Prod.snd hSum
  have hSplit := betaNSplitEquiv_bidualStar (bidualSumEquiv (X := BetaN) (Z := Cantor) Ω).1
  have hRHS := betaNSplitEquiv_bidualStar (bidualEquivYToX D Ω)
  apply Prod.ext
  · apply Subtype.ext
    change (betaNSplitEquiv (bidualEquivYToX D (bidualStar Ω))).1.1 =
      (betaNSplitEquiv (bidualStar (bidualEquivYToX D Ω))).1.1
    rw [hRHS.1, betaNSplit_bidualEquivYToX, betaNSplit_bidualEquivYToX, hSum1, hSplit.1]
  · apply BoundedSeq.ext
    intro k
    change (betaNSplitEquiv (bidualEquivYToX D (bidualStar Ω))).2.seq k =
      (betaNSplitEquiv (bidualStar (bidualEquivYToX D Ω))).2.seq k
    rw [hRHS.2 k, betaNSplit_bidualEquivYToX, betaNSplit_bidualEquivYToX, hSum1, hSum2]
    exact shiftEquiv_bidualStar D _ _ hSplit.2 _ k

theorem exists_bidual_cstar_iso :
    ∃ T : Bidual BetaN ≃ₗ[ℂ] Bidual SpaceY,
      (∀ Φ Ψ : Bidual BetaN, T (arensMul Φ Ψ) = arensMul (T Φ) (T Ψ)) ∧
      (∀ Φ : Bidual BetaN, T (bidualStar Φ) = bidualStar (T Φ)) := by
  let D : CantorSplitData := buildCantorSplitData
  let E : Bidual SpaceY ≃ₗ[ℂ] Bidual BetaN := bidualEquivYToX D
  refine ⟨E.symm, ?_, ?_⟩
  · intro Φ Ψ
    apply E.injective
    rw [E.apply_symm_apply, bidualEquivYToX_arensMul, E.apply_symm_apply, E.apply_symm_apply]
  · intro Φ
    apply E.injective
    rw [E.apply_symm_apply, bidualEquivYToX_bidualStar, E.apply_symm_apply]

end Swindle

end MO424581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424581.main) := by
  intro hmain
  let _ : MeasurableSpace MO424581.BetaN := borel MO424581.BetaN
  have _ : BorelSpace MO424581.BetaN := ⟨rfl⟩
  let _ : MeasurableSpace MO424581.SpaceY := borel MO424581.SpaceY
  have _ : BorelSpace MO424581.SpaceY := ⟨rfl⟩
  exact MO424581.no_univMeasurable_equiv
    (hmain MO424581.BetaN MO424581.SpaceY MO424581.exists_bidual_cstar_iso)
