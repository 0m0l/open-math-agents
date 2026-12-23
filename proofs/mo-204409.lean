import OMAStatements.S_mo_204409

open MeasureTheory Set Finset OMA.S_mo_204409

namespace OMA.S_mo_204409_Proof

private noncomputable def upperInt (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : ℝ → ℝ, IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
    (∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) ∧ r = ∫ x in Icc (0 : ℝ) 1, g x}

private def BddFun : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C}
  add_mem' := by
    rintro f g ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    exact ⟨Cf + Cg, fun x => le_trans (abs_add_le (f x) (g x)) (add_le_add (hCf x) (hCg x))⟩
  zero_mem' := ⟨0, fun _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨Cf, hCf⟩
    refine ⟨|c| * Cf, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg c)

private lemma upperInt_set_nonempty (f : BddFun) :
    {r : ℝ | ∃ g : ℝ → ℝ, IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f.1 x ≤ g x) ∧ r = ∫ x in Icc (0 : ℝ) 1, g x}.Nonempty := by
  obtain ⟨C, hC⟩ := f.2
  refine ⟨∫ _ in Icc (0 : ℝ) 1, C, fun _ => C, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun x _ => ?_, rfl⟩
  exact le_trans (le_abs_self (f.1 x)) (hC x)

private lemma upperInt_set_bddBelow (f : BddFun) :
    BddBelow {r : ℝ | ∃ g : ℝ → ℝ, IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f.1 x ≤ g x) ∧ r = ∫ x in Icc (0 : ℝ) 1, g x} := by
  obtain ⟨C, hC⟩ := f.2
  refine ⟨∫ _ in Icc (0 : ℝ) 1, (-C), ?_⟩
  rintro r ⟨g, hg, hle, rfl⟩
  refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg
    measurableSet_Icc fun x hx => ?_
  have h1 : -C ≤ f.1 x := (abs_le.mp (hC x)).1
  exact le_trans h1 (hle x hx)

private lemma upperInt_le_of_integrableOn {f g : ℝ → ℝ} (hf : f ∈ BddFun)
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume) (hle : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) :
    upperInt f ≤ ∫ x in Icc (0 : ℝ) 1, g x :=
  csInf_le (upperInt_set_bddBelow ⟨f, hf⟩) ⟨g, hg, hle, rfl⟩

private lemma upperInt_zero : upperInt (0 : BddFun).1 = 0 := by
  refine le_antisymm ?_ ?_
  · have h := upperInt_le_of_integrableOn (0 : BddFun).2 (g := fun _ => (0 : ℝ))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ => le_rfl)
    simpa using h
  · refine le_csInf (upperInt_set_nonempty 0) ?_
    rintro r ⟨g, _, hle, rfl⟩
    exact setIntegral_nonneg measurableSet_Icc fun x hx => hle x hx

private lemma upperInt_add (f₁ f₂ : BddFun) :
    upperInt (f₁ + f₂).1 ≤ upperInt f₁.1 + upperInt f₂.1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∃ r₁ ∈ {r : ℝ | ∃ g : ℝ → ℝ, IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f₁.1 x ≤ g x) ∧ r = ∫ x in Icc (0 : ℝ) 1, g x},
      r₁ < upperInt f₁.1 + ε / 2 :=
    exists_lt_of_csInf_lt (upperInt_set_nonempty f₁) (by unfold upperInt; linarith)
  have h2 : ∃ r₂ ∈ {r : ℝ | ∃ g : ℝ → ℝ, IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f₂.1 x ≤ g x) ∧ r = ∫ x in Icc (0 : ℝ) 1, g x},
      r₂ < upperInt f₂.1 + ε / 2 :=
    exists_lt_of_csInf_lt (upperInt_set_nonempty f₂) (by unfold upperInt; linarith)
  rcases h1 with ⟨_, ⟨g₁, hg₁, hle₁, rfl⟩, hr₁⟩
  rcases h2 with ⟨_, ⟨g₂, hg₂, hle₂, rfl⟩, hr₂⟩
  have hsum : upperInt (f₁ + f₂).1 ≤ ∫ x in Icc (0 : ℝ) 1, (g₁ x + g₂ x) :=
    upperInt_le_of_integrableOn (f₁ + f₂).2 (hg₁.add hg₂)
      (fun x hx => add_le_add (hle₁ x hx) (hle₂ x hx))
  rw [integral_add hg₁ hg₂] at hsum
  linarith

private lemma upperInt_smul (c : ℝ) (hc : 0 < c) (f : BddFun) :
    upperInt (c • f).1 = c * upperInt f.1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : ∃ r ∈ {r : ℝ | ∃ g : ℝ → ℝ, IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
        (∀ x ∈ Icc (0 : ℝ) 1, f.1 x ≤ g x) ∧ r = ∫ x in Icc (0 : ℝ) 1, g x},
        r < upperInt f.1 + ε / c :=
      exists_lt_of_csInf_lt (upperInt_set_nonempty f) (by unfold upperInt; linarith [div_pos hε hc])
    rcases h1 with ⟨_, ⟨g, hg, hle, rfl⟩, hr⟩
    have hle_c : upperInt (c • f).1 ≤ ∫ x in Icc (0 : ℝ) 1, c * g x :=
      upperInt_le_of_integrableOn (c • f).2 (hg.const_mul c)
        (fun x hx => mul_le_mul_of_nonneg_left (hle x hx) (le_of_lt hc))
    rw [integral_const_mul] at hle_c
    have hmul : c * (∫ x in Icc (0 : ℝ) 1, g x) < c * (upperInt f.1 + ε / c) :=
      mul_lt_mul_of_pos_left hr hc
    have hsimp : c * (upperInt f.1 + ε / c) = c * upperInt f.1 + ε := by
      field_simp [ne_of_gt hc]
    linarith
  · refine le_csInf (upperInt_set_nonempty (c • f)) ?_
    rintro r ⟨g, hg, hle, rfl⟩
    have hle' : upperInt f.1 ≤ ∫ x in Icc (0 : ℝ) 1, c⁻¹ * g x := by
      refine upperInt_le_of_integrableOn f.2 (hg.const_mul c⁻¹) fun x hx => ?_
      have hx' := hle x hx
      have hmul := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr (le_of_lt hc))
      simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc)] using hmul
    rw [integral_const_mul] at hle'
    have hmul2 := mul_le_mul_of_nonneg_left hle' (le_of_lt hc)
    have hcancel : c * (c⁻¹ * ∫ x in Icc (0 : ℝ) 1, g x) = ∫ x in Icc (0 : ℝ) 1, g x := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
    rwa [hcancel] at hmul2

private lemma ind_mem_BddFun (A : Set ℝ) : Set.indicator A (fun _ => (1 : ℝ)) ∈ BddFun := by
  refine ⟨1, fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

private lemma exists_extension : ∃ m : Charge, IsExtension m := by
  let f0 : BddFun →ₗ.[ℝ] ℝ := LinearPMap.mk (⊥ : Submodule ℝ BddFun) 0
  obtain ⟨L, -, hL_le⟩ := exists_extension_of_le_sublinear f0
    (fun f : BddFun => upperInt f.1)
    (fun c hc f => upperInt_smul c hc f)
    (fun f₁ f₂ => upperInt_add f₁ f₂)
    (fun x => by
      have hx0 : (x : BddFun) = 0 := x.2
      change (0 : ℝ) ≤ upperInt (x : BddFun).1
      rw [hx0, upperInt_zero])
  let ind : Set ℝ → BddFun := fun A => ⟨Set.indicator A (fun _ => (1 : ℝ)), ind_mem_BddFun A⟩
  let m : Charge := fun A => L (ind A)
  have hm_meas : ∀ A : Set ℝ, MeasurableSet A → m A = refMass A := by
    intro A hA
    have hint : IntegrableOn (Set.indicator A (fun _ => (1 : ℝ))) (Icc (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hA
    have hint_eq : ∫ x in Icc (0 : ℝ) 1, Set.indicator A (fun _ => (1 : ℝ)) x = refMass A := by
      rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Set.inter_comm]
      rfl
    have hup : m A ≤ refMass A := by
      calc m A = L (ind A) := rfl
        _ ≤ upperInt (ind A).1 := hL_le (ind A)
        _ ≤ ∫ x in Icc (0 : ℝ) 1, Set.indicator A (fun _ => (1 : ℝ)) x :=
            upperInt_le_of_integrableOn (ind A).2 hint (fun _ _ => le_rfl)
        _ = refMass A := hint_eq
    have hlo : -m A ≤ -refMass A := by
      calc -m A = L (-ind A) := by rw [map_neg]
        _ ≤ upperInt (-ind A).1 := hL_le (-ind A)
        _ ≤ ∫ x in Icc (0 : ℝ) 1, -(Set.indicator A (fun _ => (1 : ℝ)) x) :=
            upperInt_le_of_integrableOn (-ind A).2 hint.neg (fun _ _ => le_rfl)
        _ = -refMass A := by rw [integral_neg, hint_eq]
    linarith
  refine ⟨m, ?_, ?_, ?_, ?_, hm_meas⟩
  · intro A
    have hneg : -m A ≤ 0 := by
      calc -m A = L (-ind A) := by rw [map_neg]
        _ ≤ upperInt (-ind A).1 := hL_le (-ind A)
        _ ≤ ∫ _ in Icc (0 : ℝ) 1, (0 : ℝ) :=
            upperInt_le_of_integrableOn (-ind A).2 (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun x _ => by
              change -(Set.indicator A (fun _ => (1 : ℝ)) x) ≤ 0
              by_cases hx : x ∈ A <;> simp [hx])
        _ = 0 := by simp
    linarith
  · have h0 : ind ∅ = 0 := by ext x; simp [ind]
    simp [m, h0]
  · rw [hm_meas Set.univ MeasurableSet.univ]
    simp [refMass, Real.volume_Icc]
  · intro A B hAB
    have hadd : ind (A ∪ B) = ind A + ind B := by
      ext x
      simp [ind, Set.indicator_union_of_disjoint hAB]
    simp [m, hadd, map_add]

private lemma extension_mono {m : Charge} (hm : IsExtension m) {A B : Set ℝ} (hAB : A ⊆ B) :
    m A ≤ m B := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
  have h := hm.2.2.2.1 A (B \ A) hdisj
  rw [hunion] at h
  linarith [hm.1 (B \ A)]

private lemma extension_le_one {m : Charge} (hm : IsExtension m) (A : Set ℝ) : m A ≤ 1 := by
  calc m A ≤ m Set.univ := extension_mono hm (Set.subset_univ A)
    _ = 1 := hm.2.2.1

private lemma extension_subadditive {m : Charge} (hm : IsExtension m) (A B : Set ℝ) :
    m (A ∪ B) ≤ m A + m B := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = A ∪ B := Set.union_sdiff_self
  rw [← hunion, hm.2.2.2.1 A (B \ A) hdisj]
  linarith [extension_mono hm (Set.sdiff_subset (s := B) (t := A))]

private lemma isCompact_extensions : IsCompact {m : Charge | IsExtension m} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Set ℝ => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {m : Charge | IsExtension m} ⊆ Set.pi Set.univ fun _ : Set ℝ => Icc (0 : ℝ) 1 :=
    fun m hm A _ => ⟨hm.1 A, extension_le_one hm A⟩
  have hclosed : IsClosed {m : Charge | IsExtension m} := by
    have heq : {m : Charge | IsExtension m} =
        (⋂ A : Set ℝ, {m : Charge | 0 ≤ m A}) ∩
        {m : Charge | m ∅ = 0} ∩
        {m : Charge | m Set.univ = 1} ∩
        (⋂ A : Set ℝ, ⋂ B : Set ℝ, {m : Charge | Disjoint A B → m (A ∪ B) = m A + m B}) ∩
        (⋂ A : Set ℝ, {m : Charge | MeasurableSet A → m A = refMass A}) := by
      ext m
      simp [IsExtension, and_assoc]
    rw [heq]
    refine ((((isClosed_iInter fun A => isClosed_le continuous_const (continuous_apply A)).inter
      (isClosed_eq (continuous_apply ∅) continuous_const)).inter
      (isClosed_eq (continuous_apply Set.univ) continuous_const)).inter
      (isClosed_iInter fun A => isClosed_iInter fun B => ?_)).inter
      (isClosed_iInter fun A => ?_)
    · by_cases h : Disjoint A B
      · simp only [h, true_implies]
        exact isClosed_eq (continuous_apply (A ∪ B))
          ((continuous_apply A).add (continuous_apply B))
      · simp [h]
    · by_cases h : MeasurableSet A
      · simp only [h, true_implies]
        exact isClosed_eq (continuous_apply A) continuous_const
      · simp [h]
  exact hbox.of_isClosed_subset hclosed hsub

private lemma refMass_singleton (t : ℝ) : refMass {t} = 0 := by
  unfold refMass
  have hsub : ({t} : Set ℝ) ∩ Icc 0 1 ⊆ {t} := inter_subset_left
  have h0 : volume (({t} : Set ℝ) ∩ Icc 0 1) = 0 :=
    measure_mono_null hsub (Real.volume_singleton)
  simp [h0]

private lemma halfSplitter_on_Ioo {m : Charge} (hm : IsExtension m) {X : Set ℝ}
    (hX : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → m (X ∩ Icc a b) = (b - a) / 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    m (X ∩ Ioo a b) = (b - a) / 2 := by
  have hsub : X ∩ Ioo a b ⊆ X ∩ Icc a b := inter_subset_inter_right X Ioo_subset_Icc_self
  have hle1 : m (X ∩ Ioo a b) ≤ (b - a) / 2 := by
    rw [← hX a b ha hab hb]
    exact extension_mono hm hsub
  have hcov : X ∩ Icc a b ⊆ (X ∩ Ioo a b) ∪ ({a} ∪ {b}) := by
    intro x ⟨hxX, hxa, hxb⟩
    rcases eq_or_lt_of_le hxa with rfl | hlt1
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hxb with rfl | hlt2
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hxX, hlt1, hlt2⟩
  have hma : m {a} = 0 := (hm.2.2.2.2 {a} (measurableSet_singleton a)).trans (refMass_singleton a)
  have hmb : m {b} = 0 := (hm.2.2.2.2 {b} (measurableSet_singleton b)).trans (refMass_singleton b)
  have hle2 : m (X ∩ Icc a b) ≤ m (X ∩ Ioo a b) + (m {a} + m {b}) :=
    le_trans (extension_mono hm hcov)
      (le_trans (extension_subadditive hm _ _) (add_le_add le_rfl (extension_subadditive hm _ _)))
  rw [hX a b ha hab hb, hma, hmb] at hle2
  linarith

private lemma halfSplitter_on_finUnion_Ioo {m : Charge} (hm : IsExtension m) {X : Set ℝ}
    (hX : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → m (X ∩ Icc a b) = (b - a) / 2)
    {k : ℕ} (a b : Fin k → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, b i ≤ 1) :
    m (X ∩ ⋃ i : Fin k, Ioo (a i) (b i)) = refMass (⋃ i : Fin k, Ioo (a i) (b i)) / 2 := by
  classical
  let pts : Finset ℝ :=
    (Finset.univ.image a) ∪ (Finset.univ.image b) ∪ {0, 1}
  let L : List ℝ := pts.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) :=
    ((pts.pairwise_sort (· ≤ ·)).and (pts.sort_nodup (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hmem_L : ∀ x, x ∈ L ↔ x ∈ pts := fun x => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ pts := by simp [pts]
  have h1_mem : (1 : ℝ) ∈ pts := by simp [pts]
  have hL_len : 1 < L.length := by
    by_contra hle
    have h0L : (0 : ℝ) ∈ L := (hmem_L 0).mpr h0_mem
    have h1L : (1 : ℝ) ∈ L := (hmem_L 1).mpr h1_mem
    cases hL : L with
    | nil => simp [hL] at h0L
    | cons x xs =>
      cases hxs : xs with
      | nil =>
        simp [hL, hxs] at h0L h1L
        linarith
      | cons y ys =>
        simp [hL, hxs] at hle
  let U : Set ℝ := ⋃ i : Fin k, Ioo (a i) (b i)
  let N := L.length - 1
  let seg (j : Fin N) : Set ℝ := Ioo (L[j.1]'(by omega)) (L[j.1 + 1]'(by omega))
  let good : Finset (Fin N) := Finset.univ.filter fun j =>
    ∃ i : Fin k, a i ≤ L[j.1]'(by omega) ∧ L[j.1 + 1]'(by omega) ≤ b i
  have hL_mono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hsorted _ _ hi hj hij
  have hU_sub : U ⊆ (⋃ j ∈ good, seg j) ∪ (pts : Set ℝ) := by
    intro x hx
    by_cases hxpts : x ∈ pts
    · exact Or.inr hxpts
    · left
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      have hmin : L[0]'(by omega) ≤ x := by
        have hmem_a : a i ∈ L := (hmem_L (a i)).mpr (by simp [pts])
        obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem_a
        have h0le : L[0]'(by omega) ≤ L[idx] := by
          rcases Nat.eq_zero_or_pos idx with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (hL_mono (by omega) hidx hpos)
        linarith [hxi.1]
      have hmax : x ≤ L[N]'(by omega) := by
        have hmem_b : b i ∈ L := (hmem_L (b i)).mpr (by simp [pts])
        obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem_b
        have hleN : L[idx] ≤ L[N]'(by omega) := by
          rcases eq_or_lt_of_le (show idx ≤ N by omega) with heq | hlt
          · simp [heq]
          · exact le_of_lt (hL_mono hidx (by omega) hlt)
        linarith [hxi.2]
      let S : Finset ℕ := (Finset.range L.length).filter fun r =>
        ∃ hr : r < L.length, L[r] < x
      have h0_lt : L[0]'(by omega) < x := lt_of_le_of_ne hmin (fun h => hxpts ((hmem_L x).mp (h ▸ List.getElem_mem _)))
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, h0_lt⟩⟩
      set j0 := S.max' hS_ne
      have hj0_mem : j0 ∈ S := Finset.max'_mem S hS_ne
      rcases (Finset.mem_filter.mp hj0_mem).2 with ⟨hj0_lt, hLj0_lt⟩
      have hj0_ltN : j0 < N := by
        by_contra hge
        have heq : j0 = N := by omega
        have hLN : L[j0] = L[N]'(by omega) := by simp [heq]
        linarith
      have hx_lt : x < L[j0 + 1]'(by omega) := by
        by_contra hge
        push Not at hge
        have hlt : L[j0 + 1]'(by omega) < x :=
          lt_of_le_of_ne hge (fun h => hxpts ((hmem_L x).mp (h ▸ List.getElem_mem _)))
        have hmem_next : j0 + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hlt⟩
        have hle := Finset.le_max' S (j0 + 1) hmem_next
        omega
      refine Set.mem_iUnion₂.mpr ⟨⟨j0, hj0_ltN⟩, ?_, ⟨hLj0_lt, hx_lt⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, ?_⟩
      · have hmem_a : a i ∈ L := (hmem_L (a i)).mpr (by simp [pts])
        obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem_a
        by_contra hgt
        push Not at hgt
        have hidx_gt : j0 < idx := by
          by_contra hle
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · linarith
          · have := hL_mono hidx hj0_lt hlt; linarith
        have hstep : j0 + 1 ≤ idx := hidx_gt
        have hle_a : L[j0 + 1]'(by omega) ≤ a i := by
          rcases eq_or_lt_of_le hstep with heq | hlt
          · rw [← hval]
            simp [heq]
          · exact le_of_lt (hval ▸ hL_mono (by omega) hidx hlt)
        linarith [hxi.1]
      · have hmem_b : b i ∈ L := (hmem_L (b i)).mpr (by simp [pts])
        obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem_b
        by_contra hgt
        push Not at hgt
        have hidx_lt : idx < j0 + 1 := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
          · rw [← hval] at hgt
            simp [heq] at hgt
          · have := hL_mono (by omega) hidx hlt; linarith
        have hle_b : b i ≤ L[j0]'(by omega) := by
          rcases eq_or_lt_of_le (show idx ≤ j0 by omega) with heq | hlt
          · rw [← hval]
            simp [heq]
          · exact le_of_lt (hval ▸ hL_mono hidx hj0_lt hlt)
        linarith [hxi.2]
  have hgood_sub : (⋃ j ∈ good, seg j) ⊆ U := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rcases (Finset.mem_filter.mp hj).2 with ⟨i, hai, hbi⟩
    exact Set.mem_iUnion.mpr ⟨i, lt_of_le_of_lt hai hxj.1, lt_of_lt_of_le hxj.2 hbi⟩
  have hpts_zero : m (pts : Set ℝ) = 0 := by
    have hvol : volume ((pts : Set ℝ) ∩ Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null inter_subset_left (pts.countable_toSet.measure_zero volume)
    rw [hm.2.2.2.2 (pts : Set ℝ) pts.measurableSet]
    simp [refMass, hvol]
  have hm_eq : m (X ∩ U) = m (X ∩ ⋃ j ∈ good, seg j) := by
    refine le_antisymm ?_ ?_
    · have hcov : X ∩ U ⊆ (X ∩ ⋃ j ∈ good, seg j) ∪ (pts : Set ℝ) := by
        intro x ⟨hxX, hxU⟩
        rcases hU_sub hxU with h1 | h2
        · exact Or.inl ⟨hxX, h1⟩
        · exact Or.inr h2
      have hle := le_trans (extension_mono hm hcov) (extension_subadditive hm _ _)
      linarith
    · exact extension_mono hm (inter_subset_inter_right X hgood_sub)
  have href_eq : refMass U = refMass (⋃ j ∈ good, seg j) := by
    have hmeasU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_Ioo
    have hmeasG : MeasurableSet (⋃ j ∈ good, seg j) :=
      Finset.measurableSet_biUnion good fun _ _ => measurableSet_Ioo
    rw [← hm.2.2.2.2 U hmeasU, ← hm.2.2.2.2 _ hmeasG]
    refine le_antisymm ?_ ?_
    · have hle := le_trans (extension_mono hm hU_sub) (extension_subadditive hm _ _)
      linarith
    · exact extension_mono hm hgood_sub
  have hdisj : Pairwise fun j₁ j₂ : Fin N => Disjoint (seg j₁) (seg j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : L[j₁.1 + 1]'(by omega) ≤ L[j₂.1]'(by omega) := by
        rcases eq_or_lt_of_le (show j₁.1 + 1 ≤ j₂.1 by omega) with heq | hlt'
        · simp [heq]
        · exact le_of_lt (hL_mono (by omega) (by omega) hlt')
      linarith [hx1.2, hx2.1]
    · have hle : L[j₂.1 + 1]'(by omega) ≤ L[j₁.1]'(by omega) := by
        rcases eq_or_lt_of_le (show j₂.1 + 1 ≤ j₁.1 by omega) with heq | hlt'
        · simp [heq]
        · exact le_of_lt (hL_mono (by omega) (by omega) hlt')
      linarith [hx2.2, hx1.1]
  have hsum_add : ∀ (S : Finset (Fin N)) (f : Fin N → Set ℝ),
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (f j₁) (f j₂)) →
      m (⋃ j ∈ S, f j) = ∑ j ∈ S, m (f j) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => intro _; simp [hm.2.1]
    | @insert j S hj ih =>
      intro hpw
      rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
      have hdj : Disjoint (f j) (⋃ k ∈ S, f k) := by
        rw [Set.disjoint_iUnion₂_right]
        intro k hk
        exact hpw j (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk)
          (fun heq => hj (heq ▸ hk))
      rw [hm.2.2.2.1 _ _ hdj, ih]
      intro j₁ hj₁ j₂ hj₂ hne
      exact hpw j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne
  have hm_sum : m (X ∩ ⋃ j ∈ good, seg j) = ∑ j ∈ good, m (X ∩ seg j) := by
    rw [Set.inter_iUnion₂]
    exact hsum_add good (fun j => X ∩ seg j) fun j₁ _ j₂ _ hne =>
      (hdisj hne).mono inter_subset_right inter_subset_right
  have href_sum : refMass (⋃ j ∈ good, seg j) = ∑ j ∈ good, refMass (seg j) := by
    have hmeasG : MeasurableSet (⋃ j ∈ good, seg j) :=
      Finset.measurableSet_biUnion good fun _ _ => measurableSet_Ioo
    rw [← hm.2.2.2.2 _ hmeasG, hsum_add good seg (fun j₁ _ j₂ _ hne => hdisj hne)]
    refine Finset.sum_congr rfl fun j _ => hm.2.2.2.2 (seg j) measurableSet_Ioo
  rw [hm_eq, href_eq, hm_sum, href_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases (Finset.mem_filter.mp hj).2 with ⟨i, hai, hbi⟩
  have hja : 0 ≤ L[j.1]'(by omega) := le_trans (h0 i) hai
  have hjb : L[j.1 + 1]'(by omega) ≤ 1 := le_trans hbi (h1 i)
  have hjab : L[j.1]'(by omega) ≤ L[j.1 + 1]'(by omega) :=
    le_of_lt (hL_mono (by omega) (by omega) (Nat.lt_succ_self _))
  have hsubIcc : seg j ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have href_seg : refMass (seg j) = L[j.1 + 1]'(by omega) - L[j.1]'(by omega) := by
    unfold refMass
    rw [Set.inter_eq_left.mpr hsubIcc, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  rw [href_seg]
  exact halfSplitter_on_Ioo hm hX hja hjab hjb

private lemma halfSplitter_on_measurable {m : Charge} (hm : IsExtension m) {X : Set ℝ}
    (hX : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → m (X ∩ Icc a b) = (b - a) / 2)
    (A : Set ℝ) (hA : MeasurableSet A) :
    m (X ∩ A) = refMass A / 2 := by
  have hX_sub : m (X ∩ A) = m (X ∩ (A ∩ Icc (0 : ℝ) 1)) := by
    have hdiff : m (X ∩ (A \ Icc (0 : ℝ) 1)) = 0 := by
      refine le_antisymm ?_ (hm.1 _)
      calc m (X ∩ (A \ Icc (0 : ℝ) 1)) ≤ m (A \ Icc (0 : ℝ) 1) :=
            extension_mono hm inter_subset_right
        _ = refMass (A \ Icc (0 : ℝ) 1) := hm.2.2.2.2 _ (hA.diff measurableSet_Icc)
        _ = 0 := by
          have hempty : (A \ Icc (0 : ℝ) 1) ∩ Icc (0 : ℝ) 1 = ∅ := by
            ext x; simp
          simp [refMass, hempty]
    have hsplit : X ∩ A = (X ∩ (A ∩ Icc (0 : ℝ) 1)) ∪ (X ∩ (A \ Icc (0 : ℝ) 1)) := by
      ext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
    have hdj : Disjoint (X ∩ (A ∩ Icc (0 : ℝ) 1)) (X ∩ (A \ Icc (0 : ℝ) 1)) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      exact h2.2.2 h1.2.2
    rw [hsplit, hm.2.2.2.1 _ _ hdj, hdiff, add_zero]
  rw [hX_sub]
  set B : Set ℝ := A ∩ Icc (0 : ℝ) 1
  have hB_meas : MeasurableSet B := hA.inter measurableSet_Icc
  have hB_sub : B ⊆ Icc (0 : ℝ) 1 := inter_subset_right
  have href_B : refMass B = refMass A := by
    simp [refMass, B, Set.inter_assoc]
  rw [← href_B]
  suffices ∀ ε : ℝ, 0 < ε → |m (X ∩ B) - refMass B / 2| ≤ ε by
    by_contra hne
    have hpos : 0 < |m (X ∩ B) - refMass B / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [this (|m (X ∩ B) - refMass B / 2| / 2) (by linarith)]
  intro ε hε
  have hε_pos : (0 : ENNReal) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  have hvolB_lt : volume B ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hB_sub) measure_Icc_lt_top)
  obtain ⟨U, hBU, hUopen, hU_lt⟩ :=
    hB_meas.exists_isOpen_sdiff_lt hvolB_lt (ne_of_gt hε_pos)
  let U0 : Set ℝ := U ∩ Ioo (0 : ℝ) 1
  have hU0_open : IsOpen U0 := hUopen.inter isOpen_Ioo
  let ratIoo : Set (Set ℝ) :=
    {s | ∃ p q : ℚ, s = Ioo (p : ℝ) (q : ℝ) ∧ 0 ≤ (p : ℝ) ∧ (q : ℝ) ≤ 1 ∧ s ⊆ U0}
  have hrat_cnt : ratIoo.Countable := by
    let g : ℚ × ℚ → Set ℝ := fun pq => Ioo (pq.1 : ℝ) (pq.2 : ℝ)
    have hsub : ratIoo ⊆ Set.range g := by
      rintro s ⟨p, q, rfl, _, _, _⟩
      exact ⟨(p, q), rfl⟩
    exact (Set.countable_range g).mono hsub
  have hU0_eq : U0 = ⋃ s ∈ ratIoo, s := by
    refine subset_antisymm ?_ (Set.iUnion₂_subset fun _ hs => hs.choose_spec.choose_spec.2.2.2)
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU0_open x hx
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max 0 (x - δ) < x from max_lt hx.2.1 (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < min 1 (x + δ) from lt_min hx.2.2 (by linarith))
    refine Set.mem_iUnion₂.mpr ⟨Ioo (p : ℝ) (q : ℝ), ⟨p, q, rfl, ?_, ?_, ?_⟩, ⟨hp2, hq1⟩⟩
    · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hp1)
    · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
    · intro y hy
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right (0 : ℝ) (x - δ), hp1, hy.1]
      · linarith [min_le_right (1 : ℝ) (x + δ), hq2, hy.2]
  have hvolU0_lt : volume U0 < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) measure_Ioo_lt_top
  have hex_fin : ∃ F : Finset (ℚ × ℚ),
      (∀ pq ∈ F, (0 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) ≤ 1 ∧ Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U0) ∧
      volume (U0 \ ⋃ pq ∈ F, Ioo (pq.1 : ℝ) (pq.2 : ℝ)) < ENNReal.ofReal (ε / 4) := by
    classical
    let S : Set (ℚ × ℚ) := {pq | (0 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) ≤ 1 ∧
      Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U0}
    by_cases hSne : S.Nonempty
    · obtain ⟨e, he⟩ := (Set.to_countable S).exists_eq_range hSne
      have hU0_seq : U0 = ⋃ n : ℕ, Ioo ((e n).1 : ℝ) ((e n).2 : ℝ) := by
        rw [hU0_eq]
        ext x
        simp only [Set.mem_iUnion, ratIoo, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨p, q, rfl, hp, hq, hsub⟩, hx⟩
          have hmem : (p, q) ∈ Set.range e := by rw [← he]; exact ⟨hp, hq, hsub⟩
          obtain ⟨n, hn⟩ := hmem
          exact ⟨n, by rw [hn]; exact hx⟩
        · rintro ⟨n, hx⟩
          have hmem : e n ∈ S := by rw [he]; exact Set.mem_range_self n
          exact ⟨Ioo ((e n).1 : ℝ) ((e n).2 : ℝ), ⟨(e n).1, (e n).2, rfl, hmem.1, hmem.2.1, hmem.2.2⟩, hx⟩
      let V : ℕ → Set ℝ := fun N => ⋃ n < N, Ioo ((e n).1 : ℝ) ((e n).2 : ℝ)
      have hmono : Monotone V := fun a b hab =>
        Set.biUnion_subset_biUnion_left fun n hn => lt_of_lt_of_le hn hab
      have hunionV : (⋃ N : ℕ, V N) = U0 := by
        rw [hU0_seq]
        ext x
        simp only [Set.mem_iUnion, V]
        exact ⟨fun ⟨_, n, _, hx⟩ => ⟨n, hx⟩, fun ⟨n, hx⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hx⟩⟩
      have htend : Filter.Tendsto (fun N => volume (V N)) Filter.atTop (nhds (volume U0)) := by
        rw [← hunionV]
        exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
      have hdiff_tend : Filter.Tendsto (fun N => volume (U0 \ V N)) Filter.atTop (nhds 0) := by
        have hsubV : ∀ N, V N ⊆ U0 := fun N => by
          rw [← hunionV]
          exact Set.subset_iUnion V N
        have heq_diff : ∀ N, volume (U0 \ V N) = volume U0 - volume (V N) := fun N =>
          measure_sdiff (hsubV N) (MeasurableSet.biUnion (Set.to_countable _)
            fun _ _ => measurableSet_Ioo).nullMeasurableSet
            (ne_of_lt (lt_of_le_of_lt (measure_mono (hsubV N)) hvolU0_lt))
        simp_rw [heq_diff]
        have hsub_tend := ENNReal.Tendsto.sub tendsto_const_nhds htend
          (Or.inl (ne_of_lt hvolU0_lt))
        simpa using hsub_tend
      have hev := (hdiff_tend.eventually (gt_mem_nhds hε_pos)).exists
      obtain ⟨N, hN⟩ := hev
      refine ⟨(Finset.range N).image e, ?_, ?_⟩
      · intro pq hpq
        rcases Finset.mem_image.mp hpq with ⟨n, _, rfl⟩
        have hmem : e n ∈ S := by rw [he]; exact Set.mem_range_self n
        exact hmem
      · convert hN using 2
        ext x
        simp [V]
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      have hU0_empty : U0 = ∅ := by
        rw [hU0_eq]
        ext x
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro _ ⟨p, q, rfl, hp, hq, hsub⟩
        have hmem : (p, q) ∈ S := ⟨hp, hq, hsub⟩
        rw [hSne] at hmem
        exact absurd hmem (Set.notMem_empty _)
      refine ⟨∅, by simp, ?_⟩
      simp [hU0_empty, hε_pos]
  obtain ⟨F, hF_prop, hF_lt⟩ := hex_fin
  let W : Set ℝ := ⋃ pq ∈ F, Ioo (pq.1 : ℝ) (pq.2 : ℝ)
  have hW_meas : MeasurableSet W := Finset.measurableSet_biUnion F fun _ _ => measurableSet_Ioo
  have hW_sub_U0 : W ⊆ U0 := Set.iUnion₂_subset fun pq hpq => (hF_prop pq hpq).2.2
  have hW_sub_Icc : W ⊆ Icc (0 : ℝ) 1 := hW_sub_U0.trans (inter_subset_right.trans Ioo_subset_Icc_self)
  have hmW : m (X ∩ W) = refMass W / 2 := by
    let eF : Fin F.card ≃ F := F.equivFin.symm
    have hWeq : W = ⋃ i : Fin F.card, Ioo (((eF i).1.1 : ℝ)) (((eF i).1.2 : ℝ)) := by
      ext x
      simp only [W, Set.mem_iUnion]
      constructor
      · rintro ⟨pq, hpq, hx⟩
        exact ⟨eF.symm ⟨pq, hpq⟩, by simpa using hx⟩
      · rintro ⟨i, hx⟩
        exact ⟨(eF i).1, (eF i).2, hx⟩
    rw [hWeq]
    exact halfSplitter_on_finUnion_Ioo hm hX (fun i => ((eF i).1.1 : ℝ)) (fun i => ((eF i).1.2 : ℝ))
      (fun i => (hF_prop _ (eF i).2).1) (fun i => (hF_prop _ (eF i).2).2.1)
  have hvol_BW : volume (B \ W) < ENNReal.ofReal (ε / 4) := by
    have hsub : B \ W ⊆ (U0 \ W) ∪ ({0} ∪ {1}) := by
      intro x ⟨hxB, hxW⟩
      have hxIcc := hB_sub hxB
      rcases eq_or_lt_of_le hxIcc.1 with h0 | h0
      · exact Or.inr (Or.inl h0.symm)
      · rcases eq_or_lt_of_le hxIcc.2 with h1 | h1
        · exact Or.inr (Or.inr h1)
        · exact Or.inl ⟨⟨hBU hxB, h0, h1⟩, hxW⟩
    have hnull01 : volume ({(0 : ℝ)} ∪ {1}) = 0 := by
      refine le_antisymm ?_ bot_le
      calc volume ({(0 : ℝ)} ∪ {1}) ≤ volume {(0 : ℝ)} + volume {(1 : ℝ)} := measure_union_le _ _
        _ = 0 := by simp
    calc volume (B \ W) ≤ volume ((U0 \ W) ∪ ({0} ∪ {1})) := measure_mono hsub
      _ ≤ volume (U0 \ W) + volume ({(0 : ℝ)} ∪ {1}) := measure_union_le _ _
      _ = volume (U0 \ W) := by rw [hnull01, add_zero]
      _ < ENNReal.ofReal (ε / 4) := hF_lt
  have hvol_WB : volume (W \ B) < ENNReal.ofReal (ε / 4) := by
    have hsub : W \ B ⊆ U \ B := Set.sdiff_subset_sdiff_left (hW_sub_U0.trans inter_subset_left)
    exact lt_of_le_of_lt (measure_mono hsub) hU_lt.2
  have hm_BW : m (B \ W) ≤ ε / 4 := by
    rw [hm.2.2.2.2 (B \ W) (hB_meas.diff hW_meas)]
    unfold refMass
    have hle : volume ((B \ W) ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (ε / 4) :=
      le_trans (measure_mono inter_subset_left) (le_of_lt hvol_BW)
    calc (volume ((B \ W) ∩ Icc (0 : ℝ) 1)).toReal
        ≤ (ENNReal.ofReal (ε / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ε / 4 := ENNReal.toReal_ofReal (by linarith)
  have hm_WB : m (W \ B) ≤ ε / 4 := by
    rw [hm.2.2.2.2 (W \ B) (hW_meas.diff hB_meas)]
    unfold refMass
    have hle : volume ((W \ B) ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (ε / 4) :=
      le_trans (measure_mono inter_subset_left) (le_of_lt hvol_WB)
    calc (volume ((W \ B) ∩ Icc (0 : ℝ) 1)).toReal
        ≤ (ENNReal.ofReal (ε / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ε / 4 := ENNReal.toReal_ofReal (by linarith)
  have hmX_diff1 : m (X ∩ B) - m (X ∩ W) ≤ ε / 4 := by
    have hcov : X ∩ B ⊆ (X ∩ W) ∪ (B \ W) := fun x ⟨hxX, hxB⟩ =>
      by_cases (fun hxW : x ∈ W => Or.inl ⟨hxX, hxW⟩) (fun hxW => Or.inr ⟨hxB, hxW⟩)
    have hle := le_trans (extension_mono hm hcov) (extension_subadditive hm _ _)
    linarith
  have hmX_diff2 : m (X ∩ W) - m (X ∩ B) ≤ ε / 4 := by
    have hcov : X ∩ W ⊆ (X ∩ B) ∪ (W \ B) := fun x ⟨hxX, hxW⟩ =>
      by_cases (fun hxB : x ∈ B => Or.inl ⟨hxX, hxB⟩) (fun hxB => Or.inr ⟨hxW, hxB⟩)
    have hle := le_trans (extension_mono hm hcov) (extension_subadditive hm _ _)
    linarith
  have href_diff1 : refMass B - refMass W ≤ ε / 4 := by
    rw [← hm.2.2.2.2 B hB_meas, ← hm.2.2.2.2 W hW_meas]
    have hcov : B ⊆ W ∪ (B \ W) := fun x hxB =>
      by_cases (fun hxW : x ∈ W => Or.inl hxW) (fun hxW => Or.inr ⟨hxB, hxW⟩)
    have hle := le_trans (extension_mono hm hcov) (extension_subadditive hm _ _)
    linarith
  have href_diff2 : refMass W - refMass B ≤ ε / 4 := by
    rw [← hm.2.2.2.2 B hB_meas, ← hm.2.2.2.2 W hW_meas]
    have hcov : W ⊆ B ∪ (W \ B) := fun x hxW =>
      by_cases (fun hxB : x ∈ B => Or.inl hxB) (fun hxB => Or.inr ⟨hxW, hxB⟩)
    have hle := le_trans (extension_mono hm hcov) (extension_subadditive hm _ _)
    linarith
  rw [hmW] at hmX_diff1 hmX_diff2
  rw [abs_le]
  constructor <;> linarith

private lemma main_proof : ∃ m : Charge, IsExtension m ∧ ¬ IsHalfSplitter m := by
  obtain ⟨m, hm_ext⟩ := isCompact_extensions.extremePoints_nonempty exists_extension
  have hm : IsExtension m := extremePoints_subset (𝕜 := ℝ) (A := {m : Charge | IsExtension m}) hm_ext
  refine ⟨m, hm, ?_⟩
  rintro ⟨X, hXsub, hXsplit⟩
  have hX_meas : ∀ A : Set ℝ, MeasurableSet A → m (X ∩ A) = refMass A / 2 :=
    halfSplitter_on_measurable hm hXsplit
  let m1 : Charge := fun A => 2 * m (X ∩ A)
  let m2 : Charge := fun A => 2 * m (Xᶜ ∩ A)
  have hm1 : IsExtension m1 := by
    refine ⟨fun A => mul_nonneg (by norm_num) (hm.1 _), ?_, ?_, ?_, ?_⟩
    · simp [m1, hm.2.1]
    · simp only [m1, Set.inter_univ]
      have hXeq : X = X ∩ Icc (0 : ℝ) 1 := (Set.inter_eq_left.mpr hXsub).symm
      rw [hXeq, hXsplit 0 1 le_rfl zero_le_one le_rfl]
      ring
    · intro A B hAB
      simp only [m1, Set.inter_union_distrib_left]
      have hdj : Disjoint (X ∩ A) (X ∩ B) := hAB.mono inter_subset_right inter_subset_right
      rw [hm.2.2.2.1 _ _ hdj]
      ring
    · intro A hA
      simp only [m1, hX_meas A hA]
      ring
  have hm2 : IsExtension m2 := by
    have hsplit_all : ∀ A : Set ℝ, m (X ∩ A) + m (Xᶜ ∩ A) = m A := by
      intro A
      have hdj : Disjoint (X ∩ A) (Xᶜ ∩ A) :=
        disjoint_compl_right.mono inter_subset_left inter_subset_left
      have hun : (X ∩ A) ∪ (Xᶜ ∩ A) = A := by
        ext x; by_cases hx : x ∈ X <;> simp [hx]
      rw [← hm.2.2.2.1 _ _ hdj, hun]
    refine ⟨fun A => mul_nonneg (by norm_num) (hm.1 _), ?_, ?_, ?_, ?_⟩
    · simp [m2, hm.2.1]
    · have h1 := hsplit_all Set.univ
      rw [hm.2.2.1] at h1
      have hX1 : m (X ∩ Set.univ) = 1 / 2 := by
        rw [Set.inter_univ, show X = X ∩ Icc (0 : ℝ) 1 from (Set.inter_eq_left.mpr hXsub).symm,
            hXsplit 0 1 le_rfl zero_le_one le_rfl]
        ring
      simp only [m2]
      linarith
    · intro A B hAB
      simp only [m2, Set.inter_union_distrib_left]
      have hdj : Disjoint (Xᶜ ∩ A) (Xᶜ ∩ B) := hAB.mono inter_subset_right inter_subset_right
      rw [hm.2.2.2.1 _ _ hdj]
      ring
    · intro A hA
      have h1 := hsplit_all A
      rw [hm.2.2.2.2 A hA, hX_meas A hA] at h1
      simp only [m2]
      linarith
  have hmid : m ∈ openSegment ℝ m1 m2 := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    funext A
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1, m2]
    have hdj : Disjoint (X ∩ A) (Xᶜ ∩ A) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hun : (X ∩ A) ∪ (Xᶜ ∩ A) = A := by
      ext x; by_cases hx : x ∈ X <;> simp [hx]
    have hadd := hm.2.2.2.1 _ _ hdj
    rw [hun] at hadd
    linarith
  have hm1_eq : m1 = m := hm_ext.2 hm1 hm2 hmid
  have hval := congrFun hm1_eq X
  have hXm : m X = 1 / 2 := by
    have hXeq : X = X ∩ Icc (0 : ℝ) 1 := (Set.inter_eq_left.mpr hXsub).symm
    rw [hXeq, hXsplit 0 1 le_rfl zero_le_one le_rfl]
    ring
  simp only [m1, Set.inter_self, hXm] at hval
  norm_num at hval

end OMA.S_mo_204409_Proof

theorem OMA.solution : type_of% @OMA.S_mo_204409.main :=
  OMA.S_mo_204409_Proof.main_proof
