import OMAReductions.R_arxiv_2504_12293_R1

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.P_arxiv_2504_12293_R1_H1

open OMA.S_arxiv_2504_12293 OMA.R_arxiv_2504_12293_R1

abbrev Idx := Site × (ℤ ⊕ (Bool × ℕ))

lemma isProb_exp1 : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

local instance : IsProbabilityMeasure (expMeasure 1) := isProb_exp1

lemma infinitePi_map_piEquivPiSubtypeProd {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    Measure.map (MeasurableEquiv.piEquivPiSubtypeProd X p) (Measure.infinitePi μ) =
      (Measure.infinitePi (fun i : {i // p i} => μ i.1)).prod
        (Measure.infinitePi (fun i : {i // ¬ p i} => μ i.1)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let ν₁ := Measure.infinitePi (fun i : {i // p i} => μ i.1)
  let ν₂ := Measure.infinitePi (fun i : {i // ¬ p i} => μ i.1)
  have hsymm : Measure.map e.symm (ν₁.prod ν₂) = Measure.infinitePi μ := by
    refine Measure.eq_infinitePi μ ?_
    intro s t ht
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
    let s₁ : Finset {i // p i} := s.subtype p
    let s₂ : Finset {i // ¬ p i} := s.subtype (fun i => ¬ p i)
    have hpre : e.symm ⁻¹' ((s : Set ι).pi t) =
        ((s₁ : Set {i // p i}).pi (fun i => t i.1)) ×ˢ
          ((s₂ : Set {i // ¬ p i}).pi (fun i => t i.1)) := by
      ext ⟨f₁, f₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        s₁, s₂, Finset.mem_subtype, e]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := h i.1 hi
          simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.2] using this
        · have := h i.1 hi
          simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.2] using this
      · rintro ⟨h₁, h₂⟩ i hi
        by_cases hp : p i
        · simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp] using
            h₁ ⟨i, hp⟩ hi
        · simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp] using
            h₂ ⟨i, hp⟩ hi
    rw [hpre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i.1),
      Measure.infinitePi_pi _ (fun i _ => ht i.1)]
    have h1 : ∏ i ∈ s₁, μ i.1 (t i.1) = ∏ i ∈ s.filter p, μ i (t i) := by
      refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_subtype.mp hi), i.2⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨his, hip⟩
        exact ⟨⟨i, hip⟩, Finset.mem_subtype.mpr his, rfl⟩
      · intro i _; rfl
    have h2 : ∏ i ∈ s₂, μ i.1 (t i.1) = ∏ i ∈ s.filter (fun i => ¬ p i), μ i (t i) := by
      refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_subtype.mp hi), i.2⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨his, hip⟩
        exact ⟨⟨i, hip⟩, Finset.mem_subtype.mpr his, rfl⟩
      · intro i _; rfl
    rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

lemma infinitePi_inter_eq_mul {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p]
    {A₁ : Set ((i : {i // p i}) → X i.1)} {A₂ : Set ((i : {i // ¬ p i}) → X i.1)}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    Measure.infinitePi μ
      (((fun x (i : {i // p i}) => x i.1) ⁻¹' A₁) ∩
        ((fun x (i : {i // ¬ p i}) => x i.1) ⁻¹' A₂)) =
    Measure.infinitePi μ ((fun x (i : {i // p i}) => x i.1) ⁻¹' A₁) *
      Measure.infinitePi μ ((fun x (i : {i // ¬ p i}) => x i.1) ⁻¹' A₂) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let ν₁ := Measure.infinitePi (fun i : {i // p i} => μ i.1)
  let ν₂ := Measure.infinitePi (fun i : {i // ¬ p i} => μ i.1)
  have hmap := infinitePi_map_piEquivPiSubtypeProd μ p
  have hpre :
      (((fun x (i : {i // p i}) => x i.1) ⁻¹' A₁) ∩
        ((fun x (i : {i // ¬ p i}) => x i.1) ⁻¹' A₂)) = e ⁻¹' (A₁ ×ˢ A₂) := rfl
  have hpre1 : ((fun x (i : {i // p i}) => x i.1) ⁻¹' A₁) = e ⁻¹' (A₁ ×ˢ Set.univ) := by
    ext x; simp [e]
  have hpre2 : ((fun x (i : {i // ¬ p i}) => x i.1) ⁻¹' A₂) = e ⁻¹' (Set.univ ×ˢ A₂) := by
    ext x; simp [e]
  rw [hpre, hpre1, hpre2,
    ← Measure.map_apply e.measurable (hA₁.prod hA₂),
    ← Measure.map_apply e.measurable (hA₁.prod MeasurableSet.univ),
    ← Measure.map_apply e.measurable (MeasurableSet.univ.prod hA₂),
    hmap, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-! ### Deterministic geometry of strip-confined bigeodesics -/

def swapIdx : Idx ≃ Idx where
  toFun := fun p => (Prod.swap p.1, p.2)
  invFun := fun p => (Prod.swap p.1, p.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

def swapSample : Sample ≃ᵐ Sample :=
  MeasurableEquiv.piCongrLeft (fun _ : Idx => ℝ) swapIdx

lemma measurePreserving_swapSample : MeasurePreserving swapSample law law := by
  refine ⟨swapSample.measurable, ?_⟩
  simpa [law, swapSample] using
    Measure.infinitePi_map_piCongrLeft (fun _ : Idx => expMeasure 1) swapIdx

lemma weights_swapSample (input : Sample) (t : ℝ) (z : Site) :
    weights (swapSample input) t z = weights input t (Prod.swap z) := by
  have heval : ∀ (a : ℤ ⊕ (Bool × ℕ)),
      swapSample input (z, a) = input (Prod.swap z, a) := by
    intro a
    simp [swapSample, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, swapIdx]
  have hrt : ∀ fwd k, ringTime (swapSample input) z fwd k =
      ringTime input (Prod.swap z) fwd k := by
    intro fwd k
    simp [ringTime, heval]
  have hrc : ∀ fwd u, ringCount (swapSample input) z fwd u =
      ringCount input (Prod.swap z) fwd u := by
    intro fwd u
    simp [ringCount, hrt]
  simp only [weights, hrc, heval]

lemma nontrivialBigeodesic_swap {w : Site → ℝ} {path : ℤ → Site}
    (h : NontrivialBigeodesic w path) :
    NontrivialBigeodesic (fun z => w (Prod.swap z)) (fun j => Prod.swap (path j)) := by
  rcases h with ⟨hstep, ⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hmax⟩
  refine ⟨fun j => step_swap (hstep j), ?_, ?_, ?_⟩
  · refine ⟨j₂, ?_⟩
    simp [hj₂]
  · refine ⟨j₁, ?_⟩
    simp [hj₁]
  · intro j n p hp0 hpn hpstep
    let p' : ℕ → Site := fun k => Prod.swap (p k)
    have hp'0 : p' 0 = path j := by simp [p', hp0]
    have hp'n : p' n = path (j + (n : ℤ)) := by simp [p', hpn]
    have hp'step : ∀ k < n, Step (p' k) (p' (k + 1)) := fun k hk => step_swap (hpstep k hk)
    simpa [weightSum, p'] using hmax j n p' hp'0 hp'n hp'step

def bwdSiteA (x₁ y₁ : ℤ) (m : ℕ) : Site := (x₁ - 1 - (m : ℤ), y₁ + 1)
def bwdSiteB (x₁ y₁ : ℤ) (m : ℕ) : Site := (x₁ - (m : ℤ), y₁)
def fwdSiteA (x₂ y₂ : ℤ) (m : ℕ) : Site := (x₂ + 1 + (m : ℤ), y₂)
def fwdSiteB (x₂ y₂ : ℤ) (m : ℕ) : Site := (x₂ + (m : ℤ), y₂ + 1)

def bwdWalk (w : Site → ℝ) (x₁ y₁ : ℤ) (N : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range k, (w (bwdSiteA x₁ y₁ m) - w (bwdSiteB x₁ y₁ m)) ≤ 0

def fwdWalk (w : Site → ℝ) (x₂ y₂ : ℤ) (N : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range k, (w (fwdSiteA x₂ y₂ m) - w (fwdSiteB x₂ y₂ m)) ≤ 0

lemma horizontal_strip_gives_walks {w : Site → ℝ} {path : ℤ → Site}
    (hbg : NontrivialBigeodesic w path)
    (hfin_range : (Set.range (fun j : ℤ => (path j).2)).Finite) :
    ∃ x₁ y₁ x₂ y₂ : ℤ, x₁ ≤ x₂ ∧ y₁ ≤ y₂ ∧
      (∀ N : ℕ, bwdWalk w x₁ y₁ N) ∧ (∀ N : ℕ, fwdWalk w x₂ y₂ N) := by
  rcases hbg with ⟨hstep, _, ⟨jv, hjv⟩, hmax⟩
  have hVfin : {j : ℤ | path (j + 1) = path j + (0, 1)}.Finite :=
    (range_snd_finite_iff_vertical_steps_finite hstep).mp hfin_range
  let V : Finset ℤ := hVfin.toFinset
  have hVne : V.Nonempty := ⟨jv, hVfin.mem_toFinset.mpr hjv⟩
  let jmin : ℤ := V.min' hVne
  let jmax : ℤ := V.max' hVne
  have hjmin_mem : path (jmin + 1) = path jmin + (0, 1) :=
    hVfin.mem_toFinset.mp (Finset.min'_mem V hVne)
  have hjmax_mem : path (jmax + 1) = path jmax + (0, 1) :=
    hVfin.mem_toFinset.mp (Finset.max'_mem V hVne)
  have hjle : jmin ≤ jmax := Finset.min'_le V jmax (Finset.max'_mem V hVne)
  refine ⟨(path jmin).1, (path jmin).2, (path jmax).1, (path jmax).2,
    monotone_fst_of_step hstep hjle, monotone_snd_of_step hstep hjle, ?_, ?_⟩
  · -- Backward walk inequalities at jmin
    have hleft : ∀ n : ℕ, path (jmin - (n : ℤ)) = ((path jmin).1 - (n : ℤ), (path jmin).2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : jmin - ((n + 1 : ℕ) : ℤ) < jmin := by omega
        have hnotV : jmin - ((n + 1 : ℕ) : ℤ) ∉ V := by
          intro hmem
          have := Finset.min'_le V _ hmem
          omega
        have hhoriz : path (jmin - ((n + 1 : ℕ) : ℤ) + 1) = path (jmin - ((n + 1 : ℕ) : ℤ)) + (1, 0) := by
          rcases hstep (jmin - ((n + 1 : ℕ) : ℤ)) with h | h
          · exact h
          · exact absurd (hVfin.mem_toFinset.mpr h) hnotV
        have hidx : jmin - ((n + 1 : ℕ) : ℤ) + 1 = jmin - (n : ℤ) := by omega
        rw [hidx, ih] at hhoriz
        rw [Prod.ext_iff] at hhoriz
        ext <;> push_cast at hhoriz ⊢ <;> simp at hhoriz ⊢ <;> omega
    intro N k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    let p : ℕ → Site := fun i =>
      if i = 0 then ((path jmin).1 - (k : ℤ), (path jmin).2)
      else ((path jmin).1 - (k : ℤ) + ((i - 1 : ℕ) : ℤ), (path jmin).2 + 1)
    have hp0 : p 0 = path (jmin - (k : ℤ)) := by simp [p, hleft k]
    have hpn : p (k + 1) = path (jmin - (k : ℤ) + ((k + 1 : ℕ) : ℤ)) := by
      have hidx : jmin - (k : ℤ) + ((k + 1 : ℕ) : ℤ) = jmin + 1 := by omega
      rw [hidx, hjmin_mem]
      ext <;> simp [p]
    have hpstep : ∀ i < k + 1, Step (p i) (p (i + 1)) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; right; ext <;> simp [p]
      · left; ext <;> simp [p, hi0] <;> omega
    have hcmp := hmax (jmin - (k : ℤ)) (k + 1) p hp0 hpn hpstep
    have hsum_p : weightSum w p (k + 1) =
        w (p 0) + (∑ m ∈ Finset.range k, w (bwdSiteA (path jmin).1 (path jmin).2 m)) +
          w (p (k + 1)) := by
      unfold weightSum
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hrev : ∑ i ∈ Finset.range k, w (p (i + 1)) =
          ∑ m ∈ Finset.range k, w (bwdSiteA (path jmin).1 (path jmin).2 m) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : m < k := Finset.mem_range.mp hm
        congr 1
        ext <;> simp [p, bwdSiteA] <;> omega
      rw [hrev]; ring
    have hsum_path : weightSum w (fun i => path (jmin - (k : ℤ) + (i : ℤ))) (k + 1) =
        w (p 0) + (∑ m ∈ Finset.range k, w (bwdSiteB (path jmin).1 (path jmin).2 m)) +
          w (p (k + 1)) := by
      unfold weightSum
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : path (jmin - (k : ℤ) + (0 : ℕ)) = p 0 := by simpa using hp0.symm
      have hlast : path (jmin - (k : ℤ) + ((k + 1 : ℕ) : ℤ)) = p (k + 1) := hpn.symm
      have hrev : ∑ i ∈ Finset.range k, w (path (jmin - (k : ℤ) + ((i + 1 : ℕ) : ℤ))) =
          ∑ m ∈ Finset.range k, w (bwdSiteB (path jmin).1 (path jmin).2 m) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : m < k := Finset.mem_range.mp hm
        have hidx : jmin - (k : ℤ) + ((k - 1 - m + 1 : ℕ) : ℤ) = jmin - (m : ℤ) := by omega
        rw [hidx, hleft m]
        rfl
      dsimp only
      rw [h0, hlast, hrev]; ring
    rw [hsum_p, hsum_path] at hcmp
    rw [Finset.sum_sub_distrib]
    linarith
  · -- Forward walk inequalities at jmax
    have hright : ∀ n : ℕ, path (jmax + 1 + (n : ℤ)) = ((path jmax).1 + (n : ℤ), (path jmax).2 + 1) := by
      intro n
      induction n with
      | zero => ext <;> simp [hjmax_mem]
      | succ n ih =>
        have hgt : jmax < jmax + 1 + (n : ℤ) := by omega
        have hnotV : jmax + 1 + (n : ℤ) ∉ V := by
          intro hmem
          have := Finset.le_max' V _ hmem
          omega
        have hhoriz : path (jmax + 1 + (n : ℤ) + 1) = path (jmax + 1 + (n : ℤ)) + (1, 0) := by
          rcases hstep (jmax + 1 + (n : ℤ)) with h | h
          · exact h
          · exact absurd (hVfin.mem_toFinset.mpr h) hnotV
        have hidx : jmax + 1 + ((n + 1 : ℕ) : ℤ) = jmax + 1 + (n : ℤ) + 1 := by omega
        rw [hidx, hhoriz, ih]
        ext <;> simp <;> omega
    intro N k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    let q : ℕ → Site := fun i =>
      if i ≤ k then ((path jmax).1 + (i : ℤ), (path jmax).2)
      else ((path jmax).1 + (k : ℤ), (path jmax).2 + 1)
    have hq0 : q 0 = path jmax := by simp [q]
    have hqn : q (k + 1) = path (jmax + ((k + 1 : ℕ) : ℤ)) := by
      have hidx : jmax + ((k + 1 : ℕ) : ℤ) = jmax + 1 + (k : ℤ) := by omega
      rw [hidx, hright k]
      ext <;> simp [q]
    have hqstep : ∀ i < k + 1, Step (q i) (q (i + 1)) := by
      intro i hi
      by_cases hik : i < k
      · left
        have hi1 : i ≤ k := le_of_lt hik
        have hi2 : i + 1 ≤ k := hik
        ext <;> simp [q, hi1, hi2] <;> omega
      · have hik_eq : i = k := by omega
        subst hik_eq
        right
        ext <;> simp [q]
    have hcmp := hmax jmax (k + 1) q hq0 hqn hqstep
    have hsum_q : weightSum w q (k + 1) =
        w (q 0) + (∑ m ∈ Finset.range k, w (fwdSiteA (path jmax).1 (path jmax).2 m)) +
          w (q (k + 1)) := by
      unfold weightSum
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have heq : ∑ m ∈ Finset.range k, w (q (m + 1)) =
          ∑ m ∈ Finset.range k, w (fwdSiteA (path jmax).1 (path jmax).2 m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
        congr 1
        ext <;> simp [q, fwdSiteA, hmk] <;> omega
      rw [heq]; ring
    have hsum_path : weightSum w (fun i => path (jmax + (i : ℤ))) (k + 1) =
        w (q 0) + (∑ m ∈ Finset.range k, w (fwdSiteB (path jmax).1 (path jmax).2 m)) +
          w (q (k + 1)) := by
      unfold weightSum
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : path (jmax + (0 : ℕ)) = q 0 := by simpa using hq0.symm
      have hlast : path (jmax + ((k + 1 : ℕ) : ℤ)) = q (k + 1) := hqn.symm
      have heq : ∑ m ∈ Finset.range k, w (path (jmax + ((m + 1 : ℕ) : ℤ))) =
          ∑ m ∈ Finset.range k, w (fwdSiteB (path jmax).1 (path jmax).2 m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hidx : jmax + ((m + 1 : ℕ) : ℤ) = jmax + 1 + (m : ℤ) := by omega
        rw [hidx, hright m]
        rfl
      dsimp only
      rw [h0, hlast, heq]; ring
    rw [hsum_q, hsum_path] at hcmp
    rw [Finset.sum_sub_distrib]
    linarith

/-! ### Sparre Andersen bound for differences of i.i.d. Exp(1) variables -/

def subPair (p : ℝ × ℝ) : ℝ := p.1 - p.2

lemma measurable_subPair : Measurable subPair := measurable_fst.sub measurable_snd

noncomputable def muDiff : Measure ℝ :=
  Measure.map subPair ((expMeasure 1).prod (expMeasure 1))

lemma isProb_muDiff : IsProbabilityMeasure muDiff := by
  unfold muDiff
  exact Measure.isProbabilityMeasure_map measurable_subPair.aemeasurable

local instance : IsProbabilityMeasure muDiff := isProb_muDiff

lemma map_neg_muDiff : Measure.map Neg.neg muDiff = muDiff := by
  unfold muDiff
  rw [Measure.map_map measurable_neg measurable_subPair]
  have hcomp : Neg.neg ∘ subPair = subPair ∘ Prod.swap := by
    ext ⟨a, b⟩; simp [subPair, sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map measurable_subPair measurable_swap,
    Measure.prod_swap]

lemma nullSingleton_exp1 : NullSingletonClass (expMeasure 1) := by
  refine ⟨fun c => ?_⟩
  rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton c)]
  simp [Measure.restrict_singleton]

lemma nullSingleton_muDiff : NullSingletonClass muDiff := by
  have : NullSingletonClass (expMeasure 1) := nullSingleton_exp1
  refine ⟨fun c => ?_⟩
  unfold muDiff
  rw [Measure.map_apply measurable_subPair (measurableSet_singleton c),
    Measure.prod_apply (measurable_subPair (measurableSet_singleton c))]
  have hslice : ∀ x : ℝ, (expMeasure 1) (Prod.mk x ⁻¹' (subPair ⁻¹' {c})) = 0 := by
    intro x
    have hset : Prod.mk x ⁻¹' (subPair ⁻¹' {c}) = {x - c} := by
      ext y; simp [subPair, sub_eq_iff_eq_add]; constructor <;> intro h <;> linarith
    rw [hset, measure_singleton]
  simp [hslice]

local instance : NullSingletonClass muDiff := nullSingleton_muDiff

lemma pi_muDiff_sum_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) (c : ℝ) :
    (Measure.pi fun _ : Fin n => muDiff) {x | ∑ i ∈ S, x i = c} = 0 := by
  rcases hS with ⟨i₀, hi₀⟩
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => muDiff)
        (muDiff.prod (Measure.pi fun _ : Fin m => muDiff)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => muDiff) i₀
    have hmeas : MeasurableSet {x : Fin (m + 1) → ℝ | ∑ i ∈ S, x i = c} :=
      measurableSet_eq_fun (Finset.measurable_sum S (fun i _ => measurable_pi_apply i)) measurable_const
    let A : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' {x | ∑ i ∈ S, x i = c}
    have hA : MeasurableSet A := hmeas.preimage e.symm.measurable
    have hpre : {x : Fin (m + 1) → ℝ | ∑ i ∈ S, x i = c} = e ⁻¹' A := by
      ext x; simp [A]
    rw [hpre, ← Measure.map_apply e.measurable hA, hmp.map_eq, Measure.prod_apply_symm hA]
    have hslice : ∀ y : Fin m → ℝ, muDiff {a : ℝ | (a, y) ∈ A} = 0 := by
      intro y
      have hset : {a : ℝ | (a, y) ∈ A} =
          {c - ∑ i ∈ S.erase i₀, (e.symm (0, y)) i} := by
        ext a
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, A, Set.mem_preimage]
        rw [← Finset.add_sum_erase S _ hi₀]
        have he0 : e.symm (a, y) i₀ = a := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]
        have he_rest : ∑ i ∈ S.erase i₀, e.symm (a, y) i =
            ∑ i ∈ S.erase i₀, e.symm (0, y) i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
        rw [he0, he_rest]
        constructor <;> intro h <;> linarith
      rw [hset, measure_singleton]
    have hslice' : ∀ y : Fin m → ℝ, muDiff ((fun x => (x, y)) ⁻¹' A) = 0 := hslice
    simp [hslice']

def walkSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : Fin n, ∑ i : Fin n with i.1 ≤ k.1, x i ≤ 0}

def walkSetStrict (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : Fin n, ∑ i : Fin n with i.1 ≤ k.1, x i < 0}

noncomputable def walkProb (n : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n => muDiff) (walkSet n)

noncomputable def walkProbStrict (n : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n => muDiff) (walkSetStrict n)

lemma measurableSet_walkSet (n : ℕ) : MeasurableSet (walkSet n) := by
  unfold walkSet
  have : {x : Fin n → ℝ | ∀ k : Fin n, ∑ i : Fin n with i.1 ≤ k.1, x i ≤ 0} =
      ⋂ k : Fin n, {x : Fin n → ℝ | ∑ i : Fin n with i.1 ≤ k.1, x i ≤ 0} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const

lemma measurableSet_walkSetStrict (n : ℕ) : MeasurableSet (walkSetStrict n) := by
  unfold walkSetStrict
  have : {x : Fin n → ℝ | ∀ k : Fin n, ∑ i : Fin n with i.1 ≤ k.1, x i < 0} =
      ⋂ k : Fin n, {x : Fin n → ℝ | ∑ i : Fin n with i.1 ≤ k.1, x i < 0} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun k =>
    measurableSet_lt (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const

lemma walkProbStrict_eq_walkProb (n : ℕ) : walkProbStrict n = walkProb n := by
  let μ := Measure.pi (fun _ : Fin n => muDiff)
  have hsub : walkSetStrict n ⊆ walkSet n := fun x hx k => le_of_lt (hx k)
  refine le_antisymm (measure_mono hsub) ?_
  have hdiff : walkSet n ⊆ walkSetStrict n ∪
      ⋃ k : Fin n, {x : Fin n → ℝ | ∑ i : Fin n with i.1 ≤ k.1, x i = 0} := by
    intro x hx
    by_cases hst : x ∈ walkSetStrict n
    · exact Or.inl hst
    · right
      simp only [walkSetStrict, Set.mem_setOf_eq, not_forall, not_lt] at hst
      rcases hst with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, le_antisymm (hx k) hk⟩
  calc μ (walkSet n)
      ≤ μ (walkSetStrict n ∪ ⋃ k : Fin n, {x | ∑ i : Fin n with i.1 ≤ k.1, x i = 0}) :=
        measure_mono hdiff
    _ ≤ μ (walkSetStrict n) + μ (⋃ k : Fin n, {x | ∑ i : Fin n with i.1 ≤ k.1, x i = 0}) :=
        measure_union_le _ _
    _ ≤ μ (walkSetStrict n) + ∑' k : Fin n, μ {x | ∑ i : Fin n with i.1 ≤ k.1, x i = 0} :=
        add_le_add le_rfl (measure_iUnion_le _)
    _ = μ (walkSetStrict n) := by
        have hzero : ∀ k : Fin n, μ {x | ∑ i : Fin n with i.1 ≤ k.1, x i = 0} = 0 := by
          intro k
          exact pi_muDiff_sum_eq_zero ⟨k, by simp⟩ 0
        simp_rw [hzero]
        simp

lemma walkProb_antitone : Antitone walkProb := by
  intro m n hmn
  let f : (Fin n → ℝ) → (Fin m → ℝ) := fun x i => x (Fin.castLE hmn i)
  have hf_meas : Measurable f := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hf_mp : MeasurePreserving f (Measure.pi fun _ : Fin n => muDiff)
      (Measure.pi fun _ : Fin m => muDiff) := by
    refine ⟨hf_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs)]
    let t : Fin n → Set ℝ := fun j => if h : j.1 < m then s ⟨j.1, h⟩ else Set.univ
    have ht : ∀ j : Fin n, MeasurableSet (t j) := by
      intro j; by_cases h : j.1 < m <;> simp [t, h, hs]
    have hpre : f ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, f, t]
      constructor
      · intro h j
        by_cases hj : j.1 < m
        · simp [hj]; exact h ⟨j.1, hj⟩
        · simp [hj]
      · intro h i
        have := h (Fin.castLE hmn i)
        simpa [i.2] using this
    rw [hpre, Measure.pi_pi]
    have hprod : ∏ j : Fin n, muDiff (t j) = ∏ i : Fin m, muDiff (s i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.1 < m)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < m), muDiff (t j) =
          ∏ i : Fin m, muDiff (s i) := by
        refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _
          refine ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
        · intro j hj
          have hj' : j.1 < m := (Finset.mem_filter.mp hj).2
          simp [t, hj']
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < m), muDiff (t j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hj' : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
        simp [t, hj']
      rw [h1, h2, mul_one]
    exact hprod
  have hsub : walkSet n ⊆ f ⁻¹' walkSet m := by
    intro x hx k
    have hk := hx (Fin.castLE hmn k)
    have hsum : ∑ i : Fin m with i.1 ≤ k.1, f x i =
        ∑ j : Fin n with j.1 ≤ (Fin.castLE hmn k).1, x j := by
      refine Finset.sum_bij (fun i _ => Fin.castLE hmn i) ?_ ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        have hjk : j.1 ≤ k.1 := by simpa using hj
        refine ⟨⟨j.1, lt_of_le_of_lt hjk k.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hjk, rfl⟩
      · intro i _; rfl
    rw [hsum]
    exact hk
  calc walkProb n
      ≤ (Measure.pi fun _ : Fin n => muDiff) (f ⁻¹' walkSet m) := measure_mono hsub
    _ = walkProb m := by
        rw [← Measure.map_apply hf_meas (measurableSet_walkSet m), hf_mp.map_eq]; rfl

def splitEquiv (N : ℕ) (k : Fin (N + 1)) :
    (Fin N → ℝ) ≃ᵐ (Fin k.1 → ℝ) × (Fin (N - k.1) → ℝ) where
  toFun x := (fun r => -x ⟨k.1 - 1 - r.1, by omega⟩, fun r => x ⟨k.1 + r.1, by omega⟩)
  invFun p i := if h : i.1 < k.1 then -p.1 ⟨k.1 - 1 - i.1, by omega⟩ else p.2 ⟨i.1 - k.1, by omega⟩
  left_inv x := by
    ext i
    by_cases h : i.1 < k.1
    · simp only [h, ↓reduceDIte, neg_neg]
      congr 1; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    apply Prod.ext
    · funext r
      dsimp
      have h : k.1 - 1 - r.1 < k.1 := by omega
      simp only [h, ↓reduceDIte, neg_neg]
      exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · funext r
      dsimp
      have h : ¬ k.1 + r.1 < k.1 := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_lambda _ (fun r => (measurable_pi_apply _).neg)
    · exact measurable_pi_lambda _ (fun r => measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun p : (Fin k.1 → ℝ) × (Fin (N - k.1) → ℝ) =>
      if h : i.1 < k.1 then -p.1 ⟨k.1 - 1 - i.1, by omega⟩ else p.2 ⟨i.1 - k.1, by omega⟩)
    by_cases h : i.1 < k.1
    · have heq : (fun p : (Fin k.1 → ℝ) × (Fin (N - k.1) → ℝ) =>
          if h' : i.1 < k.1 then -p.1 ⟨k.1 - 1 - i.1, by omega⟩ else p.2 ⟨i.1 - k.1, by omega⟩) =
          (fun p => -p.1 ⟨k.1 - 1 - i.1, by omega⟩) := by
        funext p; simp [h]
      rw [heq]
      exact ((measurable_pi_apply (⟨k.1 - 1 - i.1, by omega⟩ : Fin k.1)).comp measurable_fst).neg
    · have heq : (fun p : (Fin k.1 → ℝ) × (Fin (N - k.1) → ℝ) =>
          if h' : i.1 < k.1 then -p.1 ⟨k.1 - 1 - i.1, by omega⟩ else p.2 ⟨i.1 - k.1, by omega⟩) =
          (fun p => p.2 ⟨i.1 - k.1, by omega⟩) := by
        funext p; simp [h]
      rw [heq]
      exact (measurable_pi_apply (⟨i.1 - k.1, by omega⟩ : Fin (N - k.1))).comp measurable_snd

lemma measurePreserving_splitEquiv (N : ℕ) (k : Fin (N + 1)) :
    MeasurePreserving (splitEquiv N k)
      (Measure.pi fun _ : Fin N => muDiff)
      ((Measure.pi fun _ : Fin k.1 => muDiff).prod (Measure.pi fun _ : Fin (N - k.1) => muDiff)) := by
  let e := splitEquiv N k
  let μ₁ := Measure.pi fun _ : Fin k.1 => muDiff
  let μ₂ := Measure.pi fun _ : Fin (N - k.1) => muDiff
  have hsymm : Measure.map e.symm (μ₁.prod μ₂) = Measure.pi fun _ : Fin N => muDiff := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    let t₁ : Fin k.1 → Set ℝ := fun r => Neg.neg ⁻¹' s ⟨k.1 - 1 - r.1, by omega⟩
    let t₂ : Fin (N - k.1) → Set ℝ := fun r => s ⟨k.1 + r.1, by omega⟩
    have hpre : e.symm ⁻¹' (Set.univ.pi s) = (Set.univ.pi t₁) ×ˢ (Set.univ.pi t₂) := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        e, splitEquiv, t₁, t₂]
      constructor
      · intro h
        refine ⟨fun r => ?_, fun r => ?_⟩
        · have h1 := h ⟨k.1 - 1 - r.1, by omega⟩
          dsimp at h1
          have hr : k.1 - 1 - r.1 < k.1 := by omega
          simp only [hr, ↓reduceDIte] at h1
          have hidx : (⟨k.1 - 1 - (k.1 - 1 - r.1), by omega⟩ : Fin k.1) = r :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          exact h1
        · have h2 := h ⟨k.1 + r.1, by omega⟩
          dsimp at h2
          have hr : ¬ k.1 + r.1 < k.1 := by omega
          simp only [hr, ↓reduceDIte] at h2
          have hidx : (⟨k.1 + r.1 - k.1, by omega⟩ : Fin (N - k.1)) = r :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h2
          exact h2
      · rintro ⟨h₁, h₂⟩ i
        dsimp
        by_cases hi : i.1 < k.1
        · simp only [hi, ↓reduceDIte]
          have h1 := h₁ ⟨k.1 - 1 - i.1, by omega⟩
          have hidx : (⟨k.1 - 1 - (k.1 - 1 - i.1), by omega⟩ : Fin N) = i :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          exact h1
        · simp only [hi, ↓reduceDIte]
          have h2 := h₂ ⟨i.1 - k.1, by omega⟩
          have hidx : (⟨k.1 + (i.1 - k.1), by omega⟩ : Fin N) = i :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h2
          exact h2
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hneg : ∀ r : Fin k.1, muDiff (t₁ r) = muDiff (s ⟨k.1 - 1 - r.1, by omega⟩) := by
      intro r
      have := Measure.map_apply measurable_neg (hs ⟨k.1 - 1 - r.1, by omega⟩) (μ := muDiff)
      rw [map_neg_muDiff] at this
      exact this.symm
    simp_rw [hneg]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.1 < k.1)]
    congr 1
    · refine Finset.prod_bij (fun r _ => (⟨k.1 - 1 - r.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r₁ _ r₂ _ h
        have hv : k.1 - 1 - r₁.1 = k.1 - 1 - r₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi
        have hik : i.1 < k.1 := (Finset.mem_filter.mp hi).2
        refine ⟨⟨k.1 - 1 - i.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      · intro r _; rfl
    · refine Finset.prod_bij (fun r _ => (⟨k.1 + r.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r₁ _ r₂ _ h
        have hv : k.1 + r₁.1 = k.1 + r₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi
        have hik : ¬ i.1 < k.1 := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.1 - k.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
      · intro r _; rfl
  refine ⟨e.measurable, ?_⟩
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

lemma sparre_andersen_bound (N : ℕ) :
    walkProb N * walkProb N ≤ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let μ := Measure.pi (fun _ : Fin N => muDiff)
  let S : (Fin N → ℝ) → Fin (N + 1) → ℝ :=
    fun x j => ∑ i : Fin N with i.1 < j.1, x i
  let E : Fin (N + 1) → Set (Fin N → ℝ) :=
    fun k => {x | ∀ j : Fin (N + 1), j ≠ k → S x j < S x k}
  have hE_pre : ∀ k : Fin (N + 1),
      E k = (splitEquiv N k) ⁻¹' (walkSetStrict k.1 ×ˢ walkSetStrict (N - k.1)) := by
    intro k
    ext x
    simp only [E, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, walkSetStrict, splitEquiv]
    constructor
    · intro h
      refine ⟨fun r => ?_, fun r => ?_⟩
      · let j : Fin (N + 1) := ⟨k.1 - 1 - r.1, by omega⟩
        have hjk : j ≠ k := by intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega
        have hlt := h j hjk
        have hsum : ∑ i : Fin k.1 with i.1 ≤ r.1, -x ⟨k.1 - 1 - i.1, by omega⟩ = S x j - S x k := by
          rw [Finset.sum_neg_distrib]
          have hsub : S x k - S x j =
              ∑ i : Fin k.1 with i.1 ≤ r.1, x ⟨k.1 - 1 - i.1, by omega⟩ := by
            have hpart : (Finset.univ.filter fun i : Fin N => i.1 < k.1) =
                (Finset.univ.filter fun i : Fin N => i.1 < j.1) ∪
                  (Finset.univ.filter fun i : Fin N => j.1 ≤ i.1 ∧ i.1 < k.1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, j]
              omega
            have hdisj : Disjoint
                (Finset.univ.filter fun i : Fin N => i.1 < j.1)
                (Finset.univ.filter fun i : Fin N => j.1 ≤ i.1 ∧ i.1 < k.1) := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
            have hSk : S x k = S x j + ∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < k.1, x i := by
              simp only [S]
              rw [hpart, Finset.sum_union hdisj]
            rw [hSk, add_sub_cancel_left]
            refine Finset.sum_bij (fun i hi => ⟨k.1 - 1 - i.1, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
            · intro i hi
              have := (Finset.mem_filter.mp hi).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp [j] at this ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg Fin.val heq
              dsimp at hv
              exact Fin.ext (by omega)
            · intro a ha
              have ha' : a.1 ≤ r.1 := (Finset.mem_filter.mp ha).2
              refine ⟨⟨k.1 - 1 - a.1, by omega⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega
              · ext; dsimp; omega
            · intro i hi
              have := (Finset.mem_filter.mp hi).2
              congr 1; ext; dsimp; omega
          linarith
        dsimp only [splitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        rw [hsum]; linarith
      · let j : Fin (N + 1) := ⟨k.1 + r.1 + 1, by omega⟩
        have hjk : j ≠ k := by intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega
        have hlt := h j hjk
        have hsum : ∑ i : Fin (N - k.1) with i.1 ≤ r.1, x ⟨k.1 + i.1, by omega⟩ = S x j - S x k := by
          have hpart : (Finset.univ.filter fun i : Fin N => i.1 < j.1) =
              (Finset.univ.filter fun i : Fin N => i.1 < k.1) ∪
                (Finset.univ.filter fun i : Fin N => k.1 ≤ i.1 ∧ i.1 < j.1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, j]; omega
          have hdisj : Disjoint
              (Finset.univ.filter fun i : Fin N => i.1 < k.1)
              (Finset.univ.filter fun i : Fin N => k.1 ≤ i.1 ∧ i.1 < j.1) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          have hSj : S x j = S x k + ∑ i : Fin N with k.1 ≤ i.1 ∧ i.1 < j.1, x i := by
            simp only [S]
            rw [hpart, Finset.sum_union hdisj]
          rw [hSj, add_sub_cancel_left]
          refine Finset.sum_bij (fun a _ => ⟨k.1 + a.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro a ha
            have ha' : a.1 ≤ r.1 := (Finset.mem_filter.mp ha).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega
          · intro a₁ _ a₂ _ heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            refine ⟨⟨i.1 - k.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp [j] at hi'; omega
            · ext; dsimp; omega
          · intro a _; rfl
        dsimp only [splitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        rw [hsum]; linarith
    · rintro ⟨h1, h2⟩ j hjk
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · let r : Fin k.1 := ⟨k.1 - 1 - j.1, by omega⟩
        have hr := h1 r
        have hpart : (Finset.univ.filter fun i : Fin N => i.1 < k.1) =
            (Finset.univ.filter fun i : Fin N => i.1 < j.1) ∪
              (Finset.univ.filter fun i : Fin N => j.1 ≤ i.1 ∧ i.1 < k.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin N => i.1 < j.1)
            (Finset.univ.filter fun i : Fin N => j.1 ≤ i.1 ∧ i.1 < k.1) := by
          rw [Finset.disjoint_left]
          intro i ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          omega
        have hSk : S x k = S x j + ∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < k.1, x i := by
          simp only [S]; rw [hpart, Finset.sum_union hdisj]
        have hsum : ∑ i : Fin k.1 with i.1 ≤ r.1, -x ⟨k.1 - 1 - i.1, by omega⟩ =
            -(∑ i : Fin N with j.1 ≤ i.1 ∧ i.1 < k.1, x i) := by
          rw [Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_bij (fun a _ => ⟨k.1 - 1 - a.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro a ha
            have ha' : a.1 ≤ r.1 := (Finset.mem_filter.mp ha).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [r] at ha'; omega
          · intro a₁ _ a₂ _ heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            refine ⟨⟨k.1 - 1 - i.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]; omega
            · ext; dsimp; omega
          · intro a _; rfl
        dsimp only [splitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hr
        rw [hsum] at hr
        linarith
      · let r : Fin (N - k.1) := ⟨j.1 - k.1 - 1, by omega⟩
        have hr := h2 r
        have hpart : (Finset.univ.filter fun i : Fin N => i.1 < j.1) =
            (Finset.univ.filter fun i : Fin N => i.1 < k.1) ∪
              (Finset.univ.filter fun i : Fin N => k.1 ≤ i.1 ∧ i.1 < j.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin N => i.1 < k.1)
            (Finset.univ.filter fun i : Fin N => k.1 ≤ i.1 ∧ i.1 < j.1) := by
          rw [Finset.disjoint_left]
          intro i ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          omega
        have hSj : S x j = S x k + ∑ i : Fin N with k.1 ≤ i.1 ∧ i.1 < j.1, x i := by
          simp only [S]; rw [hpart, Finset.sum_union hdisj]
        have hsum : ∑ i : Fin (N - k.1) with i.1 ≤ r.1, x ⟨k.1 + i.1, by omega⟩ =
            ∑ i : Fin N with k.1 ≤ i.1 ∧ i.1 < j.1, x i := by
          refine Finset.sum_bij (fun a _ => ⟨k.1 + a.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro a ha
            have ha' : a.1 ≤ r.1 := (Finset.mem_filter.mp ha).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [r] at ha'; omega
          · intro a₁ _ a₂ _ heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            refine ⟨⟨i.1 - k.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]; omega
            · ext; dsimp; omega
          · intro a _; rfl
        dsimp only [splitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hr
        rw [hsum] at hr
        linarith
  have hE_meas : ∀ k : Fin (N + 1), MeasurableSet (E k) := by
    intro k
    rw [hE_pre k]
    exact ((measurableSet_walkSetStrict k.1).prod (measurableSet_walkSetStrict (N - k.1))).preimage
      (splitEquiv N k).measurable
  have hE_prob : ∀ k : Fin (N + 1), μ (E k) = walkProb k.1 * walkProb (N - k.1) := by
    intro k
    rw [hE_pre k, ← Measure.map_apply (splitEquiv N k).measurable
        ((measurableSet_walkSetStrict k.1).prod (measurableSet_walkSetStrict (N - k.1))),
      (measurePreserving_splitEquiv N k).map_eq, Measure.prod_prod]
    rw [← walkProbStrict_eq_walkProb k.1, ← walkProbStrict_eq_walkProb (N - k.1)]
    rfl
  have hdisj : ∀ k₁ k₂ : Fin (N + 1), k₁ ≠ k₂ → Disjoint (E k₁) (E k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    have hlt1 := h1 k₂ hne.symm
    have hlt2 := h2 k₁ hne
    linarith
  have hsum_le : ∑ k : Fin (N + 1), μ (E k) ≤ 1 := by
    rw [← measure_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj k₁ k₂ hne) (fun k _ => hE_meas k)]
    exact prob_le_one
  have hmono_sum : ((N + 1 : ℕ) : ℝ≥0∞) * (walkProb N * walkProb N) ≤
      ∑ k : Fin (N + 1), walkProb k.1 * walkProb (N - k.1) := by
    calc ((N + 1 : ℕ) : ℝ≥0∞) * (walkProb N * walkProb N)
        = ∑ _k : Fin (N + 1), walkProb N * walkProb N := by simp
      _ ≤ ∑ k : Fin (N + 1), walkProb k.1 * walkProb (N - k.1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul' (walkProb_antitone (by omega)) (walkProb_antitone (by omega))
  have hle1 : ((N + 1 : ℕ) : ℝ≥0∞) * (walkProb N * walkProb N) ≤ 1 := by
    refine hmono_sum.trans ?_
    simpa [hE_prob] using hsum_le
  rw [ENNReal.le_inv_iff_mul_le]
  simpa [mul_comm] using hle1

/-! ### Gamma density for sums of Exp(1) waiting times and Poisson ring-count bound -/

noncomputable def gammaPdf (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then ENNReal.ofReal (t ^ k / (k.factorial : ℝ) * Real.exp (-t)) else 0

lemma measurable_gammaPdf (k : ℕ) : Measurable (gammaPdf k) := by
  refine Measurable.ite (measurableSet_Ici) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp
    (((measurable_id.pow_const k).div_const _).mul (Real.measurable_exp.comp measurable_neg))

lemma expMeasure_eq_withDensity_gammaPdf0 :
    expMeasure 1 = volume.withDensity (gammaPdf 0) := by
  rw [expMeasure, gammaMeasure]
  congr 1
  funext t
  unfold gammaPdf gammaPDF gammaPDFReal
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [ht]

lemma gammaPdf_conv (k : ℕ) (u : ℝ) :
    ∫⁻ x : ℝ, gammaPdf k x * gammaPdf 0 (u - x) ∂volume = gammaPdf (k + 1) u := by
  by_cases hu : 0 ≤ u
  · have hsupp : ∀ x : ℝ, gammaPdf k x * gammaPdf 0 (u - x) =
        (Set.Icc 0 u).indicator (fun x => ENNReal.ofReal (Real.exp (-u) / (k.factorial : ℝ)) *
          ENNReal.ofReal (x ^ k)) x := by
      intro x
      by_cases hx : x ∈ Set.Icc 0 u
      · rcases hx with ⟨hx0, hxu⟩
        have hux : 0 ≤ u - x := sub_nonneg.mpr hxu
        simp only [Set.indicator_of_mem (show x ∈ Set.Icc 0 u from ⟨hx0, hxu⟩),
          gammaPdf, hx0, hux, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-x) * Real.exp (-(u - x)) = Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc x ^ k / (k.factorial : ℝ) * Real.exp (-x) * Real.exp (-(u - x))
            = x ^ k / (k.factorial : ℝ) * (Real.exp (-x) * Real.exp (-(u - x))) := by ring
          _ = x ^ k / (k.factorial : ℝ) * Real.exp (-u) := by rw [hexp]
          _ = Real.exp (-u) / (k.factorial : ℝ) * x ^ k := by ring
      · simp only [Set.indicator_of_notMem hx, gammaPdf]
        by_cases hx0 : 0 ≤ x
        · have hux : ¬ 0 ≤ u - x := by
            intro h; exact hx ⟨hx0, by linarith⟩
          simp [hx0, hux]
        · simp [hx0]
    simp_rw [hsupp]
    have hmpow : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ k)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)
    rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul _ hmpow]
    have hint : ∫⁻ x in Set.Icc 0 u, ENNReal.ofReal (x ^ k) ∂volume =
        ENNReal.ofReal (u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (Continuous.integrableOn_Icc (continuous_pow k))
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => pow_nonneg hx.1 k)]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu,
        integral_pow]
      simp
    rw [hint, ← ENNReal.ofReal_mul (by positivity)]
    simp only [gammaPdf, hu, ↓reduceIte]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  · have hzero : ∀ x : ℝ, gammaPdf k x * gammaPdf 0 (u - x) = 0 := by
      intro x
      by_cases hx0 : 0 ≤ x
      · have hux : ¬ 0 ≤ u - x := by linarith
        simp [gammaPdf, hx0, hux]
      · simp [gammaPdf, hx0]
    simp_rw [hzero]
    simp [gammaPdf, hu]

lemma sum_exp1_law (k : ℕ) :
    Measure.map (fun w : Fin (k + 1) → ℝ => ∑ i : Fin (k + 1), w i)
      (Measure.pi fun _ : Fin (k + 1) => expMeasure 1) =
    volume.withDensity (gammaPdf k) := by
  induction k with
  | zero =>
    have hsum : (fun w : Fin 1 → ℝ => ∑ i : Fin 1, w i) = fun w => w 0 := by
      funext w; simp
    rw [hsum, ← expMeasure_eq_withDensity_gammaPdf0]
    exact (measurePreserving_eval (fun _ : Fin 1 => expMeasure 1) 0).map_eq
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))
    have hmp : MeasurePreserving e
        (Measure.pi fun _ : Fin (k + 2) => expMeasure 1)
        ((expMeasure 1).prod (Measure.pi fun _ : Fin (k + 1) => expMeasure 1)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => expMeasure 1) (Fin.last (k + 1))
    let sumK : (Fin (k + 1) → ℝ) → ℝ := fun w => ∑ i : Fin (k + 1), w i
    have hsumK_meas : Measurable sumK :=
      Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
    let addSwap : ℝ × ℝ → ℝ := fun p => p.2 + p.1
    have haddSwap_meas : Measurable addSwap := measurable_snd.add measurable_fst
    have hcomp : (fun w : Fin (k + 2) → ℝ => ∑ i : Fin (k + 2), w i) =
        addSwap ∘ (Prod.map id sumK) ∘ e := by
      funext w
      change ∑ i : Fin (k + 2), w i = sumK (e w).2 + (e w).1
      rw [Fin.sum_univ_castSucc]
      have he1 : (e w).1 = w (Fin.last (k + 1)) := by
        simp [e, MeasurableEquiv.piFinSuccAbove_apply]
      have he2 : (e w).2 = fun i : Fin (k + 1) => w i.castSucc := by
        funext i
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
      rw [he1, he2]
    have hmap_prod :
        Measure.map (Prod.map id sumK)
          ((expMeasure 1).prod (Measure.pi fun _ : Fin (k + 1) => expMeasure 1)) =
        (volume.withDensity (gammaPdf 0)).prod (volume.withDensity (gammaPdf k)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hsumK_meas, Measure.map_id, ih,
        expMeasure_eq_withDensity_gammaPdf0]
    rw [hcomp,
      ← Measure.map_map haddSwap_meas ((measurable_id.prodMap hsumK_meas).comp e.measurable),
      ← Measure.map_map (measurable_id.prodMap hsumK_meas) e.measurable,
      hmp.map_eq, hmap_prod]
    ext s hs
    rw [Measure.map_apply haddSwap_meas hs,
      withDensity_apply _ hs,
      Measure.prod_apply_symm (haddSwap_meas hs)]
    have : SigmaFinite (volume.withDensity (gammaPdf 0)) := by
      rw [← expMeasure_eq_withDensity_gammaPdf0]; infer_instance
    have : SigmaFinite (volume.withDensity (gammaPdf k)) := by
      rw [← ih]
      have : IsProbabilityMeasure (Measure.map sumK (Measure.pi fun _ : Fin (k + 1) => expMeasure 1)) :=
        Measure.isProbabilityMeasure_map hsumK_meas.aemeasurable
      infer_instance
    have hstep1 : ∀ x : ℝ,
        (volume.withDensity (gammaPdf 0)) ((fun y => (y, x)) ⁻¹' (addSwap ⁻¹' s)) =
        ∫⁻ u : ℝ, s.indicator 1 u * gammaPdf 0 (u - x) ∂volume := by
      intro x
      have hpre : (fun y : ℝ => (y, x)) ⁻¹' (addSwap ⁻¹' s) =
          (fun y : ℝ => x + y) ⁻¹' s := rfl
      have hmeas_add : Measurable (fun y : ℝ => x + y) := measurable_const.add measurable_id
      rw [hpre, withDensity_apply _ (hs.preimage hmeas_add),
        ← lintegral_indicator (hs.preimage hmeas_add)]
      have hind : ∀ y : ℝ,
          ((fun y => x + y) ⁻¹' s).indicator (gammaPdf 0) y =
          s.indicator 1 (x + y) * gammaPdf 0 y := by
        intro y
        by_cases hy : x + y ∈ s
        · simp [hy]
        · simp [hy]
      simp_rw [hind]
      have htrans := lintegral_add_left_eq_self (μ := volume)
        (fun u : ℝ => s.indicator 1 u * gammaPdf 0 (u - x)) x
      simpa [add_sub_cancel_left] using htrans
    simp_rw [hstep1]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPdf k)]
    · have hmeas2 : AEMeasurable
          (Function.uncurry fun (x u : ℝ) => s.indicator 1 u * (gammaPdf k x * gammaPdf 0 (u - x)))
          (volume.prod volume) := by
        refine Measurable.aemeasurable ?_
        have h1 : Measurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ → ℝ≥0∞) p.2) :=
          (measurable_const.indicator hs).comp measurable_snd
        have h2 : Measurable (fun p : ℝ × ℝ => gammaPdf k p.1) :=
          (measurable_gammaPdf k).comp measurable_fst
        have h3 : Measurable (fun p : ℝ × ℝ => gammaPdf 0 (p.2 - p.1)) :=
          (measurable_gammaPdf 0).comp (measurable_snd.sub measurable_fst)
        exact h1.mul (h2.mul h3)
      have hmul : ∀ x : ℝ,
          gammaPdf k x * ∫⁻ u : ℝ, s.indicator 1 u * gammaPdf 0 (u - x) ∂volume =
          ∫⁻ u : ℝ, s.indicator 1 u * (gammaPdf k x * gammaPdf 0 (u - x)) ∂volume := by
        intro x
        have hmeas_u : Measurable (fun u : ℝ => s.indicator (1 : ℝ → ℝ≥0∞) u * gammaPdf 0 (u - x)) :=
          (measurable_const.indicator hs).mul ((measurable_gammaPdf 0).comp (measurable_id.sub_const x))
        rw [← lintegral_const_mul _ hmeas_u]
        congr 1; funext u; ring
      have hmul' : ∀ x : ℝ,
          (gammaPdf k * fun x => ∫⁻ u : ℝ, s.indicator 1 u * gammaPdf 0 (u - x) ∂volume) x =
          ∫⁻ u : ℝ, s.indicator 1 u * (gammaPdf k x * gammaPdf 0 (u - x)) ∂volume := hmul
      simp_rw [hmul']
      rw [lintegral_lintegral_swap hmeas2]
      have hinner : ∀ u : ℝ,
          ∫⁻ x : ℝ, s.indicator 1 u * (gammaPdf k x * gammaPdf 0 (u - x)) ∂volume =
          s.indicator (gammaPdf (k + 1)) u := by
        intro u
        have hmeas_x : Measurable (fun x : ℝ => gammaPdf k x * gammaPdf 0 (u - x)) :=
          (measurable_gammaPdf k).mul ((measurable_gammaPdf 0).comp (measurable_const.sub measurable_id))
        rw [lintegral_const_mul _ hmeas_x, gammaPdf_conv k u]
        by_cases hu : u ∈ s
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; exact one_mul _
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]; exact zero_mul _
      simp_rw [hinner]
      rw [lintegral_indicator hs]
    · exact Measurable.lintegral_prod_right'
        (((measurable_const.indicator hs).comp measurable_snd).mul
          ((measurable_gammaPdf 0).comp (measurable_snd.sub measurable_fst)))

lemma tsum_gammaPdf (t : ℝ) (ht : 0 ≤ t) : ∑' k : ℕ, gammaPdf k t = 1 := by
  have hterm : ∀ k : ℕ, gammaPdf k t = ENNReal.ofReal (t ^ k / (k.factorial : ℝ) * Real.exp (-t)) := by
    intro k; simp [gammaPdf, ht]
  simp_rw [hterm]
  have hsum_real : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) * Real.exp (-t)) 1 := by
    have h1 : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t)
    have h2 := h1.mul_right (Real.exp (-t))
    simpa [← Real.exp_add] using h2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real.summable,
    hsum_real.tsum_eq, ENNReal.ofReal_one]

lemma encard_coe_eq_tsum_indicator (S : Set ℕ) :
    ((S.encard : ℕ∞) : ℝ≥0∞) = ∑' k : ℕ, S.indicator (1 : ℕ → ℝ≥0∞) k := by
  by_cases hfin : S.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    have htsum : ∑' k : ℕ, S.indicator (1 : ℕ → ℝ≥0∞) k =
        ∑ k ∈ hfin.toFinset, S.indicator (1 : ℕ → ℝ≥0∞) k := by
      refine tsum_eq_sum fun k hk => ?_
      have hk' : k ∉ S := fun h => hk (hfin.mem_toFinset.mpr h)
      simp [hk']
    rw [htsum]
    have hsum : ∑ k ∈ hfin.toFinset, S.indicator (1 : ℕ → ℝ≥0∞) k = (hfin.toFinset.card : ℝ≥0∞) := by
      have h1 : ∀ k ∈ hfin.toFinset, S.indicator (1 : ℕ → ℝ≥0∞) k = 1 := by
        intro k hk; simp [hfin.mem_toFinset.mp hk]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    simp
  · have hinf : S.Infinite := hfin
    rw [hinf.encard_eq, ENat.toENNReal_top]
    symm
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
    obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq n
    have hle1 : (n : ℝ≥0∞) ≤ ∑' k : ℕ, S.indicator (1 : ℕ → ℝ≥0∞) k := by
      calc (n : ℝ≥0∞)
          = (F.card : ℝ≥0∞) := by rw [hFcard]
        _ = ∑ k ∈ F, S.indicator (1 : ℕ → ℝ≥0∞) k := by
            have h1 : ∀ k ∈ F, S.indicator (1 : ℕ → ℝ≥0∞) k = 1 := by
              intro k hk; simp [hFS hk]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑' k : ℕ, S.indicator (1 : ℕ → ℝ≥0∞) k := ENNReal.sum_le_tsum F
    have hc_le : c ≤ (n : ℝ≥0∞) := by
      have hne : c ≠ ⊤ := ne_top_of_lt hc
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_le_ofReal (le_of_lt hn)).trans (by simp)
    exact hc_le.trans hle1

lemma lintegral_ringCount_in_set {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t) :
    ∫⁻ w : ℕ → ℝ,
      (({k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}.encard : ℕ∞) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1) = volume I := by
  let π := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  have hencard : ∀ w : ℕ → ℝ,
      (({k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}.encard : ℕ∞) : ℝ≥0∞) =
      ∑' k : ℕ, ({w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}).indicator (fun _ => (1 : ℝ≥0∞)) w := by
    intro w
    rw [encard_coe_eq_tsum_indicator]
    refine tsum_congr fun k => ?_
    by_cases hk : ∑ j ∈ Finset.range (k + 1), w j ∈ I
    · rw [Set.indicator_of_mem (show k ∈ {k | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk),
        Set.indicator_of_mem (show w ∈ {w | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk)]
      rfl
    · rw [Set.indicator_of_notMem (show k ∉ {k | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk),
        Set.indicator_of_notMem (show w ∉ {w | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk)]
  simp_rw [hencard]
  have hmeas_k : ∀ k : ℕ, MeasurableSet {w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I} := by
    intro k
    exact hI_meas.preimage (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j))
  rw [lintegral_tsum (fun k => (measurable_const.indicator (hmeas_k k)).aemeasurable)]
  have hprob_k : ∀ k : ℕ,
      ∫⁻ w, ({w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}).indicator (fun _ => (1 : ℝ≥0∞)) w ∂π =
      ∫⁻ t in I, gammaPdf k t ∂volume := by
    intro k
    rw [lintegral_indicator (hmeas_k k), setLIntegral_one]
    let res : (ℕ → ℝ) → (Fin (k + 1) → ℝ) := fun w i => w i.1
    have hres_meas : Measurable res := measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
    have hres_map : Measure.map res π = Measure.pi (fun _ : Fin (k + 1) => expMeasure 1) := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hres_meas (MeasurableSet.univ_pi hs)]
      let t : ℕ → Set ℝ := fun j => if h : j < k + 1 then s ⟨j, h⟩ else Set.univ
      have ht : ∀ j ∈ Finset.range (k + 1), MeasurableSet (t j) := by
        intro j hj
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        simp only [t, hlt, ↓reduceDIte]
        exact hs _
      have hpre : res ⁻¹' (Set.univ.pi s) = (Finset.range (k + 1) : Set ℕ).pi t := by
        ext w
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Finset.mem_coe, Finset.mem_range, res, t]
        constructor
        · intro h j hj; simp only [hj, ↓reduceDIte]; exact h ⟨j, hj⟩
        · intro h i; have := h i.1 i.2; simpa [i.2] using this
      rw [hpre, Measure.infinitePi_pi _ ht]
      refine Finset.prod_bij (fun j hj => (⟨j, Finset.mem_range.mp hj⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
      · intro i _; exact ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
      · intro j hj
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        simp only [t, hlt, ↓reduceDIte]
    have hsum_eq : ∀ w : ℕ → ℝ, ∑ j ∈ Finset.range (k + 1), w j = ∑ i : Fin (k + 1), res w i := by
      intro w; rw [Fin.sum_univ_eq_sum_range (fun j => w j) (k + 1)]
    have hpre_I : {w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I} =
        ((fun v : Fin (k + 1) → ℝ => ∑ i, v i) ∘ res) ⁻¹' I := by
      ext w
      change ∑ j ∈ Finset.range (k + 1), w j ∈ I ↔ ∑ i : Fin (k + 1), res w i ∈ I
      rw [hsum_eq]
    have hsum_meas : Measurable (fun v : Fin (k + 1) → ℝ => ∑ i : Fin (k + 1), v i) :=
      Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
    rw [hpre_I, ← Measure.map_apply (hsum_meas.comp hres_meas) hI_meas,
      ← Measure.map_map hsum_meas hres_meas, hres_map, sum_exp1_law k, withDensity_apply _ hI_meas]
  change (∑' k : ℕ, ∫⁻ w, ({w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}).indicator
      (fun _ => (1 : ℝ≥0∞)) w ∂π) = volume I
  simp_rw [hprob_k]
  have htsum_int := lintegral_tsum (μ := volume.restrict I) (fun k => (measurable_gammaPdf k).aemeasurable)
  rw [← htsum_int]
  have h1 : ∫⁻ t in I, (∑' k : ℕ, gammaPdf k t) ∂volume = ∫⁻ _t in I, (1 : ℝ≥0∞) ∂volume := by
    refine setLIntegral_congr_fun hI_meas (fun t ht => ?_)
    exact tsum_gammaPdf t (hI_nonneg t ht)
  rw [h1, setLIntegral_one]

/-! ### Unified interval walk probability bound via Tonelli -/

def ringSet (input : Sample) (z : Site) (fwd : Bool) (u : ℝ) : Set ℕ :=
  {k : ℕ | if fwd then ringTime input z fwd (k + 1) ≤ u else ringTime input z fwd (k + 1) < u}

noncomputable def siteIndex (input : Sample) (z : Site) (t : ℝ) : ℤ :=
  if 0 ≤ t then (ringCount input z true t : ℤ) else -(ringCount input z false (-t) : ℤ)

lemma weights_eq_siteIndex (input : Sample) (t : ℝ) (z : Site) :
    weights input t z = input (z, Sum.inl (siteIndex input z t)) := rfl

lemma ringCount_eq_ncard (input : Sample) (z : Site) (fwd : Bool) (u : ℝ) :
    ringCount input z fwd u = (ringSet input z fwd u).ncard := rfl

lemma ringSet_finite_ae (z : Site) (fwd : Bool) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᵐ input ∂law, (ringSet input z fwd B).Finite := by
  let proj : Sample → (ℕ → ℝ) := fun input j => input (z, Sum.inr (fwd, j))
  have hproj_meas : Measurable proj := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have hproj_map : Measure.map proj law = Measure.infinitePi (fun _ : ℕ => expMeasure 1) := by
    refine Measure.eq_infinitePi (fun _ : ℕ => expMeasure 1) fun s t ht => ?_
    rw [Measure.map_apply hproj_meas (MeasurableSet.pi s.countable_toSet (fun j _ => ht j))]
    let s' : Finset Idx := s.image (fun j => (z, Sum.inr (fwd, j)))
    let t' : Idx → Set ℝ := fun idx =>
      match idx.2 with
      | Sum.inr (_, j) => t j
      | Sum.inl _ => Set.univ
    have ht' : ∀ idx ∈ s', MeasurableSet (t' idx) := by
      intro idx hidx
      rcases Finset.mem_image.mp hidx with ⟨j, _, rfl⟩
      exact ht j
    have hpre : proj ⁻¹' ((s : Set ℕ).pi t) = (s' : Set Idx).pi t' := by
      ext input
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, proj]
      constructor
      · rintro h _ ⟨j, hj, rfl⟩; exact h j hj
      · intro h j hj; exact h _ ⟨j, hj, rfl⟩
    rw [hpre, law, Measure.infinitePi_pi _ ht']
    symm
    refine Finset.prod_bij (fun j _ => (z, Sum.inr (fwd, j))) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    · intro j₁ _ j₂ _ h; injection h with _ h2; injection h2 with h3; injection h3
    · intro idx hidx; rcases Finset.mem_image.mp hidx with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · intro j _; rfl
  let I : Set ℝ := if fwd then Set.Icc 0 B else Set.Ico 0 B
  have hI_meas : MeasurableSet I := by cases fwd <;> simp [I, measurableSet_Icc, measurableSet_Ico]
  have hI_nonneg : ∀ x ∈ I, 0 ≤ x := by cases fwd <;> intro x hx <;> exact hx.1
  have hvol_lt : volume I < ⊤ := by
    cases fwd
    · simp only [I, Bool.false_eq_true, ↓reduceIte, Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    · simp only [I, ↓reduceIte, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  -- Actually ringTime might be negative if w j < 0, which has prob 0 under expMeasure 1
  have hpos_ae : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1), ∀ j : ℕ, 0 ≤ w j := by
    rw [ae_all_iff]
    intro j
    have h0 : (Measure.infinitePi fun _ : ℕ => expMeasure 1) {w : ℕ → ℝ | ¬ 0 ≤ w j} = 0 := by
      have hpre : {w : ℕ → ℝ | ¬ 0 ≤ w j} = (fun w : ℕ → ℝ => w j) ⁻¹' Set.Iio 0 := by
        ext w; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iio,
        Measure.infinitePi_map_eval, expMeasure_eq_withDensity_gammaPdf0,
        withDensity_apply _ measurableSet_Iio]
      have hzero : ∀ x ∈ Set.Iio (0 : ℝ), gammaPdf 0 x = 0 := by
        intro x hx
        have hnx : ¬ 0 ≤ x := not_le.mpr (Set.mem_Iio.mp hx)
        simp [gammaPdf, hnx]
      rw [setLIntegral_congr_fun measurableSet_Iio hzero, lintegral_zero]
    exact h0
  have hlt_top : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
      (({k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}.encard : ℕ∞) : ℝ≥0∞) < ⊤ := by
    refine ae_lt_top ?_ ?_
    · have heq : (fun w : ℕ → ℝ => (({k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}.encard : ℕ∞) : ℝ≥0∞)) =
          fun w => ∑' k : ℕ, ({w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}).indicator (fun _ => (1 : ℝ≥0∞)) w := by
        funext w
        rw [encard_coe_eq_tsum_indicator]
        refine tsum_congr fun k => ?_
        by_cases hk : ∑ j ∈ Finset.range (k + 1), w j ∈ I
        · rw [Set.indicator_of_mem (show k ∈ {k | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk),
            Set.indicator_of_mem (show w ∈ {w | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk)]
          rfl
        · rw [Set.indicator_of_notMem (show k ∉ {k | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk),
            Set.indicator_of_notMem (show w ∉ {w | ∑ j ∈ Finset.range (k + 1), w j ∈ I} from hk)]
      rw [heq]
      exact Measurable.ennreal_tsum fun k =>
        measurable_const.indicator (hI_meas.preimage (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))
    · rw [lintegral_ringCount_in_set hI_meas hI_nonneg]
      exact ne_of_lt hvol_lt
  have hae_w : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
      {k : ℕ | if fwd then ∑ j ∈ Finset.range (k + 1), w j ≤ B else ∑ j ∈ Finset.range (k + 1), w j < B}.Finite := by
    filter_upwards [hpos_ae, hlt_top] with w hwpos hwfin
    have hsub : {k : ℕ | if fwd then ∑ j ∈ Finset.range (k + 1), w j ≤ B else ∑ j ∈ Finset.range (k + 1), w j < B} ⊆
        {k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I} := by
      intro k hk
      have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), w j := Finset.sum_nonneg (fun j _ => hwpos j)
      cases fwd <;> simp [I] at hk ⊢ <;> exact ⟨hnn, hk⟩
    have hfinI : {k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I}.Finite := by
      rw [← Set.encard_lt_top_iff]
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENat.toENNReal_top] at hwfin
      exact lt_irrefl ⊤ hwfin
    exact hfinI.subset hsub
  have hmp : MeasurePreserving proj law (Measure.infinitePi fun _ : ℕ => expMeasure 1) :=
    ⟨hproj_meas, hproj_map⟩
  exact hmp.quasiMeasurePreserving.ae hae_w

lemma ringSet_nonneg_ae (z : Site) (fwd : Bool) :
    ∀ᵐ input ∂law, ∀ j : ℕ, 0 ≤ input (z, Sum.inr (fwd, j)) := by
  rw [ae_all_iff]
  intro j
  have hpre : {input : Sample | ¬ 0 ≤ input (z, Sum.inr (fwd, j))} =
      (fun input : Sample => input (z, Sum.inr (fwd, j))) ⁻¹' Set.Iio 0 := by
    ext input; simp
  have h0 : law {input : Sample | ¬ 0 ≤ input (z, Sum.inr (fwd, j))} = 0 := by
    rw [hpre, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iio,
      law, Measure.infinitePi_map_eval, expMeasure_eq_withDensity_gammaPdf0,
      withDensity_apply _ measurableSet_Iio]
    have hzero : ∀ x ∈ Set.Iio (0 : ℝ), gammaPdf 0 x = 0 := by
      intro x hx
      have hnx : ¬ 0 ≤ x := not_le.mpr (Set.mem_Iio.mp hx)
      simp [gammaPdf, hnx]
    rw [setLIntegral_congr_fun measurableSet_Iio hzero, lintegral_zero]
  exact h0

lemma exists_rat_same_siteIndex {N : ℕ} (sites : Fin (2 * N) → Site)
    {a b : ℝ} (hab : a < b) (hsign : 0 ≤ a ∨ b ≤ 0)
    (input : Sample)
    (hfin : ∀ i : Fin (2 * N),
      (ringSet input (sites i) (decide (0 ≤ a)) (if 0 ≤ a then b else -a)).Finite)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico a b) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ico a b ∧ ∀ i : Fin (2 * N),
      siteIndex input (sites i) (q : ℝ) = siteIndex input (sites i) t₀ := by
  by_cases ha : 0 ≤ a
  · have hstep : ∀ i : Fin (2 * N), ∃ ε : ℝ, 0 < ε ∧
        ∀ t ∈ Set.Ico t₀ (t₀ + ε),
          ringSet input (sites i) true t = ringSet input (sites i) true t₀ := by
      intro i
      have hfi : (ringSet input (sites i) true b).Finite := by simpa [ha] using hfin i
      let M : Finset ℕ := (hfi.subset (fun k (hk : k ∈ ringSet input (sites i) true b ∧
          t₀ < ringTime input (sites i) true (k + 1)) => hk.1)).toFinset
      by_cases hM : M.Nonempty
      · let fT : ℕ → ℝ := fun k => ringTime input (sites i) true (k + 1)
        let Tmin : ℝ := (M.image fT).min' (hM.image fT)
        have hTmin_gt : t₀ < Tmin := by
          obtain ⟨k, hkM, hkEq⟩ := Finset.mem_image.mp (Finset.min'_mem (M.image fT) (hM.image fT))
          change t₀ < (M.image fT).min' (hM.image fT)
          rw [← hkEq]
          exact ((Set.Finite.mem_toFinset _).mp hkM).2
        refine ⟨min (b - t₀) (Tmin - t₀), lt_min (sub_pos.mpr ht₀.2) (sub_pos.mpr hTmin_gt), ?_⟩
        intro t ht
        ext k
        simp only [ringSet, ↓reduceIte, Set.mem_ofPred_eq]
        constructor
        · intro hle
          by_contra hgt
          push Not at hgt
          have hleb : ringTime input (sites i) true (k + 1) ≤ b :=
            hle.trans (le_of_lt (lt_of_lt_of_le ht.2 (by linarith [min_le_left (b - t₀) (Tmin - t₀)])))
          have hkM : k ∈ M := (Set.Finite.mem_toFinset _).mpr ⟨hleb, hgt⟩
          have hmin : Tmin ≤ fT k :=
            Finset.min'_le (M.image fT) (fT k) (Finset.mem_image.mpr ⟨k, hkM, rfl⟩)
          have hlt_Tmin : t < Tmin := lt_of_lt_of_le ht.2 (by linarith [min_le_right (b - t₀) (Tmin - t₀)])
          dsimp only [fT] at hmin
          linarith
        · intro hle; exact hle.trans ht.1
      · refine ⟨b - t₀, sub_pos.mpr ht₀.2, ?_⟩
        intro t ht
        ext k
        simp only [ringSet, ↓reduceIte, Set.mem_ofPred_eq]
        constructor
        · intro hle
          by_contra hgt
          push_neg at hgt
          have hleb : ringTime input (sites i) true (k + 1) ≤ b :=
            hle.trans (le_of_lt (by linarith [ht.2]))
          exact hM ⟨k, (Set.Finite.mem_toFinset _).mpr ⟨hleb, hgt⟩⟩
        · intro hle; exact hle.trans ht.1
    choose ε hεpos hεeq using hstep
    let δ : ℝ := if h : 0 < 2 * N then
      min (b - t₀) (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) ε)
      else b - t₀
    have hδpos : 0 < δ := by
      by_cases h : 0 < 2 * N
      · simp only [δ, h, ↓reduceDIte]
        refine lt_min (sub_pos.mpr ht₀.2) ?_
        rw [Finset.lt_inf'_iff]
        intro i _; exact hεpos i
      · simp only [δ, h, ↓reduceDIte]; exact sub_pos.mpr ht₀.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t₀ hδpos)
    have hq_mem : (q : ℝ) ∈ Set.Ico a b := by
      refine ⟨ht₀.1.trans (le_of_lt hq1), ?_⟩
      have hδb : δ ≤ b - t₀ := by
        by_cases h : 0 < 2 * N
        · simp only [δ, h, ↓reduceDIte]; exact min_le_left _ _
        · simp only [δ, h, ↓reduceDIte]; exact le_rfl
      linarith
    refine ⟨q, hq_mem, fun i => ?_⟩
    have hNpos : 0 < 2 * N := lt_of_le_of_lt (Nat.zero_le _) i.2
    have hδi : δ ≤ ε i := by
      simp only [δ, hNpos, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hq_eq := hεeq i (q : ℝ) ⟨le_of_lt hq1, lt_of_lt_of_le hq2 (by linarith)⟩
    have ht0_nn : 0 ≤ t₀ := ha.trans ht₀.1
    have hq_nn : 0 ≤ (q : ℝ) := ha.trans hq_mem.1
    simp only [siteIndex, ht0_nn, hq_nn, ↓reduceIte, ringCount_eq_ncard, hq_eq]
  · have hb : b ≤ 0 := hsign.resolve_left ha
    have hstep : ∀ i : Fin (2 * N), ∃ ε : ℝ, 0 < ε ∧
        ∀ t ∈ Set.Ico t₀ (t₀ + ε),
          ringSet input (sites i) false (-t) = ringSet input (sites i) false (-t₀) := by
      intro i
      have hfi : (ringSet input (sites i) false (-a)).Finite := by simpa [ha] using hfin i
      let M : Finset ℕ := (hfi.subset (fun k (hk : k ∈ ringSet input (sites i) false (-t₀)) =>
        lt_of_lt_of_le hk (neg_le_neg ht₀.1))).toFinset
      by_cases hM : M.Nonempty
      · let fT : ℕ → ℝ := fun k => ringTime input (sites i) false (k + 1)
        let Tmax : ℝ := (M.image fT).max' (hM.image fT)
        have hTmax_lt : Tmax < -t₀ := by
          obtain ⟨k, hkM, hkEq⟩ := Finset.mem_image.mp (Finset.max'_mem (M.image fT) (hM.image fT))
          change (M.image fT).max' (hM.image fT) < -t₀
          rw [← hkEq]
          change k ∈ ringSet input (sites i) false (-t₀)
          exact (Set.Finite.mem_toFinset _).mp hkM
        refine ⟨min (b - t₀) (-t₀ - Tmax), lt_min (sub_pos.mpr ht₀.2) (sub_pos.mpr hTmax_lt), ?_⟩
        intro t ht
        ext k
        simp only [ringSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
        constructor
        · intro hlt; exact lt_of_lt_of_le hlt (neg_le_neg ht.1)
        · intro hlt
          have hkM : k ∈ M := (Set.Finite.mem_toFinset _).mpr hlt
          have hle_max : fT k ≤ Tmax :=
            Finset.le_max' (M.image fT) (fT k) (Finset.mem_image.mpr ⟨k, hkM, rfl⟩)
          have ht_lt : t < -Tmax := by
            have := ht.2
            have := min_le_right (b - t₀) (-t₀ - Tmax)
            linarith
          dsimp only [fT] at hle_max
          linarith
      · refine ⟨b - t₀, sub_pos.mpr ht₀.2, ?_⟩
        intro t ht
        ext k
        simp only [ringSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
        constructor
        · intro hlt; exact lt_of_lt_of_le hlt (neg_le_neg ht.1)
        · intro hlt; exact absurd ⟨k, (Set.Finite.mem_toFinset _).mpr hlt⟩ hM
    choose ε hεpos hεeq using hstep
    let δ : ℝ := if h : 0 < 2 * N then
      min (b - t₀) (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) ε)
      else b - t₀
    have hδpos : 0 < δ := by
      by_cases h : 0 < 2 * N
      · simp only [δ, h, ↓reduceDIte]
        refine lt_min (sub_pos.mpr ht₀.2) ?_
        rw [Finset.lt_inf'_iff]
        intro i _; exact hεpos i
      · simp only [δ, h, ↓reduceDIte]; exact sub_pos.mpr ht₀.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t₀ hδpos)
    have hq_mem : (q : ℝ) ∈ Set.Ico a b := by
      refine ⟨ht₀.1.trans (le_of_lt hq1), ?_⟩
      have hδb : δ ≤ b - t₀ := by
        by_cases h : 0 < 2 * N
        · simp only [δ, h, ↓reduceDIte]; exact min_le_left _ _
        · simp only [δ, h, ↓reduceDIte]; exact le_rfl
      linarith
    refine ⟨q, hq_mem, fun i => ?_⟩
    have hNpos : 0 < 2 * N := lt_of_le_of_lt (Nat.zero_le _) i.2
    have hδi : δ ≤ ε i := by
      simp only [δ, hNpos, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hq_eq := hεeq i (q : ℝ) ⟨le_of_lt hq1, lt_of_lt_of_le hq2 (by linarith)⟩
    have ht0_neg : ¬ 0 ≤ t₀ := not_le.mpr (lt_of_lt_of_le ht₀.2 hb)
    have hq_neg : ¬ 0 ≤ (q : ℝ) := not_le.mpr (lt_of_lt_of_le hq_mem.2 hb)
    simp only [siteIndex, ht0_neg, hq_neg, ↓reduceIte, ringCount_eq_ncard, hq_eq]

lemma card_monotone_image_le {k : ℕ} {I : Set ℝ} {v : ℝ → Fin k → ℕ} {lo hi : Fin k → ℕ}
    (hmono : (∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ i, v s i ≤ v t i) ∨
             (∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ i, v t i ≤ v s i))
    (hlo : ∀ t ∈ I, ∀ i, lo i ≤ v t i)
    (hhi : ∀ t ∈ I, ∀ i, v t i ≤ hi i) :
    ((v '' I).encard : ℝ≥0∞) ≤ 1 + ∑ i : Fin k, ((hi i - lo i : ℕ) : ℝ≥0∞) := by
  let S : (Fin k → ℕ) → ℕ := fun u => ∑ i : Fin k, (u i - lo i)
  have hinj : Set.InjOn S (v '' I) := by
    rintro u₁ ⟨t₁, ht₁, rfl⟩ u₂ ⟨t₂, ht₂, rfl⟩ hS
    have hcomp : (∀ i, v t₁ i ≤ v t₂ i) ∨ (∀ i, v t₂ i ≤ v t₁ i) := by
      rcases le_total t₁ t₂ with h12 | h21
      · rcases hmono with hm | hm
        · exact Or.inl (hm t₁ ht₁ t₂ ht₂ h12)
        · exact Or.inr (hm t₁ ht₁ t₂ ht₂ h12)
      · rcases hmono with hm | hm
        · exact Or.inr (hm t₂ ht₂ t₁ ht₁ h21)
        · exact Or.inl (hm t₂ ht₂ t₁ ht₁ h21)
    funext i
    rcases hcomp with hle | hle
    · have hsub_le : ∀ j : Fin k, v t₁ j - lo j ≤ v t₂ j - lo j := fun j => Nat.sub_le_sub_right (hle j) _
      have heq_sub : v t₁ i - lo i = v t₂ i - lo i := by
        by_contra hne
        have hlt : v t₁ i - lo i < v t₂ i - lo i := lt_of_le_of_ne (hsub_le i) hne
        have hsum_lt : S (v t₁) < S (v t₂) :=
          Finset.sum_lt_sum (fun j _ => hsub_le j) ⟨i, Finset.mem_univ i, hlt⟩
        exact ne_of_lt hsum_lt hS
      have h1 := hlo t₁ ht₁ i
      have h2 := hlo t₂ ht₂ i
      omega
    · have hsub_le : ∀ j : Fin k, v t₂ j - lo j ≤ v t₁ j - lo j := fun j => Nat.sub_le_sub_right (hle j) _
      have heq_sub : v t₂ i - lo i = v t₁ i - lo i := by
        by_contra hne
        have hlt : v t₂ i - lo i < v t₁ i - lo i := lt_of_le_of_ne (hsub_le i) hne
        have hsum_lt : S (v t₂) < S (v t₁) :=
          Finset.sum_lt_sum (fun j _ => hsub_le j) ⟨i, Finset.mem_univ i, hlt⟩
        exact ne_of_lt hsum_lt hS.symm
      have h1 := hlo t₁ ht₁ i
      have h2 := hlo t₂ ht₂ i
      omega
  let M : ℕ := ∑ i : Fin k, (hi i - lo i)
  have hsub : S '' (v '' I) ⊆ (Finset.range (1 + M) : Set ℕ) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    have hle : S (v t) ≤ M :=
      Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right (hhi t ht i) _
    omega
  have hcard : (v '' I).encard ≤ (1 + M : ℕ) := by
    calc (v '' I).encard
        = (S '' (v '' I)).encard := (hinj.encard_image).symm
      _ ≤ ((Finset.range (1 + M) : Set ℕ)).encard := Set.encard_le_encard hsub
      _ = (1 + M : ℕ) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  have hcoe : ((v '' I).encard : ℝ≥0∞) ≤ ((1 + M : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hcard
  refine hcoe.trans ?_
  simp [M]

def walkCond (N : ℕ) (sites : Fin (2 * N) → Site) (w : Site → ℝ) : Prop :=
  ∀ k : Fin N,
    ∑ m : Fin N with m.1 ≤ k.1,
      (w (sites ⟨2 * m.1, by omega⟩) - w (sites ⟨2 * m.1 + 1, by omega⟩)) ≤ 0

def goodSiteClocks (N : ℕ) (sites : Fin (2 * N) → Site) (a b : ℝ) (input : Sample) : Prop :=
  ∀ i : Fin (2 * N),
    (ringSet input (sites i) (decide (0 ≤ a)) (if 0 ≤ a then b else -a)).Finite

def intervalEvent (N : ℕ) (sites : Fin (2 * N) → Site) (a b : ℝ) (input : Sample) : Prop :=
  goodSiteClocks N sites a b input ∧
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ico a b ∧ walkCond N sites (weights input (q : ℝ))

lemma measurableSet_ringSet_finite (z : Site) (fwd : Bool) (u : ℝ) :
    MeasurableSet {input : Sample | (ringSet input z fwd u).Finite} := by
  have heq : {input : Sample | (ringSet input z fwd u).Finite} =
      ⋃ M : ℕ, ⋂ k : ℕ, ⋂ (_ : M ≤ k), {input : Sample | k ∉ ringSet input z fwd u} := by
    ext input
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hfin
      by_cases hne : hfin.toFinset.Nonempty
      · refine ⟨hfin.toFinset.max' hne + 1, fun k hk hmem => ?_⟩
        have := Finset.le_max' hfin.toFinset k (hfin.mem_toFinset.mpr hmem)
        omega
      · refine ⟨0, fun k _ hmem => hne ⟨k, hfin.mem_toFinset.mpr hmem⟩⟩
    · rintro ⟨M, hM⟩
      refine (Set.finite_lt_nat M).subset fun k hk => ?_
      by_contra hge
      exact hM k (not_lt.mp hge) hk
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have hrt : Measurable (fun input : Sample => ringTime input z fwd (k + 1)) :=
    Finset.measurable_sum _ (fun j _ => measurable_pi_apply _)
  cases fwd
  · exact (measurableSet_lt hrt measurable_const).compl
  · exact (measurableSet_le hrt measurable_const).compl

lemma measurableSet_ringCount_eq (z : Site) (fwd : Bool) (u : ℝ) (n : ℕ) :
    MeasurableSet {input : Sample | (ringSet input z fwd u).Finite ∧ ringCount input z fwd u = n} := by
  have heq : {input : Sample | (ringSet input z fwd u).Finite ∧ ringCount input z fwd u = n} =
      ⋃ (F : Finset ℕ) (_ : F.card = n),
        ⋂ k : ℕ, {input : Sample | k ∈ F ↔ k ∈ ringSet input z fwd u} := by
    ext input
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hfin, hcard⟩
      refine ⟨hfin.toFinset, ?_, fun k => hfin.mem_toFinset⟩
      rw [ringCount_eq_ncard, Set.ncard_eq_toFinset_card _ hfin] at hcard
      exact hcard
    · rintro ⟨F, hFcard, hF⟩
      have hset : ringSet input z fwd u = (F : Set ℕ) := by
        ext k; exact (hF k).symm
      rw [ringCount_eq_ncard, hset]
      exact ⟨F.finite_toSet, by rw [Set.ncard_coe_finset, hFcard]⟩
  rw [heq]
  refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k => ?_
  have hrt : Measurable (fun input : Sample => ringTime input z fwd (k + 1)) :=
    Finset.measurable_sum _ (fun j _ => measurable_pi_apply _)
  have hm : MeasurableSet {input : Sample | k ∈ ringSet input z fwd u} := by
    cases fwd
    · exact measurableSet_lt hrt measurable_const
    · exact measurableSet_le hrt measurable_const
  by_cases hk : k ∈ F
  · have heq' : {input : Sample | k ∈ F ↔ k ∈ ringSet input z fwd u} =
        {input : Sample | k ∈ ringSet input z fwd u} := by ext input; simp [hk]
    rw [heq']; exact hm
  · have heq' : {input : Sample | k ∈ F ↔ k ∈ ringSet input z fwd u} =
        {input : Sample | k ∈ ringSet input z fwd u}ᶜ := by ext input; simp [hk]
    rw [heq']; exact hm.compl

lemma measurableSet_intervalEvent (N : ℕ) (sites : Fin (2 * N) → Site)
    {a b : ℝ} (hsign : 0 ≤ a ∨ b ≤ 0) :
    MeasurableSet {input : Sample | intervalEvent N sites a b input} := by
  have hgood : MeasurableSet {input : Sample | goodSiteClocks N sites a b input} := by
    have : {input : Sample | goodSiteClocks N sites a b input} =
        ⋂ i : Fin (2 * N), {input : Sample |
          (ringSet input (sites i) (decide (0 ≤ a)) (if 0 ≤ a then b else -a)).Finite} := by
      ext input; simp [goodSiteClocks]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_ringSet_finite _ _ _
  have heq : {input : Sample | intervalEvent N sites a b input} =
      {input : Sample | goodSiteClocks N sites a b input} ∩
        ⋃ (q : ℚ) (_ : (q : ℝ) ∈ Set.Ico a b) (u : Fin (2 * N) → ℤ),
          ({input : Sample | goodSiteClocks N sites a b input ∧
              ∀ i : Fin (2 * N), siteIndex input (sites i) (q : ℝ) = u i} ∩
            {input : Sample | ∀ k : Fin N,
              ∑ m : Fin N with m.1 ≤ k.1,
                (input (sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)) -
                  input (sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩))) ≤ 0}) := by
    ext input
    simp only [intervalEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hg, q, hq, hw⟩
      refine ⟨hg, q, hq, fun i => siteIndex input (sites i) (q : ℝ), ⟨hg, fun _ => rfl⟩, ?_⟩
      intro k
      simpa [weights_eq_siteIndex] using hw k
    · rintro ⟨hg, q, hq, u, ⟨_, hu⟩, hw⟩
      refine ⟨hg, q, hq, fun k => ?_⟩
      have := hw k
      simpa [weights_eq_siteIndex, hu] using this
  rw [heq]
  refine hgood.inter (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    MeasurableSet.iUnion fun u => MeasurableSet.inter ?_ ?_)
  · have heq2 : {input : Sample | goodSiteClocks N sites a b input ∧
        ∀ i : Fin (2 * N), siteIndex input (sites i) (q : ℝ) = u i} =
        {input : Sample | goodSiteClocks N sites a b input} ∩
          ⋂ i : Fin (2 * N),
            if h0 : 0 ≤ (q : ℝ) then
              if hu : 0 ≤ u i then
                {input : Sample | (ringSet input (sites i) true (q : ℝ)).Finite ∧
                  ringCount input (sites i) true (q : ℝ) = (u i).toNat}
              else ∅
            else
              if hu : u i ≤ 0 then
                {input : Sample | (ringSet input (sites i) false (-(q : ℝ))).Finite ∧
                  ringCount input (sites i) false (-(q : ℝ)) = (-u i).toNat}
              else ∅ := by
      ext input
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hg, hui⟩
        refine ⟨hg, fun i => ?_⟩
        by_cases h0 : 0 ≤ (q : ℝ)
        · have ha : 0 ≤ a := by
            rcases hsign with ha | hb
            · exact ha
            · exfalso; linarith [hq.2]
          have hfin_q : (ringSet input (sites i) true (q : ℝ)).Finite := by
            have hgb := hg i; simp only [ha, decide_true, ↓reduceIte] at hgb
            exact hgb.subset fun k hk => le_trans hk (le_of_lt hq.2)
          have hEq : (ringCount input (sites i) true (q : ℝ) : ℤ) = u i := by
            simpa [siteIndex, h0] using hui i
          have hu : 0 ≤ u i := by omega
          simp only [h0, ↓reduceDIte, hu, Set.mem_ofPred_eq]
          exact ⟨hfin_q, by omega⟩
        · have hna : ¬ 0 ≤ a := by intro ha; exact h0 (ha.trans hq.1)
          have hfin_q : (ringSet input (sites i) false (-(q : ℝ))).Finite := by
            have hga := hg i; simp only [hna, decide_false, ↓reduceIte] at hga
            exact hga.subset fun k hk => lt_of_lt_of_le hk (neg_le_neg hq.1)
          have hEq : -(ringCount input (sites i) false (-(q : ℝ)) : ℤ) = u i := by
            simpa [siteIndex, h0] using hui i
          have hu : u i ≤ 0 := by omega
          simp only [h0, ↓reduceDIte, hu, Set.mem_ofPred_eq]
          exact ⟨hfin_q, by omega⟩
      · rintro ⟨hg, hi⟩
        refine ⟨hg, fun i => ?_⟩
        have := hi i
        by_cases h0 : 0 ≤ (q : ℝ)
        · simp only [h0, ↓reduceDIte] at this
          by_cases hu : 0 ≤ u i
          · simp only [hu, ↓reduceDIte, Set.mem_ofPred_eq] at this
            simp only [siteIndex, h0, ↓reduceIte]
            omega
          · simp [hu] at this
        · simp only [h0, ↓reduceDIte] at this
          by_cases hu : u i ≤ 0
          · simp only [hu, ↓reduceDIte, Set.mem_ofPred_eq] at this
            simp only [siteIndex, h0, ↓reduceIte]
            omega
          · simp [hu] at this
    rw [heq2]
    refine hgood.inter (MeasurableSet.iInter fun i => ?_)
    by_cases h0 : 0 ≤ (q : ℝ)
    · simp only [h0, ↓reduceDIte]
      by_cases hu : 0 ≤ u i
      · simp only [hu, ↓reduceDIte]; exact measurableSet_ringCount_eq _ _ _ _
      · simp [hu]
    · simp only [h0, ↓reduceDIte]
      by_cases hu : u i ≤ 0
      · simp only [hu, ↓reduceDIte]; exact measurableSet_ringCount_eq _ _ _ _
      · simp [hu]
  · have : {input : Sample | ∀ k : Fin N,
        ∑ m : Fin N with m.1 ≤ k.1,
          (input (sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)) -
            input (sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩))) ≤ 0} =
        ⋂ k : Fin N, {input : Sample |
          ∑ m : Fin N with m.1 ≤ k.1,
            (input (sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)) -
              input (sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩))) ≤ 0} := by
      ext input; simp
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    exact measurableSet_le
      (Finset.measurable_sum _ fun m _ =>
        Measurable.sub
          (measurable_pi_apply (sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)))
          (measurable_pi_apply (sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩))))
      measurable_const

lemma prob_marks_walk_eq {N : ℕ} (sites : Fin (2 * N) → Site) (hsites : Function.Injective sites)
    (u : Fin (2 * N) → ℤ) :
    let lawMarks : Measure ((i : {idx : Idx // idx.2.isLeft}) → ℝ) :=
      Measure.infinitePi (fun _ => expMeasure 1)
    lawMarks {marks | ∀ k : Fin N,
      ∑ m : Fin N with m.1 ≤ k.1,
        (marks ⟨(sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)), rfl⟩ -
         marks ⟨(sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩)), rfl⟩) ≤ 0} =
    walkProb N := by
  intro lawMarks
  let coord : Fin (2 * N) → {idx : Idx // idx.2.isLeft} :=
    fun i => ⟨(sites i, Sum.inl (u i)), rfl⟩
  have hcoord_inj : Function.Injective coord := by
    intro i j h
    have h1 : sites i = sites j := congrArg (fun x => x.1.1) h
    exact hsites h1
  let proj : ((i : {idx : Idx // idx.2.isLeft}) → ℝ) → (Fin (2 * N) → ℝ) :=
    fun marks i => marks (coord i)
  have hproj_meas : Measurable proj := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hproj_map : Measure.map proj lawMarks = Measure.pi (fun _ : Fin (2 * N) => expMeasure 1) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    let F : Finset {idx : Idx // idx.2.isLeft} := Finset.univ.image coord
    let t : {idx : Idx // idx.2.isLeft} → Set ℝ := fun idx =>
      if h : ∃ i : Fin (2 * N), coord i = idx then s h.choose else Set.univ
    have ht : ∀ idx ∈ F, MeasurableSet (t idx) := by
      intro idx _
      by_cases h : ∃ i : Fin (2 * N), coord i = idx
      · simp only [t, h, ↓reduceDIte]; exact hs _
      · simp only [t, h, ↓reduceDIte]; exact MeasurableSet.univ
    have hpre : proj ⁻¹' (Set.univ.pi s) = (F : Set {idx : Idx // idx.2.isLeft}).pi t := by
      ext marks
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.mem_coe, F, Finset.mem_image, proj]
      constructor
      · rintro h _ ⟨i, -, rfl⟩
        have hex : ∃ j : Fin (2 * N), coord j = coord i := ⟨i, rfl⟩
        simp only [t, hex, ↓reduceDIte]
        have heq : hex.choose = i := hcoord_inj hex.choose_spec
        rw [heq]; exact h i
      · intro h i
        have hi := h (coord i) ⟨i, Finset.mem_univ i, rfl⟩
        have hex : ∃ j : Fin (2 * N), coord j = coord i := ⟨i, rfl⟩
        simp only [t, hex, ↓reduceDIte] at hi
        have heq : hex.choose = i := hcoord_inj hex.choose_spec
        rw [heq] at hi; exact hi
    rw [hpre, Measure.infinitePi_pi _ ht]
    refine Finset.prod_bij (fun idx hidx => (Finset.mem_image.mp hidx).choose) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro idx₁ h₁ idx₂ h₂ heq
      have c₁ := (Finset.mem_image.mp h₁).choose_spec.2
      have c₂ := (Finset.mem_image.mp h₂).choose_spec.2
      rw [← c₁, ← c₂, heq]
    · intro i _
      refine ⟨coord i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      exact hcoord_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
    · intro idx hidx
      have hspec := (Finset.mem_image.mp hidx).choose_spec.2
      have hex : ∃ j : Fin (2 * N), coord j = idx := ⟨_, hspec⟩
      simp only [t, hex, ↓reduceDIte]
      have heq : hex.choose = (Finset.mem_image.mp hidx).choose :=
        hcoord_inj (hex.choose_spec.trans hspec.symm)
      rw [heq]
  let diffMap : (Fin (2 * N) → ℝ) → (Fin N → ℝ) :=
    fun x m => x ⟨2 * m.1, by omega⟩ - x ⟨2 * m.1 + 1, by omega⟩
  have hdiff_meas : Measurable diffMap :=
    measurable_pi_lambda _ fun m => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hdiff_map : Measure.map diffMap (Measure.pi fun _ : Fin (2 * N) => expMeasure 1) =
      Measure.pi (fun _ : Fin N => muDiff) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hdiff_meas (MeasurableSet.univ_pi hs)]
    let e2 : (Fin (2 * N) → ℝ) ≃ᵐ (Fin N → ℝ × ℝ) :=
      { toFun := fun x m => (x ⟨2 * m.1, by omega⟩, x ⟨2 * m.1 + 1, by omega⟩)
        invFun := fun y i => if h : i.1 % 2 = 0 then (y ⟨i.1 / 2, by omega⟩).1 else (y ⟨i.1 / 2, by omega⟩).2
        left_inv := fun x => by
          funext i
          by_cases h : i.1 % 2 = 0
          · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
          · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun y => by
          funext m
          apply Prod.ext
          · have h : (2 * m.1) % 2 = 0 := by omega
            simp only [h, ↓reduceDIte]
            exact congrArg (fun k => (y k).1) (Fin.ext (by dsimp; omega))
          · have h : ¬ (2 * m.1 + 1) % 2 = 0 := by omega
            simp only [h, ↓reduceDIte]
            exact congrArg (fun k => (y k).2) (Fin.ext (by dsimp; omega))
        measurable_toFun := measurable_pi_lambda _ fun m =>
          (measurable_pi_apply _).prodMk (measurable_pi_apply _)
        measurable_invFun := measurable_pi_lambda _ fun i => by
          change Measurable (fun y : Fin N → ℝ × ℝ =>
            if h : i.1 % 2 = 0 then (y ⟨i.1 / 2, by omega⟩).1 else (y ⟨i.1 / 2, by omega⟩).2)
          by_cases h : i.1 % 2 = 0
          · have heq : (fun y : Fin N → ℝ × ℝ =>
                if h' : i.1 % 2 = 0 then (y ⟨i.1 / 2, by omega⟩).1 else (y ⟨i.1 / 2, by omega⟩).2) =
                (fun y => (y ⟨i.1 / 2, by omega⟩).1) := by funext y; simp [h]
            rw [heq]
            exact measurable_fst.comp (measurable_pi_apply (⟨i.1 / 2, by omega⟩ : Fin N))
          · have heq : (fun y : Fin N → ℝ × ℝ =>
                if h' : i.1 % 2 = 0 then (y ⟨i.1 / 2, by omega⟩).1 else (y ⟨i.1 / 2, by omega⟩).2) =
                (fun y => (y ⟨i.1 / 2, by omega⟩).2) := by funext y; simp [h]
            rw [heq]
            exact measurable_snd.comp (measurable_pi_apply (⟨i.1 / 2, by omega⟩ : Fin N)) }
    have he2_map : Measure.map e2 (Measure.pi fun _ : Fin (2 * N) => expMeasure 1) =
        Measure.pi (fun _ : Fin N => (expMeasure 1).prod (expMeasure 1)) := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hsymm : Measure.map e2.symm (Measure.pi fun _ : Fin N => (expMeasure 1).prod (expMeasure 1)) =
          Measure.pi (fun _ : Fin (2 * N) => expMeasure 1) := by
        symm
        refine Measure.pi_eq fun r hr => ?_
        rw [Measure.map_apply e2.symm.measurable (MeasurableSet.univ_pi hr)]
        have hpre : e2.symm ⁻¹' (Set.univ.pi r) =
            Set.univ.pi (fun m : Fin N => r ⟨2 * m.1, by omega⟩ ×ˢ r ⟨2 * m.1 + 1, by omega⟩) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e2]
          constructor
          · intro h m
            constructor
            · have h1 := h ⟨2 * m.1, by omega⟩
              have hm : (2 * m.1) % 2 = 0 := by omega
              dsimp at h1; simp only [hm, ↓reduceDIte] at h1
              have hidx : (⟨(2 * m.1) / 2, by omega⟩ : Fin N) = m := Fin.ext (by dsimp; omega)
              rw [hidx] at h1; exact h1
            · have h2 := h ⟨2 * m.1 + 1, by omega⟩
              have hm : ¬ (2 * m.1 + 1) % 2 = 0 := by omega
              dsimp at h2; simp only [hm, ↓reduceDIte] at h2
              have hidx : (⟨(2 * m.1 + 1) / 2, by omega⟩ : Fin N) = m := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; exact h2
          · intro h i
            dsimp
            by_cases hi : i.1 % 2 = 0
            · simp only [hi, ↓reduceDIte]
              have h1 := (h ⟨i.1 / 2, by omega⟩).1
              have hidx : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * N)) = i := Fin.ext (by dsimp; omega)
              rw [hidx] at h1; exact h1
            · simp only [hi, ↓reduceDIte]
              have h2 := (h ⟨i.1 / 2, by omega⟩).2
              have hidx : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * N)) = i := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; exact h2
        rw [hpre, Measure.pi_pi]
        simp_rw [Measure.prod_prod]
        rw [Finset.prod_mul_distrib]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * N) => i.1 % 2 = 0)]
        congr 1
        · refine Finset.prod_bij (fun m _ => (⟨2 * m.1, by omega⟩ : Fin (2 * N))) ?_ ?_ ?_ ?_
          · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro m₁ _ m₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
          · intro i hi
            have hi' : i.1 % 2 = 0 := (Finset.mem_filter.mp hi).2
            refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro _ _; rfl
        · refine Finset.prod_bij (fun m _ => (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * N))) ?_ ?_ ?_ ?_
          · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro m₁ _ m₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
          · intro i hi
            have hi' : ¬ i.1 % 2 = 0 := (Finset.mem_filter.mp hi).2
            refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro _ _; rfl
      rw [← hsymm, Measure.map_map e2.measurable e2.symm.measurable, e2.self_comp_symm, Measure.map_id,
        Measure.pi_pi]
    have hpre2 : diffMap ⁻¹' (Set.univ.pi s) =
        e2 ⁻¹' (Set.univ.pi (fun m : Fin N => subPair ⁻¹' (s m))) := by
      ext x; simp [diffMap, e2, subPair]
    rw [hpre2, ← Measure.map_apply e2.measurable (MeasurableSet.univ_pi fun m => measurable_subPair (hs m)),
      he2_map, Measure.pi_pi]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [muDiff, Measure.map_apply measurable_subPair (hs m)]
  have hpre_walk :
      {marks : (i : {idx : Idx // idx.2.isLeft}) → ℝ | ∀ k : Fin N,
        ∑ m : Fin N with m.1 ≤ k.1,
          (marks ⟨(sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)), rfl⟩ -
           marks ⟨(sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩)), rfl⟩) ≤ 0} =
      (diffMap ∘ proj) ⁻¹' (walkSet N) := rfl
  rw [hpre_walk, ← Measure.map_apply (hdiff_meas.comp hproj_meas) (measurableSet_walkSet N),
    ← Measure.map_map hdiff_meas hproj_meas, hproj_map, hdiff_map]
  rfl

lemma prob_interval_walk_le {N : ℕ} (sites : Fin (2 * N) → Site) (hsites : Function.Injective sites)
    {a b : ℝ} (hab : a < b) (hsign : 0 ≤ a ∨ b ≤ 0) :
    law {input : Sample | intervalEvent N sites a b input} ≤
      (1 + (2 * N : ℝ≥0∞) * ENNReal.ofReal (b - a)) * walkProb N := by
  let p : Idx → Prop := fun idx => idx.2.isLeft
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx => ℝ) p
  let lawMarks : Measure ((i : {idx : Idx // p idx}) → ℝ) := Measure.infinitePi (fun _ => expMeasure 1)
  let lawClocks : Measure ((i : {idx : Idx // ¬ p idx}) → ℝ) := Measure.infinitePi (fun _ => expMeasure 1)
  have hmap : Measure.map e law = lawMarks.prod lawClocks :=
    infinitePi_map_piEquivPiSubtypeProd (fun _ : Idx => expMeasure 1) p
  let E : Set Sample := {input : Sample | intervalEvent N sites a b input}
  have hE_meas : MeasurableSet E := measurableSet_intervalEvent N sites hsign
  let E' : Set (((i : {idx : Idx // p idx}) → ℝ) × ((i : {idx : Idx // ¬ p idx}) → ℝ)) :=
    e.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage e.symm.measurable
  have hpre : E = e ⁻¹' E' := by ext x; simp [E']
  change law E ≤ _
  rw [hpre, ← Measure.map_apply e.measurable hE'_meas, hmap, Measure.prod_apply_symm hE'_meas]
  let fwd : Bool := decide (0 ≤ a)
  let I_diff : Set ℝ := if 0 ≤ a then Set.Ioc a b else Set.Ico (-b) (-a)
  have hI_meas : MeasurableSet I_diff := by
    by_cases ha : 0 ≤ a <;> simp [I_diff, ha, measurableSet_Ioc, measurableSet_Ico]
  have hI_nonneg : ∀ x ∈ I_diff, 0 ≤ x := by
    by_cases ha : 0 ≤ a
    · intro x hx; simp only [I_diff, ha, ↓reduceIte] at hx; exact ha.trans (le_of_lt hx.1)
    · have hb : b ≤ 0 := hsign.resolve_left ha
      intro x hx; simp only [I_diff, ha, ↓reduceIte] at hx; linarith [hx.1]
  have hI_vol : volume I_diff = ENNReal.ofReal (b - a) := by
    by_cases ha : 0 ≤ a
    · simp [I_diff, ha, Real.volume_Ioc]
    · simp only [I_diff, ha, ↓reduceIte, Real.volume_Ico]
      congr 1; ring
  let diffCnt (clocks : (i : {idx : Idx // ¬ p idx}) → ℝ) (i : Fin (2 * N)) : ℝ≥0∞ :=
    (({k : ℕ | ∑ j ∈ Finset.range (k + 1),
      clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff}.encard : ℕ∞) : ℝ≥0∞)
  have hslice : ∀ clocks : (i : {idx : Idx // ¬ p idx}) → ℝ,
      lawMarks ((fun marks => (marks, clocks)) ⁻¹' E') ≤
        (1 + ∑ i : Fin (2 * N), diffCnt clocks i) * walkProb N := by
    intro clocks
    let input0 : Sample := e.symm (0, clocks)
    have hclock_eq : ∀ marks (z : Site) (b' : Bool) (j : ℕ),
        e.symm (marks, clocks) (z, Sum.inr (b', j)) = clocks ⟨(z, Sum.inr (b', j)), by simp [p]⟩ := by
      intro marks z b' j
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
    have hmark_eq : ∀ marks (z : Site) (n : ℤ),
        e.symm (marks, clocks) (z, Sum.inl n) = marks ⟨(z, Sum.inl n), by simp [p]⟩ := by
      intro marks z n
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
    have hrt_eq : ∀ marks z b' k, ringTime (e.symm (marks, clocks)) z b' k = ringTime input0 z b' k := by
      intro marks z b' k
      simp only [ringTime, hclock_eq, input0]
    have hrc_eq : ∀ marks z b' u, ringCount (e.symm (marks, clocks)) z b' u = ringCount input0 z b' u := by
      intro marks z b' u
      simp only [ringCount, hrt_eq]
    have hsi_eq : ∀ marks z t, siteIndex (e.symm (marks, clocks)) z t = siteIndex input0 z t := by
      intro marks z t
      simp only [siteIndex, hrc_eq]
    have hgood_eq : ∀ marks, goodSiteClocks N sites a b (e.symm (marks, clocks)) ↔
        goodSiteClocks N sites a b input0 := by
      intro marks
      simp only [goodSiteClocks, ringSet, hrt_eq]
    by_cases hgood : goodSiteClocks N sites a b input0
    · let U : Set (Fin (2 * N) → ℤ) :=
        (fun t : ℝ => fun i : Fin (2 * N) => siteIndex input0 (sites i) t) '' (Set.Ico a b)
      have hcardU : ((U.encard : ℕ∞) : ℝ≥0∞) ≤ 1 + ∑ i : Fin (2 * N), diffCnt clocks i := by
        by_cases ha : 0 ≤ a
        · let v : ℝ → Fin (2 * N) → ℕ := fun t i => ringCount input0 (sites i) true t
          let lo : Fin (2 * N) → ℕ := fun i => ringCount input0 (sites i) true a
          let hi : Fin (2 * N) → ℕ := fun i => ringCount input0 (sites i) true b
          have hfin_b : ∀ i, (ringSet input0 (sites i) true b).Finite := by
            intro i; simpa [goodSiteClocks, ha] using hgood i
          have hv_mono : ∀ s ∈ Set.Ico a b, ∀ t ∈ Set.Ico a b, s ≤ t → ∀ i, v s i ≤ v t i := by
            intro s _ t ht hst i
            simp only [v, ringCount_eq_ncard]
            refine Set.ncard_le_ncard (fun k hk => le_trans hk hst)
              ((hfin_b i).subset fun k hk => le_trans hk (le_of_lt ht.2))
          have hv_lo : ∀ t ∈ Set.Ico a b, ∀ i, lo i ≤ v t i := by
            intro t ht i
            simp only [lo, v, ringCount_eq_ncard]
            refine Set.ncard_le_ncard (fun k hk => le_trans hk ht.1)
              ((hfin_b i).subset fun k hk => le_trans hk (le_of_lt ht.2))
          have hv_hi : ∀ t ∈ Set.Ico a b, ∀ i, v t i ≤ hi i := by
            intro t ht i
            simp only [hi, v, ringCount_eq_ncard]
            refine Set.ncard_le_ncard (fun k hk => le_trans hk (le_of_lt ht.2)) (hfin_b i)
          have hU_eq : U = (fun u : Fin (2 * N) → ℕ => fun i => (u i : ℤ)) '' (v '' Set.Ico a b) := by
            ext u
            simp only [U, Set.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              refine ⟨v t, ⟨t, ht, rfl⟩, ?_⟩
              funext i; simp [siteIndex, ha.trans ht.1, v]
            · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
              refine ⟨t, ht, ?_⟩
              funext i; simp [siteIndex, ha.trans ht.1, v]
          have hU_card : ((U.encard : ℕ∞) : ℝ≥0∞) ≤ ((v '' Set.Ico a b).encard : ℝ≥0∞) := by
            rw [hU_eq]
            exact_mod_cast Set.encard_image_le _ _
          refine hU_card.trans ((card_monotone_image_le (Or.inl hv_mono) hv_lo hv_hi).trans ?_)
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          have hsub : ringSet input0 (sites i) true a ⊆ ringSet input0 (sites i) true b :=
            fun k hk => le_trans hk (le_of_lt hab)
          have hdiff_eq : (hi i - lo i : ℕ) =
              (ringSet input0 (sites i) true b \ ringSet input0 (sites i) true a).ncard := by
            simp only [hi, lo, ringCount_eq_ncard]
            have hunion : (ringSet input0 (sites i) true b \ ringSet input0 (sites i) true a) ∪
                ringSet input0 (sites i) true a = ringSet input0 (sites i) true b :=
              Set.diff_union_of_subset hsub
            have hadd := Set.ncard_union_eq disjoint_sdiff_self_left (hfin_b i).sdiff
              ((hfin_b i).subset hsub)
            rw [hunion] at hadd
            omega
          have hset_eq : ringSet input0 (sites i) true b \ ringSet input0 (sites i) true a =
              {k : ℕ | ∑ j ∈ Finset.range (k + 1),
                clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} := by
            ext k
            simp only [Set.mem_diff, ringSet, ↓reduceIte, Set.mem_ofPred_eq,
              I_diff, ha, fwd, decide_true, Set.mem_Ioc, ringTime, input0, hclock_eq, not_le]
            exact and_comm
          rw [hdiff_eq, hset_eq]
          have hfin_d : {k : ℕ | ∑ j ∈ Finset.range (k + 1),
              clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff}.Finite := by
            rw [← hset_eq]; exact (hfin_b i).sdiff
          dsimp only [diffCnt]
          rw [← hfin_d.cast_ncard_eq]
          simp
        · have hb : b ≤ 0 := hsign.resolve_left ha
          let v : ℝ → Fin (2 * N) → ℕ := fun t i => ringCount input0 (sites i) false (-t)
          let lo : Fin (2 * N) → ℕ := fun i => ringCount input0 (sites i) false (-b)
          let hi : Fin (2 * N) → ℕ := fun i => ringCount input0 (sites i) false (-a)
          have hfin_a : ∀ i, (ringSet input0 (sites i) false (-a)).Finite := by
            intro i; simpa [goodSiteClocks, ha] using hgood i
          have hv_anti : ∀ s ∈ Set.Ico a b, ∀ t ∈ Set.Ico a b, s ≤ t → ∀ i, v t i ≤ v s i := by
            intro s hs t _ hst i
            simp only [v, ringCount_eq_ncard]
            refine Set.ncard_le_ncard (fun k hk => lt_of_lt_of_le hk (neg_le_neg hst))
              ((hfin_a i).subset fun k hk => lt_of_lt_of_le hk (neg_le_neg hs.1))
          have hv_lo : ∀ t ∈ Set.Ico a b, ∀ i, lo i ≤ v t i := by
            intro t ht i
            simp only [lo, v, ringCount_eq_ncard]
            refine Set.ncard_le_ncard (fun k hk => lt_of_lt_of_le hk (neg_le_neg (le_of_lt ht.2)))
              ((hfin_a i).subset fun k hk => lt_of_lt_of_le hk (neg_le_neg ht.1))
          have hv_hi : ∀ t ∈ Set.Ico a b, ∀ i, v t i ≤ hi i := by
            intro t ht i
            simp only [hi, v, ringCount_eq_ncard]
            refine Set.ncard_le_ncard (fun k hk => lt_of_lt_of_le hk (neg_le_neg ht.1)) (hfin_a i)
          have hU_eq : U = (fun u : Fin (2 * N) → ℕ => fun i => -(u i : ℤ)) '' (v '' Set.Ico a b) := by
            ext u
            simp only [U, Set.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              refine ⟨v t, ⟨t, ht, rfl⟩, ?_⟩
              funext i
              have htneg : ¬ 0 ≤ t := not_le.mpr (lt_of_lt_of_le ht.2 hb)
              simp [siteIndex, htneg, v]
            · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
              refine ⟨t, ht, ?_⟩
              funext i
              have htneg : ¬ 0 ≤ t := not_le.mpr (lt_of_lt_of_le ht.2 hb)
              simp [siteIndex, htneg, v]
          have hU_card : ((U.encard : ℕ∞) : ℝ≥0∞) ≤ ((v '' Set.Ico a b).encard : ℝ≥0∞) := by
            rw [hU_eq]
            exact_mod_cast Set.encard_image_le _ _
          refine hU_card.trans ((card_monotone_image_le (Or.inr hv_anti) hv_lo hv_hi).trans ?_)
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          have hsub : ringSet input0 (sites i) false (-b) ⊆ ringSet input0 (sites i) false (-a) :=
            fun k hk => lt_of_lt_of_le hk (neg_le_neg (le_of_lt hab))
          have hdiff_eq : (hi i - lo i : ℕ) =
              (ringSet input0 (sites i) false (-a) \ ringSet input0 (sites i) false (-b)).ncard := by
            simp only [hi, lo, ringCount_eq_ncard]
            have hunion : (ringSet input0 (sites i) false (-a) \ ringSet input0 (sites i) false (-b)) ∪
                ringSet input0 (sites i) false (-b) = ringSet input0 (sites i) false (-a) :=
              Set.diff_union_of_subset hsub
            have hadd := Set.ncard_union_eq disjoint_sdiff_self_left (hfin_a i).sdiff
              ((hfin_a i).subset hsub)
            rw [hunion] at hadd
            omega
          have hset_eq : ringSet input0 (sites i) false (-a) \ ringSet input0 (sites i) false (-b) =
              {k : ℕ | ∑ j ∈ Finset.range (k + 1),
                clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} := by
            ext k
            simp only [Set.mem_diff, ringSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
              I_diff, ha, fwd, decide_false, Set.mem_Ico, ringTime, input0, hclock_eq, not_lt]
            exact and_comm
          rw [hdiff_eq, hset_eq]
          have hfin_d : {k : ℕ | ∑ j ∈ Finset.range (k + 1),
              clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff}.Finite := by
            rw [← hset_eq]; exact (hfin_a i).sdiff
          dsimp only [diffCnt]
          rw [← hfin_d.cast_ncard_eq]
          simp
      have hU_fin : U.Finite := by
        rw [← Set.encard_lt_top_iff]
        have hlt_top : ((U.encard : ℕ∞) : ℝ≥0∞) < ⊤ := by
          refine lt_of_le_of_lt hcardU ?_
          refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
          rw [ENNReal.sum_lt_top]
          intro i _
          have hfi : (ringSet input0 (sites i) fwd (if 0 ≤ a then b else -a)).Finite := hgood i
          have hsub : {k : ℕ | ∑ j ∈ Finset.range (k + 1),
              clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} ⊆
              ringSet input0 (sites i) fwd (if 0 ≤ a then b else -a) := by
            intro k hk
            by_cases ha : 0 ≤ a
            · simp only [I_diff, ha, ↓reduceIte, Set.mem_Ioc, Set.mem_ofPred_eq] at hk
              simp only [ringSet, fwd, ha, decide_true, ↓reduceIte, ringTime, input0, hclock_eq,
                Set.mem_ofPred_eq]
              simpa [fwd, ha] using hk.2
            · simp only [I_diff, ha, ↓reduceIte, Set.mem_Ico, Set.mem_ofPred_eq] at hk
              simp only [ringSet, fwd, ha, decide_false, Bool.false_eq_true, ↓reduceIte, ringTime,
                input0, hclock_eq, Set.mem_ofPred_eq]
              simpa [fwd, ha] using hk.2
          have hfd := hfi.subset hsub
          dsimp only [diffCnt]
          rw [hfd.encard_eq_coe_toFinset_card]
          simp
        by_contra h
        rw [not_lt, top_le_iff] at h
        rw [h, ENat.toENNReal_top] at hlt_top
        exact lt_irrefl ⊤ hlt_top
      have hslice_sub : (fun marks => (marks, clocks)) ⁻¹' E' ⊆
          ⋃ u ∈ hU_fin.toFinset, {marks | ∀ k : Fin N,
            ∑ m : Fin N with m.1 ≤ k.1,
              (marks ⟨(sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)), rfl⟩ -
               marks ⟨(sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩)), rfl⟩) ≤ 0} := by
        intro marks hmarks
        simp only [Set.mem_preimage, E', E, Set.mem_ofPred_eq, intervalEvent] at hmarks
        rcases hmarks with ⟨_, q, hq, hw⟩
        let u : Fin (2 * N) → ℤ := fun i => siteIndex input0 (sites i) (q : ℝ)
        have huU : u ∈ U := ⟨(q : ℝ), hq, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨u, hU_fin.mem_toFinset.mpr huU, fun k => ?_⟩
        have hwk := hw k
        simpa [weights_eq_siteIndex, hsi_eq, hmark_eq, u] using hwk
      calc lawMarks ((fun marks => (marks, clocks)) ⁻¹' E')
          ≤ lawMarks (⋃ u ∈ hU_fin.toFinset, {marks | ∀ k : Fin N,
              ∑ m : Fin N with m.1 ≤ k.1,
                (marks ⟨(sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)), rfl⟩ -
                 marks ⟨(sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩)), rfl⟩) ≤ 0}) :=
            measure_mono hslice_sub
        _ ≤ ∑ u ∈ hU_fin.toFinset, lawMarks {marks | ∀ k : Fin N,
              ∑ m : Fin N with m.1 ≤ k.1,
                (marks ⟨(sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)), rfl⟩ -
                 marks ⟨(sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩)), rfl⟩) ≤ 0} :=
            measure_biUnion_finset_le _ _
        _ = (hU_fin.toFinset.card : ℝ≥0∞) * walkProb N := by
            have hwalk : ∀ u : Fin (2 * N) → ℤ,
                lawMarks {marks | ∀ k : Fin N,
                  ∑ m : Fin N with m.1 ≤ k.1,
                    (marks ⟨(sites ⟨2 * m.1, by omega⟩, Sum.inl (u ⟨2 * m.1, by omega⟩)), rfl⟩ -
                     marks ⟨(sites ⟨2 * m.1 + 1, by omega⟩, Sum.inl (u ⟨2 * m.1 + 1, by omega⟩)), rfl⟩) ≤ 0} =
                walkProb N := fun u => prob_marks_walk_eq sites hsites u
            simp_rw [hwalk]
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((U.encard : ℕ∞) : ℝ≥0∞) * walkProb N := by
            rw [hU_fin.encard_eq_coe_toFinset_card]; simp
        _ ≤ (1 + ∑ i : Fin (2 * N), diffCnt clocks i) * walkProb N :=
            mul_le_mul' hcardU le_rfl
    · have hempty : (fun marks => (marks, clocks)) ⁻¹' E' = ∅ := by
        ext marks
        simp only [Set.mem_preimage, E', E, Set.mem_ofPred_eq, intervalEvent, hgood_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hgood
      rw [hempty, measure_empty]
      exact bot_le
  have hmd : ∀ i : Fin (2 * N), Measurable (fun clocks => diffCnt clocks i) := by
    intro i
    have heq : (fun clocks : (i : {idx : Idx // ¬ p idx}) → ℝ => diffCnt clocks i) =
        fun clocks => ∑' k : ℕ, ({clocks : (i : {idx : Idx // ¬ p idx}) → ℝ |
          ∑ j ∈ Finset.range (k + 1),
            clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff}).indicator
          (fun _ => (1 : ℝ≥0∞)) clocks := by
      funext clocks
      simp only [diffCnt, encard_coe_eq_tsum_indicator]
      refine tsum_congr fun k => ?_
      by_cases hk : ∑ j ∈ Finset.range (k + 1),
          clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff
      · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | ∑ j ∈ Finset.range (k + 1),
            clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} from hk),
          Set.indicator_of_mem (show clocks ∈ {clocks : (i : {idx : Idx // ¬ p idx}) → ℝ |
            ∑ j ∈ Finset.range (k + 1),
              clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} from hk)]
        rfl
      · rw [Set.indicator_of_notMem (show k ∉ {k : ℕ | ∑ j ∈ Finset.range (k + 1),
            clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} from hk),
          Set.indicator_of_notMem (show clocks ∉ {clocks : (i : {idx : Idx // ¬ p idx}) → ℝ |
            ∑ j ∈ Finset.range (k + 1),
              clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ ∈ I_diff} from hk)]
    rw [heq]
    exact Measurable.ennreal_tsum fun k =>
      measurable_const.indicator
        (hI_meas.preimage (Finset.measurable_sum _ fun j _ => measurable_pi_apply _))
  calc ∫⁻ clocks, lawMarks ((fun marks => (marks, clocks)) ⁻¹' E') ∂lawClocks
      ≤ ∫⁻ clocks, (1 + ∑ i : Fin (2 * N), diffCnt clocks i) * walkProb N ∂lawClocks :=
        lintegral_mono hslice
    _ = (∫⁻ clocks, (1 + ∑ i : Fin (2 * N), diffCnt clocks i) ∂lawClocks) * walkProb N := by
        rw [lintegral_mul_const _ (Measurable.const_add (Finset.measurable_sum _ fun i _ => hmd i) 1)]
    _ = (1 + ∑ i : Fin (2 * N), ∫⁻ clocks, diffCnt clocks i ∂lawClocks) * walkProb N := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finset_sum _ (fun i _ => hmd i)]
    _ = (1 + (2 * N : ℝ≥0∞) * ENNReal.ofReal (b - a)) * walkProb N := by
        have hdiff_int : ∀ i : Fin (2 * N), ∫⁻ clocks, diffCnt clocks i ∂lawClocks =
            ENNReal.ofReal (b - a) := by
          intro i
          let proj : ((j : {idx : Idx // ¬ p idx}) → ℝ) → (ℕ → ℝ) :=
            fun clocks j => clocks ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩
          have hproj_meas : Measurable proj := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
          have hproj_map : Measure.map proj lawClocks =
              Measure.infinitePi (fun _ : ℕ => expMeasure 1) := by
            refine Measure.eq_infinitePi (fun _ : ℕ => expMeasure 1) fun s t ht => ?_
            rw [Measure.map_apply hproj_meas (MeasurableSet.pi s.countable_toSet (fun j _ => ht j))]
            let s' : Finset {idx : Idx // ¬ p idx} :=
              s.image (fun j => ⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩)
            let t' : {idx : Idx // ¬ p idx} → Set ℝ := fun idx =>
              match idx.1.2 with
              | Sum.inr (_, j) => t j
              | Sum.inl _ => Set.univ
            have ht' : ∀ idx ∈ s', MeasurableSet (t' idx) := by
              intro idx hidx; rcases Finset.mem_image.mp hidx with ⟨j, _, rfl⟩; exact ht j
            have hpre : proj ⁻¹' ((s : Set ℕ).pi t) = (s' : Set {idx : Idx // ¬ p idx}).pi t' := by
              ext clocks
              simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, proj]
              constructor
              · rintro h _ ⟨j, hj, rfl⟩; exact h j hj
              · intro h j hj; exact h _ ⟨j, hj, rfl⟩
            rw [hpre, Measure.infinitePi_pi _ ht']
            symm
            refine Finset.prod_bij (fun j _ => (⟨(sites i, Sum.inr (fwd, j)), by simp [p]⟩ : {idx : Idx // ¬ p idx})) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
            · intro j₁ _ j₂ _ h
              have h1 := congrArg (fun x : {idx : Idx // ¬ p idx} => x.1.2) h
              injection h1 with h2; injection h2
            · intro idx hidx; rcases Finset.mem_image.mp hidx with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
            · intro _ _; rfl
          have hf_meas : Measurable (fun w : ℕ → ℝ =>
              (({k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff}.encard : ℕ∞) : ℝ≥0∞)) := by
            have heq : (fun w : ℕ → ℝ =>
                (({k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff}.encard : ℕ∞) : ℝ≥0∞)) =
                fun w => ∑' k : ℕ, ({w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff}).indicator
                  (fun _ => (1 : ℝ≥0∞)) w := by
              funext w
              rw [encard_coe_eq_tsum_indicator]
              refine tsum_congr fun k => ?_
              by_cases hk : ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff
              · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff} from hk),
                  Set.indicator_of_mem (show w ∈ {w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff} from hk)]
                rfl
              · rw [Set.indicator_of_notMem (show k ∉ {k : ℕ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff} from hk),
                  Set.indicator_of_notMem (show w ∉ {w : ℕ → ℝ | ∑ j ∈ Finset.range (k + 1), w j ∈ I_diff} from hk)]
            rw [heq]
            exact Measurable.ennreal_tsum fun k =>
              measurable_const.indicator
                (hI_meas.preimage (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))
          have hchange := lintegral_map hf_meas hproj_meas (μ := lawClocks)
          rw [hproj_map, lintegral_ringCount_in_set hI_meas hI_nonneg, hI_vol] at hchange
          exact hchange.symm
        simp_rw [hdiff_int]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_cast

/-! ### Disjointness, independence, Fatou bound, and main theorem -/

def bwdSites (x₁ y₁ : ℤ) (N : ℕ) : Fin (2 * N) → Site :=
  fun i => if i.1 % 2 = 0 then bwdSiteA x₁ y₁ (i.1 / 2) else bwdSiteB x₁ y₁ (i.1 / 2)

def fwdSites (x₂ y₂ : ℤ) (N : ℕ) : Fin (2 * N) → Site :=
  fun i => if i.1 % 2 = 0 then fwdSiteA x₂ y₂ (i.1 / 2) else fwdSiteB x₂ y₂ (i.1 / 2)

lemma bwdSites_injective (x₁ y₁ : ℤ) (N : ℕ) : Function.Injective (bwdSites x₁ y₁ N) := by
  intro i j h
  unfold bwdSites bwdSiteA bwdSiteB at h
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h; omega
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h; omega
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h
    exact Fin.ext (by omega)

lemma fwdSites_injective (x₂ y₂ : ℤ) (N : ℕ) : Function.Injective (fwdSites x₂ y₂ N) := by
  intro i j h
  unfold fwdSites fwdSiteA fwdSiteB at h
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h; omega
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h; omega
  · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h
    exact Fin.ext (by omega)

lemma bwdSites_disjoint_fwdSites {x₁ y₁ x₂ y₂ : ℤ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (N : ℕ)
    (i j : Fin (2 * N)) : bwdSites x₁ y₁ N i ≠ fwdSites x₂ y₂ N j := by
  intro h
  unfold bwdSites fwdSites bwdSiteA bwdSiteB fwdSiteA fwdSiteB at h
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
    simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at h <;> omega

lemma bwdWalk_iff_walkCond (w : Site → ℝ) (x₁ y₁ : ℤ) (N : ℕ) :
    bwdWalk w x₁ y₁ N ↔ walkCond N (bwdSites x₁ y₁ N) w := by
  unfold bwdWalk walkCond
  constructor
  · intro h k
    have hk := h (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsum : ∑ m : Fin N with m.1 ≤ k.1,
        (w (bwdSites x₁ y₁ N ⟨2 * m.1, by omega⟩) - w (bwdSites x₁ y₁ N ⟨2 * m.1 + 1, by omega⟩)) =
        ∑ m ∈ Finset.range (k.1 + 1), (w (bwdSiteA x₁ y₁ m) - w (bwdSiteB x₁ y₁ m)) := by
      refine Finset.sum_bij (fun m _ => m.1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k.1 + 1 := Finset.mem_range.mp hm
        refine ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      · intro m _
        have h1 : (2 * m.1) % 2 = 0 := by omega
        have h3 : (2 * m.1) / 2 = m.1 := by omega
        have h4 : (2 * m.1 + 1) / 2 = m.1 := by omega
        simp [bwdSites, h1, h3, h4]
    rw [hsum]; exact hk
  · intro h k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hfin := h ⟨k - 1, by omega⟩
    have hsum : ∑ m : Fin N with m.1 ≤ k - 1,
        (w (bwdSites x₁ y₁ N ⟨2 * m.1, by omega⟩) - w (bwdSites x₁ y₁ N ⟨2 * m.1 + 1, by omega⟩)) =
        ∑ m ∈ Finset.range k, (w (bwdSiteA x₁ y₁ m) - w (bwdSiteB x₁ y₁ m)) := by
      refine Finset.sum_bij (fun m _ => m.1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        refine ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      · intro m _
        have h1 : (2 * m.1) % 2 = 0 := by omega
        have h3 : (2 * m.1) / 2 = m.1 := by omega
        have h4 : (2 * m.1 + 1) / 2 = m.1 := by omega
        simp [bwdSites, h1, h3, h4]
    rw [← hsum]; exact hfin

lemma fwdWalk_iff_walkCond (w : Site → ℝ) (x₂ y₂ : ℤ) (N : ℕ) :
    fwdWalk w x₂ y₂ N ↔ walkCond N (fwdSites x₂ y₂ N) w := by
  unfold fwdWalk walkCond
  constructor
  · intro h k
    have hk := h (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsum : ∑ m : Fin N with m.1 ≤ k.1,
        (w (fwdSites x₂ y₂ N ⟨2 * m.1, by omega⟩) - w (fwdSites x₂ y₂ N ⟨2 * m.1 + 1, by omega⟩)) =
        ∑ m ∈ Finset.range (k.1 + 1), (w (fwdSiteA x₂ y₂ m) - w (fwdSiteB x₂ y₂ m)) := by
      refine Finset.sum_bij (fun m _ => m.1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k.1 + 1 := Finset.mem_range.mp hm
        refine ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      · intro m _
        have h1 : (2 * m.1) % 2 = 0 := by omega
        have h3 : (2 * m.1) / 2 = m.1 := by omega
        have h4 : (2 * m.1 + 1) / 2 = m.1 := by omega
        simp [fwdSites, h1, h3, h4]
    rw [hsum]; exact hk
  · intro h k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hfin := h ⟨k - 1, by omega⟩
    have hsum : ∑ m : Fin N with m.1 ≤ k - 1,
        (w (fwdSites x₂ y₂ N ⟨2 * m.1, by omega⟩) - w (fwdSites x₂ y₂ N ⟨2 * m.1 + 1, by omega⟩)) =
        ∑ m ∈ Finset.range k, (w (fwdSiteA x₂ y₂ m) - w (fwdSiteB x₂ y₂ m)) := by
      refine Finset.sum_bij (fun m _ => m.1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        refine ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      · intro m _
        have h1 : (2 * m.1) % 2 = 0 := by omega
        have h3 : (2 * m.1) / 2 = m.1 := by omega
        have h4 : (2 * m.1 + 1) / 2 = m.1 := by omega
        simp [fwdSites, h1, h3, h4]
    rw [← hsum]; exact hfin

lemma intervalEvent_depends_only_on_sites (N : ℕ) (sites : Fin (2 * N) → Site)
    (a b : ℝ) (p : Idx → Prop) [DecidablePred p]
    (hp : ∀ i : Fin (2 * N), ∀ c : ℤ ⊕ (Bool × ℕ), p (sites i, c)) :
    ∃ A : Set ((idx : {idx : Idx // p idx}) → ℝ),
      {input : Sample | intervalEvent N sites a b input} =
        (fun input (idx : {idx : Idx // p idx}) => input idx.1) ⁻¹' A := by
  let ext0 : ((idx : {idx : Idx // p idx}) → ℝ) → Sample :=
    fun f idx => if h : p idx then f ⟨idx, h⟩ else 0
  refine ⟨ext0 ⁻¹' {input : Sample | intervalEvent N sites a b input}, ?_⟩
  ext input
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have heval : ∀ i : Fin (2 * N), ∀ c : ℤ ⊕ (Bool × ℕ),
      ext0 (fun idx => input idx.1) (sites i, c) = input (sites i, c) := by
    intro i c; simp [ext0, hp i c]
  have hrt : ∀ i fwd k,
      ringTime (ext0 (fun idx => input idx.1)) (sites i) fwd k = ringTime input (sites i) fwd k := by
    intro i fwd k; simp only [ringTime, heval]
  have hrc : ∀ i fwd u,
      ringCount (ext0 (fun idx => input idx.1)) (sites i) fwd u = ringCount input (sites i) fwd u := by
    intro i fwd u; simp only [ringCount, hrt]
  have hwt : ∀ i t,
      weights (ext0 (fun idx => input idx.1)) t (sites i) = weights input t (sites i) := by
    intro i t; simp only [weights, hrc, heval]
  simp only [intervalEvent, goodSiteClocks, ringSet, walkCond, hrt, hwt]

lemma prob_bwd_fwd_interval_le {x₁ y₁ x₂ y₂ : ℤ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b) (hsign : 0 ≤ a ∨ b ≤ 0)
    (hlen : b - a = 1 / (N : ℝ)) :
    law ({input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} ∩
         {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input}) ≤
      9 * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let p : Idx → Prop := fun idx => idx.1 ∈ Set.range (bwdSites x₁ y₁ N)
  haveI : DecidablePred p := Classical.decPred p
  have hp1 : ∀ i : Fin (2 * N), ∀ c, p (bwdSites x₁ y₁ N i, c) :=
    fun i _ => Set.mem_range_self i
  have hp2 : ∀ i : Fin (2 * N), ∀ c, ¬ p (fwdSites x₂ y₂ N i, c) := by
    intro i _ hmem
    rcases hmem with ⟨j, hj⟩
    exact bwdSites_disjoint_fwdSites hx hy N j i hj
  obtain ⟨A₁, hA₁⟩ := intervalEvent_depends_only_on_sites N (bwdSites x₁ y₁ N) a b p hp1
  obtain ⟨A₂, hA₂⟩ := intervalEvent_depends_only_on_sites N (fwdSites x₂ y₂ N) a b (fun idx => ¬ p idx) hp2
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx => ℝ) p
  have hA₁_meas : MeasurableSet A₁ := by
    let s₁ : ((idx : {idx : Idx // p idx}) → ℝ) → Sample := fun f => e.symm (f, 0)
    have hs₁_meas : Measurable s₁ :=
      e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hpre : s₁ ⁻¹' {input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} = A₁ := by
      ext f
      rw [Set.mem_preimage, hA₁, Set.mem_preimage]
      have hf : (fun idx : {idx : Idx // p idx} => s₁ f idx.1) = f := by
        funext idx
        simp [s₁, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, idx.2]
      rw [hf]
    rw [← hpre]
    exact (measurableSet_intervalEvent N (bwdSites x₁ y₁ N) hsign).preimage hs₁_meas
  have hA₂_meas : MeasurableSet A₂ := by
    let s₂ : ((idx : {idx : Idx // ¬ p idx}) → ℝ) → Sample := fun f => e.symm (0, f)
    have hs₂_meas : Measurable s₂ :=
      e.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hpre : s₂ ⁻¹' {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input} = A₂ := by
      ext f
      rw [Set.mem_preimage, hA₂, Set.mem_preimage]
      have hf : (fun idx : {idx : Idx // ¬ p idx} => s₂ f idx.1) = f := by
        funext idx
        simp [s₂, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, idx.2]
      rw [hf]
    rw [← hpre]
    exact (measurableSet_intervalEvent N (fwdSites x₂ y₂ N) hsign).preimage hs₂_meas
  have hind : law ({input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} ∩
      {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input}) =
      law {input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} *
      law {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input} := by
    rw [hA₁, hA₂]
    exact infinitePi_inter_eq_mul (fun _ : Idx => expMeasure 1) p hA₁_meas hA₂_meas
  have h3 : (1 : ℝ≥0∞) + (2 * N : ℝ≥0∞) * ENNReal.ofReal (b - a) = 3 := by
    rw [hlen]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2N : (2 * N : ℝ≥0∞) = ENNReal.ofReal (2 * (N : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [h2N, ← ENNReal.ofReal_mul (by positivity)]
    have hmul : 2 * (N : ℝ) * (1 / (N : ℝ)) = 2 := by field_simp
    rw [hmul, ENNReal.ofReal_ofNat]
    norm_num
  have hbwd : law {input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} ≤ 3 * walkProb N := by
    simpa [h3] using prob_interval_walk_le (bwdSites x₁ y₁ N) (bwdSites_injective x₁ y₁ N) hab hsign
  have hfwd : law {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input} ≤ 3 * walkProb N := by
    simpa [h3] using prob_interval_walk_le (fwdSites x₂ y₂ N) (fwdSites_injective x₂ y₂ N) hab hsign
  calc law ({input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} ∩
        {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input})
      = law {input : Sample | intervalEvent N (bwdSites x₁ y₁ N) a b input} *
        law {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) a b input} := hind
    _ ≤ (3 * walkProb N) * (3 * walkProb N) := mul_le_mul' hbwd hfwd
    _ = 9 * (walkProb N * walkProb N) := by ring
    _ ≤ 9 * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := mul_le_mul' le_rfl (sparre_andersen_bound N)

lemma dimH_fixed_params_eq_zero_ae {x₁ y₁ x₂ y₂ : ℤ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (m : ℤ) :
    ∀ᵐ input ∂law,
      dimH {t : ℝ | t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) ∧
        (∀ N : ℕ, bwdWalk (weights input t) x₁ y₁ N) ∧
        (∀ N : ℕ, fwdWalk (weights input t) x₂ y₂ N)} = 0 := by
  let A : Sample → Set ℝ := fun input =>
    {t : ℝ | t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) ∧
      (∀ N : ℕ, bwdWalk (weights input t) x₁ y₁ N) ∧
      (∀ N : ℕ, fwdWalk (weights input t) x₂ y₂ N)}
  have hgood_all : ∀ᵐ input ∂law,
      ∀ (z : Site) (fwd : Bool) (B : ℕ), (ringSet input z fwd (B : ℝ)).Finite := by
    rw [ae_all_iff]; intro z
    rw [ae_all_iff]; intro fwd
    rw [ae_all_iff]; intro B
    exact ringSet_finite_ae z fwd (B : ℝ) (Nat.cast_nonneg B)
  have hhaus : ∀ q : ℕ, ∀ᵐ input ∂law, μH[(1 / ((q : ℝ) + 1))] (A input) = 0 := by
    intro q
    let s : ℝ := 1 / ((q : ℝ) + 1)
    have hs_pos : 0 < s := by positivity
    let subA : (N : ℕ) → Fin N → ℝ := fun N j => (m : ℝ) + (j.1 : ℝ) / (N : ℝ)
    let subB : (N : ℕ) → Fin N → ℝ := fun N j => (m : ℝ) + ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
    let E_int : (N : ℕ) → Fin N → Set Sample := fun N j =>
      {input : Sample | intervalEvent N (bwdSites x₁ y₁ N) (subA N j) (subB N j) input} ∩
      {input : Sample | intervalEvent N (fwdSites x₂ y₂ N) (subA N j) (subB N j) input}
    have hsign_j : ∀ (N : ℕ) (j : Fin N), 0 ≤ subA N j ∨ subB N j ≤ 0 := by
      intro N j
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) j.2)
      by_cases hm : 0 ≤ m
      · left
        have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hj' : (0 : ℝ) ≤ (j.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
        simp only [subA]; linarith
      · right
        have hm' : (m : ℝ) + 1 ≤ 0 := by
          have : m + 1 ≤ 0 := by omega
          exact_mod_cast this
        have hj' : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hNpos]
          exact_mod_cast j.2
        simp only [subB]; linarith
    have hmeas_E : ∀ (N : ℕ) (j : Fin N), MeasurableSet (E_int N j) := by
      intro N j
      exact (measurableSet_intervalEvent N (bwdSites x₁ y₁ N) (hsign_j N j)).inter
        (measurableSet_intervalEvent N (fwdSites x₂ y₂ N) (hsign_j N j))
    let G : ℕ → Sample → ℝ≥0∞ := fun N input =>
      ∑ j : Fin N, ((N : ℝ≥0∞)⁻¹ ^ s) * (E_int N j).indicator (fun _ => (1 : ℝ≥0∞)) input
    have hG_meas : ∀ N : ℕ, Measurable (G N) := by
      intro N
      refine Finset.measurable_sum _ fun j _ => ?_
      exact measurable_const.mul (measurable_const.indicator (hmeas_E N j))
    have hG_int_le : ∀ N : ℕ, 1 ≤ N →
        ∫⁻ input, G N input ∂law ≤ 9 * ((N : ℝ≥0∞)⁻¹ ^ s) := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hterm_meas : ∀ j : Fin N, Measurable (fun input : Sample =>
          ((N : ℝ≥0∞)⁻¹ ^ s) * (E_int N j).indicator (fun _ => (1 : ℝ≥0∞)) input) :=
        fun j => Measurable.const_mul (measurable_const.indicator (hmeas_E N j)) _
      dsimp only [G]
      rw [lintegral_finsetSum _ (fun j _ => hterm_meas j)]
      have hterm : ∀ j : Fin N,
          ∫⁻ input, ((N : ℝ≥0∞)⁻¹ ^ s) * (E_int N j).indicator (fun _ => (1 : ℝ≥0∞)) input ∂law ≤
            ((N : ℝ≥0∞)⁻¹ ^ s) * (9 * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
        intro j
        rw [lintegral_const_mul _ (measurable_const.indicator (hmeas_E N j)),
          lintegral_indicator (hmeas_E N j), setLIntegral_one]
        refine mul_le_mul' le_rfl ?_
        have hab : subA N j < subB N j := by
          simp only [subA, subB]
          have h1 : (j.1 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith [div_lt_div_of_pos_right h1 hNpos]
        have hlen : subB N j - subA N j = 1 / (N : ℝ) := by
          simp only [subA, subB]; push_cast; ring
        exact prob_bwd_fwd_interval_le hx hy hN hab (hsign_j N j) hlen
      calc ∑ j : Fin N, ∫⁻ input, ((N : ℝ≥0∞)⁻¹ ^ s) * (E_int N j).indicator (fun _ => (1 : ℝ≥0∞)) input ∂law
          ≤ ∑ _j : Fin N, ((N : ℝ≥0∞)⁻¹ ^ s) * (9 * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (N : ℝ≥0∞) * (((N : ℝ≥0∞)⁻¹ ^ s) * (9 * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((N : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) * (9 * ((N : ℝ≥0∞)⁻¹ ^ s)) := by ring
        _ ≤ 1 * (9 * ((N : ℝ≥0∞)⁻¹ ^ s)) := by
            refine mul_le_mul' ?_ le_rfl
            calc (N : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹
                ≤ ((N + 1 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
                  mul_le_mul' (by norm_cast; omega) le_rfl
              _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
        _ = 9 * ((N : ℝ≥0∞)⁻¹ ^ s) := one_mul _
    have hliminf_int : ∫⁻ input, Filter.liminf (fun N => G N input) Filter.atTop ∂law = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc ∫⁻ input, Filter.liminf (fun N => G N input) Filter.atTop ∂law
          ≤ Filter.liminf (fun N => ∫⁻ input, G N input ∂law) Filter.atTop :=
            lintegral_liminf_le hG_meas
        _ ≤ Filter.liminf (fun N : ℕ => 9 * ((N : ℝ≥0∞)⁻¹ ^ s)) Filter.atTop := by
            refine Filter.liminf_le_liminf ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with N hN
            exact hG_int_le N hN
        _ = 0 := by
            have htend : Filter.Tendsto (fun N : ℕ => 9 * ((N : ℝ≥0∞)⁻¹ ^ s)) Filter.atTop (nhds 0) := by
              have hinv : Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) := by
                simpa [ENNReal.inv_top] using (tendsto_inv_iff.mpr ENNReal.tendsto_nat_nhds_top)
              have hrpow : Filter.Tendsto (fun N : ℕ => ((N : ℝ≥0∞)⁻¹) ^ s) Filter.atTop (nhds (0 ^ s)) :=
                (ENNReal.continuous_rpow_const.tendsto 0).comp hinv
              rw [ENNReal.zero_rpow_of_pos hs_pos] at hrpow
              simpa using ENNReal.Tendsto.const_mul hrpow (Or.inr ENNReal.ofNat_ne_top)
            exact htend.liminf_eq
    have hliminf_ae : ∀ᵐ input ∂law, Filter.liminf (fun N => G N input) Filter.atTop = 0 := by
      have hmeas_liminf : Measurable (fun input => Filter.liminf (fun N => G N input) Filter.atTop) :=
        Measurable.liminf hG_meas
      exact (lintegral_eq_zero_iff hmeas_liminf).mp hliminf_int
    filter_upwards [hgood_all, hliminf_ae] with input hgood hlim0
    have hle_liminf : μH[s] (A input) ≤ Filter.liminf (fun N => G N input) Filter.atTop := by
      rw [Measure.hausdorffMeasure_apply]
      refine iSup₂_le fun r hr => ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (N₀ : ℝ≥0∞)⁻¹ ≤ r := by
        by_cases hrtop : r = ⊤
        · exact ⟨1, le_rfl, by simp [hrtop]⟩
        · obtain ⟨n, hn⟩ := exists_nat_gt (r.toReal)⁻¹
          refine ⟨max 1 n, le_max_left _ _, ?_⟩
          have hrpos : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt hr) hrtop
          let M : ℕ := max 1 n
          have hMpos : 0 < M := by omega
          have h1 : (r.toReal)⁻¹ < (M : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast le_max_right 1 n)
          rw [← ENNReal.ofReal_toReal hrtop]
          have h2 : (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((M : ℝ)⁻¹) := by
            rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hMpos), ENNReal.ofReal_natCast]
          change (M : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal r.toReal
          rw [h2]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_le_comm₀ (by exact_mod_cast hMpos) hrpos]
          exact le_of_lt h1
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hN1 : 1 ≤ N := hN₀.1.trans hN
      have hN_inv_le : (N : ℝ≥0∞)⁻¹ ≤ r :=
        (ENNReal.inv_le_inv.mpr (by exact_mod_cast hN)).trans hN₀.2
      classical
      let cov : ℕ → Set ℝ := fun n =>
        if h : n < N then
          if input ∈ E_int N ⟨n, h⟩ then Set.Ico (subA N ⟨n, h⟩) (subB N ⟨n, h⟩) else ∅
        else ∅
      have hcov_sub : A input ⊆ ⋃ n : ℕ, cov n := by
        intro t ht
        rcases ht with ⟨htI, htbwd, htfwd⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        let n : ℕ := Nat.floor ((t - (m : ℝ)) * (N : ℝ))
        have htm0 : 0 ≤ t - (m : ℝ) := sub_nonneg.mpr htI.1
        have htm1 : t - (m : ℝ) < 1 := by linarith [htI.2]
        have hn_lt : n < N := by
          rw [Nat.floor_lt (mul_nonneg htm0 (le_of_lt hNpos))]
          nlinarith
        have ht_in : t ∈ Set.Ico (subA N ⟨n, hn_lt⟩) (subB N ⟨n, hn_lt⟩) := by
          constructor
          · simp only [subA]
            have hfl : (n : ℝ) ≤ (t - (m : ℝ)) * (N : ℝ) := Nat.floor_le (mul_nonneg htm0 (le_of_lt hNpos))
            have hdiv : (n : ℝ) / (N : ℝ) ≤ t - (m : ℝ) := (div_le_iff₀ hNpos).mpr hfl
            linarith
          · simp only [subB]
            have hfl : (t - (m : ℝ)) * (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one _
            have hdiv : t - (m : ℝ) < ((n + 1 : ℕ) : ℝ) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr hfl
            linarith
        have hgood_bwd : goodSiteClocks N (bwdSites x₁ y₁ N) (subA N ⟨n, hn_lt⟩) (subB N ⟨n, hn_lt⟩) input := by
          intro i
          let B : ℕ := Int.natAbs m + 2
          have hleB : (if 0 ≤ subA N ⟨n, hn_lt⟩ then subB N ⟨n, hn_lt⟩ else -subA N ⟨n, hn_lt⟩) ≤ (B : ℝ) := by
            have h1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast le_of_lt hn_lt)
            have h2 : ((n + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hn_lt)
            have h3 : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
            have hm_le : (m : ℝ) ≤ (Int.natAbs m : ℝ) := by
              have h : m ≤ (Int.natAbs m : ℤ) := Int.le_natAbs
              have h' : (m : ℝ) ≤ ((Int.natAbs m : ℤ) : ℝ) := Int.cast_le.mpr h
              simpa using h'
            have hnm_le : -(m : ℝ) ≤ (Int.natAbs m : ℝ) := by
              have h : -m ≤ (Int.natAbs m : ℤ) := by omega
              have h' : ((-m : ℤ) : ℝ) ≤ ((Int.natAbs m : ℤ) : ℝ) := Int.cast_le.mpr h
              simpa using h'
            by_cases ha : 0 ≤ subA N ⟨n, hn_lt⟩
            · simp only [ha, ↓reduceIte, subB, B]; push_cast at h2 ⊢; linarith
            · simp only [ha, ↓reduceIte, subA, B]; push_cast; linarith
          refine (hgood (bwdSites x₁ y₁ N i) (decide (0 ≤ subA N ⟨n, hn_lt⟩)) B).subset fun k hk => ?_
          by_cases ha : 0 ≤ subA N ⟨n, hn_lt⟩
          · simp only [ringSet, ha, decide_true, ↓reduceIte, Set.mem_ofPred_eq] at hk ⊢
            exact hk.trans (by simpa [ha] using hleB)
          · simp only [ringSet, ha, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hk ⊢
            exact lt_of_lt_of_le hk (by simpa [ha] using hleB)
        have hgood_fwd : goodSiteClocks N (fwdSites x₂ y₂ N) (subA N ⟨n, hn_lt⟩) (subB N ⟨n, hn_lt⟩) input := by
          intro i
          let B : ℕ := Int.natAbs m + 2
          have hleB : (if 0 ≤ subA N ⟨n, hn_lt⟩ then subB N ⟨n, hn_lt⟩ else -subA N ⟨n, hn_lt⟩) ≤ (B : ℝ) := by
            have h2 : ((n + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hn_lt)
            have h3 : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
            have hm_le : (m : ℝ) ≤ (Int.natAbs m : ℝ) := by
              have h : m ≤ (Int.natAbs m : ℤ) := Int.le_natAbs
              have h' : (m : ℝ) ≤ ((Int.natAbs m : ℤ) : ℝ) := Int.cast_le.mpr h
              simpa using h'
            have hnm_le : -(m : ℝ) ≤ (Int.natAbs m : ℝ) := by
              have h : -m ≤ (Int.natAbs m : ℤ) := by omega
              have h' : ((-m : ℤ) : ℝ) ≤ ((Int.natAbs m : ℤ) : ℝ) := Int.cast_le.mpr h
              simpa using h'
            by_cases ha : 0 ≤ subA N ⟨n, hn_lt⟩
            · simp only [ha, ↓reduceIte, subB, B]; push_cast at h2 ⊢; linarith
            · simp only [ha, ↓reduceIte, subA, B]; push_cast; linarith
          refine (hgood (fwdSites x₂ y₂ N i) (decide (0 ≤ subA N ⟨n, hn_lt⟩)) B).subset fun k hk => ?_
          by_cases ha : 0 ≤ subA N ⟨n, hn_lt⟩
          · simp only [ringSet, ha, decide_true, ↓reduceIte, Set.mem_ofPred_eq] at hk ⊢
            exact hk.trans (by simpa [ha] using hleB)
          · simp only [ringSet, ha, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hk ⊢
            exact lt_of_lt_of_le hk (by simpa [ha] using hleB)
        have hab : subA N ⟨n, hn_lt⟩ < subB N ⟨n, hn_lt⟩ := by
          simp only [subA, subB]
          have h1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith [div_lt_div_of_pos_right h1 hNpos]
        obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ :=
          exists_rat_same_siteIndex (bwdSites x₁ y₁ N) hab (hsign_j N ⟨n, hn_lt⟩) input hgood_bwd ht_in
        obtain ⟨q₂, hq₂_mem, hq₂_eq⟩ :=
          exists_rat_same_siteIndex (fwdSites x₂ y₂ N) hab (hsign_j N ⟨n, hn_lt⟩) input hgood_fwd ht_in
        have hmem_E : input ∈ E_int N ⟨n, hn_lt⟩ := by
          refine ⟨⟨hgood_bwd, q₁, hq₁_mem, ?_⟩, ⟨hgood_fwd, q₂, hq₂_mem, ?_⟩⟩
          · intro k
            have := (bwdWalk_iff_walkCond (weights input t) x₁ y₁ N).mp (htbwd N) k
            simpa [weights_eq_siteIndex, hq₁_eq] using this
          · intro k
            have := (fwdWalk_iff_walkCond (weights input t) x₂ y₂ N).mp (htfwd N) k
            simpa [weights_eq_siteIndex, hq₂_eq] using this
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        simp only [cov, hn_lt, ↓reduceDIte, hmem_E, ↓reduceIte]
        exact ht_in
      have hcov_diam : ∀ n : ℕ, Metric.ediam (cov n) ≤ (N : ℝ≥0∞)⁻¹ := by
        intro n
        by_cases hn : n < N
        · by_cases hE : input ∈ E_int N ⟨n, hn⟩
          · simp only [cov, hn, ↓reduceDIte, hE, ↓reduceIte]
            have hle : Metric.ediam (Set.Ico (subA N ⟨n, hn⟩) (subB N ⟨n, hn⟩)) ≤
                ENNReal.ofReal (subB N ⟨n, hn⟩ - subA N ⟨n, hn⟩) := by
              refine (Metric.ediam_mono Set.Ico_subset_Icc_self).trans ?_
              rw [Real.ediam_Icc]
            have hlen : subB N ⟨n, hn⟩ - subA N ⟨n, hn⟩ = (N : ℝ)⁻¹ := by
              simp only [subA, subB]; push_cast; ring
            rw [hlen, ENNReal.ofReal_inv_of_pos (by exact_mod_cast (by omega : 0 < N)),
              ENNReal.ofReal_natCast] at hle
            exact hle
          · simp [cov, hn, hE]
        · simp [cov, hn]
      refine iInf₂_le_of_le cov hcov_sub ?_
      refine iInf_le_of_le (fun n => (hcov_diam n).trans hN_inv_le) ?_
      have htsum_eq : ∑' n : ℕ, ⨆ (_ : (cov n).Nonempty), Metric.ediam (cov n) ^ s =
          ∑ n ∈ Finset.range N, ⨆ (_ : (cov n).Nonempty), Metric.ediam (cov n) ^ s := by
        refine tsum_eq_sum fun n hn => ?_
        have hge : ¬ n < N := by simpa [Finset.mem_range] using hn
        simp [cov, hge]
      rw [htsum_eq, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hE : input ∈ E_int N j
      · simp only [Set.indicator_of_mem hE, mul_one]
        refine iSup_le fun _ => ?_
        exact ENNReal.rpow_le_rpow (hcov_diam j.1) (le_of_lt hs_pos)
      · have hempty : cov j.1 = ∅ := by simp [cov, j.2, hE]
        simp [hempty, hE]
    rw [hlim0] at hle_liminf
    exact nonpos_iff_eq_zero.mp hle_liminf
  have hhaus_all : ∀ᵐ input ∂law, ∀ q : ℕ, μH[(1 / ((q : ℝ) + 1))] (A input) = 0 :=
    ae_all_iff.mpr hhaus
  filter_upwards [hhaus_all] with input hq
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  obtain ⟨q, hq_lt⟩ := exists_nat_gt ((ε : ℝ))⁻¹
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let d : NNReal := ⟨1 / ((q : ℝ) + 1), by positivity⟩
  have hd_ne : μH[(d : ℝ)] (A input) ≠ ⊤ := by
    rw [show (d : ℝ) = 1 / ((q : ℝ) + 1) from rfl, hq q]
    exact ENNReal.zero_ne_top
  have hdim_le : dimH (A input) ≤ (d : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hd_ne
  refine hdim_le.trans ?_
  have hd_le : d ≤ ε := by
    change (1 / ((q : ℝ) + 1) : ℝ) ≤ (ε : ℝ)
    have hq1 : ((ε : ℝ))⁻¹ < (q : ℝ) + 1 := lt_trans hq_lt (by linarith)
    rw [one_div, inv_le_comm₀ (by positivity) hεpos]
    exact le_of_lt hq1
  exact_mod_cast hd_le

lemma horizontal_strip_dimH_eq_zero_ae :
    ∀ᵐ input ∂law,
      dimH {t : ℝ | ∃ path : ℤ → Site,
        NontrivialBigeodesic (weights input t) path ∧
        (Set.range (fun j : ℤ => (path j).2)).Finite} = 0 := by
  let P : Type := {p : ℤ × ℤ × ℤ × ℤ × ℤ // p.1 ≤ p.2.2.1 ∧ p.2.1 ≤ p.2.2.2.1}
  have hall : ∀ᵐ input ∂law, ∀ p : P,
      dimH {t : ℝ | t ∈ Set.Ico (p.1.2.2.2.2 : ℝ) ((p.1.2.2.2.2 : ℝ) + 1) ∧
        (∀ N : ℕ, bwdWalk (weights input t) p.1.1 p.1.2.1 N) ∧
        (∀ N : ℕ, fwdWalk (weights input t) p.1.2.2.1 p.1.2.2.2.1 N)} = 0 := by
    rw [ae_all_iff]
    intro p
    exact dimH_fixed_params_eq_zero_ae p.2.1 p.2.2 p.1.2.2.2.2
  filter_upwards [hall] with input hinput
  have hsub : {t : ℝ | ∃ path : ℤ → Site,
      NontrivialBigeodesic (weights input t) path ∧
      (Set.range (fun j : ℤ => (path j).2)).Finite} ⊆
      ⋃ p : P, {t : ℝ | t ∈ Set.Ico (p.1.2.2.2.2 : ℝ) ((p.1.2.2.2.2 : ℝ) + 1) ∧
        (∀ N : ℕ, bwdWalk (weights input t) p.1.1 p.1.2.1 N) ∧
        (∀ N : ℕ, fwdWalk (weights input t) p.1.2.2.1 p.1.2.2.2.1 N)} := by
    rintro t ⟨path, hbg, hfin⟩
    obtain ⟨x₁, y₁, x₂, y₂, hx, hy, hbwd, hfwd⟩ := horizontal_strip_gives_walks hbg hfin
    let m : ℤ := Int.floor t
    refine Set.mem_iUnion.mpr ⟨⟨(x₁, y₁, x₂, y₂, m), hx, hy⟩, ?_⟩
    exact ⟨⟨Int.floor_le t, Int.lt_floor_add_one t⟩, hbwd, hfwd⟩
  rw [← nonpos_iff_eq_zero]
  calc dimH {t : ℝ | ∃ path : ℤ → Site,
        NontrivialBigeodesic (weights input t) path ∧
        (Set.range (fun j : ℤ => (path j).2)).Finite}
      ≤ dimH (⋃ p : P, {t : ℝ | t ∈ Set.Ico (p.1.2.2.2.2 : ℝ) ((p.1.2.2.2.2 : ℝ) + 1) ∧
          (∀ N : ℕ, bwdWalk (weights input t) p.1.1 p.1.2.1 N) ∧
          (∀ N : ℕ, fwdWalk (weights input t) p.1.2.2.1 p.1.2.2.2.1 N)}) := dimH_mono hsub
    _ = ⨆ p : P, dimH {t : ℝ | t ∈ Set.Ico (p.1.2.2.2.2 : ℝ) ((p.1.2.2.2.2 : ℝ) + 1) ∧
          (∀ N : ℕ, bwdWalk (weights input t) p.1.1 p.1.2.1 N) ∧
          (∀ N : ℕ, fwdWalk (weights input t) p.1.2.2.1 p.1.2.2.2.1 N)} := dimH_iUnion _
    _ = 0 := by simp_rw [hinput]; simp

theorem main : OMA.R_arxiv_2504_12293_R1.H1 := by
  have hhoriz := horizontal_strip_dimH_eq_zero_ae
  have hvert : ∀ᵐ input ∂law,
      dimH {t : ℝ | ∃ path : ℤ → Site,
        NontrivialBigeodesic (weights input t) path ∧
        (Set.range (fun j : ℤ => (path j).1)).Finite} = 0 := by
    have hpull := measurePreserving_swapSample.quasiMeasurePreserving.ae hhoriz
    filter_upwards [hpull] with input hswap
    have heq : {t : ℝ | ∃ path : ℤ → Site,
        NontrivialBigeodesic (weights input t) path ∧
        (Set.range (fun j : ℤ => (path j).1)).Finite} =
        {t : ℝ | ∃ path : ℤ → Site,
          NontrivialBigeodesic (weights (swapSample input) t) path ∧
          (Set.range (fun j : ℤ => (path j).2)).Finite} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨path, hbg, hfin⟩
        refine ⟨fun j => Prod.swap (path j), ?_, ?_⟩
        · have hw : weights (swapSample input) t = fun z => weights input t (Prod.swap z) :=
            funext (weights_swapSample input t)
          rw [hw]
          exact nontrivialBigeodesic_swap hbg
        · simpa using hfin
      · rintro ⟨path, hbg, hfin⟩
        refine ⟨fun j => Prod.swap (path j), ?_, ?_⟩
        · have hw : weights input t = fun z => weights (swapSample input) t (Prod.swap z) := by
            funext z; rw [weights_swapSample, Prod.swap_swap]
          rw [hw]
          exact nontrivialBigeodesic_swap hbg
        · simpa using hfin
    rw [heq]
    exact hswap
  filter_upwards [hhoriz, hvert] with input hh hv
  have hunion : {t : ℝ | ∃ path : ℤ → Site,
      NontrivialBigeodesic (weights input t) path ∧
      ((Set.range (fun j : ℤ => (path j).2)).Finite ∨
        (Set.range (fun j : ℤ => (path j).1)).Finite)} =
      {t : ℝ | ∃ path : ℤ → Site,
        NontrivialBigeodesic (weights input t) path ∧
        (Set.range (fun j : ℤ => (path j).2)).Finite} ∪
      {t : ℝ | ∃ path : ℤ → Site,
        NontrivialBigeodesic (weights input t) path ∧
        (Set.range (fun j : ℤ => (path j).1)).Finite} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨path, hbg, h | h⟩
      · exact Or.inl ⟨path, hbg, h⟩
      · exact Or.inr ⟨path, hbg, h⟩
    · rintro (⟨path, hbg, h⟩ | ⟨path, hbg, h⟩)
      · exact ⟨path, hbg, Or.inl h⟩
      · exact ⟨path, hbg, Or.inr h⟩
  rw [hunion, dimH_union, hh, hv, max_self]

end OMA.P_arxiv_2504_12293_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_12293_R1.H1 :=
  OMA.P_arxiv_2504_12293_R1_H1.main
