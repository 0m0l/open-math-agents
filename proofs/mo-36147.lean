import OMAStatements.S_mo_36147
import Mathlib

/-!
# A product of real lines with two sum bases

The coordinate vectors give a sum basis of a product indexed by a set of cardinality
`𝔠`. We construct a Hamel basis in the same product by transfinite recursion.
For each vector outside the span of the earlier choices, we adjoin two vectors
whose difference is that vector. Both new vectors lie above a common
coordinatewise lower bound. The lower bounds are chosen so that an infinite
support always has a coordinate at which infinitely many terms have absolute
value at least one. Thus every summable expansion in the Hamel basis has finite
support. Since the product has cardinality `2 ^ 𝔠`, this basis must be larger.
-/

namespace H36147
open OMA.S_mo_36147
open scoped Classical

/-- The coordinate vectors of a product of real lines. -/
def coordB (I : Type) [DecidableEq I] : Set (I → ℝ) := Set.range (fun i : I => Pi.single i (1 : ℝ))

lemma coord_apply (I : Type) [DecidableEq I] (b : coordB I) (j : I) :
    (b : I → ℝ) j = if (b : I → ℝ) = Pi.single j 1 then 1 else 0 := by
  obtain ⟨_, i, rfl⟩ := b
  by_cases h : i = j
  · subst h; simp
  · have : (Pi.single i (1:ℝ) : I → ℝ) ≠ Pi.single j 1 := by
      intro e
      have := congrFun e j
      simp [Ne.symm h] at this
    simp [this, Ne.symm h]

lemma hasSum_coord (I : Type) [DecidableEq I] (f : coordB I → ℝ) (j : I) :
    HasSum (fun b : coordB I => f b * (b : I → ℝ) j) (f ⟨Pi.single j 1, j, rfl⟩) := by
  have : (fun b : coordB I => f b * (b : I → ℝ) j) =
      fun b => if b = ⟨Pi.single j 1, j, rfl⟩ then f ⟨Pi.single j 1, j, rfl⟩ else 0 := by
    funext b
    rw [coord_apply]
    by_cases h : (b : I → ℝ) = Pi.single j 1
    · have hb : b = ⟨Pi.single j 1, j, rfl⟩ := Subtype.ext h
      simp [hb]
    · have hb : b ≠ ⟨Pi.single j 1, j, rfl⟩ := fun e => h (congrArg Subtype.val e)
      simp [h, hb]
  rw [this]
  exact hasSum_ite_eq _ _

lemma coord_isSumBasis (I : Type) [DecidableEq I] : IsSumBasis ℝ (coordB I) := by
  constructor
  · intro f hf b
    obtain ⟨_, j, rfl⟩ := b
    have h1 := Pi.hasSum.mp hf j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    exact (hasSum_coord I f j).unique h1
  · intro v
    refine ⟨fun b => v (Classical.choose b.2), ?_⟩
    rw [Pi.hasSum]
    intro j
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hasSum_coord I (fun b => v (Classical.choose b.2)) j
    convert this using 1
    have hc := Classical.choose_spec (⟨Pi.single j 1, j, rfl⟩ : coordB I).2
    have : Classical.choose (⟨Pi.single j 1, j, rfl⟩ : coordB I).2 = j := by
      have := congrFun hc j
      by_contra hne
      simp [hne] at this
    simp only [this]

lemma coord_card (I : Type) [DecidableEq I] : Cardinal.mk (coordB I) = Cardinal.mk I := by
  rw [coordB, Cardinal.mk_range_eq]
  intro i j h
  have := congrFun h j
  by_contra hne
  simp [hne] at this

open Cardinal Set Submodule Filter

/- Each coordinate records a countable list of test points, distinct restrictions, and
   the values assigned to those restrictions. -/
abbrev Coord := (ℕ × ℕ → ℝ) × (ℕ → ℕ × ℕ → Bool) × (ℕ → ℝ)
abbrev Vec := Coord → ℝ
abbrev Label := ℝ → Bool

noncomputable def pattern (p : Label) (i : Coord) : ℝ :=
  if h : ∃ n, (fun k => p (i.1 k)) = i.2.1 n then i.2.2 (Classical.choose h) else 0

lemma pattern_values (p : ℕ → Label) (hp : Function.Injective p) (a : ℕ → ℝ) :
    ∃ i : Coord, ∀ n, pattern (p n) i = a n := by
  classical
  have hd (n m : ℕ) (h : n ≠ m) : ∃ x, p n x ≠ p m x := by
    by_contra! hh
    exact h (hp (funext hh))
  let q : ℕ × ℕ → ℝ := fun k =>
    if h : k.1 ≠ k.2 then Classical.choose (hd _ _ h) else 0
  let r : ℕ → ℕ × ℕ → Bool := fun n k => p n (q k)
  have hr : Function.Injective r := by
    intro n m he
    by_contra hn
    have hc := congrFun he (n, m)
    change p n (q (n, m)) = p m (q (n, m)) at hc
    simp only [q, dif_pos hn] at hc
    exact Classical.choose_spec (hd _ _ hn) hc
  refine ⟨(q, r, a), fun n => ?_⟩
  have h : ∃ m, r n = r m := ⟨n, rfl⟩
  change (if h : ∃ m, r n = r m then a (Classical.choose h) else 0) = a n
  rw [dif_pos h, ← hr (Classical.choose_spec h)]

lemma card_coord : Cardinal.mk Coord = 𝔠 := by
  unfold Coord
  simp only [mk_prod, mk_arrow, lift_id, mk_bool, mk_nat, Cardinal.mk_real]
  rw [aleph0_mul_aleph0, two_power_aleph0, continuum_power_aleph0,
    mul_eq_self aleph0_le_continuum, mul_eq_self aleph0_le_continuum]

lemma card_label : Cardinal.mk Label = 2 ^ 𝔠 := by
  simp [Label, Cardinal.mk_real]

lemma card_vec : Cardinal.mk Vec = 2 ^ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id, card_coord, Cardinal.mk_real, ← two_power_aleph0,
    ← power_mul, two_power_aleph0, mul_eq_right aleph0_le_continuum aleph0_le_continuum aleph0_ne_zero]

lemma continuum_lt_vec : 𝔠 < Cardinal.mk Vec := by
  rw [card_vec]
  exact cantor _

lemma span_card_le {J : Type} (f : J → Vec) :
    Cardinal.mk (span ℝ (Set.range f)) ≤ max 𝔠 (Cardinal.mk J) := by
  classical
  by_cases h : Nonempty J
  · let := h
    calc
      _ ≤ Cardinal.mk (J →₀ ℝ) := by
        rw [← Finsupp.range_linearCombination]
        exact Cardinal.mk_le_of_surjective (LinearMap.range_eq_top.mp
          (Finsupp.linearCombination ℝ f).range_rangeRestrict)
      _ = _ := by rw [mk_finsupp_of_infinite', Cardinal.mk_real, max_comm]
  · have : IsEmpty J := not_nonempty_iff.mp h
    simpa [Set.range_eq_empty] using one_le_aleph0.trans aleph0_le_continuum

lemma span_proper {J : Type} (f : J → Vec) (hJ : Cardinal.mk J < Cardinal.mk Vec) :
    span ℝ (Set.range f) ≠ ⊤ := by
  intro h
  have hc := (span_card_le f).trans_lt (max_lt continuum_lt_vec hJ)
  rw [h] at hc
  exact (not_lt_of_ge (Cardinal.mk_le_of_injective (f := fun v : Vec =>
    (⟨v, Submodule.mem_top⟩ : (⊤ : Submodule ℝ Vec))) (fun _ _ h => congrArg Subtype.val h))) hc

lemma cone_not_subset (W : Submodule ℝ Vec) (hW : W ≠ ⊤) (p : Vec) :
    ∃ x : Vec, p ≤ x ∧ x ∉ W := by
  by_contra! h
  apply hW
  rw [eq_top_iff']
  intro x
  have h₁ : (p + x) ⊔ p ∈ W := h _ (le_sup_right)
  have h₂ : ((p + x) ⊔ p) - x ∈ W := h _ (by
    intro i
    change p i ≤ max (p i + x i) (p i) - x i
    linarith [le_max_left (p i + x i) (p i)])
  convert W.sub_mem h₁ h₂ using 1
  abel

abbrev Stage := (Cardinal.mk Vec).ord.ToType

noncomputable def stageVec : Stage ≃ Vec :=
  Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType _))

noncomputable def stageLabel : Stage ≃ Label :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, card_vec, card_label]))

noncomputable def pairVec (j : Stage) (e : Vec) (b : Bool) : Vec :=
  if b then e + stageVec j else e

noncomputable def previous (j : Stage) (f : ∀ k : Stage, k < j → Vec) : Submodule ℝ Vec :=
  span ℝ (Set.range fun x : Set.Iio j × Bool =>
    if f x.1 x.1.property = 0 then 0 else pairVec x.1 (f x.1 x.1.property) x.2)

lemma enlarged_proper (j : Stage) (f : ∀ k : Stage, k < j → Vec) :
    previous j f ⊔ ℝ ∙ stageVec j ≠ ⊤ := by
  classical
  let g : (Set.Iio j × Bool) ⊕ Unit → Vec := Sum.elim
    (fun x => if f x.1 x.1.property = 0 then 0 else pairVec x.1 (f x.1 x.1.property) x.2)
    (fun _ => stageVec j)
  have hc : ℵ₀ ≤ Cardinal.mk Vec := aleph0_le_continuum.trans continuum_lt_vec.le
  have hJ : Cardinal.mk ((Set.Iio j × Bool) ⊕ Unit) < Cardinal.mk Vec := by
    simp only [mk_sum, mk_prod, lift_id, mk_bool, mk_unit]
    exact Cardinal.add_lt_of_lt hc
      (Cardinal.mul_lt_of_lt hc (by simpa using Cardinal.mk_Iio_lt j (by simp))
        ((natCast_lt_aleph0 (n := 2)).trans_le hc)) (one_lt_aleph0.trans_le hc)
  apply ne_top_of_le_ne_top (span_proper g hJ)
  rw [sup_le_iff, previous, span_le, span_le]
  constructor
  · rintro _ ⟨x, rfl⟩
    exact subset_span ⟨Sum.inl x, rfl⟩
  · rintro _ rfl
    exact subset_span ⟨Sum.inr (), rfl⟩

lemma exists_step (j : Stage) (f : ∀ k : Stage, k < j → Vec) :
    ∃ e : Vec, pattern (stageLabel j) + |stageVec j| ≤ e ∧
      e ∉ previous j f ⊔ ℝ ∙ stageVec j :=
  cone_not_subset _ (enlarged_proper j f) _

noncomputable def chooseStep (j : Stage) (f : ∀ k : Stage, k < j → Vec) : Vec :=
  if _h : stageVec j ∈ previous j f then 0 else Classical.choose (exists_step j f)

/- When the stage vector is outside the earlier span, add two vectors with that
   difference. Both dominate the same growth pattern. -/
noncomputable def picked : Stage → Vec :=
  (inferInstance : WellFoundedLT Stage).wf.fix chooseStep

lemma picked_eq (j : Stage) : picked j = chooseStep j (fun k _ => picked k) := by
  unfold picked
  exact WellFounded.fix_eq _ _ _

noncomputable def before (j : Stage) : Submodule ℝ Vec := previous j (fun k _ => picked k)

lemma picked_zero_iff (j : Stage) : picked j = 0 ↔ stageVec j ∈ before j := by
  classical
  rw [picked_eq]
  change chooseStep j (fun k _ => picked k) = 0 ↔ stageVec j ∈ previous j (fun k _ => picked k)
  unfold chooseStep
  split_ifs with h
  · simp [h]
  · have hs := (Classical.choose_spec (exists_step j (fun k _ => picked k))).2
    simpa [h] using (show Classical.choose (exists_step j (fun k _ => picked k)) ≠ 0 from
      fun hz => hs (hz ▸ zero_mem _))

lemma picked_spec {j : Stage} (hj : picked j ≠ 0) :
    pattern (stageLabel j) + |stageVec j| ≤ picked j ∧
    picked j ∉ before j ⊔ ℝ ∙ stageVec j := by
  classical
  have hn : stageVec j ∉ previous j (fun k _ => picked k) :=
    fun h => hj ((picked_zero_iff j).2 h)
  rw [picked_eq]
  simp only [chooseStep, dif_neg hn]
  exact Classical.choose_spec (exists_step j (fun k _ => picked k))

abbrev Active := {j : Stage // picked j ≠ 0} × Bool

noncomputable def screened (a : Active) : Vec := pairVec a.1 (picked a.1) a.2

lemma screened_dom (a : Active) : pattern (stageLabel a.1) ≤ screened a := by
  have h := (picked_spec a.1.property).1
  intro i
  have hi := h i
  change pattern (stageLabel a.1) i + |stageVec a.1 i| ≤ picked a.1 i at hi
  cases hb : a.2
  · simpa [screened, pairVec, hb] using (show pattern (stageLabel a.1) i ≤ picked a.1 i by
      linarith [abs_nonneg (stageVec a.1 i)])
  · simpa [screened, pairVec, hb] using
      (show pattern (stageLabel a.1) i ≤ picked a.1 i + stageVec a.1 i by
        linarith [neg_abs_le (stageVec a.1 i)])

lemma screened_mem_before (a : Active) (j : Stage) (h : a.1.val < j) : screened a ∈ before j := by
  apply subset_span
  exact ⟨(⟨a.1, h⟩, a.2), by simp [screened, a.1.property]⟩

lemma before_le_span (j : Stage) : before j ≤ span ℝ (Set.range screened) := by
  classical
  apply span_le.mpr
  rintro _ ⟨⟨k, b⟩, rfl⟩
  change (if picked k = 0 then 0 else pairVec k (picked k) b) ∈ span ℝ (Set.range screened)
  by_cases hk : picked k = 0
  · simp [hk]
  · rw [if_neg hk]
    exact subset_span ⟨(⟨k, hk⟩, b), rfl⟩

lemma screened_spans : span ℝ (Set.range screened) = ⊤ := by
  apply eq_top_iff'.2
  intro v
  obtain ⟨j, rfl⟩ := stageVec.surjective v
  by_cases hj : picked j = 0
  · exact before_le_span j ((picked_zero_iff j).1 hj)
  · have h₁ := subset_span (R := ℝ) (Set.mem_range_self (f := screened) (⟨j, hj⟩, true))
    have h₀ := subset_span (R := ℝ) (Set.mem_range_self (f := screened) (⟨j, hj⟩, false))
    simpa [screened, pairVec] using (span ℝ (Set.range screened)).sub_mem h₁ h₀

lemma block_independent (j : Stage) (hj : picked j ≠ 0) (a b : ℝ)
    (h : a • picked j + b • (picked j + stageVec j) ∈ before j) :
    a = 0 ∧ b = 0 := by
  have hsum : (a + b) • picked j + b • stageVec j ∈ before j := by
    simpa [add_smul, smul_add, add_assoc] using h
  let U := before j ⊔ ℝ ∙ stageVec j
  have hterm : b • stageVec j ∈ ℝ ∙ stageVec j :=
    Submodule.smul_mem _ _ (subset_span (Set.mem_singleton _))
  have hsmul : (a + b) • picked j ∈ U := by
    have ha : (a + b) • picked j + b • stageVec j ∈ U :=
      (show before j ≤ U from le_sup_left) hsum
    have hb : b • stageVec j ∈ U :=
      (show ℝ ∙ stageVec j ≤ U from le_sup_right) hterm
    simpa using U.sub_mem ha hb
  have he : a + b = 0 := by
    by_contra hn
    exact (picked_spec hj).2 ((U.smul_mem_iff hn).1 hsmul)
  rw [he, zero_smul, zero_add] at hsum
  have hb : b = 0 := by
    by_contra hn
    exact hj ((picked_zero_iff j).2 (((before j).smul_mem_iff hn).1 hsum))
  exact ⟨by simpa [hb] using he, hb⟩

/- A nonzero finite relation would have a greatest stage with nonzero coefficients. -/
lemma screened_independent : LinearIndependent ℝ screened := by
  classical
  rw [linearIndependent_iff']
  intro s g hs x hx
  by_contra hne
  let t := s.filter (fun y => g y ≠ 0)
  have ht : ∑ y ∈ t, g y • screened y = 0 := by
    rw [← hs]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro y hy hyn
      have hyz : g y = 0 := by simpa [t, hy] using hyn
      simp [hyz])
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image (fun y => (y.1.val : Stage))
    ⟨x, Finset.mem_filter.mpr ⟨hx, hne⟩⟩
  let j : Stage := m.1
  let p : Active := (m.1, false)
  let q : Active := (m.1, true)
  let early := t.filter (fun y => y.1.val < j)
  let last := t.filter (fun y => ¬ y.1.val < j)
  have hpq : p ≠ q := by simp [p, q]
  have hlast : last ⊆ {p, q} := by
    intro y hy
    obtain ⟨hyt, hyj⟩ := Finset.mem_filter.mp hy
    have he : y.1 = m.1 := Subtype.ext (le_antisymm (hmax y hyt) (le_of_not_gt hyj))
    rcases y with ⟨k, b⟩
    change k = m.1 at he
    subst k
    cases b <;> simp [p, q]
  let c : Active → ℝ := fun y => if y ∈ last then g y else 0
  have hsplit : (∑ y ∈ early, g y • screened y) +
      (∑ y ∈ last, g y • screened y) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, ht]
  have hsmall : (∑ y ∈ early, g y • screened y) ∈ before j := by
    apply Submodule.sum_mem
    intro y hy
    exact Submodule.smul_mem _ _ (screened_mem_before y j (Finset.mem_filter.mp hy).2)
  have hbig : (∑ y ∈ last, g y • screened y) ∈ before j := by
    rw [← neg_eq_of_add_eq_zero_right hsplit]
    exact (before j).neg_mem hsmall
  have hpair : c p • screened p + c q • screened q ∈ before j := by
    have heq : (∑ y ∈ last, g y • screened y) =
        ∑ y ∈ ({p, q} : Finset Active), c y • screened y := by
      calc
        _ = ∑ y ∈ last, c y • screened y := by
          apply Finset.sum_congr rfl
          intro y hy
          simp [c, hy]
        _ = _ := Finset.sum_subset hlast (by intro y _ hy; simp [c, hy])
    rw [heq, Finset.sum_insert (by simpa using hpq), Finset.sum_singleton] at hbig
    exact hbig
  have hc : c p = 0 ∧ c q = 0 := block_independent j m.1.property (c p) (c q)
    (by simpa [screened, pairVec, p, q, j] using hpair)
  have hm' : m ∈ last := Finset.mem_filter.mpr ⟨hm, lt_irrefl _⟩
  have hcm : c m = 0 := by
    rcases Finset.mem_insert.mp (hlast hm') with he | he
    · simpa [he] using hc.1
    · rw [Finset.mem_singleton] at he
      simpa [he] using hc.2
  exact (Finset.mem_filter.mp hm).2 (by simpa [c, hm'] using hcm)

/- Along any infinite support, a coordinate makes infinitely many individual terms
   have absolute value at least one. -/
lemma coefficients_finite (f : Active → ℝ) (v : Vec)
    (hf : HasSum (fun a => f a • screened a) v) : (Function.support f).Finite := by
  classical
  by_contra hn
  let S := Prod.fst '' Function.support f
  have hS : S.Infinite := by
    intro hs
    apply hn
    refine Set.Finite.of_finite_fibers Prod.fst hs (fun j _ => ?_)
    apply (Set.finite_range (fun b : Bool => (j, b))).subset
    rintro ⟨k, b⟩ ⟨_, hk⟩
    change k = j at hk
    exact ⟨b, by rw [hk]⟩
  let j := hS.natEmbedding S
  have hj (n : ℕ) : ∃ a : Active, a ∈ Function.support f ∧ a.1 = (j n).val :=
    (j n).property
  choose a ha he using hj
  have hinj : Function.Injective (fun n => stageLabel (a n).1) := by
    intro n m h
    apply j.injective
    apply Subtype.ext
    rw [← he n, ← he m]
    exact Subtype.ext (stageLabel.injective h)
  obtain ⟨i, hi⟩ := pattern_values _ hinj (fun n => |f (a n)|⁻¹)
  have hc : HasSum (fun a => f a * screened a i) (v i) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using (Pi.hasSum.mp hf i)
  have ht := (continuous_abs.tendsto (0 : ℝ)).comp hc.summable.tendsto_cofinite_zero
  have hsmall : ∀ᶠ a in Filter.cofinite, |f a * screened a i| < 1 := by
    have hI : ∀ᶠ y : ℝ in nhds |(0 : ℝ)|, y < 1 :=
      Iio_mem_nhds (by norm_num)
    exact ht.eventually hI
  have hfinite : {a : Active | ¬ |f a * screened a i| < 1}.Finite :=
    Filter.mem_cofinite.mp hsmall
  have ha_inj : Function.Injective a := fun _ _ h => hinj (congrArg (fun x : Active => stageLabel x.1) h)
  apply (Set.infinite_range_of_injective ha_inj) (hfinite.subset ?_)
  rintro _ ⟨n, rfl⟩
  change ¬ |f (a n) * screened (a n) i| < 1
  have hpos : 0 < |f (a n)| := abs_pos.mpr (ha n)
  have hdom := screened_dom (a n) i
  change pattern (stageLabel (a n).1) i ≤ screened (a n) i at hdom
  rw [hi] at hdom
  have hmul := mul_le_mul_of_nonneg_left (hdom.trans (le_abs_self _)) hpos.le
  rwa [mul_inv_cancel₀ hpos.ne', ← abs_mul, ← not_lt] at hmul

lemma screened_sum_basis : IsSumBasis ℝ (Set.range screened) := by
  classical
  let e := Equiv.ofInjective screened screened_independent.injective
  constructor
  · intro f hf b
    let g : Active → ℝ := f ∘ e
    have hg : HasSum (fun a => g a • screened a) 0 := e.hasSum_iff.mpr hf
    let s := (coefficients_finite g 0 hg).toFinset
    have hz : ∀ a ∉ s, g a = 0 := by
      intro a ha
      simpa [s, Function.mem_support] using ha
    have hsum : HasSum (fun a => g a • screened a) (∑ a ∈ s, g a • screened a) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by simp [hz a ha]
    have hall := (linearIndependent_iff''.mp screened_independent) s g hz (hsum.unique hg)
    obtain ⟨a, rfl⟩ := e.surjective b
    exact hall a
  · intro v
    obtain ⟨l, hl⟩ := (LinearMap.range_eq_top.mp
      ((Finsupp.range_linearCombination ℝ (v := screened)).trans screened_spans)) v
    refine ⟨fun b => l (e.symm b), e.hasSum_iff.mp ?_⟩
    change HasSum (fun a : Active => l (e.symm (e a)) • screened a) v
    simp only [Equiv.symm_apply_apply]
    have hs : HasSum (fun a => l a • screened a) (∑ a ∈ l.support, l a • screened a) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by simp [Finsupp.notMem_support_iff.mp ha]
    exact (show (∑ a ∈ l.support, l a • screened a) = v from hl) ▸ hs

lemma screened_card_ne : Cardinal.mk (Set.range screened) ≠ Cardinal.mk Coord := by
  intro h
  have hc := span_card_le screened
  rw [screened_spans, ← Cardinal.mk_range_eq screened screened_independent.injective,
    h, card_coord, max_self] at hc
  have hle : Cardinal.mk Vec ≤ Cardinal.mk (⊤ : Submodule ℝ Vec) :=
    Cardinal.mk_le_of_injective (f := fun v : Vec => (⟨v, Submodule.mem_top⟩ : (⊤ : Submodule ℝ Vec)))
      (fun _ _ h => congrArg Subtype.val h)
  exact continuum_lt_vec.not_ge (hle.trans hc)

/- Transport the counterexample to the independent scalar and vector universes. -/
abbrev LiftedReal.{w} := ULift.{w} ℝ

noncomputable abbrev liftedField.{w} : NormedField LiftedReal.{w} :=
  NormedField.induced _ _ (ULift.ringEquiv : LiftedReal.{w} ≃+* ℝ) ULift.down_injective

noncomputable instance liftedRCLike.{w} : RCLike LiftedReal.{w} where
  toDenselyNormedField := {
    liftedField with
    lt_norm_lt := fun x y hx hxy => by
      obtain ⟨z, h₁, h₂⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hxy
      exact ⟨ULift.up z, h₁, h₂⟩ }
  toStarRing := starRingOfComm
  toNormedAlgebra := {
    (inferInstance : Algebra ℝ LiftedReal.{w}) with
    norm_smul_le := fun r x => (norm_mul r x.down).le }
  toCompleteSpace := by
    let := liftedField.{w}
    have hd : Isometry (ULift.down : LiftedReal.{w} → ℝ) := fun _ _ => rfl
    exact (hd.isUniformInducing.completeSpace_congr ULift.down_surjective).mpr inferInstance
  re := (ULift.ringEquiv : LiftedReal.{w} ≃+* ℝ).toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    apply ULift.down_injective
    change z.down + 0 * 0 = z.down
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z x := by change z.down * x.down = z.down * x.down - 0 * 0; simp
  mul_im_ax z x := by change 0 = z.down * 0 + 0 * x.down; simp
  conj_re_ax _ := rfl
  conj_im_ax _ := neg_zero.symm
  conj_I_ax := by change (0 : LiftedReal.{w}) = -0; simp
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    rw [Real.norm_eq_abs, pow_two, ← abs_mul, abs_mul_self, mul_zero, add_zero]
  mul_im_I_ax _ := mul_zero _
  toPartialOrder := inferInstance
  le_iff_re_im := (and_iff_left rfl).symm
  toDecidableEq := Classical.decEq _

noncomputable instance liftedModule.{w,z} : Module LiftedReal.{w} (ULift.{z} Coord → ℝ) :=
  ULift.module

noncomputable def liftVecEquiv.{w} : Vec ≃L[ℝ] (ULift.{w} Coord → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ULift.{w} Coord => ℝ) Equiv.ulift.symm

lemma lift_basis.{w,z} (B : Set Vec) (hB : IsSumBasis ℝ B) :
    IsSumBasis LiftedReal.{w} (liftVecEquiv.{z} '' B) := by
  let E := liftVecEquiv.{z}
  let e := Equiv.Set.image E B E.injective
  change IsSumBasis LiftedReal.{w} (E '' B)
  constructor
  · intro f hf b
    let g : B → ℝ := fun a => (f (e a)).down
    have hg : HasSum (fun a : B => g a • (a : Vec)) 0 := by
      have hh := (e.hasSum_iff.mpr hf).map E.symm.toLinearEquiv.toAddMonoidHom E.symm.continuous
      change HasSum (fun a : B => E.symm (g a • E (a : Vec))) (E.symm 0) at hh
      simpa only [map_smul, E.symm_apply_apply, map_zero] using hh
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ULift.down_injective (hB.1 g hg a)
  · intro v
    obtain ⟨g, hg⟩ := hB.2 (E.symm v)
    refine ⟨fun b => ULift.up (g (e.symm b)), e.hasSum_iff.mp ?_⟩
    have hh := hg.map E.toLinearEquiv.toAddMonoidHom E.continuous
    change HasSum (fun a : B => E (g a • (a : Vec))) (E (E.symm v)) at hh
    simp only [map_smul, E.apply_symm_apply] at hh
    change HasSum (fun a : B => g (e.symm (e a)) • E (a : Vec)) v
    simpa only [Equiv.symm_apply_apply] using hh

lemma lifted_tower.{w,z} : IsScalarTower ℝ LiftedReal.{w} (ULift.{z} Coord → ℝ) where
  smul_assoc a b x := by
    funext i
    change (a * b.down) * x i = a * (b.down * x i)
    exact mul_assoc _ _ _

lemma lifted_continuous_smul.{w,z} : ContinuousSMul LiftedReal.{w} (ULift.{z} Coord → ℝ) where
  continuous_smul := by
    have hd : Isometry (ULift.down : LiftedReal.{w} → ℝ) := fun _ _ => rfl
    exact (hd.continuous.fst').smul continuous_snd

lemma universe_disproof.{w,z} : ¬ (type_of% @OMA.S_mo_36147.main.{w,z}) := by
  classical
  intro H
  let B := coordB Coord
  let C := Set.range screened
  let E := liftVecEquiv.{z}
  have he : Cardinal.mk (E '' B) = Cardinal.mk (E '' C) := by
    refine @H LiftedReal.{w} (ULift.{z} Coord → ℝ) liftedRCLike inferInstance liftedModule
      inferInstance lifted_tower inferInstance inferInstance ?_ inferInstance inferInstance
      inferInstance (E '' B) (E '' C)
      (lift_basis B (coord_isSumBasis Coord)) (lift_basis C screened_sum_basis)
    exact lifted_continuous_smul
  apply screened_card_ne
  rw [← coord_card Coord]
  change Cardinal.mk C = Cardinal.mk B
  apply Cardinal.lift_injective
  calc
    Cardinal.lift.{z} (Cardinal.mk C) = Cardinal.lift.{0} (Cardinal.mk (E '' C)) :=
      (Cardinal.mk_image_eq_lift E C E.injective).symm
    _ = Cardinal.lift.{0} (Cardinal.mk (E '' B)) :=
      congrArg (fun c : Cardinal.{z} => Cardinal.lift.{0} c) he.symm
    _ = Cardinal.lift.{z} (Cardinal.mk B) :=
      Cardinal.mk_image_eq_lift E B E.injective

end H36147

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_36147.main) := by
  exact H36147.universe_disproof

