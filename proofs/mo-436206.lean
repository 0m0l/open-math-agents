import OMAStatements.S_mo_436206
import Mathlib.SetTheory.Cardinal.Continuum

open Cardinal OMA.S_mo_436206

namespace CoverProof

variable {c μ θ : Cardinal.{0}}

def Good {α : Type} (μ : Cardinal.{0}) (F : Set (Set α)) : Prop :=
  (∀ s ∈ F, #s < μ) ∧ ∀ a : Set α, #a < μ → ∃ s ∈ F, a ⊆ s

lemma optimal (c μ : Cardinal.{0}) :
    ∃ F : Set (Set c.out), #F = coveringNumber c μ ∧ Good μ F := by
  unfold coveringNumber
  refine csInf_mem (s := {k | ∃ F : Set (Set c.out), #F = k ∧ Good μ F}) ?_
  let F : Set (Set c.out) := {s | #s < μ}
  exact ⟨#F, F, rfl, fun _ h => h, fun a h => ⟨a, h, Set.Subset.rfl⟩⟩

lemma bound {F : Set (Set c.out)} (h : Good μ F) :
    coveringNumber c μ ≤ #F :=
  csInf_le (OrderBot.bddBelow _) ⟨F, rfl, h⟩

lemma segment {α : Type} (e : α ↪ c.ord.ToType) (hc : ℵ₀ ≤ c)
    (i : c.ord.ToType) : #(e ⁻¹' Set.Iic i) < c := by
  apply (mk_preimage_of_injective e _ e.injective).trans_lt
  have h := mk_Iic_lt i (by rw [mk_ord_toType, Ordinal.type_toType]) (by simpa)
  rwa [mk_ord_toType] at h

lemma unionBound {α ι : Type} (f : ι → Set α) (hc : ℵ₀ ≤ c)
    (hi : #ι ≤ c) (hf : ∀ i, #(f i) ≤ c) : #(⋃ i, f i) ≤ c :=
  (mk_iUnion_le f).trans ((mul_le_mul' hi (ciSup_le' hf)).trans_eq (mul_eq_self hc))

lemma lower (c μ : Cardinal.{0}) (hr : μ.IsRegular) (h : μ ≤ c) :
    c ≤ coveringNumber c μ ∧
    (c.ord.cof < μ → Order.succ c ≤ coveringNumber c μ) := by
  obtain ⟨F, he, hs, ht⟩ := optimal c μ
  rw [← he]
  have hc := hr.aleph0_le.trans h
  have miss (G : Set F) (hg : #G < c) : ∃ x : c.out, ∀ s ∈ G, x ∉ (s : F).val := by
    let f : G → Set c.out := fun s => s.val.val
    have hu : #(⋃ s, f s) < c := by
      rcases h.eq_or_lt with rfl | hl
      · exact (card_iUnion_lt_iff_forall_of_isRegular hr hg).2 fun s => hs _ s.val.property
      · exact (mk_iUnion_le f).trans_lt (lt_of_le_of_lt
          (mul_le_mul' le_rfl (ciSup_le' fun s : G => (hs _ s.val.property).le))
          (mul_lt_of_lt hc hg hl))
    by_contra! hn
    have hu' : (⋃ s, f s) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨s, hg', hx⟩ := hn x
      exact Set.mem_iUnion.mpr ⟨⟨s, hg'⟩, hx⟩
    rw [hu', mk_univ, mk_out] at hu
    exact lt_irrefl _ hu
  constructor
  · by_contra! hf
    obtain ⟨x, hx⟩ := miss Set.univ (by rwa [mk_univ])
    obtain ⟨s, hsf, hxs⟩ := ht {x} (by rw [mk_singleton]; exact one_lt_aleph0.trans_le hr.aleph0_le)
    exact hx ⟨s, hsf⟩ trivial (hxs rfl)
  · intro hl
    rw [Order.succ_le_iff]
    by_contra! hf
    obtain ⟨e⟩ := (le_def F c.ord.ToType).mp (by rwa [mk_ord_toType])
    obtain ⟨I, hi, hi'⟩ := Order.exists_cof_eq c.ord.ToType
    rw [Ordinal.cof_toType] at hi'
    choose x hx using fun i : I => miss _ (segment e hc i.val)
    obtain ⟨s, hsf, hxs⟩ := ht (Set.range x) (mk_range_le.trans_lt (hi'.trans_lt hl))
    obtain ⟨i, hiI, his⟩ := hi (e ⟨s, hsf⟩)
    exact hx ⟨i, hiI⟩ ⟨s, hsf⟩ his (hxs ⟨_, rfl⟩)

lemma powerBound {ν : Cardinal.{0}} (hr : μ.IsRegular) (hc : ℵ₀ ≤ c)
    (hv : ∀ a < μ, a ≤ ν) : coveringNumber c μ ≤ c ^ ν := by
  classical
  have hp : 0 < #c.out := by rw [mk_out]; exact aleph0_pos.trans_le hc
  obtain ⟨y⟩ := mk_ne_zero_iff.mp hp.ne'
  let f : (ν.out → c.out) → Set c.out := fun g =>
    if #(Set.range g) < μ then Set.range g else ∅
  have hf : Good μ (Set.range f) := by
    constructor
    · rintro _ ⟨g, rfl⟩
      unfold f
      split
      · assumption
      · simpa using aleph0_pos.trans_le hr.aleph0_le
    · intro a ha
      rcases a.eq_empty_or_nonempty with rfl | hn
      · exact ⟨_, ⟨fun _ => y, rfl⟩, Set.empty_subset _⟩
      have : Nonempty a := hn.to_subtype
      obtain ⟨e⟩ := (le_def a ν.out).mp (by rw [mk_out]; exact hv _ ha)
      let g : ν.out → c.out := fun i => (Function.invFun e i).val
      have hg : Set.range g = a := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact (Function.invFun e i).property
        · intro hx
          exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨x, hx⟩)⟩
      exact ⟨f g, ⟨g, rfl⟩, by simp [f, hg, ha]⟩
  apply (bound hf).trans
  exact mk_range_le.trans_eq (by rw [← power_def, mk_out, mk_out])

lemma countEq (c : Cardinal.{0}) (hc : 2 ^ ℵ₀ ≤ c) :
    coveringNumber c ℵ₁ = c ^ ℵ₀ := by
  have h := aleph_one_le_continuum.trans hc
  refine le_antisymm (powerBound isRegular_aleph_one (aleph0_lt_aleph_one.le.trans h)
    (fun _ => lt_aleph_one_iff.mp)) ?_
  obtain ⟨F, he, hs, ht⟩ := optimal c ℵ₁
  let f : F → Set (ℕ → c.out) := fun s =>
    Set.range (fun g : ℕ → s.val => fun n => (g n).val)
  have hu : (⋃ s, f s) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨s, hsf, hgs⟩ := ht (Set.range g)
      (lt_aleph_one_iff.mpr (mk_range_le.trans_eq mk_nat))
    exact Set.mem_iUnion.mpr ⟨⟨s, hsf⟩, fun n => ⟨g n, hgs ⟨n, rfl⟩⟩, rfl⟩
  have hl := (lower c ℵ₁ isRegular_aleph_one h).1
  have hb : ∀ i, #(f i) ≤ coveringNumber c ℵ₁ := by
    intro i
    apply mk_range_le.trans
    rw [← power_def, mk_nat]
    exact (power_le_power_right (lt_aleph_one_iff.mp (hs _ i.property))).trans
      (aleph0_power_aleph0.le.trans (hc.trans hl))
  have hu' := unionBound f (aleph0_lt_aleph_one.le.trans (h.trans hl)) he.le hb
  rwa [hu, mk_univ, ← power_def, mk_out, mk_nat] at hu'

lemma restrictCover {α : Type} (S : Set α) {d : Cardinal.{0}} (hd : #S ≤ d)
    (hb : coveringNumber d μ ≤ c) :
    ∃ F : Set (Set α), #F ≤ c ∧ (∀ s ∈ F, #s < μ) ∧
      ∀ a : Set α, a ⊆ S → #a < μ → ∃ s ∈ F, a ⊆ s := by
  obtain ⟨e⟩ := (le_def S d.out).mp (by rwa [mk_out])
  obtain ⟨F, he, hs, ht⟩ := optimal d μ
  let f : Set d.out → Set α := fun s => Subtype.val '' (e ⁻¹' s)
  refine ⟨f '' F, mk_image_le.trans (he.le.trans hb), ?_, ?_⟩
  · rintro _ ⟨s, hsf, rfl⟩
    exact mk_image_le.trans_lt ((mk_preimage_of_injective e s e.injective).trans_lt (hs _ hsf))
  · intro a ha h
    obtain ⟨s, hsf, has⟩ := ht (e '' (Subtype.val ⁻¹' a))
      (mk_image_le.trans_lt ((mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt h))
    exact ⟨_, ⟨s, hsf, rfl⟩, fun x hx =>
      ⟨⟨x, ha hx⟩, has ⟨⟨x, ha hx⟩, hx, rfl⟩, rfl⟩⟩

lemma step (hc : ℵ₀ ≤ c) (hco : μ ≤ c.ord.cof) (hlt : θ < c)
    (ih : ∀ d < c, θ ≤ d → coveringNumber d μ ≤ Order.succ d) :
    coveringNumber c μ ≤ c := by
  obtain ⟨e⟩ := (le_def c.out c.ord.ToType).mp (by rw [mk_out, mk_ord_toType])
  let S := fun i : c.ord.ToType => e ⁻¹' Set.Iic i
  have aux (i : c.ord.ToType) := by
    have h := max_lt hlt (segment e hc i)
    exact restrictCover (S i) (le_max_right θ _) ((ih _ h (le_max_left _ _)).trans
      (Order.succ_le_iff.mpr h))
  choose F hf hs ht using aux
  have hg : Good μ (⋃ i, F i) := by
    constructor
    · intro s h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact hs i s hi
    · intro a ha
      have hn : ¬ IsCofinal (e '' a) := by
        intro h
        have h' := Order.cof_le h
        rw [Ordinal.cof_toType] at h'
        exact (ha.trans_le (hco.trans (h'.trans mk_image_le))).false
      unfold IsCofinal at hn
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      obtain ⟨s, hsf, has⟩ := ht i a (fun x hx => (hi _ ⟨x, hx, rfl⟩).le) ha
      exact ⟨s, Set.mem_iUnion.mpr ⟨i, hsf⟩, has⟩
  exact (bound hg).trans (unionBound F hc (mk_ord_toType c).le hf)

lemma formula (hr : μ.IsRegular) (hm : μ ≤ θ) (hb : coveringNumber θ μ ≤ θ) :
    (∀ c : Cardinal.{0}, θ ≤ c → c.ord.cof < μ →
      coveringNumber c μ ≤ Order.succ c) ↔
    (∀ c : Cardinal.{0}, θ ≤ c →
      coveringNumber c μ = if μ ≤ c.ord.cof then c else Order.succ c) := by
  constructor
  · intro h c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      intro hc
      obtain ⟨hl, hs⟩ := lower c μ hr (hm.trans hc)
      split
      · next hco =>
        refine le_antisymm ?_ hl
        rcases hc.eq_or_lt with rfl | ht
        · exact hb
        apply step (hr.aleph0_le.trans (hm.trans hc)) hco ht
        intro d hd hθ
        rw [ih d hd hθ]
        split
        · exact (Order.lt_succ d).le
        · exact le_rfl
      · next hco =>
        exact le_antisymm (h c hc (lt_of_not_ge hco)) (hs (lt_of_not_ge hco))
  · intro h c hc hl
    rw [h c hc, if_neg hl.not_ge]

lemma base {ν a : Cardinal.{0}} (hr : μ.IsRegular) (hv : ℵ₀ ≤ ν)
    (hm : μ ≤ a ^ ν) (hs : ∀ b < μ, b ≤ ν) :
    coveringNumber (a ^ ν) μ ≤ a ^ ν := by
  apply (powerBound hr (hr.aleph0_le.trans hm) hs).trans
  rw [← power_mul, mul_eq_self hv]

lemma countCof (hc : 2 ^ ℵ₀ ≤ c) : c.ord.cof < ℵ₁ ↔ c.ord.cof = ℵ₀ := by
  have h := aleph0_lt_aleph_one.le.trans (aleph_one_le_continuum.trans hc)
  rw [lt_aleph_one_iff]
  exact ⟨fun hl => hl.antisymm (Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord h))), fun he => he.le⟩

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_436206.main := by
  refine ⟨lower, countEq, ?_, ?_⟩
  · intro κ
    let θ : Cardinal.{0} := (max κ 2) ^ ℵ₀
    have ht : 2 ^ ℵ₀ ≤ θ := power_le_power_right (le_max_right _ _)
    have hm : ℵ₁ ≤ θ := aleph_one_le_continuum.trans ht
    have hr := isRegular_aleph_one
    constructor
    · constructor
      · intro h c hc he
        rw [countEq c (ht.trans hc), h c hc he]
      · intro h c hc he
        rw [← countEq c (ht.trans hc)]
        exact le_antisymm (h c hc he) ((lower c ℵ₁ hr (hm.trans hc)).2
          ((countCof (ht.trans hc)).mpr he))
    · have hb := base (a := max κ 2) (ν := ℵ₀) hr le_rfl hm
        (fun _ => lt_aleph_one_iff.mp)
      refine Iff.trans ?_ (formula hr hm hb)
      exact ⟨fun h c hc he => h c hc ((countCof (ht.trans hc)).mp he),
        fun h c hc he => h c hc ((countCof (ht.trans hc)).mpr he)⟩
  · intro κ μ hr
    let a := max (max κ μ) 2
    have hm : μ ≤ a ^ μ := ((le_max_right κ μ).trans (le_max_left _ 2)).trans
      (self_le_power a (one_lt_aleph0.le.trans hr.aleph0_le))
    exact formula hr hm (base hr hr.aleph0_le hm (fun _ h => h.le))
