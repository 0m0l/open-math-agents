import OMAStatements.S_mo_327169

open OMA.S_mo_327169 Finset

namespace OMA.P_mo_327169

variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P]

lemma mem_support' {a x : P} : a ∈ support x ↔ IsAtom a ∧ a ≤ x := by
  classical
  simp [support, vertices]

lemma support_mono' {x y : P} (h : x ≤ y) : support x ⊆ support y := by
  intro a ha
  obtain ⟨ha, hax⟩ := mem_support'.mp ha
  exact mem_support'.mpr ⟨ha, hax.trans h⟩

lemma atom_fun_inj {t : P} {k : ℕ} (e : Set.Iic t ≃o Finset (Fin k)) :
    Function.Injective (fun i : Fin k => (e.symm {i}).val) := by
  intro i j h
  have he : e.symm ({i} : Finset (Fin k)) = e.symm {j} := Subtype.ext h
  simpa using e.symm.injective he

lemma interval_support {t : P} {k : ℕ} (e : Set.Iic t ≃o Finset (Fin k))
    (w : Set.Iic t) :
    support w.val = (open Classical in (e w).image fun i => (e.symm {i}).val) := by
  classical
  ext a
  rw [mem_support', mem_image]
  constructor
  · rintro ⟨ha, haw⟩
    let av : Set.Iic t := ⟨a, haw.trans w.property⟩
    have hat : IsAtom (e av) := (e.isAtom_iff av).2 (ha.Iic av.property)
    obtain ⟨i, hi⟩ := Finset.isAtom_iff.mp hat
    have hl : e av ≤ e w := e.monotone haw
    rw [hi] at hl
    refine ⟨i, Finset.singleton_subset_iff.mp hl, ?_⟩
    rw [← hi, e.symm_apply_apply]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨IsAtom.of_isAtom_coe_Iic ((e.symm.isAtom_iff _).2 (Finset.isAtom_singleton i)), ?_⟩
    have hl : ({i} : Finset (Fin k)) ≤ e w := Finset.singleton_subset_iff.mpr hi
    simpa using e.symm.monotone hl

lemma interval_rank {t : P} {k : ℕ} (e : Set.Iic t ≃o Finset (Fin k)) :
    rank t = k := by
  classical
  have ht : (⟨t, le_rfl⟩ : Set.Iic t) = ⊤ := rfl
  unfold rank
  rw [show support t = support (⟨t, le_rfl⟩ : Set.Iic t).val from rfl,
    interval_support e, ht, map_top, card_image_of_injective _ (atom_fun_inj e)]
  simp

lemma realize_between (hs : IsSimplicial P) {x t : P} (hxt : x ≤ t)
    {s : Finset P} (hxs : support x ⊆ s) (hst : s ⊆ support t) :
    ∃ z : P, x ≤ z ∧ z ≤ t ∧ support z = s := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := hs t
  let f : Fin k → P := fun i => (e.symm {i}).val
  let u : Finset (Fin k) := univ.filter fun i => f i ∈ s
  let z := e.symm u
  have ht : support t = (univ : Finset (Fin k)).image f := by
    have hh := interval_support e (⊤ : Set.Iic t)
    simpa [f] using hh
  have hu : u.image f = s := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      have hat := hst ha
      rw [ht] at hat
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hat
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ha⟩, rfl⟩
  have hz : support z.val = s := by
    rw [interval_support e]
    change (e (e.symm u)).image f = s
    rw [e.apply_symm_apply, hu]
  have hx : (e (⟨x, hxt⟩ : Set.Iic t)).image f ⊆ u.image f := by
    rw [← hu] at hxs
    simpa only [interval_support e (⟨x, hxt⟩ : Set.Iic t), f] using hxs
  have hle := (image_subset_image_iff (atom_fun_inj e)).mp hx
  refine ⟨z.val, ?_, z.property, hz⟩
  have hh : (⟨x, hxt⟩ : Set.Iic t) ≤ z := e.le_iff_le.mp (by simpa [z] using hle)
  exact hh

lemma maximal_above (kept : Finset P) {x : P} (hx : retained kept x) :
    ∃ z, x ≤ z ∧ MaximalRetained kept z := by
  obtain ⟨z, hxz, hz⟩ := Finite.exists_le_maximal hx
  exact ⟨z, hxz, hz.1, fun y hy hzy => le_antisymm (hz.2 hy hzy) hzy⟩

end OMA.P_mo_327169

open OMA.P_mo_327169

theorem OMA.solution : type_of% @OMA.S_mo_327169.main := by
  classical
  intro P _ _ _ hs
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro pure x y hxy
    let kept := support x ∪ support y
    have hx : retained kept x := subset_union_left
    have hy : retained kept y := subset_union_right
    obtain ⟨t, hxt, ht⟩ := maximal_above kept hx
    obtain ⟨v, hyv, hv⟩ := maximal_above kept hy
    have hr := pure kept t v ht hv
    have hvy : rank y ≤ rank v := card_le_card (support_mono' hyv)
    have hlt : rank x < rank t := by omega
    have hns : ¬ support t ⊆ support x := fun h => (not_le_of_gt hlt) (card_le_card h)
    obtain ⟨a, ha, hax⟩ := not_subset.mp hns
    have hay : a ∈ support y := (mem_union.mp (ht.1 ha)).resolve_left hax
    obtain ⟨z, hxz, _, hz⟩ := realize_between hs hxt
      (s := insert a (support x)) (subset_insert _ _) (insert_subset_iff.mpr ⟨ha, support_mono' hxt⟩)
    exact ⟨a, hay, hax, z, hxz, hz⟩
  · intro aug kept x y hx hy
    have hn : ∀ u v : P, MaximalRetained kept u → MaximalRetained kept v → ¬ rank u < rank v := by
      intro u v hu hv huv
      obtain ⟨a, ha, hna, z, huz, hz⟩ := aug u v huv
      have hzk : retained kept z := by
        unfold retained
        rw [hz]
        exact insert_subset_iff.mpr ⟨hv.1 ha, hu.1⟩
      have he := hu.2 z hzk huz
      subst z
      exact hna (hz.symm ▸ mem_insert_self a (support u))
    exact le_antisymm (le_of_not_gt (hn y x hy hx)) (le_of_not_gt (hn x y hx hy))
  · intro kept x
    constructor
    · intro h a ha hn hl
      exact hn (h (mem_support'.mpr ⟨ha, hl⟩))
    · intro h a ha
      by_contra hn
      exact h a (mem_support'.mp ha).1 hn (mem_support'.mp ha).2
  · intro htop
    have hfull : ∀ kept : Finset P, ∀ x : P, MaximalRetained kept x →
        support x = kept ∩ vertices P := by
      intro kept x hx
      obtain ⟨t, hxt, ht⟩ := maximal_above (vertices P) (x := x)
        (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_support'.mp ha).1⟩)
      have hmax : ∀ y : P, t ≤ y → y = t := by
        intro y hty
        exact ht.2 y (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_support'.mp ha).1⟩) hty
      obtain ⟨e⟩ := htop t hmax
      have hst : support t = vertices P := eq_of_subset_of_card_le ht.1 (by
        change (vertices P).card ≤ rank t
        rw [interval_rank e])
      have hsub : support x ⊆ kept ∩ vertices P := fun a ha =>
        mem_inter.mpr ⟨hx.1 ha, mem_filter.mpr ⟨mem_univ _, (mem_support'.mp ha).1⟩⟩
      obtain ⟨z, hxz, _, hz⟩ := realize_between hs hxt hsub (by rw [hst]; exact inter_subset_right)
      have hzk : retained kept z := by unfold retained; rw [hz]; exact inter_subset_left
      rw [hx.2 z hzk hxz] at hz
      exact hz
    exact ⟨hfull, fun kept x y hx hy => by unfold rank; rw [hfull kept x hx, hfull kept y hy]⟩
