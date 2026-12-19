import OMAStatements.S_mo_131045

open scoped commutatorElement

private theorem criterion (G : Type) [Group G] :
    (∀ M : Subgroup G, IsCoatom M →
      (Subgroup.center M).map M.subtype = Subgroup.center G) ↔
    (∀ M : Subgroup G, IsCoatom M → Subgroup.center G ≤ M) ∧
      (∀ x : G, x ∉ Subgroup.center G →
        ¬ IsCoatom (Subgroup.centralizer ({x} : Set G))) := by
  constructor
  · intro h
    constructor
    · intro M hM x hx
      rw [← h M hM] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    · intro x hx hC
      let C := Subgroup.centralizer ({x} : Set G)
      have hxC : x ∈ C := Subgroup.mem_centralizer_iff.mpr (by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy])
      apply hx
      rw [← h C hC]
      refine ⟨⟨x, hxC⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
      intro y
      apply Subtype.ext
      exact (Subgroup.mem_centralizer_iff.mp y.property x (by simp)).symm
  · rintro ⟨hz, hc⟩ M hM
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_contra hn
      have hle : M ≤ Subgroup.centralizer ({(y : G)} : Set G) := by
        intro z hzM
        apply Subgroup.mem_centralizer_iff.mpr
        intro a ha
        rw [Set.mem_singleton_iff.mp ha]
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z, hzM⟩)).symm
      rcases hM.le_iff.mp hle with htop | heq
      · apply hn
        refine Subgroup.mem_center_iff.mpr fun z => ?_
        exact (Subgroup.mem_centralizer_iff.mp
          (htop.symm ▸ (Subgroup.mem_top z)) _ (by simp)).symm
      · exact hc (y : G) hn (heq.symm ▸ hM)
    · intro hx
      refine ⟨⟨x, hz M hM hx⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
      intro y
      exact Subtype.ext (Subgroup.mem_center_iff.mp hx (y : G))

/-- The six strict upper triangular entries, in the order 12, 23, 34, 13, 24, 14. -/
private structure UT (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

namespace UT

variable {K : Type}

private theorem eq_of_entries {x y : UT K}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) (he : x.e = y.e) (hf : x.f = y.f) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hf
  rfl

private def coordinates : UT K ≃ K × K × K × K × K × K where
  toFun x := (x.a, x.b, x.c, x.d, x.e, x.f)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl

private instance [Finite K] : Finite (UT K) := Finite.of_equiv _ coordinates.symm

section Ring

variable [CommRing K]

private def unit : UT K := ⟨0, 0, 0, 0, 0, 0⟩

private def product (x y : UT K) : UT K :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d + x.a * y.b,
    x.e + y.e + x.b * y.c, x.f + y.f + x.a * y.e + x.d * y.c⟩

private def inverse (x : UT K) : UT K :=
  ⟨-x.a, -x.b, -x.c, -x.d + x.a * x.b, -x.e + x.b * x.c,
    -x.f + x.a * x.e + x.d * x.c - x.a * x.b * x.c⟩

private instance : Group (UT K) where
  one := unit
  mul := product
  inv := inverse
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    apply eq_of_entries <;> (simp only [product]; ring)
  one_mul x := by
    change product unit x = x
    apply eq_of_entries <;> simp [product, unit]
  mul_one x := by
    change product x unit = x
    apply eq_of_entries <;> simp [product, unit]
  inv_mul_cancel x := by
    change product (inverse x) x = unit
    apply eq_of_entries <;> (simp only [product, inverse, unit]; ring)

private theorem mul_def (x y : UT K) : x * y = product x y := rfl
private theorem inv_def (x : UT K) : x⁻¹ = inverse x := rfl

private def first (t : K) : UT K := ⟨t, 0, 0, 0, 0, 0⟩
private def middle (t : K) : UT K := ⟨0, t, 0, 0, 0, 0⟩
private def third (t : K) : UT K := ⟨0, 0, t, 0, 0, 0⟩
private def entry13 (t : K) : UT K := ⟨0, 0, 0, t, 0, 0⟩
private def entry24 (t : K) : UT K := ⟨0, 0, 0, 0, t, 0⟩
private def entry14 (t : K) : UT K := ⟨0, 0, 0, 0, 0, t⟩

private theorem first_sub (s t : K) : (first s)⁻¹ * first t = first (t - s) := by
  apply eq_of_entries <;> simp [mul_def, inv_def, product, inverse, first, sub_eq_add_neg, add_comm]

private theorem middle_sub (s t : K) : (middle s)⁻¹ * middle t = middle (t - s) := by
  apply eq_of_entries <;> simp [mul_def, inv_def, product, inverse, middle, sub_eq_add_neg, add_comm]

private theorem third_sub (s t : K) : (third s)⁻¹ * third t = third (t - s) := by
  apply eq_of_entries <;> simp [mul_def, inv_def, product, inverse, third, sub_eq_add_neg, add_comm]

private theorem entry14_mem_center (t : K) : entry14 t ∈ Subgroup.center (UT K) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply eq_of_entries <;> simp [mul_def, product, entry14, add_comm]

private theorem commutator_12_24 (t : K) : ⁅first (1 : K), entry24 t⁆ = entry14 t := by
  apply eq_of_entries <;>
    simp [commutatorElement_def, mul_def, inv_def, product, inverse, first, entry24, entry14]

private theorem commutator_12_23 : ⁅first (1 : K), middle (1 : K)⁆ = entry13 1 := by
  apply eq_of_entries <;>
    simp [commutatorElement_def, mul_def, inv_def, product, inverse, first, middle, entry13]

end Ring

section Field

variable [Field K]

/-- A nonzero element from each adjacent root subgroup suffices to detect the center. -/
private theorem eq_entry14_of_commute {x : UT K} {r s t : K}
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h₁ : first r * x = x * first r)
    (h₂ : middle s * x = x * middle s)
    (h₃ : third t * x = x * third t) :
    x = entry14 x.f := by
  have hb : x.d + r * x.b = x.d := by
    simpa [mul_def, product, first] using congrArg UT.d h₁
  have he : x.f + r * x.e = x.f := by
    simpa [mul_def, product, first] using congrArg UT.f h₁
  have ha : x.d = x.d + x.a * s := by
    simpa [mul_def, product, middle] using congrArg UT.d h₂
  have hc : x.e + s * x.c = x.e := by
    simpa [mul_def, product, middle] using congrArg UT.e h₂
  have hd : x.f = x.f + x.d * t := by
    simpa [mul_def, product, third] using congrArg UT.f h₃
  apply eq_of_entries
  · exact (mul_eq_zero.mp (add_left_cancel (ha.symm.trans (add_zero _).symm))).resolve_right hs
  · exact (mul_eq_zero.mp (add_left_cancel (hb.trans (add_zero _).symm))).resolve_left hr
  · exact (mul_eq_zero.mp (add_left_cancel (hc.trans (add_zero _).symm))).resolve_left hs
  · exact (mul_eq_zero.mp (add_left_cancel (hd.symm.trans (add_zero _).symm))).resolve_right ht
  · exact (mul_eq_zero.mp (add_left_cancel (he.trans (add_zero _).symm))).resolve_left hr
  · rfl

private theorem eq_entry14_of_center {x : UT K} (h : x ∈ Subgroup.center (UT K)) :
    x = entry14 x.f :=
  eq_entry14_of_commute one_ne_zero one_ne_zero one_ne_zero
    (Subgroup.mem_center_iff.mp h (first 1))
    (Subgroup.mem_center_iff.mp h (middle 1))
    (Subgroup.mem_center_iff.mp h (third 1))

private theorem class_gt_two [Group.IsNilpotent (UT K)] : 2 < Group.nilpotencyClass (UT K) := by
  by_contra! h
  have ht := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h
  have hx : first (1 : K) ∈ Subgroup.upperCentralSeries (UT K) (1 + 1) := by
    rw [show 1 + 1 = (2 : ℕ) by rfl, ht]
    trivial
  have hz := Subgroup.mem_upperCentralSeries_succ_iff.mp hx (middle (1 : K))
  rw [commutator_12_23, Subgroup.upperCentralSeries_one] at hz
  have he := eq_entry14_of_center hz
  exact one_ne_zero (congrArg UT.d he)

end Field
end UT

/-- A normal maximal subgroup of a finite p-group has index p. -/
private theorem maximal_quotient_card {G : Type} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G)
    (M : Subgroup G) (hM : IsCoatom M) [M.Normal] : Nat.card (G ⧸ M) = p := by
  rcases (hG.to_quotient M).card_eq_or_dvd with h1 | hdvd
  · exact (hM.ne_top (QuotientGroup.subgroup_eq_top_of_subsingleton M
      (Nat.card_eq_one_iff_unique.mp h1).1)).elim
  · obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ⧸ M) p (n := 1)
      (by simpa using hdvd)
    have hle := QuotientGroup.le_comap_mk' M H
    rcases hM.le_iff.mp hle with htop | hbot
    · have h : H = ⊤ := by
        apply top_unique
        intro q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        show x ∈ H.comap (QuotientGroup.mk' M)
        rw [htop]
        exact Subgroup.mem_top _
      rw [h, Subgroup.card_top, pow_one] at hH
      exact hH
    · have h : H = ⊥ := by
        apply bot_unique
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hx : x ∈ H.comap (QuotientGroup.mk' M) := hq
        rw [hbot] at hx
        exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
      rw [h, Subgroup.card_bot, pow_one] at hH
      exact (ne_of_gt hp.out.one_lt hH.symm).elim

/-- A root subgroup with more than p elements meets an index-p subgroup nontrivially. -/
private theorem root_meets {G : Type} [Group G] [Finite G]
    {K : Type} [Field K] (M : Subgroup G) [M.Normal]
    (hcard : Nat.card (G ⧸ M) < Nat.card K) (root : K → G)
    (hsub : ∀ s t, (root s)⁻¹ * root t = root (t - s)) :
    ∃ t : K, t ≠ 0 ∧ root t ∈ M := by
  by_contra h
  have hinj : Function.Injective (fun t => QuotientGroup.mk' M (root t)) := by
    intro s t heq
    have hst : (root s)⁻¹ * root t ∈ M := QuotientGroup.eq.mp heq
    rw [hsub] at hst
    have hz : t - s = 0 := by
      by_contra hn
      exact h ⟨t - s, hn, hst⟩
    exact (sub_eq_zero.mp hz).symm
  exact (not_le_of_gt hcard) (Nat.card_le_card_of_injective _ hinj)

private theorem maximal_center {K : Type} [Field K] [Finite K]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p (UT K)) (hsize : p < Nat.card K)
    (M : Subgroup (UT K)) (hM : IsCoatom M) :
    (Subgroup.center M).map M.subtype = Subgroup.center (UT K) := by
  have : Group.IsNilpotent (UT K) := hG.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hq := maximal_quotient_card hG M hM
  have hlt : Nat.card (UT K ⧸ M) < Nat.card K := hq.symm ▸ hsize
  have hcomm : _root_.commutator (UT K) ≤ M :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
      (isCyclic_of_prime_card hq).isMulCommutative
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hrM⟩ := root_meets M hlt UT.first UT.first_sub
    obtain ⟨s, hs, hsM⟩ := root_meets M hlt UT.middle UT.middle_sub
    obtain ⟨t, ht, htM⟩ := root_meets M hlt UT.third UT.third_sub
    have he := UT.eq_entry14_of_commute hr hs ht
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨_, hrM⟩))
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨_, hsM⟩))
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨_, htM⟩))
    rw [show M.subtype y = (y : UT K) from rfl, he]
    exact UT.entry14_mem_center _
  · intro hx
    have hxM : x ∈ M := by
      have he := UT.eq_entry14_of_center hx
      rw [he, ← UT.commutator_12_24]
      exact hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    refine ⟨⟨x, hxM⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp hx (y : UT K))

theorem OMA.solution : type_of% @OMA.S_mo_131045.main := by
  refine ⟨criterion, ?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  have hK : Nat.card K = p ^ 2 := GaloisField.card p 2 (by decide)
  have hG : IsPGroup p (UT K) := by
    apply IsPGroup.of_card (n := 12)
    rw [Nat.card_congr UT.coordinates]
    simp only [Nat.card_prod, hK]
    ring
  have : Group.IsNilpotent (UT K) := hG.isNilpotent
  refine ⟨UT K, inferInstance, inferInstance, hG, UT.class_gt_two, ?_⟩
  apply maximal_center hG
  rw [hK]
  simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
