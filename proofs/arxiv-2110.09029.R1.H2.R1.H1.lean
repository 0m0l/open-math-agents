import OMAReductions.R_arxiv_2110_09029_R1_H2_R1

/-!
# Ordered quadratic identities for fixed-point-free automorphisms
Credit: @Cameron-Lyons

For Moens's Conjecture 1.5(b) (arXiv:2110.09029) in degree two with
nonzero constant and linear terms, one can take k = |a₀| |a₁|.
In fact the group is nilpotent of class at most two.

We use the power inverses, the bijectivity of x ↦ x⁻¹ α(x) and the
Fitting-height lemmas of @dynamicwebpaige from the first reduction.
-/

open OMA.S_arxiv_2110_09029 OMA.R_arxiv_2110_09029_R1

open scoped commutatorElement

namespace OMA.QuadraticOrdered

variable {G : Type} [Group G]

/-- Evaluating a product identity at an element and its inverse
allows us to reverse the first two factors. -/
private lemma reverse_three {x y z : G} (h : x * y * z = 1)
    (hi : x⁻¹ * y⁻¹ * z⁻¹ = 1) : Commute x y := by
  have h' : z * (y * x) = 1 := by simpa using congrArg Inv.inv hi
  change x * y = y * x
  exact (eq_inv_of_mul_eq_one_left h).trans (eq_inv_of_mul_eq_one_right h').symm

/-- Polarize the commuting condition at x⁻¹ y. -/
private lemma switch (α : MulAut G) (h : ∀ t, t * α t = α t * t) (x y : G) :
    ⁅α x, y⁆ = ⁅x, α y⁆ := by
  have hh := h (x⁻¹ * y)
  rw [map_mul, map_inv] at hh
  rw [commutatorElement_def, commutatorElement_def]
  calc
    _ = (α x * x) * (x⁻¹ * y * ((α x)⁻¹ * α y)) * (y * α y)⁻¹ := by group
    _ = (x * α x) * ((α x)⁻¹ * α y * (x⁻¹ * y)) * (α y * y)⁻¹ := by
      rw [← h x, h y, hh]
    _ = _ := by group

/-- Expand the same identity at t x. Conjugation by t and by α(t)
agree on every commutator. Their differences exhaust the finite group. -/
private lemma class_two [Finite G] (α : MulAut G)
    (hf : ∀ t, α t = t → t = 1) (h : ∀ t, t * α t = α t * t) :
    Group.IsNilpotent G := by
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, ?_⟩
  change ⁅⁅(⊤ : Subgroup G), ⊤⁆, (⊤ : Subgroup G)⁆ = ⊥
  refine Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr
    (Subgroup.commutator_le.mpr ?_)
  intro x _ y _
  rw [Subgroup.mem_center_iff]
  intro u
  obtain ⟨t, rfl⟩ := (inv_mul_aut_bijective α hf).2 u
  obtain ⟨v, rfl⟩ := α.surjective y
  have he := switch α h (t * x) v
  rw [map_mul, commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_mul_left_eq_conj_mul, switch α h x v, switch α h t v] at he
  have hc := mul_right_cancel he
  calc
    _ = t⁻¹ * (α t * ⁅x, α v⁆ * (α t)⁻¹) * α t := by group
    _ = t⁻¹ * (t * ⁅x, α v⁆ * t⁻¹) * α t := by rw [hc]
    _ = _ := by group

/-- The image of the quadratic in ℚ[X] is a nonzero nonunit. -/
private lemma positive_irr {f : Polynomial ℤ} (hd : f.natDegree = 2) : 1 ≤ irr f := by
  let q := f.map (Int.castRingHom ℚ)
  have hq : q.natDegree = 2 :=
    (Polynomial.natDegree_map_eq_of_injective Int.cast_injective f).trans hd
  have hn : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  apply Multiset.card_pos.mpr
  intro h
  have hu := (UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hn).mp h
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

end OMA.QuadraticOrdered

open OMA.QuadraticOrdered

theorem OMA.solution : OMA.R_arxiv_2110_09029_R1_H2_R1.H1 := by
  intro f hd h0 h1
  refine ⟨(f.coeff 0).natAbs * (f.coeff 1).natAbs,
    Nat.mul_pos (Int.natAbs_pos.mpr h0) (Int.natAbs_pos.mpr h1), ?_⟩
  intro G _ _ α hf hcop hid
  obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_right.mp hcop
  obtain ⟨u, hu⟩ := exists_zpow_left_inv_of_coprime (G := G) ha
  obtain ⟨v, hv⟩ := exists_zpow_left_inv_of_coprime (G := G) hb
  have hprod (x : G) : x ^ f.coeff 0 * (α x) ^ f.coeff 1 *
      ((α ^ 2) x) ^ f.coeff 2 = 1 := by
    have hx := hid x
    rw [hd] at hx
    simpa only [Nat.reduceAdd, List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
      pow_zero, pow_one, MulAut.one_apply, mul_one, one_mul] using hx
  have h (x : G) : x * α x = α x * x := by
    have hc := reverse_three (hprod x) (by simpa only [map_inv, inv_zpow] using hprod x⁻¹)
    have hpow := (hc.zpow_left u).zpow_right v
    rw [hu x, hv (α x)] at hpow
    exact hpow.eq
  have : Group.IsNilpotent G := class_two α hf h
  exact fittingHeightLE_mono (positive_irr hd) (fittingHeightLE_one_of_isNilpotent G)
