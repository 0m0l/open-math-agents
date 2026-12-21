import FormalConjectures.GreensOpenProblems.«5»

/-! # The index-two case of Kedlaya's product-free set bound

Credit: @bigdegenenergy

An index-two subgroup is normal, and two elements in its other coset multiply into the
subgroup. This gives a product-free set of size exactly half the group order.
-/

namespace OMA.R_Green5_green_5_variants_kedlaya_R2

/-- The nonidentity coset of an index-two subgroup gives a product-free half of the group. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ∀ K : Subgroup G, K.index = 2 →
    ∃ S : Finset G, IsProductFree (S : Set G) ∧ 2 * S.card = Fintype.card G

/-- The remaining uniform bound, restricted to groups having no index-two subgroup. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ (G : Type) [Group G] [Fintype G], Nontrivial G →
    (∀ K : Subgroup G, K.index ≠ 2) →
    ∃ S : Finset G, IsProductFree (S : Set G) ∧
      c * (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) ≤ (S.card : ℝ)

theorem index_two_case : H1 := by
  classical
  intro G _ _ K hK
  haveI : K.Normal := K.normal_of_index_eq_two hK
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hqn : Nat.card (G ⧸ K) = 2 := K.index_eq_card.symm.trans hK
  have hq : Fintype.card (G ⧸ K) = 2 := by
    simpa only [Nat.card_eq_fintype_card] using hqn
  -- In the two-element quotient, any two nonidentity elements coincide.
  have unique_nonidentity (x y : G ⧸ K) (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
    by_contra hxy
    have := Fintype.two_lt_card_iff.mpr ⟨x, y, 1, hxy, hx, hy⟩
    omega
  have mul_mem_of_not_mem {a b : G} (ha : a ∉ K) (hb : b ∉ K) : a * b ∈ K := by
    let q := QuotientGroup.mk' K
    have ha' : q a ≠ 1 := fun h => ha ((QuotientGroup.eq_one_iff a).mp h)
    have hb' : q b ≠ 1 := fun h => hb ((QuotientGroup.eq_one_iff b).mp h)
    have hsq : q a * q a = 1 := by
      simpa only [hqn, pow_two] using (pow_card_eq_one' (x := q a))
    apply (QuotientGroup.eq_one_iff (a * b)).mp
    change q (a * b) = 1
    rw [map_mul, ← unique_nonidentity _ _ ha' hb', hsq]
  let T : Finset G := Finset.univ.filter (fun x => x ∈ K)
  let S : Finset G := Finset.univ.filter (fun x => x ∉ K)
  have hT : Nat.card K = T.card := Nat.subtype_card T (by simp [T])
  have hTS : T.card + S.card = Fintype.card G :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G => x ∈ K)
  have hcard := K.index_mul_card
  rw [hK, hT, Nat.card_eq_fintype_card] at hcard
  refine ⟨S, ?_, by omega⟩
  rw [isProductFree_iff]
  intro a ha b hb hab
  have haK : a ∉ K := by simpa [S] using ha
  have hbK : b ∉ K := by simpa [S] using hb
  have habK : a * b ∉ K := by simpa [S] using hab
  exact habK (mul_mem_of_not_mem haK hbK)

theorem main : H1 → H2 → type_of% @Green5.green_5.variants.kedlaya := by
  classical
  intro h1 h2
  obtain ⟨c, hc, hrest⟩ := h2
  refine ⟨min (1 / 2 : ℝ) c, lt_min (by norm_num) hc, ?_⟩
  intro G _ _ hG
  have hpow : 0 ≤ (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h : ∃ K : Subgroup G, K.index = 2
  · obtain ⟨K, hK⟩ := h
    obtain ⟨S, hfree, hsize⟩ := h1 G K hK
    have hn : 1 ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
    have hle : (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) ≤ (Fintype.card G : ℝ) :=
      Real.rpow_le_self_of_one_le hn (by norm_num)
    have hsize' : 2 * (S.card : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hsize
    refine ⟨S, hfree, ?_⟩
    calc
      _ ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hpow
      _ ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (S.card : ℝ) := by linarith
  · obtain ⟨S, hfree, hsize⟩ := hrest G hG (fun K hK => h ⟨K, hK⟩)
    exact ⟨S, hfree, (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow).trans hsize⟩

end OMA.R_Green5_green_5_variants_kedlaya_R2
