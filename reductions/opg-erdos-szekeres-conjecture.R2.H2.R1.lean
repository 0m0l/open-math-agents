import OMAReductions.R_opg_erdos_szekeres_conjecture_R2
import Mathlib

/-!
# Erdős–Szekeres Integer-Lattice Core: Exact-Cardinality Thinning, Nonnegative Quadrant Shift, and `n = 6` / `n ≥ 7` Split

Refines `opg-erdos-szekeres-conjecture.R2.H2` by proving unconditionally:
1. **Exact cardinality thinning**: any general-position integer lattice set `Z` with
   `2 ^ (n - 2) + 1 ≤ Z.card` contains a subset of exact cardinality `2 ^ (n - 2) + 1`
   preserving general position and integrality.
2. **Nonnegative quadrant translation**: shifting by `(-min_x, -min_y)` via an integer
   translation preserves cardinality, `IsGeneralPosition`, `InConvexPosition`, and integrality,
   while ensuring every point has nonnegative integer coordinates (`∃ a b : ℕ, x 0 = a ∧ x 1 = b`)
   and both coordinate axes are touched (`∃ x ∈ Z', x 0 = 0` and `∃ y ∈ Z', y 1 = 0`).

We split the normalized integer-lattice problem at the Szekeres–Peters threshold:
- `H1`: `n = 6` (`Z.card = 17`),
- `H2`: `7 ≤ n` (`Z.card = 2 ^ (n - 2) + 1`, the open high-order core).
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R2_H2_R1

open OMA.S_opg_erdos_szekeres_conjecture

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma collinear_vadd_iff (t : E2) (s : Set E2) :
    Collinear ℝ ((fun x : E2 => x + t) '' s) ↔ Collinear ℝ s := by
  have hvsub : ((fun x : E2 => x + t) '' s) -ᵥ ((fun x : E2 => x + t) '' s) = s -ᵥ s := by
    ext v
    simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + t, ⟨a, ha, rfl⟩, b + t, ⟨b, hb, rfl⟩, by abel⟩
  have hvs : vectorSpan ℝ ((fun x : E2 => x + t) '' s) = vectorSpan ℝ s := by
    rw [vectorSpan_def, vectorSpan_def, hvsub]
  unfold Collinear
  rw [hvs]

private lemma isGeneralPosition_translate (t : E2) (S : Finset E2)
    (hgp : IsGeneralPosition S) :
    IsGeneralPosition (S.image fun x => x + t) := by
  intro a ha b hb c hc hab hbc hac hcol
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg (· + t) h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg (· + t) h)
  have hac' : a' ≠ c' := fun h => hac (congrArg (· + t) h)
  have hset : ({a' + t, b' + t, c' + t} : Set E2) = (fun x => x + t) '' ({a', b', c'} : Set E2) := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨a', Or.inl rfl, rfl⟩
      · exact ⟨b', Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨c', Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rw [hset, collinear_vadd_iff] at hcol
  exact hgp a' ha' b' hb' c' hc' hab' hbc' hac' hcol

private lemma inConvexPosition_translate (t : E2) (U : Finset E2)
    (hcvx : InConvexPosition U) :
    InConvexPosition (U.image fun x => x + t) := by
  classical
  intro p hp hmem
  rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
  have hinj : Function.Injective (fun x : E2 => x + t) := add_left_injective t
  have herase : ((U.image fun x => x + t).erase (p' + t) : Set E2) =
      (fun x => x + t) '' ((U.erase p' : Finset E2) : Set E2) := by
    ext y
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hxU, rfl⟩, hne⟩
      exact ⟨x, ⟨hxU, fun h => hne (congrArg (· + t) h)⟩, rfl⟩
    · rintro ⟨x, ⟨hxU, hne⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, fun h => hne (hinj h)⟩
  let f : E2 ≃ᵃ[ℝ] E2 := AffineEquiv.constVAdd ℝ E2 t
  have hf_eq : ∀ x : E2, f x = x + t := fun x => by simp [f, add_comm]
  have hconv : convexHull ℝ ((fun x => x + t) '' ((U.erase p' : Finset E2) : Set E2)) =
      (fun x => x + t) '' convexHull ℝ ((U.erase p' : Finset E2) : Set E2) := by
    have h1 : (fun x => x + t) '' ((U.erase p' : Finset E2) : Set E2) =
        f '' ((U.erase p' : Finset E2) : Set E2) := by
      ext y; simp [hf_eq]
    have h2 : (fun x => x + t) '' convexHull ℝ ((U.erase p' : Finset E2) : Set E2) =
        f '' convexHull ℝ ((U.erase p' : Finset E2) : Set E2) := by
      ext y; simp [hf_eq]
    rw [h1, h2]
    exact (AffineMap.image_convexHull f.toAffineMap _).symm
  rw [herase, hconv] at hmem
  rcases hmem with ⟨q, hq, hqt⟩
  have hqp : q = p' := hinj hqt
  exact hcvx p' hp' (hqp ▸ hq)

private lemma translate_to_nonneg_quadrant (Z : Finset E2) (hne : Z.Nonempty)
    (hint : ∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k) :
    ∃ t : E2,
      (∀ i, ∃ k : ℤ, t i = k) ∧
      (∀ y ∈ Z.image (fun x => x + t), ∃ a b : ℕ, y 0 = (a : ℝ) ∧ y 1 = (b : ℝ)) ∧
      (∃ y ∈ Z.image (fun x => x + t), y 0 = 0) ∧
      (∃ y ∈ Z.image (fun x => x + t), y 1 = 0) := by
  classical
  have hne0 : (Z.image fun x : E2 => x 0).Nonempty := hne.image _
  have hne1 : (Z.image fun x : E2 => x 1).Nonempty := hne.image _
  let m0 : ℝ := (Z.image fun x : E2 => x 0).min' hne0
  let m1 : ℝ := (Z.image fun x : E2 => x 1).min' hne1
  have hm0_mem : m0 ∈ Z.image (fun x : E2 => x 0) := Finset.min'_mem _ hne0
  have hm1_mem : m1 ∈ Z.image (fun x : E2 => x 1) := Finset.min'_mem _ hne1
  rcases Finset.mem_image.mp hm0_mem with ⟨x0, hx0Z, hx0_eq⟩
  rcases Finset.mem_image.mp hm1_mem with ⟨x1, hx1Z, hx1_eq⟩
  obtain ⟨k0, hk0⟩ := hint x0 hx0Z 0
  obtain ⟨k1, hk1⟩ := hint x1 hx1Z 1
  let t : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-m0, -m1]
  have ht0 : t 0 = -m0 := by simp [t]
  have ht1 : t 1 = -m1 := by simp [t]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change ∃ k : ℤ, t 0 = k
      exact ⟨-k0, by rw [ht0, ← hx0_eq, hk0]; push_cast; ring⟩
    · change ∃ k : ℤ, t 1 = k
      exact ⟨-k1, by rw [ht1, ← hx1_eq, hk1]; push_cast; ring⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxZ, rfl⟩
    obtain ⟨aZ, haZ⟩ := hint x hxZ 0
    obtain ⟨bZ, hbZ⟩ := hint x hxZ 1
    have hle0 : m0 ≤ x 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxZ)
    have hle1 : m1 ≤ x 1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxZ)
    have hka : k0 ≤ aZ := by
      have : (k0 : ℝ) ≤ (aZ : ℝ) := by linarith [hx0_eq, hk0, haZ, hle0]
      exact_mod_cast this
    have hkb : k1 ≤ bZ := by
      have : (k1 : ℝ) ≤ (bZ : ℝ) := by linarith [hx1_eq, hk1, hbZ, hle1]
      exact_mod_cast this
    refine ⟨(aZ - k0).toNat, (bZ - k1).toNat, ?_, ?_⟩
    · have hnat : (((aZ - k0).toNat : ℕ) : ℤ) = aZ - k0 := Int.toNat_of_nonneg (by omega)
      have hcast : (((aZ - k0).toNat : ℕ) : ℝ) = (aZ : ℝ) - (k0 : ℝ) := by exact_mod_cast hnat
      change x 0 + t 0 = _
      rw [ht0, ← hx0_eq, hk0, haZ, hcast]
      ring
    · have hnat : (((bZ - k1).toNat : ℕ) : ℤ) = bZ - k1 := Int.toNat_of_nonneg (by omega)
      have hcast : (((bZ - k1).toNat : ℕ) : ℝ) = (bZ : ℝ) - (k1 : ℝ) := by exact_mod_cast hnat
      change x 1 + t 1 = _
      rw [ht1, ← hx1_eq, hk1, hbZ, hcast]
      ring
  · refine ⟨x0 + t, Finset.mem_image_of_mem _ hx0Z, ?_⟩
    change x0 0 + t 0 = 0
    rw [ht0, hx0_eq]
    ring
  · refine ⟨x1 + t, Finset.mem_image_of_mem _ hx1Z, ?_⟩
    change x1 1 + t 1 = 0
    rw [ht1, hx1_eq]
    ring

/-- Szekeres–Peters `n = 6` threshold on normalized nonnegative integer lattice sets of exact
size `17` touching both coordinate axes. -/
def H1 : Prop :=
  ∀ Z : Finset E2, IsGeneralPosition Z →
    (∀ x ∈ Z, ∃ a b : ℕ, x 0 = (a : ℝ) ∧ x 1 = (b : ℝ)) →
    (∃ x ∈ Z, x 0 = 0) → (∃ y ∈ Z, y 1 = 0) →
    Z.card = 17 →
    ∃ J ⊆ Z, J.card = 6 ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U

/-- Open Erdős–Szekeres core (`7 ≤ n`) on normalized nonnegative integer lattice sets of exact
size `2 ^ (n - 2) + 1` touching both coordinate axes. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ Z : Finset E2, IsGeneralPosition Z →
    (∀ x ∈ Z, ∃ a b : ℕ, x 0 = (a : ℝ) ∧ x 1 = (b : ℝ)) →
    (∃ x ∈ Z, x 0 = 0) → (∃ y ∈ Z, y 1 = 0) →
    Z.card = 2 ^ (n - 2) + 1 →
    ∃ J ⊆ Z, J.card = n ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R2.H2 := by
  classical
  intro h1 h2 n hn6 Z hgp hint hcard
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hcard
  have hZ₀_gp : IsGeneralPosition Z₀ :=
    fun a ha b hb c hc => hgp a (hZ₀_sub ha) b (hZ₀_sub hb) c (hZ₀_sub hc)
  have hZ₀_int : ∀ x ∈ Z₀, ∀ i, ∃ k : ℤ, x i = k := fun x hx => hint x (hZ₀_sub hx)
  have hZ₀_ne : Z₀.Nonempty := Finset.card_pos.mp (by rw [hZ₀_card]; exact Nat.succ_pos _)
  obtain ⟨t, _, hnn, htouch0, htouch1⟩ := translate_to_nonneg_quadrant Z₀ hZ₀_ne hZ₀_int
  let Z' : Finset E2 := Z₀.image (fun x => x + t)
  have hZ'_gp : IsGeneralPosition Z' := isGeneralPosition_translate t Z₀ hZ₀_gp
  have hZ'_card : Z'.card = 2 ^ (n - 2) + 1 := by
    rw [Finset.card_image_of_injective _ (add_left_injective t), hZ₀_card]
  have hJ' : ∃ J' ⊆ Z', J'.card = n ∧ ∀ U ⊆ J', U.card = 4 → InConvexPosition U := by
    by_cases hn6eq : n = 6
    · subst hn6eq
      exact h1 Z' hZ'_gp hnn htouch0 htouch1 (by simpa using hZ'_card)
    · exact h2 n (by omega) Z' hZ'_gp hnn htouch0 htouch1 hZ'_card
  obtain ⟨J', hJ'_sub, hJ'_card, hJ'_cvx⟩ := hJ'
  let J : Finset E2 := J'.image (fun x => x + (-t))
  refine ⟨J, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyJ', rfl⟩
    rcases Finset.mem_image.mp (hJ'_sub hyJ') with ⟨z, hzZ₀, rfl⟩
    have heq : z + t + -t = z := by abel
    rw [heq]
    exact hZ₀_sub hzZ₀
  · rw [Finset.card_image_of_injective _ (add_left_injective (-t)), hJ'_card]
  · intro U hU hU4
    let U' : Finset E2 := U.image (fun x => x + t)
    have hU'_sub : U' ⊆ J' := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxU, rfl⟩
      rcases Finset.mem_image.mp (hU hxU) with ⟨w, hwJ', rfl⟩
      have heq : w + -t + t = w := by abel
      rwa [heq]
    have hU'_card : U'.card = 4 := by
      rw [Finset.card_image_of_injective _ (add_left_injective t), hU4]
    have hU'_cvx : InConvexPosition U' := hJ'_cvx U' hU'_sub hU'_card
    have hU_eq : U'.image (fun x => x + (-t)) = U := by
      ext x
      simp only [U', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hzU, rfl⟩, rfl⟩
        have heq : z + t + -t = z := by abel
        rwa [heq]
      · intro hxU
        exact ⟨x + t, ⟨x, hxU, rfl⟩, by abel⟩
    rw [← hU_eq]
    exact inConvexPosition_translate (-t) U' hU'_cvx

end OMA.R_opg_erdos_szekeres_conjecture_R2_H2_R1
