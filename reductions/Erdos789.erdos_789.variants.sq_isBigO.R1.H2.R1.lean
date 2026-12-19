import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1
import Mathlib

/-!
For `s = ⌊√|A|⌋`, a prime `s < p ≤ 4s` with at least half the elements of
`A` nonzero modulo `p` gives the desired square-root bound. A largest
nonzero residue class has size at least `|A|/(2p)`. Truncating it to
`p-1` elements retains the bound and makes equal subset sums force equal
sizes by cancellation in `ZMod p`.

The remaining cases both have a majority of multiples at every prime in
this window. They are distinguished by whether some such prime has at
most `s` exceptions or all of them have more than `s` exceptions.
-/

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1

open scoped BigOperators

private theorem nonzero_residue_bound (A : Finset ℤ) (hA : 2 ≤ A.card) (p : ℕ)
    (hp : p.Prime) (hlo : Nat.sqrt A.card < p) (hhi : p ≤ 4 * Nat.sqrt A.card)
    (hmany : A.card ≤ 2 * (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card) :
    ∃ B ⊆ A, A.card ≤ 64 * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let s := Nat.sqrt A.card
  let good := A.filter fun a : ℤ => (a : ZMod p) ≠ 0
  let residues := Finset.univ.erase (0 : ZMod p)
  let fiber (r : ZMod p) := good.filter fun a : ℤ => (a : ZMod p) = r
  have hrne : residues.Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  obtain ⟨r, hr, hmax⟩ := residues.exists_max_image (fun z => (fiber z).card) hrne
  have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
  have hmap (a : ℤ) (ha : a ∈ good) : (a : ZMod p) ∈ residues :=
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2, Finset.mem_univ _⟩
  have hcnt : good.card ≤ (fiber r).card * residues.card :=
    Finset.card_le_mul_card_image_of_maps_to hmap (fiber r).card hmax
  have hcRes : residues.card ≤ p := by
    calc
      residues.card ≤ (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      _ = p := by simp [ZMod.card]
  have hbound : A.card ≤ 2 * p * (fiber r).card := by
    calc
      A.card ≤ 2 * good.card := hmany
      _ ≤ 2 * ((fiber r).card * residues.card) := Nat.mul_le_mul_left 2 hcnt
      _ ≤ 2 * ((fiber r).card * p) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (fiber r).card hcRes)
      _ = 2 * p * (fiber r).card := by ring
  obtain ⟨B, hBsub, hBcard⟩ := (fiber r).exists_subset_card_eq
    (Nat.min_le_right (p - 1) (fiber r).card)
  have hBloc : B ⊆ A := hBsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hBlt : B.card < p := by
    rw [hBcard]
    have h := Nat.min_le_left (p - 1) (fiber r).card
    have hpos := hp.pos
    omega
  have hspos : 0 < s := by
    have h := Nat.le_sqrt.mpr (show 1 * 1 ≤ A.card by omega)
    change 1 ≤ s at h
    omega
  have hs2 : s^2 ≤ A.card := Nat.sqrt_le' _
  have hsup : A.card < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hsize : A.card ≤ 64 * B.card^2 := by
    by_cases hcut : (fiber r).card ≤ p - 1
    · rw [min_eq_right hcut] at hBcard
      rw [← hBcard] at hbound
      have hhi' : p ≤ 4 * s := hhi
      have hn : A.card ≤ 8 * s * B.card := calc
        A.card ≤ 2 * p * B.card := hbound
        _ ≤ 2 * (4 * s) * B.card := Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 2 hhi')
        _ = 8 * s * B.card := by ring
      have hsB : s ≤ 8 * B.card := by
        apply Nat.le_of_mul_le_mul_left _ hspos
        calc
          s * s = s^2 := by ring
          _ ≤ A.card := hs2
          _ ≤ 8 * s * B.card := hn
          _ = s * (8 * B.card) := by ring
      calc
        A.card ≤ 8 * s * B.card := hn
        _ ≤ 8 * (8 * B.card) * B.card :=
          Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 8 hsB)
        _ = 64 * B.card^2 := by ring
    · have hpc : p - 1 ≤ (fiber r).card := by omega
      rw [min_eq_left hpc] at hBcard
      have hlo' : s < p := hlo
      have hsB : s ≤ B.card := by omega
      have hmul := Nat.mul_le_mul (show s+1 ≤ 2 * B.card by omega)
        (show s+1 ≤ 2 * B.card by omega)
      calc
        A.card ≤ (s+1)^2 := hsup.le
        _ ≤ (2 * B.card)^2 := by simpa only [pow_two] using hmul
        _ = 4 * B.card^2 := by ring
        _ ≤ 64 * B.card^2 := Nat.mul_le_mul_right _ (by decide)
  have hconst (T : Finset ℤ) (hT : T ⊆ B) :
      (∑ a ∈ T, (a : ZMod p)) = (T.card : ZMod p) * r := by
    calc
      _ = ∑ _ ∈ T, r := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp (hBsub (hT ha))).2
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨B, hBloc, hsize, ?_⟩
  intro T hT S hS _ heq
  have hcast : (∑ a ∈ T, (a : ZMod p)) = ∑ b ∈ S, (b : ZMod p) := by
    have h := congrArg (Int.castRingHom (ZMod p)) heq
    simp only [map_sum] at h
    simpa only [Int.coe_castRingHom] using h
  rw [hconst T hT, hconst S hS] at hcast
  have hcards : (T.card : ZMod p) = (S.card : ZMod p) := mul_right_cancel₀ hr0 hcast
  simpa only [ZMod.val_natCast_of_lt ((Finset.card_le_card hT).trans_lt hBlt),
    ZMod.val_natCast_of_lt ((Finset.card_le_card hS).trans_lt hBlt)] using
    congrArg ZMod.val hcards

/-- In the sparse-exception case, some prime has at most `⌊√|A|⌋` nonmultiples. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    (∀ p : ℕ, p.Prime → Nat.sqrt A.card < p → p ≤ 4 * Nat.sqrt A.card →
      2 * (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card < A.card) →
    (∃ p : ℕ, p.Prime ∧ Nat.sqrt A.card < p ∧ p ≤ 4 * Nat.sqrt A.card ∧
      (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card ≤ Nat.sqrt A.card) →
    ∃ B ⊆ A, A.card ≤ K * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

/-- In the other case every prime in the window has more than `⌊√|A|⌋` nonmultiples. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    (∀ p : ℕ, p.Prime → Nat.sqrt A.card < p → p ≤ 4 * Nat.sqrt A.card →
      2 * (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card < A.card) →
    (∀ p : ℕ, p.Prime → Nat.sqrt A.card < p → p ≤ 4 * Nat.sqrt A.card →
      Nat.sqrt A.card < (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card) →
    ∃ B ⊆ A, A.card ≤ K * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

theorem main : H1 → H2 → OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H2 := by
  classical
  rintro ⟨K1, _, h1⟩ ⟨K2, _, h2⟩
  refine ⟨max 64 (max K1 K2), by omega, ?_⟩
  intro A hA
  by_cases hgood : ∃ p : ℕ, p.Prime ∧ Nat.sqrt A.card < p ∧ p ≤ 4 * Nat.sqrt A.card ∧
      A.card ≤ 2 * (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card
  · obtain ⟨p, hp, hplo, hphi, hpcount⟩ := hgood
    obtain ⟨B, hB, hsize, hsep⟩ := nonzero_residue_bound A hA p hp hplo hphi hpcount
    exact ⟨B, hB, hsize.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), hsep⟩
  have hfew (p : ℕ) (hp : p.Prime) (hlo : Nat.sqrt A.card < p) (hhi : p ≤ 4 * Nat.sqrt A.card) :
      2 * (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card < A.card :=
    lt_of_not_ge fun h => hgood ⟨p, hp, hlo, hhi, h⟩
  by_cases hrare : ∃ p : ℕ, p.Prime ∧ Nat.sqrt A.card < p ∧ p ≤ 4 * Nat.sqrt A.card ∧
      (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card ≤ Nat.sqrt A.card
  · obtain ⟨B, hB, hsize, hsep⟩ := h1 A hA hfew hrare
    have hK : K1 ≤ max 64 (max K1 K2) := (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨B, hB, hsize.trans (Nat.mul_le_mul_right _ hK), hsep⟩
  · have hspread (p : ℕ) (hp : p.Prime) (hlo : Nat.sqrt A.card < p)
      (hhi : p ≤ 4 * Nat.sqrt A.card) :
      Nat.sqrt A.card < (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card :=
      lt_of_not_ge fun h => hrare ⟨p, hp, hlo, hhi, h⟩
    obtain ⟨B, hB, hsize, hsep⟩ := h2 A hA hfew hspread
    have hK : K2 ≤ max 64 (max K1 K2) := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨B, hB, hsize.trans (Nat.mul_le_mul_right _ hK), hsep⟩

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1
