import OMAReductions.R_Erdos719_erdos_719_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos719.erdos_719.R1.H2.R1.H1`

Two (r+1)-sets of the family meeting in at least r points differ in one point on each side. Fixing
a member A, either all other members meet A in the same r-set K (cover by K), or they all add the
same outside point b, so the family lies in an (r+2)-set U; then ceil((r+2)/2) sets U minus a pair,
with pairs covering U, cover every (r+1)-subset of U.
-/

namespace E719

open Finset

variable {α : Type*} [DecidableEq α]

lemma pair_cover (U : Finset α) (r : ℕ) (hU : U.card = r + 2) :
    ∃ C : Finset (Finset α), 2 * C.card ≤ r + 3 ∧
      ∀ x ∈ U, ∃ e ∈ C, e ⊆ U.erase x ∧ e.card = r := by
  let eq := U.equivFin
  have hN : 0 < r + 2 := by omega
  let g : ℕ → α := fun j => (eq.symm (Fin.cast hU.symm ⟨j % (r + 2), Nat.mod_lt _ hN⟩) : α)
  have hgU : ∀ j, g j ∈ U := fun j => (eq.symm _).2
  have hg_inj : ∀ j k, g j = g k → j % (r + 2) = k % (r + 2) := by
    intro j k h
    have h1 := Subtype.ext h
    have h2 := eq.symm.injective h1
    have h3 := congrArg Fin.val h2
    simpa using h3
  have hgx : ∀ x ∈ U, ∃ j < r + 2, g j = x := by
    intro x hx
    refine ⟨(eq ⟨x, hx⟩).val, by simpa [hU] using (eq ⟨x, hx⟩).2, ?_⟩
    simp only [g]
    have hlt : (eq ⟨x, hx⟩).val < r + 2 := by simpa [hU] using (eq ⟨x, hx⟩).2
    have : Fin.cast hU.symm ⟨(eq ⟨x, hx⟩).val % (r + 2), Nat.mod_lt _ hN⟩ = eq ⟨x, hx⟩ := by
      ext; simp [Nat.mod_eq_of_lt hlt]
    rw [this, Equiv.symm_apply_apply]
  let f : ℕ → Finset α := fun i => (U.erase (g (2 * i))).erase (g (2 * i + 1))
  have hne : ∀ i, g (2 * i) ≠ g (2 * i + 1) := by
    intro i h
    have h1 := hg_inj _ _ h
    have h2 : (2 * i) ≡ (2 * i + 1) [MOD (r + 2)] := h1
    have h3 := (Nat.modEq_iff_dvd' (by omega)).mp h2
    rw [show 2 * i + 1 - 2 * i = 1 by omega] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hfcard : ∀ i, (f i).card = r := by
    intro i
    simp only [f]
    rw [card_erase_of_mem (mem_erase.mpr ⟨(hne i).symm, hgU _⟩), card_erase_of_mem (hgU _), hU]
    omega
  refine ⟨(range ((r + 3) / 2)).image f, ?_, ?_⟩
  · have := card_image_le (s := range ((r + 3) / 2)) (f := f)
    rw [card_range] at this
    omega
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hgx x hx
    refine ⟨f (j / 2), mem_image.mpr ⟨j / 2, mem_range.mpr (by omega), rfl⟩, ?_, hfcard _⟩
    intro y hy
    simp only [f, mem_erase] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine mem_erase.mpr ⟨?_, hy3⟩
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : 2 * (j / 2) = j := by omega
      rw [this] at hy2; exact hy2
    · have : 2 * (j / 2) + 1 = j := by omega
      rw [this] at hy1; exact hy1

end E719
namespace E719

open Finset

variable {α : Type*} [DecidableEq α]

lemma inter_sdiff (r : ℕ) (A S : Finset α) (hA : A.card = r + 1) (hS : S.card = r + 1)
    (hI : r ≤ (S ∩ A).card) (hne : S ≠ A) : (S ∩ A).card = r ∧ (S \ A).card = 1 := by
  have h1 : (S ∩ A).card ≤ r + 1 := (card_le_card inter_subset_left).trans hS.le
  have h2 : (S ∩ A).card ≠ r + 1 := by
    intro h
    have e1 : S ∩ A = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : S ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  have h3 := card_sdiff_add_card_inter S A
  omega

lemma pair (r : ℕ) (A S T : Finset α) (hA : A.card = r + 1)
    (hSA : (S ∩ A).card = r ∧ (S \ A).card = 1) (hTA : (T ∩ A).card = r ∧ (T \ A).card = 1)
    (h1 : S ∩ A ≠ T ∩ A) (h2 : S \ A ≠ T \ A) : (S ∩ T).card < r := by
  obtain ⟨b, hb⟩ := card_eq_one.mp hSA.2
  obtain ⟨c, hc⟩ := card_eq_one.mp hTA.2
  have hbc : b ≠ c := by intro h; apply h2; rw [hb, hc, h]
  have hsub : S ∩ T ⊆ (S ∩ A) ∩ (T ∩ A) := by
    intro x hx
    rw [mem_inter] at hx
    by_cases hxA : x ∈ A
    · exact mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1, hxA⟩, mem_inter.mpr ⟨hx.2, hxA⟩⟩
    · have hxb : x ∈ S \ A := mem_sdiff.mpr ⟨hx.1, hxA⟩
      have hxc : x ∈ T \ A := mem_sdiff.mpr ⟨hx.2, hxA⟩
      rw [hb, mem_singleton] at hxb
      rw [hc, mem_singleton] at hxc
      exact absurd (hxb.symm.trans hxc) hbc
  have hU : ((S ∩ A) ∪ (T ∩ A)).card ≤ r + 1 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hA.le
  have hU2 : ((S ∩ A) ∪ (T ∩ A)).card ≠ r := by
    intro h
    have e1 : S ∩ A = (S ∩ A) ∪ (T ∩ A) :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have e2 : T ∩ A = (S ∩ A) ∪ (T ∩ A) :=
      eq_of_subset_of_card_le subset_union_right (by omega)
    exact h1 (e1.trans e2.symm)
  have hU3 : r ≤ ((S ∩ A) ∪ (T ∩ A)).card := le_trans hSA.1.ge (card_le_card subset_union_left)
  have h4 := card_union_add_card_inter (S ∩ A) (T ∩ A)
  have h5 := card_le_card hsub
  omega

lemma structure_lemma (r : ℕ) (F : Finset (Finset α)) (hF : ∀ S ∈ F, S.card = r + 1)
    (hI : ∀ S ∈ F, ∀ T ∈ F, r ≤ (S ∩ T).card) (A : Finset α) (hAF : A ∈ F) :
    (∃ K : Finset α, K.card = r ∧ ∀ S ∈ F, K ⊆ S) ∨
    (∃ U : Finset α, U.card ≤ r + 2 ∧ ∀ S ∈ F, S ⊆ U) := by
  have hA := hF A hAF
  have key : ∀ S ∈ F, S ≠ A → (S ∩ A).card = r ∧ (S \ A).card = 1 :=
    fun S hS hne => inter_sdiff r A S hA (hF S hS) (hI S hS A hAF) hne
  by_cases hall : ∀ S ∈ F, ∀ T ∈ F, S ≠ A → T ≠ A → S ∩ A = T ∩ A
  · left
    by_cases hex : ∃ S0 ∈ F, S0 ≠ A
    · obtain ⟨S0, hS0, hS0A⟩ := hex
      refine ⟨S0 ∩ A, (key S0 hS0 hS0A).1, fun S hS => ?_⟩
      by_cases hSA : S = A
      · rw [hSA]; exact inter_subset_right
      · rw [hall S0 hS0 S hS hS0A hSA]; exact inter_subset_left
    · simp only [not_exists, not_and, not_not] at hex
      obtain ⟨K, hKA, hK⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
      refine ⟨K, hK, fun S hS => ?_⟩
      rw [hex S hS]; exact hKA
  · right
    simp only [not_forall] at hall
    obtain ⟨S1, hS1, T1, hT1, hS1A, hT1A, hne⟩ := hall
    have k1 := key S1 hS1 hS1A
    have k2 := key T1 hT1 hT1A
    have hsame : S1 \ A = T1 \ A := by
      by_contra h
      have := pair r A S1 T1 hA k1 k2 hne h
      have := hI S1 hS1 T1 hT1
      omega
    refine ⟨A ∪ (S1 \ A), ?_, fun S hS => ?_⟩
    · have := card_union_le A (S1 \ A)
      omega
    · by_cases hSA : S = A
      · rw [hSA]; exact subset_union_left
      · have kS := key S hS hSA
        have hb : S \ A = S1 \ A := by
          by_contra h
          have hSS1 : S ∩ A = S1 ∩ A := by
            by_contra h'
            have := pair r A S S1 hA kS k1 h' h
            have := hI S hS S1 hS1
            omega
          have hST1 : S ∩ A = T1 ∩ A := by
            by_contra h'
            have := pair r A S T1 hA kS k2 h' (by rw [← hsame]; exact h)
            have := hI S hS T1 hT1
            omega
          exact hne (hSS1.symm.trans hST1)
        intro x hx
        by_cases hxA : x ∈ A
        · exact mem_union_left _ hxA
        · apply mem_union_right
          rw [← hb]; exact mem_sdiff.mpr ⟨hx, hxA⟩

lemma cover (r : ℕ) (F : Finset (Finset α)) (hF : ∀ S ∈ F, S.card = r + 1)
    (hI : ∀ S ∈ F, ∀ T ∈ F, r ≤ (S ∩ T).card) :
    ∃ C : Finset (Finset α), (∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r) ∧ 2 * C.card ≤ r + 3 := by
  rcases F.eq_empty_or_nonempty with hE | ⟨A, hAF⟩
  · exact ⟨∅, by simp [hE], by simp⟩
  rcases structure_lemma r F hF hI A hAF with ⟨K, hK, hKS⟩ | ⟨U, hU, hUS⟩
  · exact ⟨{K}, fun S hS => ⟨K, mem_singleton_self K, mem_powersetCard.mpr ⟨hKS S hS, hK⟩⟩,
      by simp⟩
  · have hAU := hUS A hAF
    have hAc := hF A hAF
    have hUc : r + 1 ≤ U.card := hAc ▸ card_le_card hAU
    rcases Nat.lt_or_ge U.card (r + 2) with hlt | hge
    · -- every member equals U
      obtain ⟨K, hKA, hK⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
      refine ⟨{K}, fun S hS => ⟨K, mem_singleton_self K, mem_powersetCard.mpr ⟨?_, hK⟩⟩,
        by simp⟩
      have e1 : S = U := eq_of_subset_of_card_le (hUS S hS) (by rw [hF S hS]; omega)
      have e2 : A = U := eq_of_subset_of_card_le hAU (by omega)
      rw [e1, ← e2]; exact hKA
    · obtain ⟨C, hC, hcov⟩ := pair_cover U r (by omega)
      refine ⟨C, fun S hS => ?_, hC⟩
      have hSU := hUS S hS
      have hd : (U \ S).card = 1 := by
        have := card_sdiff_add_card_eq_card hSU
        rw [hF S hS] at this
        omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hd
      have hxU : x ∈ U := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
      obtain ⟨e, heC, heU, hec⟩ := hcov x hxU
      refine ⟨e, heC, mem_powersetCard.mpr ⟨?_, hec⟩⟩
      intro y hy
      have hyU := heU hy
      rw [mem_erase] at hyU
      by_contra hyS
      have : y ∈ U \ S := mem_sdiff.mpr ⟨hyU.2, hyS⟩
      rw [hx, mem_singleton] at this
      exact hyU.1 this

end E719

theorem OMA.solution : OMA.R_Erdos719_erdos_719_R1_H2_R1.H1 := by
  intro n r _ F hF hI
  exact E719.cover r F (fun S hS => hF S hS) hI
