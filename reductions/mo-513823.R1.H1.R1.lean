import OMAReductions.R_mo_513823_R1

-- Credit: @barislabs

/-!
# Large common row images in finite distributive magmas

AI agents by Baris Ari

Source: https://mathoverflow.net/questions/513823

Discarding the shared value at the two forbidden inputs costs at most one common
output. Every remaining common output contributes to the numerical overlap.
The residual cases have small common images and are split by associativity.
-/

namespace OMA.R_mo_513823_R1_H1_R1

open Finset

/-- Associative case with small common row images. -/
def H1 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ op : Fin n → Fin n → Fin n,
  (∀ a b, op a b = op b a) →
  (∀ a b c, op (op a b) c = op (op a c) (op b c)) →
  (∀ a, op a a = a) → (∀ a b c, op (op a b) c = op a (op b c)) →
  (¬ ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 + 1 ≤
    ((univ.image (op a)) ∩ (univ.image (op b))).card) →
  ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 ≤ ∑ z : Fin n, min
    (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
    (univ.filter (fun y => y ≠ a ∧ op b y = z)).card

/-- Nonassociative case with small common row images. -/
def H2 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ op : Fin n → Fin n → Fin n,
  (∀ a b, op a b = op b a) →
  (∀ a b c, op (op a b) c = op (op a c) (op b c)) →
  (∀ a, op a a = a) → ¬ (∀ a b c, op (op a b) c = op a (op b c)) →
  (¬ ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 + 1 ≤
    ((univ.image (op a)) ∩ (univ.image (op b))).card) →
  ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 ≤ ∑ z : Fin n, min
    (univ.filter (fun x => x ≠ b ∧ op a x = z)).card
    (univ.filter (fun y => y ≠ a ∧ op b y = z)).card

theorem main : H1 → H2 → OMA.R_mo_513823_R1.H1 := by
  intro associative nonassociative n hn op comm dist idem
  by_cases himages : ∃ a b : Fin n, a ≠ b ∧ (n - 1) / 2 + 1 ≤
      ((univ.image (op a)) ∩ (univ.image (op b))).card
  case neg =>
    by_cases hassoc : ∀ a b c, op (op a b) c = op a (op b c)
    · exact associative n hn op comm dist idem hassoc himages
    · exact nonassociative n hn op comm dist idem hassoc himages
  obtain ⟨a, b, hab, hcard⟩ := himages
  refine ⟨a, b, hab, (Nat.le_sub_one_of_lt hcard).trans ?_⟩
  let kept := ((univ.image (op a)) ∩ (univ.image (op b))).erase (op a b)
  refine (show _ ≤ kept.card from pred_card_le_card_erase).trans ?_
  rw [card_eq_sum_ones kept]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ kept))
  intro z hz
  obtain ⟨hne, hcommon⟩ := mem_erase.mp hz
  obtain ⟨ha, hb⟩ := mem_inter.mp hcommon
  have one_le_fiber (f : Fin n → Fin n) (t : Fin n) (hz : z ∈ univ.image f) (ht : z ≠ f t) :
      1 ≤ (univ.filter (fun x => x ≠ t ∧ f x = z)).card := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    have hxt : x ≠ t := mt (congrArg f) ht
    exact one_le_card.mpr ⟨x, by simp [hxt]⟩
  exact le_min (one_le_fiber _ _ ha hne) (one_le_fiber _ _ hb ((comm a b) ▸ hne))

end OMA.R_mo_513823_R1_H1_R1
