import OMAReductions.R_oeis_a257903_R1

/-!
Let p and q count the strictly positive and strictly negative differences up to N.
The two estimates below separate the dispersion of the positive differences
from excursions of the value sequence relative to the sign imbalance.
They are sufficient estimates, not asserted here as unconditional bounds.

For a finite set of k distinct positive integers, any missing positive h gives
twice the sum plus 2h at least (k+1)(k+2), simply by adjoining h. Apply this
first to the positive differences, then to the absolute negative differences
using telescoping. The second estimate involves only counts and the endpoint.
-/
namespace OMA.R_oeis_a257903_R1_H2_R1

open Finset OMA.S_oeis_a257903 OMA.R_oeis_a257903_R1

def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ), 0 ≤ d → ∃ C : ℤ, ∀ N : ℕ, 1 ≤ N →
    let P := ((Icc 1 N).image (dSeq a d)).filter (0 < ·)
    let p := P.card
    2 * (∑ x ∈ P, x) ≤ (p : ℤ) * (p + 1) + p.sqrt + C

def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ), 0 ≤ d → ∀ B : ℤ, ∃ N : ℕ, 1 ≤ N ∧
    let S := (Icc 1 N).image (dSeq a d)
    let p := (S.filter (0 < ·)).card
    let q := (S.filter (· < 0)).card
    B ≤ (p : ℤ) ∧ (p : ℤ) * (p + 1) + p.sqrt + B ≤
      ((q : ℤ) + 1) * (q + 2) + 2 * aSeq a d N

lemma triangle (s : Finset ℤ) (h : ∀ x ∈ s, 0 < x) :
    (s.card : ℤ) * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let m := s.max' he
      have hm : m ∈ s := s.max'_mem he
      have hs : s ⊆ Icc 1 m := fun x hx =>
        mem_Icc.mpr ⟨h x hx, le_max' s x hx⟩
      have hcard := card_le_card hs
      rw [Int.card_Icc] at hcard
      have hp := h m hm
      have hle : (s.card : ℤ) ≤ m := by omega
      have hi := ih (s.erase m) (erase_ssubset hm)
        (fun x hx => h x (mem_of_mem_erase hx))
      have hc : ((s.erase m).card : ℤ) = (s.card : ℤ) - 1 := by
        rw [card_erase_of_mem hm]
        have := card_pos.mpr he
        omega
      rw [hc] at hi
      have eq := sum_erase_add s (fun x => x) hm
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp he]

lemma insert_bound {s : Finset ℤ} (h : ∀ x ∈ s, 0 < x)
    {z : ℤ} (hz : 0 < z) (hzs : z ∉ s) :
    ((s.card : ℤ) + 1) * (s.card + 2) ≤ 2 * ((∑ x ∈ s, x) + z) := by
  have h' := triangle (insert z s) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hz
    · exact h x hx)
  rw [sum_insert hzs, card_insert_of_notMem hzs] at h'
  push_cast at h'
  linarith

lemma displacement (a : ℕ) (d : ℤ) (k : ℕ) :
    dSeq a d (k+2) = (aSeq a d (k+2) : ℤ) - aSeq a d (k+1) := by
  rw [dSeq_eq_K _ _ _ (by omega), aSeq_eq_H _ _ (k+2) (by omega),
    aSeq_eq_H _ _ (k+1) (by omega)]
  change ((state a d (k+1)).2.getD 0 0) =
    (((state a d (k+1)).1.getD 0 0 : ℕ) : ℤ) - (state a d k).1.getD 0 0
  rw [state]
  rfl

lemma total (a : ℕ) (d : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ (Icc 1 N).image (dSeq a d), x = d + aSeq a d N - a := by
  rw [sum_image (by
    intro i hi j hj hij
    exact dSeq_inj a d (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij)]
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, dSeq_eq_K a d 1 le_rfl, aSeq_eq_H a d 1 le_rfl]
    change d = d + (a : ℤ) - a
    ring
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [sum_Icc_succ_top (by omega), ih, displacement]
    ring

lemma split_total (S : Finset ℤ) :
    (∑ x ∈ S.filter (0 < ·), x) - (∑ x ∈ (S.filter (· < 0)).image Neg.neg, x)
      = ∑ x ∈ S, x := by
  rw [sum_image (neg_injective.injOn), sum_neg_distrib, sub_neg_eq_add,
    sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs <;> omega

lemma coverage (h₁ : H1) (h₂ : H2) (a : ℕ) (d : ℤ) (hd : 0 ≤ d)
    (z : ℤ) (hz : z ≠ 0) : ∃ i, 1 ≤ i ∧ dSeq a d i = z := by
  obtain ⟨C, hC⟩ := h₁ a d hd
  obtain ⟨N, hN, hB⟩ := h₂ a d hd (C + 2 * |z| + 2 * a + 1)
  let S := (Icc 1 N).image (dSeq a d)
  let P := S.filter (0 < ·)
  let Q := S.filter (· < 0)
  let T := Q.image Neg.neg
  have hp := hC N hN
  change 2 * (∑ x ∈ P, x) ≤ (P.card : ℤ) * (P.card + 1) + P.card.sqrt + C at hp
  change C + 2 * |z| + 2 * a + 1 ≤ (P.card : ℤ) ∧
    (P.card : ℤ) * (P.card + 1) + P.card.sqrt + (C + 2 * |z| + 2 * a + 1) ≤
    ((Q.card : ℤ) + 1) * (Q.card + 2) + 2 * aSeq a d N at hB
  have hzS : z ∈ S := by
    by_contra h
    rcases lt_or_gt_of_ne hz with hn | hn
    · have hT : -z ∉ T := by
        intro hneg
        obtain ⟨u, hu, he⟩ := mem_image.mp hneg
        exact h (neg_injective he ▸ (mem_filter.mp hu).1)
      have hq := insert_bound (s := T) (by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        exact neg_pos.mpr (mem_filter.mp hu).2) (neg_pos.mpr hn) hT
      have hc : T.card = Q.card := card_image_of_injective _ neg_injective
      rw [hc] at hq
      have ht : (∑ x ∈ P, x) - (∑ x ∈ T, x) = d + aSeq a d N - a :=
        (split_total S).trans (total a d N hN)
      rw [abs_of_neg hn] at hB
      linarith [hB.2]
    · have hp' := insert_bound (s := P) (fun x hx => (mem_filter.mp hx).2) hn
        (fun hx => h (mem_filter.mp hx).1)
      rw [abs_of_pos hn] at hB
      have sq : (P.card.sqrt : ℤ) ≤ P.card := by exact_mod_cast Nat.sqrt_le_self _
      linarith [hB.1, Int.natCast_nonneg a]
  obtain ⟨i, hi, he⟩ := mem_image.mp hzS
  exact ⟨i, (mem_Icc.mp hi).1, he⟩

theorem main : H1 → H2 → OMA.R_oeis_a257903_R1.H2 := by
  intro h₁ h₂ a d
  constructor
  · intro hd z _
    subst d
    by_cases hz : z = 0
    · subst z
      refine ⟨1, show (1 : ℕ) ≤ 1 from le_rfl, ?_⟩
      rw [dSeq_eq_K _ _ _ le_rfl]
      rfl
    obtain ⟨i, hi, hz'⟩ := coverage h₁ h₂ a 0 le_rfl z hz
    exact ⟨i, hi, hz'⟩
  · intro hd z hz
    obtain ⟨i, hi, hz'⟩ := coverage h₁ h₂ a d hd.le z hz
    exact ⟨i, hi, hz'⟩

end OMA.R_oeis_a257903_R1_H2_R1
