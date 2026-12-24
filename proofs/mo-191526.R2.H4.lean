import OMAReductions.R_mo_191526_R2
import Mathlib

namespace Mo191526H4

open Finset OMA.S_mo_191526

private lemma card_inter_compl {A B : Finset (Fin 21)} (hA : A.card = 13) (hB : B.card = 13) :
    (Aᶜ ∩ Bᶜ).card + 5 = (A ∩ B).card := by
  have h1 : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by ext x; simp
  have h2 : (A ∪ B)ᶜ.card + (A ∪ B).card = 21 := by
    have := card_compl_add_card (A ∪ B)
    simpa [Fintype.card_fin] using this
  have h3 : (A ∪ B).card + (A ∩ B).card = A.card + B.card := card_union_add_card_inter A B
  rw [h1]
  omega

private lemma complement_family (F : Finset (Finset (Fin 21)))
    (hF : TwoIntersecting 21 13 7 9 F) (hcard : 105 ≤ F.card) :
    ∃ F' : Finset (Finset (Fin 21)),
      F'.card = 105 ∧
      (∀ B ∈ F', B.card = 8) ∧
      (∀ B ∈ F', ∀ C ∈ F', B ≠ C → (B ∩ C).card = 2 ∨ (B ∩ C).card = 4) := by
  obtain ⟨G, hGF, hGcard⟩ := exists_subset_card_eq hcard
  refine ⟨G.image (·ᶜ), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ compl_injective, hGcard]
  · intro B hB
    obtain ⟨A, hAG, rfl⟩ := mem_image.mp hB
    have hA : A.card = 13 := hF.1 A (hGF hAG)
    have hc := card_compl_add_card A
    simp only [Fintype.card_fin] at hc
    omega
  · intro B hB C hC hne
    obtain ⟨A₁, hA₁G, rfl⟩ := mem_image.mp hB
    obtain ⟨A₂, hA₂G, rfl⟩ := mem_image.mp hC
    have hne' : A₁ ≠ A₂ := fun h => hne (by rw [h])
    have hi := card_inter_compl (hF.1 A₁ (hGF hA₁G)) (hF.1 A₂ (hGF hA₂G))
    have h := hF.2 A₁ (hGF hA₁G) A₂ (hGF hA₂G) hne'
    omega

set_option maxHeartbeats 800000 in
private lemma is_2_design (F' : Finset (Finset (Fin 21)))
    (hcard : F'.card = 105)
    (hsize : ∀ B ∈ F', B.card = 8)
    (hinter : ∀ B ∈ F', ∀ C ∈ F', B ≠ C → (B ∩ C).card = 2 ∨ (B ∩ C).card = 4) :
    (∀ i : Fin 21, (F'.filter (fun B => i ∈ B)).card = 40) ∧
    (∀ i j : Fin 21, i ≠ j → (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card = 14) := by
  let r : Fin 21 → ℤ := fun i => ((F'.filter (fun B => i ∈ B)).card : ℤ)
  let lam : Fin 21 → Fin 21 → ℤ := fun i j => ((F'.filter (fun B => i ∈ B ∧ j ∈ B)).card : ℤ)
  let d : Fin 21 → ℤ := fun i => r i - 40
  let e : Fin 21 → Fin 21 → ℤ := fun i j => lam i j - 14
  have hsum_r : ∑ i : Fin 21, r i = 840 := by
    have hnat : ∑ i : Fin 21, (F'.filter (fun B => i ∈ B)).card = 840 := by
      calc ∑ i : Fin 21, (F'.filter (fun B => i ∈ B)).card
          = ∑ i : Fin 21, ∑ B ∈ F', (if i ∈ B then 1 else 0) :=
              sum_congr rfl fun i _ => card_filter _ _
        _ = ∑ B ∈ F', ∑ i : Fin 21, (if i ∈ B then 1 else 0) := sum_comm
        _ = ∑ B ∈ F', B.card :=
              sum_congr rfl fun B _ => by rw [← card_filter]; congr 1; ext i; simp
        _ = ∑ _B ∈ F', 8 := sum_congr rfl hsize
        _ = 840 := by simp [hcard]
    dsimp only [r]
    rw [← Nat.cast_sum, hnat]
    norm_num
  have hsum_d : ∑ i : Fin 21, d i = 0 := by
    simp only [d, sum_sub_distrib, hsum_r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hrow_lam : ∀ i : Fin 21, ∑ j ∈ univ.erase i, lam i j = 7 * r i := by
    intro i
    have hnat : ∑ j ∈ univ.erase i, (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card =
        7 * (F'.filter (fun B => i ∈ B)).card := by
      calc ∑ j ∈ univ.erase i, (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card
          = ∑ j ∈ univ.erase i, ∑ B ∈ F', (if i ∈ B ∧ j ∈ B then 1 else 0) :=
              sum_congr rfl fun j _ => card_filter _ _
        _ = ∑ B ∈ F', ∑ j ∈ univ.erase i, (if i ∈ B ∧ j ∈ B then 1 else 0) := sum_comm
        _ = ∑ B ∈ F', (if i ∈ B then 7 else 0) := by
              refine sum_congr rfl fun B hB => ?_
              by_cases hi : i ∈ B
              · simp only [hi, true_and, if_true]
                have heq : (univ.erase i).filter (fun j => j ∈ B) = B.erase i := by
                  ext j; simp
                rw [← card_filter, heq, card_erase_of_mem hi, hsize B hB]
              · simp [hi]
        _ = 7 * (F'.filter (fun B => i ∈ B)).card := by
              rw [card_filter, mul_sum]; refine sum_congr rfl fun B _ => ?_; split_ifs <;> simp
    dsimp only [lam, r]
    rw [← Nat.cast_sum, hnat]
    push_cast
    ring
  have hrow_e : ∀ i : Fin 21, ∑ j ∈ univ.erase i, e i j = 7 * d i := by
    intro i
    simp only [e, d, sum_sub_distrib, hrow_lam i, sum_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_r_sq : ∑ i : Fin 21, (r i) ^ 2 = ∑ B ∈ F', ∑ C ∈ F', ((B ∩ C).card : ℤ) := by
    have hnat : ∑ i : Fin 21, (F'.filter (fun B => i ∈ B)).card ^ 2 =
        ∑ B ∈ F', ∑ C ∈ F', (B ∩ C).card := by
      calc ∑ i : Fin 21, (F'.filter (fun B => i ∈ B)).card ^ 2
          = ∑ i : Fin 21, (∑ B ∈ F', if i ∈ B then 1 else 0) * (∑ C ∈ F', if i ∈ C then 1 else 0) :=
              sum_congr rfl fun i _ => by rw [sq, card_filter]
        _ = ∑ i : Fin 21, ∑ B ∈ F', ∑ C ∈ F', (if i ∈ B ∧ i ∈ C then 1 else 0) := by
              refine sum_congr rfl fun i _ => ?_
              rw [sum_mul_sum]
              refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
              by_cases h1 : i ∈ B <;> by_cases h2 : i ∈ C <;> simp [h1, h2]
        _ = ∑ B ∈ F', ∑ C ∈ F', ∑ i : Fin 21, (if i ∈ B ∧ i ∈ C then 1 else 0) := by
              rw [sum_comm]
              exact sum_congr rfl fun B _ => sum_comm
        _ = ∑ B ∈ F', ∑ C ∈ F', (B ∩ C).card :=
              sum_congr rfl fun B _ => sum_congr rfl fun C _ => by
                rw [← card_filter]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_inter]
    simpa only [r, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) hnat
  have hsum_lam_sq : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (lam i j) ^ 2 =
      ∑ B ∈ F', ∑ C ∈ F', ((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) := by
    have hnat : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card ^ 2 =
        ∑ B ∈ F', ∑ C ∈ F', (B ∩ C).card * ((B ∩ C).card - 1) := by
      calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card ^ 2
          = ∑ i : Fin 21, ∑ j ∈ univ.erase i,
              (∑ B ∈ F', if i ∈ B ∧ j ∈ B then 1 else 0) *
              (∑ C ∈ F', if i ∈ C ∧ j ∈ C then 1 else 0) := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
              rw [sq, card_filter]
        _ = ∑ i : Fin 21, ∑ j ∈ univ.erase i, ∑ B ∈ F', ∑ C ∈ F',
              (if i ∈ B ∧ j ∈ B ∧ i ∈ C ∧ j ∈ C then 1 else 0) := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
              rw [sum_mul_sum]
              refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
              by_cases h1 : i ∈ B ∧ j ∈ B <;> by_cases h2 : i ∈ C ∧ j ∈ C <;> simp [h1, h2]
        _ = ∑ B ∈ F', ∑ C ∈ F', ∑ i : Fin 21, ∑ j ∈ univ.erase i,
              (if i ∈ B ∩ C ∧ j ∈ B ∩ C then 1 else 0) := by
              have hswap : ∀ (f : Fin 21 → Fin 21 → Finset (Fin 21) → Finset (Fin 21) → ℕ),
                  ∑ i : Fin 21, ∑ j ∈ univ.erase i, ∑ B ∈ F', ∑ C ∈ F', f i j B C =
                  ∑ B ∈ F', ∑ C ∈ F', ∑ i : Fin 21, ∑ j ∈ univ.erase i, f i j B C := by
                intro f
                calc ∑ i, ∑ j ∈ univ.erase i, ∑ B ∈ F', ∑ C ∈ F', f i j B C
                    = ∑ i, ∑ B ∈ F', ∑ j ∈ univ.erase i, ∑ C ∈ F', f i j B C :=
                        sum_congr rfl fun i _ => sum_comm
                  _ = ∑ B ∈ F', ∑ i, ∑ j ∈ univ.erase i, ∑ C ∈ F', f i j B C := sum_comm
                  _ = ∑ B ∈ F', ∑ i, ∑ C ∈ F', ∑ j ∈ univ.erase i, f i j B C :=
                        sum_congr rfl fun B _ => sum_congr rfl fun i _ => sum_comm
                  _ = ∑ B ∈ F', ∑ C ∈ F', ∑ i, ∑ j ∈ univ.erase i, f i j B C :=
                        sum_congr rfl fun B _ => sum_comm
              rw [hswap]
              refine sum_congr rfl fun B _ => sum_congr rfl fun C _ =>
                sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
              by_cases h1 : i ∈ B <;> by_cases h2 : j ∈ B <;>
                by_cases h3 : i ∈ C <;> by_cases h4 : j ∈ C <;> simp [h1, h2, h3, h4]
        _ = ∑ B ∈ F', ∑ C ∈ F', (B ∩ C).card * ((B ∩ C).card - 1) := by
              refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
              calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, (if i ∈ B ∩ C ∧ j ∈ B ∩ C then 1 else 0)
                  = ∑ i : Fin 21, (if i ∈ B ∩ C then ((B ∩ C).card - 1) else 0) := by
                      refine sum_congr rfl fun i _ => ?_
                      by_cases hi : i ∈ B ∩ C
                      · simp only [hi, true_and, if_true]
                        have heq : (univ.erase i).filter (fun j => j ∈ B ∩ C) = (B ∩ C).erase i := by
                          ext j; simp
                        rw [← card_filter, heq, card_erase_of_mem hi]
                      · simp [hi]
                _ = (B ∩ C).card * ((B ∩ C).card - 1) := by
                      rw [← sum_filter, sum_const, smul_eq_mul]
                      have hfilt : (univ.filter fun i : Fin 21 => i ∈ B ∩ C) = B ∩ C := by
                        simp only [filter_mem_eq_inter, univ_inter]
                      rw [hfilt]
    have hcast : ∀ a : ℕ, ((a * (a - 1) : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
      intro a; cases a <;> simp
    have h1 : (∑ i : Fin 21, ∑ j ∈ univ.erase i, (lam i j) ^ 2) =
        ∑ B ∈ F', ∑ C ∈ F', (((B ∩ C).card * ((B ∩ C).card - 1) : ℕ) : ℤ) := by
      simpa only [lam, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) hnat
    rw [h1]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => hcast (B ∩ C).card
  let V1 : ℤ := ∑ i : Fin 21, (d i) ^ 2
  let V2 : ℤ := ∑ i : Fin 21, ∑ j ∈ univ.erase i, (e i j) ^ 2
  have hV1 : ∑ i : Fin 21, (r i) ^ 2 = V1 + 33600 := by
    have : ∑ i : Fin 21, (d i) ^ 2 = ∑ i : Fin 21, (r i) ^ 2 - 80 * (∑ i : Fin 21, r i) + 33600 := by
      calc ∑ i : Fin 21, (d i) ^ 2
          = ∑ i : Fin 21, ((r i) ^ 2 - 80 * r i + 1600) := by
              refine sum_congr rfl fun i _ => ?_; simp only [d]; ring
        _ = ∑ i : Fin 21, (r i) ^ 2 - 80 * (∑ i : Fin 21, r i) + 33600 := by
              simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
                card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
    linarith
  have hsum_lam : ∑ i : Fin 21, ∑ j ∈ univ.erase i, lam i j = 5880 := by
    calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, lam i j
        = ∑ i : Fin 21, 7 * r i := sum_congr rfl fun i _ => hrow_lam i
      _ = 7 * ∑ i : Fin 21, r i := (mul_sum _ _ _).symm
      _ = 5880 := by rw [hsum_r]; norm_num
  have hV2 : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (lam i j) ^ 2 = V2 + 82320 := by
    have : V2 = ∑ i : Fin 21, ∑ j ∈ univ.erase i, (lam i j) ^ 2 -
        28 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, lam i j) + 82320 := by
      calc V2
          = ∑ i : Fin 21, ∑ j ∈ univ.erase i, ((lam i j) ^ 2 - 28 * lam i j + 196) := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_; simp only [e]; ring
        _ = ∑ i : Fin 21, ∑ j ∈ univ.erase i, (lam i j) ^ 2 -
              28 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, lam i j) + 82320 := by
              simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
                card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
    linarith
  have hquad : ∑ B ∈ F', ∑ C ∈ F',
      (((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) - 5 * ((B ∩ C).card : ℤ) + 8) = 2520 := by
    calc ∑ B ∈ F', ∑ C ∈ F',
            (((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) - 5 * ((B ∩ C).card : ℤ) + 8)
        = ∑ B ∈ F', ∑ C ∈ F', (if B = C then (24 : ℤ) else 0) := by
            refine sum_congr rfl fun B hB => sum_congr rfl fun C hC => ?_
            by_cases hBC : B = C
            · subst hBC; simp [hsize B hB]
            · simp only [hBC, if_false]
              rcases hinter B hB C hC hBC with h | h <;> rw [h] <;> norm_num
      _ = ∑ B ∈ F', (24 : ℤ) := by
            refine sum_congr rfl fun B hB => by simp [hB]
      _ = 2520 := by simp [hcard]
  have hV2_eq : V2 = 5 * V1 := by
    have h1 : ∑ B ∈ F', ∑ C ∈ F',
        (((B ∩ C).card : ℤ) * (((B ∩ C).card : ℤ) - 1) - 5 * ((B ∩ C).card : ℤ) + 8) =
        (V2 + 82320) - 5 * (V1 + 33600) + 8 * 105 * 105 := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hsum_lam_sq, ← hsum_r_sq,
        hV1, hV2, sum_const, hcard, nsmul_eq_mul]
      ring
    linarith
  have hsym : ∀ i j : Fin 21, e i j = e j i := by
    intro i j
    simp only [e, lam]
    have hfilt : (F'.filter fun B => i ∈ B ∧ j ∈ B) = F'.filter fun B => j ∈ B ∧ i ∈ B :=
      filter_congr fun B _ => and_comm
    rw [hfilt]
  have hcross : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) * e i j = 14 * V1 := by
    have hsplit : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) * e i j =
        (∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * e i j) +
        (∑ i : Fin 21, ∑ j ∈ univ.erase i, d j * e i j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
    have hpart1 : ∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * e i j = 7 * V1 := by
      calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * e i j
          = ∑ i : Fin 21, d i * (∑ j ∈ univ.erase i, e i j) :=
              sum_congr rfl fun i _ => (mul_sum _ _ _).symm
        _ = ∑ i : Fin 21, d i * (7 * d i) :=
              sum_congr rfl fun i _ => by rw [hrow_e i]
        _ = 7 * V1 := by
              rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    have hpart2 : ∑ i : Fin 21, ∑ j ∈ univ.erase i, d j * e i j =
        ∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * e i j := by
      have h1 : ∀ f : Fin 21 → Fin 21 → ℤ,
          ∑ i : Fin 21, ∑ j ∈ univ.erase i, f i j =
          ∑ i : Fin 21, ∑ j : Fin 21, if i = j then 0 else f i j := by
        intro f; refine sum_congr rfl fun i _ => ?_
        rw [← sum_erase_add _ _ (mem_univ i)]
        simp only [if_true, add_zero]
        refine sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (ne_of_mem_erase hj).symm
        simp [hne]
      rw [h1, h1, sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij, hsym i j]
    linarith
  have hdd : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) ^ 2 = 38 * V1 := by
    have h1 : ∀ i : Fin 21, ∑ j ∈ univ.erase i, d j = -d i := by
      intro i
      have h := add_sum_erase (univ : Finset (Fin 21)) d (mem_univ i)
      linarith
    have h2 : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i) ^ 2 = 20 * V1 := by
      simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      ring
    have h3 : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d j) ^ 2 = 20 * V1 := by
      have : ∀ i : Fin 21, ∑ j ∈ univ.erase i, (d j) ^ 2 = V1 - (d i) ^ 2 := by
        intro i
        have h := add_sum_erase (univ : Finset (Fin 21)) (fun j => (d j) ^ 2) (mem_univ i)
        linarith
      calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d j) ^ 2
          = ∑ i : Fin 21, (V1 - (d i) ^ 2) := sum_congr rfl fun i _ => this i
        _ = 21 * V1 - V1 := by
              simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              rfl
        _ = 20 * V1 := by ring
    have h4 : ∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * d j = -V1 := by
      calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * d j
          = ∑ i : Fin 21, d i * (∑ j ∈ univ.erase i, d j) :=
              sum_congr rfl fun i _ => (mul_sum _ _ _).symm
        _ = ∑ i : Fin 21, -(d i) ^ 2 := sum_congr rfl fun i _ => by rw [h1 i]; ring
        _ = -V1 := by rw [sum_neg_distrib]
    have hexp : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) ^ 2 =
        (∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i) ^ 2) +
        2 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, d i * d j) +
        (∑ i : Fin 21, ∑ j ∈ univ.erase i, (d j) ^ 2) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
    linarith
  have hproj_nonneg : 0 ≤ ∑ i : Fin 21, ∑ j ∈ univ.erase i, (19 * e i j - 7 * (d i + d j)) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hproj_eq : ∑ i : Fin 21, ∑ j ∈ univ.erase i, (19 * e i j - 7 * (d i + d j)) ^ 2 =
      361 * V2 - 266 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) * e i j) +
      49 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) ^ 2) := by
    calc ∑ i : Fin 21, ∑ j ∈ univ.erase i, (19 * e i j - 7 * (d i + d j)) ^ 2
        = ∑ i : Fin 21, ∑ j ∈ univ.erase i,
            (361 * (e i j) ^ 2 - 266 * ((d i + d j) * e i j) + 49 * (d i + d j) ^ 2) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = 361 * V2 - 266 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) * e i j) +
            49 * (∑ i : Fin 21, ∑ j ∈ univ.erase i, (d i + d j) ^ 2) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; rfl
  have hV1_zero : V1 = 0 := by
    have hV1_nn : 0 ≤ V1 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hV2_zero : V2 = 0 := by linarith
  constructor
  · intro i
    have hi : (d i) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (d j)).mp hV1_zero i (mem_univ i)
    have hdi : d i = 0 := sq_eq_zero_iff.mp hi
    have hri : r i = 40 := by simp only [d] at hdi; linarith
    have : ((F'.filter fun B => i ∈ B).card : ℤ) = (40 : ℕ) := by simpa [r] using hri
    exact Nat.cast_injective this
  · intro i j hij
    have hi : ∑ k ∈ univ.erase i, (e i k) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg (e a b)).mp
        hV2_zero i (mem_univ i)
    have hj : (e i j) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (e i b)).mp
        hi j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    have heij : e i j = 0 := sq_eq_zero_iff.mp hj
    have hlam : lam i j = 14 := by simp only [e] at heij; linarith
    have : ((F'.filter fun B => i ∈ B ∧ j ∈ B).card : ℤ) = (14 : ℕ) := by simpa [lam] using hlam
    exact Nat.cast_injective this

private def toVec (A : Finset (Fin 21)) : Fin 21 → ZMod 2 :=
  fun i => if i ∈ A then 1 else 0

private def toSet (v : Fin 21 → ZMod 2) : Finset (Fin 21) :=
  univ.filter (fun i => v i = 1)

private def dot (u v : Fin 21 → ZMod 2) : ZMod 2 :=
  ∑ i : Fin 21, u i * v i

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma toSet_toVec (A : Finset (Fin 21)) : toSet (toVec A) = A := by
  ext i
  simp only [toSet, toVec]
  by_cases hi : i ∈ A <;> simp [hi]

private lemma toVec_toSet (v : Fin 21 → ZMod 2) : toVec (toSet v) = v := by
  ext i
  simp only [toVec, toSet, mem_filter, mem_univ, true_and]
  rcases zmod2_cases (v i) with h | h <;> simp [h]

private lemma toVec_injective : Function.Injective toVec :=
  Function.LeftInverse.injective toSet_toVec

private lemma toSet_zero : toSet 0 = ∅ := by
  ext i; simp [toSet]

private lemma toSet_add (u v : Fin 21 → ZMod 2) :
    toSet (u + v) = symmDiff (toSet u) (toSet v) := by
  ext i
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [toSet, mem_filter, mem_univ, true_and, Pi.add_apply, mem_symmDiff]
  rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;>
    simp [h1, h2, h11]

private lemma toVec_symmDiff (A B : Finset (Fin 21)) :
    toVec (symmDiff A B) = toVec A + toVec B := by
  rw [← toSet_toVec A, ← toSet_toVec B, ← toSet_add, toVec_toSet, toVec_toSet, toVec_toSet]

private lemma dot_toVec (A B : Finset (Fin 21)) :
    dot (toVec A) (toVec B) = ((A ∩ B).card : ZMod 2) := by
  simp only [dot, toVec]
  calc ∑ i : Fin 21, (if i ∈ A then (1 : ZMod 2) else 0) * (if i ∈ B then 1 else 0)
      = ∑ i : Fin 21, (if i ∈ A ∩ B then (1 : ZMod 2) else 0) := by
          refine sum_congr rfl fun i _ => ?_
          by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [h1, h2]
    _ = ((A ∩ B).card : ZMod 2) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext i; simp

private lemma dot_eq_zero_iff_even (A B : Finset (Fin 21)) :
    dot (toVec A) (toVec B) = 0 ↔ Even (A ∩ B).card := by
  rw [dot_toVec, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma card_symmDiff_add_two_mul_inter (A B : Finset (Fin 21)) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have heq : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x; simp [mem_symmDiff, mem_union, mem_sdiff]
  have h1 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [heq, card_union_of_disjoint hd]
  have h2 : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
  have h3 : (B \ A).card + (B ∩ A).card = B.card := card_sdiff_add_card_inter B A
  have h4 : B ∩ A = A ∩ B := inter_comm B A
  rw [h4] at h3
  omega

private lemma card_even_symmDiff_inter (A B S : Finset (Fin 21)) :
    Even ((symmDiff A B) ∩ S).card ↔ (Even (A ∩ S).card ↔ Even (B ∩ S).card) := by
  have hdist : symmDiff A B ∩ S = symmDiff (A ∩ S) (B ∩ S) := by
    ext x; simp only [mem_inter, mem_symmDiff]; tauto
  rw [hdist]
  have h := card_symmDiff_add_two_mul_inter (A ∩ S) (B ∩ S)
  simp only [even_iff_two_dvd]
  omega

private lemma neg_one_pow_symmDiff_inter (A B S : Finset (Fin 21)) (hodd : ¬ Even (B ∩ S).card) :
    (-1 : ℤ) ^ ((symmDiff A B) ∩ S).card = -((-1 : ℤ) ^ (A ∩ S).card) := by
  have h := card_even_symmDiff_inter A B S
  by_cases ha : Even (A ∩ S).card
  · have hno : ¬ Even ((symmDiff A B) ∩ S).card := by rw [h]; tauto
    rw [ha.neg_one_pow, (Nat.not_even_iff_odd.mp hno).neg_one_pow]
  · have hyes : Even ((symmDiff A B) ∩ S).card := by rw [h]; tauto
    rw [hyes.neg_one_pow, (Nat.not_even_iff_odd.mp ha).neg_one_pow]
    norm_num

private lemma four_dvd_symmDiff {A B : Finset (Fin 21)}
    (hA : 4 ∣ A.card) (hB : 4 ∣ B.card) (hAB : Even (A ∩ B).card) :
    4 ∣ (symmDiff A B).card := by
  have h := card_symmDiff_add_two_mul_inter A B
  rw [even_iff_two_dvd] at hAB
  omega

private lemma code_dim_le_ten (Csub : Submodule (ZMod 2) (Fin 21 → ZMod 2))
    (horth : ∀ u ∈ Csub, ∀ v ∈ Csub, dot u v = 0) :
    Module.finrank (ZMod 2) Csub ≤ 10 := by
  let res : (Fin 21 → ZMod 2) →ₗ[ZMod 2] (Csub →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun u => dot v u.1
          map_add' := fun u₁ u₂ => by
            simp only [dot, Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib]
          map_smul' := fun c u => by
            simp only [dot, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_sum]
            refine sum_congr rfl fun i _ => by ring }
      map_add' := fun v₁ v₂ => by
        ext u; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dot,
          Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun c v => by
        ext u; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, dot,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun i _ => by ring }
  have hker : Csub ≤ LinearMap.ker res := by
    intro v hv
    rw [LinearMap.mem_ker]
    ext u
    exact horth v hv u.1 u.2
  have hsurj : Function.Surjective res := by
    intro f
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl Csub
    let g : (Fin 21 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      f.comp (Submodule.linearProjOfIsCompl Csub Q hQ)
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext u
    have hu : u.1 = ∑ i : Fin 21, (u.1 i) • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hgu : g u.1 = dot (fun i => g (Pi.single i 1)) u.1 := by
      calc g u.1 = g (∑ i : Fin 21, (u.1 i) • Pi.single i (1 : ZMod 2)) := by rw [← hu]
        _ = ∑ i : Fin 21, (u.1 i) * g (Pi.single i 1) := by
              rw [map_sum]; refine sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        _ = dot (fun i => g (Pi.single i 1)) u.1 := by
              simp only [dot]; refine sum_congr rfl fun i _ => mul_comm _ _
    have hproj : Submodule.linearProjOfIsCompl Csub Q hQ u.1 = u :=
      Submodule.linearProjOfIsCompl_apply_left hQ u
    change dot (fun i => g (Pi.single i 1)) u.1 = f u
    rw [← hgu]
    change f (Submodule.linearProjOfIsCompl Csub Q hQ u.1) = f u
    rw [hproj]
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  have htop : LinearMap.range res = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [htop, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrk
  have hmono : Module.finrank (ZMod 2) Csub ≤ Module.finrank (ZMod 2) (LinearMap.ker res) :=
    Submodule.finrank_mono hker
  omega

private def kraw (j w : ℕ) : ℤ :=
  ∑ r ∈ range (j + 1), (-1 : ℤ) ^ r * (w.choose r : ℤ) * ((21 - w).choose (j - r) : ℤ)

private lemma sum_powersetCard_neg_one_inter (A : Finset (Fin 21)) (j : ℕ) :
    ∑ S ∈ (univ : Finset (Fin 21)).powersetCard j, (-1 : ℤ) ^ (A ∩ S).card = kraw j A.card := by
  have hmaps : ∀ S ∈ (univ : Finset (Fin 21)).powersetCard j, (A ∩ S).card ∈ range (j + 1) := by
    intro S hS
    rw [mem_range]
    have h1 : (A ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have h2 : S.card = j := (mem_powersetCard.mp hS).2
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  simp only [kraw]
  refine sum_congr rfl fun r hr => ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
  calc ∑ S ∈ ((univ : Finset (Fin 21)).powersetCard j).filter (fun S => (A ∩ S).card = r),
          (-1 : ℤ) ^ (A ∩ S).card
      = ∑ _S ∈ ((univ : Finset (Fin 21)).powersetCard j).filter (fun S => (A ∩ S).card = r),
          (-1 : ℤ) ^ r := sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
    _ = ((((univ : Finset (Fin 21)).powersetCard j).filter (fun S => (A ∩ S).card = r)).card : ℤ) *
          (-1 : ℤ) ^ r := by simp [nsmul_eq_mul]
    _ = (-1 : ℤ) ^ r * (A.card.choose r : ℤ) * ((21 - A.card).choose (j - r) : ℤ) := by
          have hcard_eq :
              (((univ : Finset (Fin 21)).powersetCard j).filter (fun S => (A ∩ S).card = r)).card =
              A.card.choose r * (21 - A.card).choose (j - r) := by
            have hbij :
                ((A.powersetCard r) ×ˢ ((Aᶜ).powersetCard (j - r))).card =
                (((univ : Finset (Fin 21)).powersetCard j).filter (fun S => (A ∩ S).card = r)).card := by
              refine card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
              · intro ⟨S₁, S₂⟩ hp
                rcases mem_product.mp hp with ⟨h1, h2⟩
                rcases mem_powersetCard.mp h1 with ⟨hS1A, hS1c⟩
                rcases mem_powersetCard.mp h2 with ⟨hS2A, hS2c⟩
                have hd : Disjoint S₁ S₂ := disjoint_left.mpr fun x hx1 hx2 =>
                  (mem_compl.mp (hS2A hx2)) (hS1A hx1)
                have hAS : A ∩ (S₁ ∪ S₂) = S₁ := by
                  ext x; simp only [mem_inter, mem_union]
                  constructor
                  · rintro ⟨hxA, hx1 | hx2⟩
                    · exact hx1
                    · exact absurd hxA (mem_compl.mp (hS2A hx2))
                  · intro hx1; exact ⟨hS1A hx1, Or.inl hx1⟩
                rw [mem_filter, mem_powersetCard]
                exact ⟨⟨subset_univ _, by rw [card_union_of_disjoint hd, hS1c, hS2c]; omega⟩,
                  by rw [hAS, hS1c]⟩
              · intro ⟨S₁, S₂⟩ hp ⟨T₁, T₂⟩ hq heq
                rcases mem_product.mp hp with ⟨h1, h2⟩
                rcases mem_product.mp hq with ⟨h3, h4⟩
                rcases mem_powersetCard.mp h1 with ⟨hS1A, _⟩
                rcases mem_powersetCard.mp h2 with ⟨hS2A, _⟩
                rcases mem_powersetCard.mp h3 with ⟨hT1A, _⟩
                rcases mem_powersetCard.mp h4 with ⟨hT2A, _⟩
                have hL : S₁ = T₁ := by
                  have : A ∩ (S₁ ∪ S₂) = A ∩ (T₁ ∪ T₂) := by rw [heq]
                  ext x
                  have hx := Finset.ext_iff.mp this x
                  simp only [mem_inter, mem_union] at hx
                  constructor
                  · intro hx1
                    have := hx.mp ⟨hS1A hx1, Or.inl hx1⟩
                    rcases this.2 with ht1 | ht2
                    · exact ht1
                    · exact absurd this.1 (mem_compl.mp (hT2A ht2))
                  · intro hx1
                    have := hx.mpr ⟨hT1A hx1, Or.inl hx1⟩
                    rcases this.2 with hs1 | hs2
                    · exact hs1
                    · exact absurd this.1 (mem_compl.mp (hS2A hs2))
                have hR : S₂ = T₂ := by
                  have : (S₁ ∪ S₂) \ A = (T₁ ∪ T₂) \ A := by rw [heq]
                  ext x
                  have hx := Finset.ext_iff.mp this x
                  simp only [mem_sdiff, mem_union] at hx
                  constructor
                  · intro hx2
                    have := hx.mp ⟨Or.inr hx2, mem_compl.mp (hS2A hx2)⟩
                    rcases this.1 with ht1 | ht2
                    · exact absurd (hT1A ht1) this.2
                    · exact ht2
                  · intro hx2
                    have := hx.mpr ⟨Or.inr hx2, mem_compl.mp (hT2A hx2)⟩
                    rcases this.1 with hs1 | hs2
                    · exact absurd (hS1A hs1) this.2
                    · exact hs2
                exact Prod.ext hL hR
              · intro S hS
                rcases mem_filter.mp hS with ⟨hSp, hAS⟩
                have hSc : S.card = j := (mem_powersetCard.mp hSp).2
                have hsd : (S \ A).card + (S ∩ A).card = S.card := card_sdiff_add_card_inter S A
                have hcomm : S ∩ A = A ∩ S := inter_comm S A
                refine ⟨⟨A ∩ S, S \ A⟩, ?_, ?_⟩
                · rw [mem_product, mem_powersetCard, mem_powersetCard]
                  refine ⟨⟨inter_subset_left, hAS⟩, ⟨?_, ?_⟩⟩
                  · intro x hx; exact mem_compl.mpr (mem_sdiff.mp hx).2
                  · dsimp only; rw [hcomm] at hsd; omega
                · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
            rw [← hbij, card_product, card_powersetCard, card_powersetCard]
            congr 2
            have hc := card_compl_add_card A
            simp only [Fintype.card_fin] at hc
            omega
          rw [hcard_eq]
          push_cast
          ring

private lemma dual_card_small (F' : Finset (Finset (Fin 21)))
    (hr : ∀ i : Fin 21, (F'.filter (fun B => i ∈ B)).card = 40)
    (hlam : ∀ i j : Fin 21, i ≠ j → (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card = 14) :
    let dual := fun j => ((univ : Finset (Fin 21)).powersetCard j).filter
      (fun S => ∀ B ∈ F', Even (B ∩ S).card)
    (dual 0).card = 1 ∧ (dual 1).card = 0 ∧ (dual 2).card = 0 ∧ (dual 3).card = 0 := by
  intro dual
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : dual 0 = {∅} := by
      ext S
      simp only [dual, mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton,
        card_eq_zero]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun B _ => by simp⟩
    rw [heq, card_singleton]
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    rcases mem_filter.mp hS with ⟨hSp, hEven⟩
    obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hSp).2
    have hne : (F'.filter (fun B => i ∈ B)).Nonempty :=
      card_pos.mp (by rw [hr i]; norm_num)
    obtain ⟨B, hB⟩ := hne
    rcases mem_filter.mp hB with ⟨hBF, hiB⟩
    have h1 := hEven B hBF
    have heq : B ∩ {i} = {i} := by ext x; simp [hiB]
    rw [heq, card_singleton] at h1
    exact (by decide : ¬ Even 1) h1
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    rcases mem_filter.mp hS with ⟨hSp, hEven⟩
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hSp).2
    have hpart : (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card +
        (F'.filter (fun B => i ∈ B ∧ j ∉ B)).card = (F'.filter (fun B => i ∈ B)).card := by
      have hd : Disjoint (F'.filter (fun B => i ∈ B ∧ j ∈ B))
          (F'.filter (fun B => i ∈ B ∧ j ∉ B)) :=
        disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
      rw [← card_union_of_disjoint hd]
      congr 1; ext B; simp only [mem_union, mem_filter]; tauto
    have hpos : 0 < (F'.filter (fun B => i ∈ B ∧ j ∉ B)).card := by
      have := hr i; have := hlam i j hij; omega
    obtain ⟨B, hB⟩ := card_pos.mp hpos
    rcases mem_filter.mp hB with ⟨hBF, hiB, hjB⟩
    have h1 := hEven B hBF
    have heq : B ∩ {i, j} = {i} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hxB, rfl | rfl⟩
        · rfl
        · exact absurd hxB hjB
      · rintro rfl; exact ⟨hiB, Or.inl rfl⟩
    rw [heq, card_singleton] at h1
    exact (by decide : ¬ Even 1) h1
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    rcases mem_filter.mp hS with ⟨hSp, hEven⟩
    have hSc : S.card = 3 := (mem_powersetCard.mp hSp).2
    let m2 := (F'.filter (fun B => (B ∩ S).card = 2)).card
    have h02 : ∀ B ∈ F', (B ∩ S).card = 0 ∨ (B ∩ S).card = 2 := by
      intro B hBF
      have hle : (B ∩ S).card ≤ 3 := (card_le_card inter_subset_right).trans hSc.le
      have hev := hEven B hBF
      rw [even_iff_two_dvd] at hev
      omega
    have hsum1_lhs : ∑ B ∈ F', (B ∩ S).card = 2 * m2 := by
      calc ∑ B ∈ F', (B ∩ S).card
          = ∑ B ∈ F', (if (B ∩ S).card = 2 then 2 else 0) :=
              sum_congr rfl fun B hBF => by rcases h02 B hBF with h | h <;> simp [h]
        _ = 2 * m2 := by
              rw [← sum_filter, sum_const, smul_eq_mul]; ring
    have hsum1_rhs : ∑ B ∈ F', (B ∩ S).card = 120 := by
      calc ∑ B ∈ F', (B ∩ S).card
          = ∑ B ∈ F', ∑ i ∈ S, (if i ∈ B then 1 else 0) := by
              refine sum_congr rfl fun B _ => ?_
              rw [← card_filter]; congr 1; ext i; simp [and_comm]
        _ = ∑ i ∈ S, ∑ B ∈ F', (if i ∈ B then 1 else 0) := sum_comm
        _ = ∑ i ∈ S, 40 := sum_congr rfl fun i _ => by rw [← card_filter]; exact hr i
        _ = 120 := by simp [hSc]
    have hsum2_lhs : ∑ B ∈ F', (B ∩ S).card * ((B ∩ S).card - 1) = 2 * m2 := by
      calc ∑ B ∈ F', (B ∩ S).card * ((B ∩ S).card - 1)
          = ∑ B ∈ F', (if (B ∩ S).card = 2 then 2 else 0) :=
              sum_congr rfl fun B hBF => by rcases h02 B hBF with h | h <;> simp [h]
        _ = 2 * m2 := by
              rw [← sum_filter, sum_const, smul_eq_mul]; ring
    have hsum2_rhs : ∑ B ∈ F', (B ∩ S).card * ((B ∩ S).card - 1) = 84 := by
      calc ∑ B ∈ F', (B ∩ S).card * ((B ∩ S).card - 1)
          = ∑ B ∈ F', ∑ i ∈ S, ∑ j ∈ S.erase i, (if i ∈ B ∧ j ∈ B then 1 else 0) := by
              refine sum_congr rfl fun B _ => ?_
              calc (B ∩ S).card * ((B ∩ S).card - 1)
                  = ∑ i ∈ B ∩ S, ((B ∩ S).card - 1) := by simp
                _ = ∑ i ∈ S, (if i ∈ B then ((B ∩ S).card - 1) else 0) := by
                      rw [← sum_filter]; congr 1; ext i; simp [and_comm]
                _ = ∑ i ∈ S, ∑ j ∈ S.erase i, (if i ∈ B ∧ j ∈ B then 1 else 0) := by
                      refine sum_congr rfl fun i hiS => ?_
                      by_cases hiB : i ∈ B
                      · simp only [hiB, true_and, if_true]
                        rw [← card_filter]
                        have heq : (S.erase i).filter (fun j => j ∈ B) = (B ∩ S).erase i := by
                          ext j; simp only [mem_filter, mem_erase, mem_inter]; tauto
                        rw [heq, card_erase_of_mem (mem_inter.mpr ⟨hiB, hiS⟩)]
                      · simp [hiB]
        _ = ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ B ∈ F', (if i ∈ B ∧ j ∈ B then 1 else 0) := by
              rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
        _ = ∑ i ∈ S, ∑ j ∈ S.erase i, 14 := by
              refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
              rw [← card_filter]
              exact hlam i j (ne_of_mem_erase hj).symm
        _ = 84 := by
              have hc : ∀ i ∈ S, (S.erase i).card = 2 := fun i hi => by
                rw [card_erase_of_mem hi, hSc]
              simp only [sum_const, nsmul_eq_mul]
              calc ∑ i ∈ S, (S.erase i).card * 14
                  = ∑ _i ∈ S, 2 * 14 := sum_congr rfl fun i hi => by rw [hc i hi]
                _ = 84 := by simp [hSc]
    omega

set_option maxHeartbeats 800000 in
private lemma code_structure (F' : Finset (Finset (Fin 21)))
    (hcard : F'.card = 105)
    (hsize : ∀ B ∈ F', B.card = 8)
    (hinter : ∀ B ∈ F', ∀ C ∈ F', B ≠ C → (B ∩ C).card = 2 ∨ (B ∩ C).card = 4)
    (hr : ∀ i : Fin 21, (F'.filter (fun B => i ∈ B)).card = 40)
    (hlam : ∀ i j : Fin 21, i ≠ j → (F'.filter (fun B => i ∈ B ∧ j ∈ B)).card = 14) :
    ∃ C : Finset (Finset (Fin 21)),
      (∀ B ∈ F', B ∈ C) ∧
      (∀ A ∈ C, ∀ B ∈ C, symmDiff A B ∈ C) ∧
      (∀ A ∈ C, 4 ∣ A.card) ∧
      (∀ A ∈ C, ∀ B ∈ F', Even (A ∩ B).card) ∧
      (C.filter (fun A => A.card = 4)).card = 0 ∧
      (C.filter (fun A => A.card = 16)).card = 21 ∧
      (C.filter (fun A => A.card = 20)).card = 0 := by
  classical
  let Csub : Submodule (ZMod 2) (Fin 21 → ZMod 2) :=
    Submodule.span (ZMod 2) (toVec '' (F' : Set (Finset (Fin 21))))
  have hF_orth : ∀ A ∈ F', ∀ B ∈ F', dot (toVec A) (toVec B) = 0 := by
    intro A hA B hB
    rw [dot_eq_zero_iff_even]
    by_cases hAB : A = B
    · subst hAB; rw [inter_self, hsize A hA]; decide
    · rcases hinter A hA B hB hAB with h | h <;> rw [h] <;> decide
  have horth : ∀ u ∈ Csub, ∀ v ∈ Csub, dot u v = 0 := by
    have h1 : ∀ u ∈ Csub, ∀ B ∈ F', dot u (toVec B) = 0 := by
      intro u hu B hB
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        rcases hx with ⟨A, hAF, rfl⟩
        exact hF_orth A hAF B hB
      · simp [dot]
      · intro x y _ _ hx hy
        simp only [dot, Pi.add_apply, add_mul, sum_add_distrib] at hx hy ⊢
        rw [hx, hy, add_zero]
      · intro c x _ hx
        simp only [dot, Pi.smul_apply, smul_eq_mul] at hx ⊢
        have : ∑ i : Fin 21, c * x i * toVec B i = c * ∑ i : Fin 21, x i * toVec B i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
        rw [this, hx, mul_zero]
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      rcases hx with ⟨B, hBF, rfl⟩
      exact h1 u hu B hBF
    · simp [dot]
    · intro x y _ _ hx hy
      simp only [dot, Pi.add_apply, mul_add, sum_add_distrib] at hx hy ⊢
      rw [hx, hy, add_zero]
    · intro c x _ hx
      simp only [dot, Pi.smul_apply, smul_eq_mul] at hx ⊢
      have : ∑ i : Fin 21, u i * (c * x i) = c * ∑ i : Fin 21, u i * x i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      rw [this, hx, mul_zero]
  have h4_sub : ∀ u ∈ Csub, 4 ∣ (toSet u).card := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro x hx
      rcases hx with ⟨A, hAF, rfl⟩
      rw [toSet_toVec, hsize A hAF]; decide
    · rw [toSet_zero, card_empty]; decide
    · intro x y hx hy h4x h4y
      rw [toSet_add]
      have hxy : Even ((toSet x) ∩ (toSet y)).card := by
        rw [← dot_eq_zero_iff_even, toVec_toSet, toVec_toSet]
        exact horth x hx y hy
      exact four_dvd_symmDiff h4x h4y hxy
    · intro c x _ h4x
      fin_cases c
      · change 4 ∣ (toSet (0 • x)).card
        rw [zero_smul, toSet_zero, card_empty]; decide
      · change 4 ∣ (toSet (1 • x)).card
        rw [one_smul]; exact h4x
  let C : Finset (Finset (Fin 21)) := univ.filter (fun A => toVec A ∈ Csub)
  have hF_sub : ∀ B ∈ F', B ∈ C := fun B hB =>
    mem_filter.mpr ⟨mem_univ B, Submodule.subset_span ⟨B, hB, rfl⟩⟩
  have hzero_mem : ∅ ∈ C := by
    refine mem_filter.mpr ⟨mem_univ ∅, ?_⟩
    have : toVec ∅ = 0 := by ext i; simp [toVec]
    rw [this]; exact Csub.zero_mem
  have hsymm_mem : ∀ A ∈ C, ∀ B ∈ C, symmDiff A B ∈ C := by
    intro A hA B hB
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [toVec_symmDiff]
    exact Csub.add_mem (mem_filter.mp hA).2 (mem_filter.mp hB).2
  have h4 : ∀ A ∈ C, 4 ∣ A.card := by
    intro A hA
    have := h4_sub (toVec A) (mem_filter.mp hA).2
    rwa [toSet_toVec] at this
  have hCEven : ∀ A ∈ C, ∀ B ∈ F', Even (A ∩ B).card := by
    intro A hA B hB
    rw [← dot_eq_zero_iff_even]
    exact horth (toVec A) (mem_filter.mp hA).2 (toVec B) (mem_filter.mp (hF_sub B hB)).2
  have hdim_le : Module.finrank (ZMod 2) Csub ≤ 10 := code_dim_le_ten Csub horth
  have hC_card_eq : C.card = 2 ^ Module.finrank (ZMod 2) Csub := by
    have h1 : C.card = Fintype.card Csub := by
      refine card_bij (fun A hA => (⟨toVec A, (mem_filter.mp hA).2⟩ : Csub)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro A₁ _ A₂ _ heq
        exact toVec_injective (congrArg Subtype.val heq)
      · intro u _
        refine ⟨toSet u.1, mem_filter.mpr ⟨mem_univ _, by rw [toVec_toSet]; exact u.2⟩, ?_⟩
        ext i; exact congrFun (toVec_toSet u.1) i
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hC_le : C.card ≤ 1024 := by
    rw [hC_card_eq]
    calc 2 ^ Module.finrank (ZMod 2) Csub ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hdim_le
      _ = 1024 := by norm_num
  have hC_ge : 106 ≤ C.card := by
    have hsub : insert ∅ F' ⊆ C := insert_subset hzero_mem hF_sub
    have hnot : ∅ ∉ F' := fun h => by have := hsize ∅ h; norm_num at this
    calc 106 = (insert ∅ F').card := by rw [card_insert_of_notMem hnot, hcard]
      _ ≤ C.card := card_le_card hsub
  let dual := fun j => ((univ : Finset (Fin 21)).powersetCard j).filter
    (fun S => ∀ B ∈ F', Even (B ∩ S).card)
  have hmac : ∀ j : ℕ, ∑ A ∈ C, kraw j A.card = (C.card : ℤ) * ((dual j).card : ℤ) := by
    intro j
    calc ∑ A ∈ C, kraw j A.card
        = ∑ A ∈ C, ∑ S ∈ (univ : Finset (Fin 21)).powersetCard j, (-1 : ℤ) ^ (A ∩ S).card :=
            sum_congr rfl fun A _ => (sum_powersetCard_neg_one_inter A j).symm
      _ = ∑ S ∈ (univ : Finset (Fin 21)).powersetCard j, ∑ A ∈ C, (-1 : ℤ) ^ (A ∩ S).card :=
            sum_comm
      _ = ∑ S ∈ (univ : Finset (Fin 21)).powersetCard j,
            (if ∀ B ∈ F', Even (B ∩ S).card then (C.card : ℤ) else 0) := by
            refine sum_congr rfl fun S _ => ?_
            by_cases hS : ∀ B ∈ F', Even (B ∩ S).card
            · rw [if_pos hS]
              have hall : ∀ A ∈ C, Even (A ∩ S).card := by
                intro A hA
                rw [← dot_eq_zero_iff_even]
                have hdot_S : ∀ u ∈ Csub, dot u (toVec S) = 0 := by
                  intro u hu
                  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
                  · intro x hx
                    rcases hx with ⟨B, hBF, rfl⟩
                    exact (dot_eq_zero_iff_even B S).mpr (hS B hBF)
                  · simp [dot]
                  · intro x y _ _ hx hy
                    simp only [dot, Pi.add_apply, add_mul, sum_add_distrib] at hx hy ⊢
                    rw [hx, hy, add_zero]
                  · intro c x _ hx
                    simp only [dot, Pi.smul_apply, smul_eq_mul] at hx ⊢
                    have : ∑ i : Fin 21, c * x i * toVec S i = c * ∑ i : Fin 21, x i * toVec S i := by
                      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
                    rw [this, hx, mul_zero]
                exact hdot_S (toVec A) (mem_filter.mp hA).2
              calc ∑ A ∈ C, (-1 : ℤ) ^ (A ∩ S).card
                  = ∑ _A ∈ C, (1 : ℤ) := sum_congr rfl fun A hA => (hall A hA).neg_one_pow
                _ = (C.card : ℤ) := by simp
            · rw [if_neg hS]
              push Not at hS
              obtain ⟨B₀, hB₀F, hodd⟩ := hS
              have hB₀C : B₀ ∈ C := hF_sub B₀ hB₀F
              have hinv : ∑ A ∈ C, (-1 : ℤ) ^ (A ∩ S).card =
                  ∑ A ∈ C, (-1 : ℤ) ^ ((symmDiff A B₀) ∩ S).card := by
                refine sum_bij (fun A _ => symmDiff A B₀)
                  (fun A hA => hsymm_mem A hA B₀ hB₀C) ?_ ?_ (fun A _ => by simp [symmDiff_assoc])
                · intro A₁ _ A₂ _ heq
                  have := congrArg (fun X => symmDiff X B₀) heq
                  simpa [symmDiff_assoc] using this
                · intro A hA
                  refine ⟨symmDiff A B₀, hsymm_mem A hA B₀ hB₀C, ?_⟩
                  simp [symmDiff_assoc]
              have hneg : ∑ A ∈ C, (-1 : ℤ) ^ ((symmDiff A B₀) ∩ S).card =
                  -(∑ A ∈ C, (-1 : ℤ) ^ (A ∩ S).card) := by
                rw [← sum_neg_distrib]
                exact sum_congr rfl fun A _ => neg_one_pow_symmDiff_inter A B₀ S hodd
              linarith
      _ = (C.card : ℤ) * ((dual j).card : ℤ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hwt_mem : ∀ A ∈ C, A.card ∈ ({0, 4, 8, 12, 16, 20} : Finset ℕ) := by
    intro A hA
    have hle : A.card ≤ 21 := by
      have := card_le_univ A; simpa [Fintype.card_fin] using this
    have h4A := h4 A hA
    simp only [mem_insert, mem_singleton]
    omega
  let a : ℕ → ℤ := fun w => ((C.filter (fun A => A.card = w)).card : ℤ)
  have hsum_kraw : ∀ j : ℕ, ∑ A ∈ C, kraw j A.card =
      a 0 * kraw j 0 + a 4 * kraw j 4 + a 8 * kraw j 8 +
      a 12 * kraw j 12 + a 16 * kraw j 16 + a 20 * kraw j 20 := by
    intro j
    rw [← sum_fiberwise_of_maps_to hwt_mem]
    simp only [sum_insert (by decide : 0 ∉ ({4, 8, 12, 16, 20} : Finset ℕ)),
      sum_insert (by decide : 4 ∉ ({8, 12, 16, 20} : Finset ℕ)),
      sum_insert (by decide : 8 ∉ ({12, 16, 20} : Finset ℕ)),
      sum_insert (by decide : 12 ∉ ({16, 20} : Finset ℕ)),
      sum_insert (by decide : 16 ∉ ({20} : Finset ℕ)),
      sum_singleton]
    have hterm : ∀ w : ℕ, ∑ A ∈ C.filter (fun A => A.card = w), kraw j A.card = a w * kraw j w := by
      intro w
      calc ∑ A ∈ C.filter (fun A => A.card = w), kraw j A.card
          = ∑ _A ∈ C.filter (fun A => A.card = w), kraw j w :=
              sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]
        _ = a w * kraw j w := by simp [a]
    rw [hterm 0, hterm 4, hterm 8, hterm 12, hterm 16, hterm 20]
    ring
  have ha0 : a 0 = 1 := by
    have heq : C.filter (fun A => A.card = 0) = {∅} := by
      ext A; simp only [mem_filter, card_eq_zero, mem_singleton]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hzero_mem, rfl⟩⟩
    dsimp only [a]
    rw [heq, card_singleton]
    norm_num
  have ha20_le : a 20 ≤ 1 := by
    have hnat : (C.filter (fun A => A.card = 20)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro A hA B hB
      by_contra hne
      rcases mem_filter.mp hA with ⟨hAC, hAc⟩
      rcases mem_filter.mp hB with ⟨hBC, hBc⟩
      have hAc' : Aᶜ.card = 1 := by
        have hc := card_compl_add_card A; simp only [Fintype.card_fin] at hc; omega
      have hBc' : Bᶜ.card = 1 := by
        have hc := card_compl_add_card B; simp only [Fintype.card_fin] at hc; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hAc'
      obtain ⟨y, hy⟩ := card_eq_one.mp hBc'
      have hxy : x ≠ y := fun h => hne (compl_injective (by rw [hx, hy, h]))
      have hsd : symmDiff A B = {x, y} := by
        ext z
        have hxA : x ∉ A := mem_compl.mp (hx ▸ mem_singleton_self x)
        have hyB : y ∉ B := mem_compl.mp (hy ▸ mem_singleton_self y)
        have hxB : x ∈ B := by
          by_contra h
          have : x ∈ Bᶜ := mem_compl.mpr h
          rw [hy, mem_singleton] at this; exact hxy this
        have hyA : y ∈ A := by
          by_contra h
          have : y ∈ Aᶜ := mem_compl.mpr h
          rw [hx, mem_singleton] at this; exact hxy this.symm
        have hza : z ∉ A → z = x := fun h => mem_singleton.mp (hx ▸ mem_compl.mpr h)
        have hzb : z ∉ B → z = y := fun h => mem_singleton.mp (hy ▸ mem_compl.mpr h)
        simp only [mem_symmDiff, mem_insert, mem_singleton]
        constructor
        · rintro (⟨_, hB⟩ | ⟨_, hA⟩)
          · exact Or.inr (hzb hB)
          · exact Or.inl (hza hA)
        · rintro (rfl | rfl)
          · exact Or.inr ⟨hxB, hxA⟩
          · exact Or.inl ⟨hyA, hyB⟩
      have h4sd := h4 (symmDiff A B) (hsymm_mem A hAC B hBC)
      rw [hsd, card_pair hxy] at h4sd
      omega
    dsimp only [a]
    exact_mod_cast hnat
  have hdual := dual_card_small F' hr hlam
  have hB0 : (dual 0).card = 1 := hdual.1
  have hB1 : (dual 1).card = 0 := hdual.2.1
  have hB2 : (dual 2).card = 0 := hdual.2.2.1
  have hB3 : (dual 3).card = 0 := hdual.2.2.2
  have eq0 : 1 + a 4 + a 8 + a 12 + a 16 + a 20 = (C.card : ℤ) := by
    have h := hmac 0; rw [hsum_kraw 0, ha0, hB0] at h
    have hk : kraw 0 0 = 1 ∧ kraw 0 4 = 1 ∧ kraw 0 8 = 1 ∧
              kraw 0 12 = 1 ∧ kraw 0 16 = 1 ∧ kraw 0 20 = 1 := by decide
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] at h
    push_cast at h
    linarith
  have eq1 : 21 + 13 * a 4 + 5 * a 8 - 3 * a 12 - 11 * a 16 - 19 * a 20 = 0 := by
    have h := hmac 1; rw [hsum_kraw 1, ha0, hB1] at h
    have hk : kraw 1 0 = 21 ∧ kraw 1 4 = 13 ∧ kraw 1 8 = 5 ∧
              kraw 1 12 = -3 ∧ kraw 1 16 = -11 ∧ kraw 1 20 = -19 := by decide
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] at h
    push_cast at h
    linarith
  have eq2 : 210 + 74 * a 4 + 2 * a 8 - 6 * a 12 + 50 * a 16 + 170 * a 20 = 0 := by
    have h := hmac 2; rw [hsum_kraw 2, ha0, hB2] at h
    have hk : kraw 2 0 = 210 ∧ kraw 2 4 = 74 ∧ kraw 2 8 = 2 ∧
              kraw 2 12 = -6 ∧ kraw 2 16 = 50 ∧ kraw 2 20 = 170 := by decide
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] at h
    push_cast at h
    linarith
  have eq3 : 1330 + 234 * a 4 - 30 * a 8 + 26 * a 12 - 110 * a 16 - 950 * a 20 = 0 := by
    have h := hmac 3; rw [hsum_kraw 3, ha0, hB3] at h
    have hk : kraw 3 0 = 1330 ∧ kraw 3 4 = 234 ∧ kraw 3 8 = -30 ∧
              kraw 3 12 = 26 ∧ kraw 3 16 = -110 ∧ kraw 3 20 = -950 := by decide
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] at h
    push_cast at h
    linarith
  have eq4 : 5985 + 409 * a 4 - 47 * a 8 + 9 * a 12 + 65 * a 16 + 3705 * a 20 =
      (C.card : ℤ) * ((dual 4).card : ℤ) := by
    have h := hmac 4; rw [hsum_kraw 4, ha0] at h
    have hk : kraw 4 0 = 5985 ∧ kraw 4 4 = 409 ∧ kraw 4 8 = -47 ∧
              kraw 4 12 = 9 ∧ kraw 4 16 = 65 ∧ kraw 4 20 = 3705 := by decide
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] at h
    linarith
  have eq5 : 20349 + 221 * a 4 + 61 * a 8 - 99 * a 12 + 253 * a 16 - 10659 * a 20 =
      (C.card : ℤ) * ((dual 5).card : ℤ) := by
    have h := hmac 5; rw [hsum_kraw 5, ha0] at h
    have hk : kraw 5 0 = 20349 ∧ kraw 5 4 = 221 ∧ kraw 5 8 = 61 ∧
              kraw 5 12 = -99 ∧ kraw 5 16 = 253 ∧ kraw 5 20 = -10659 := by decide
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] at h
    linarith
  have hC_lin : (C.card : ℤ) = 512 + 128 * (a 4 - a 20) := by linarith
  have ha4_nn : 0 ≤ a 4 := by simp [a]
  have ha20_nn : 0 ≤ a 20 := by simp [a]
  have hB4_nn : 0 ≤ (C.card : ℤ) * ((dual 4).card : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB5_nn : 0 ≤ (C.card : ℤ) * ((dual 5).card : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hC_cases : C.card = 512 ∨ C.card = 1024 := by
    have hge384 : 384 ≤ C.card := by
      have : (384 : ℤ) ≤ (C.card : ℤ) := by linarith
      exact_mod_cast this
    rw [hC_card_eq] at hge384 hC_le ⊢
    have hdim_ge : 9 ≤ Module.finrank (ZMod 2) Csub := by
      by_contra hlt
      have hle8 : Module.finrank (ZMod 2) Csub ≤ 8 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
      have hpow : 2 ^ Module.finrank (ZMod 2) Csub ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hle8
      exact absurd (hge384.trans hpow) (by norm_num)
    have hd : Module.finrank (ZMod 2) Csub = 9 ∨ Module.finrank (ZMod 2) Csub = 10 := by
      rcases Nat.eq_or_lt_of_le hdim_le with h10 | hlt10
      · exact Or.inr h10
      · exact Or.inl (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt10) hdim_ge)
    rcases hd with h | h <;> rw [h] <;> norm_num
  have hC_512 : C.card = 512 := by
    rcases hC_cases with h | h
    · exact h
    · exfalso
      have h1024 : (C.card : ℤ) = 1024 := by exact_mod_cast h
      linarith
  have ha20_zero : a 20 = 0 := by
    have h512 : (C.card : ℤ) = 512 := by exact_mod_cast hC_512
    linarith
  have ha4_zero : a 4 = 0 := by
    have h512 : (C.card : ℤ) = 512 := by exact_mod_cast hC_512
    linarith
  have ha16_21 : a 16 = 21 := by
    have h512 : (C.card : ℤ) = 512 := by exact_mod_cast hC_512
    linarith
  refine ⟨C, hF_sub, hsymm_mem, h4, hCEven, ?_, ?_, ?_⟩
  · have h := ha4_zero; dsimp only [a] at h
    exact Nat.cast_injective (R := ℤ) (by simpa only [Nat.cast_zero] using h)
  · have h := ha16_21; dsimp only [a] at h
    exact Nat.cast_injective (R := ℤ) (by simpa only [Nat.cast_ofNat] using h)
  · have h := ha20_zero; dsimp only [a] at h
    exact Nat.cast_injective (R := ℤ) (by simpa only [Nat.cast_zero] using h)

private lemma ekr_5_2 {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.card = 5)
    (P : Finset (Finset α))
    (hPsub : ∀ e ∈ P, e ⊆ S ∧ e.card = 2)
    (hPint : ∀ e₁ ∈ P, ∀ e₂ ∈ P, (e₁ ∩ e₂).Nonempty) :
    P.card ≤ 4 := by
  have hstar : ∀ x ∈ S, (∀ e ∈ P, x ∈ e) → P.card ≤ 4 := by
    intro x hxS hall
    have hle : P.card ≤ ((S.erase x).powersetCard 1).card := by
      refine card_le_card_of_injOn (fun e => e.erase x) ?_ ?_
      · intro e he
        rcases hPsub e he with ⟨heS, hec⟩
        rw [mem_coe, mem_powersetCard]
        exact ⟨erase_subset_erase x heS, by rw [card_erase_of_mem (hall e he), hec]⟩
      · intro e₁ he₁ e₂ he₂ heq
        dsimp only at heq
        have h1 : insert x (e₁.erase x) = e₁ := insert_erase (hall e₁ he₁)
        have h2 : insert x (e₂.erase x) = e₂ := insert_erase (hall e₂ he₂)
        rw [← h1, ← h2, heq]
    rw [card_powersetCard, card_erase_of_mem hxS, hS] at hle
    simpa using hle
  by_cases hempty : P = ∅
  · simp [hempty]
  obtain ⟨e₁, he₁⟩ := nonempty_iff_ne_empty.mpr hempty
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hPsub e₁ he₁).2
  have haS : a ∈ S := (hPsub {a, b} he₁).1 (by simp)
  have hbS : b ∈ S := (hPsub {a, b} he₁).1 (by simp)
  by_cases halla : ∀ e ∈ P, a ∈ e
  · exact hstar a haS halla
  by_cases hallb : ∀ e ∈ P, b ∈ e
  · exact hstar b hbS hallb
  push_neg at halla hallb
  obtain ⟨e₂, he₂, hna⟩ := halla
  obtain ⟨e₃, he₃, hnb⟩ := hallb
  have hbe₂ : b ∈ e₂ := by
    obtain ⟨x, hx⟩ := hPint {a, b} he₁ e₂ he₂
    rcases mem_inter.mp hx with ⟨hx1, hx2⟩
    simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact absurd hx2 hna
    · exact hx2
  have hae₃ : a ∈ e₃ := by
    obtain ⟨x, hx⟩ := hPint {a, b} he₁ e₃ he₃
    rcases mem_inter.mp hx with ⟨hx1, hx2⟩
    simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hx2
    · exact absurd hx2 hnb
  have hce : ∃ c, c ∈ e₂ ∧ c ∈ e₃ ∧ c ≠ a ∧ c ≠ b := by
    obtain ⟨c, hc⟩ := hPint e₂ he₂ e₃ he₃
    rcases mem_inter.mp hc with ⟨hc2, hc3⟩
    have hca : c ≠ a := fun h => hna (h ▸ hc2)
    have hcb : c ≠ b := fun h => hnb (h ▸ hc3)
    exact ⟨c, hc2, hc3, hca, hcb⟩
  obtain ⟨c, hce₂, hce₃, hca, hcb⟩ := hce
  have he₂_eq : e₂ = {b, c} := by
    have hsub : ({b, c} : Finset α) ⊆ e₂ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub (by rw [(hPsub e₂ he₂).2, card_pair hcb.symm])).symm
  have he₃_eq : e₃ = {a, c} := by
    have hsub : ({a, c} : Finset α) ⊆ e₃ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub (by rw [(hPsub e₃ he₃).2, card_pair hca.symm])).symm
  have hP_in_tri : P ⊆ ({a, b, c} : Finset α).powersetCard 2 := by
    intro e he
    rw [mem_powersetCard]
    refine ⟨?_, (hPsub e he).2⟩
    obtain ⟨x, hx⟩ := hPint {a, b} he₁ e he
    obtain ⟨y, hy⟩ := hPint e₂ he₂ e he
    obtain ⟨z, hz⟩ := hPint e₃ he₃ e he
    rcases mem_inter.mp hx with ⟨hx1, hxe⟩
    rcases mem_inter.mp hy with ⟨hy2, hye⟩
    rcases mem_inter.mp hz with ⟨hz3, hze⟩
    rw [he₂_eq] at hy2
    rw [he₃_eq] at hz3
    simp only [mem_insert, mem_singleton] at hx1 hy2 hz3
    have hpair_sub : ∀ u v : α, u ≠ v → u ∈ e → v ∈ e → e = {u, v} := by
      intro u v huv hue hve
      have hsub : ({u, v} : Finset α) ⊆ e := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [(hPsub e he).2, card_pair huv])).symm
    have hmem_abc : e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
      rcases hx1 with hxa | hxb <;> rcases hy2 with hyb | hyc <;> rcases hz3 with hza | hzc
      · exact Or.inl (hpair_sub a b hab (hxa ▸ hxe) (hyb ▸ hye))
      · exact Or.inl (hpair_sub a b hab (hxa ▸ hxe) (hyb ▸ hye))
      · exact Or.inr (Or.inl (hpair_sub a c hca.symm (hxa ▸ hxe) (hyc ▸ hye)))
      · exact Or.inr (Or.inl (hpair_sub a c hca.symm (hxa ▸ hxe) (hyc ▸ hye)))
      · exact Or.inl (hpair_sub a b hab (hza ▸ hze) (hxb ▸ hxe))
      · exact Or.inr (Or.inr (hpair_sub b c hcb.symm (hxb ▸ hxe) (hzc ▸ hze)))
      · exact Or.inl (hpair_sub a b hab (hza ▸ hze) (hxb ▸ hxe))
      · exact Or.inr (Or.inr (hpair_sub b c hcb.symm (hxb ▸ hxe) (hzc ▸ hze)))
    intro w hw
    simp only [mem_insert, mem_singleton]
    rcases hmem_abc with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hw <;> tauto
  calc P.card ≤ (({a, b, c} : Finset α).powersetCard 2).card := card_le_card hP_in_tri
    _ = ({a, b, c} : Finset α).card.choose 2 := card_powersetCard 2 _
    _ ≤ 3 := by
          have hc : ({a, b, c} : Finset α).card = 3 := by
            rw [card_insert_of_notMem (by simp [hab, hca.symm]),
                card_insert_of_notMem (by simp [hcb.symm]), card_singleton]
          rw [hc]; decide
    _ ≤ 4 := by decide

private lemma pg24_contradiction (F' C : Finset (Finset (Fin 21)))
    (hFcard : F'.card = 105)
    (hFsize : ∀ B ∈ F', B.card = 8)
    (hFinter : ∀ B ∈ F', ∀ D ∈ F', B ≠ D → (B ∩ D).card = 2 ∨ (B ∩ D).card = 4)
    (hFsub : ∀ B ∈ F', B ∈ C)
    (hsymm : ∀ A ∈ C, ∀ B ∈ C, symmDiff A B ∈ C)
    (h4 : ∀ A ∈ C, 4 ∣ A.card)
    (hCEven : ∀ A ∈ C, ∀ B ∈ F', Even (A ∩ B).card)
    (ha4 : (C.filter (fun A => A.card = 4)).card = 0)
    (ha16 : (C.filter (fun A => A.card = 16)).card = 21) : False := by
  let Lset : Finset (Finset (Fin 21)) := (C.filter (fun A => A.card = 16)).image (·ᶜ)
  have hLcard : Lset.card = 21 := by
    rw [card_image_of_injective _ compl_injective, ha16]
  have hLmem : ∀ L ∈ Lset, L.card = 5 ∧ Lᶜ ∈ C ∧ ∀ B ∈ F', Even (B ∩ L).card := by
    intro L hL
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hL
    rcases mem_filter.mp hA with ⟨hAC, hAc⟩
    have hc : Aᶜ.card = 5 := by
      have := card_compl_add_card A; simp only [Fintype.card_fin] at this; omega
    refine ⟨hc, by simpa using hAC, ?_⟩
    intro B hBF
    have hAB := hCEven A hAC B hBF
    have hB8 := hFsize B hBF
    have hpart : (A ∩ B).card + (B ∩ Aᶜ).card = B.card := by
      have heq : A ∩ B = B ∩ A := inter_comm A B
      rw [heq]
      have hd : Disjoint (B ∩ A) (B ∩ Aᶜ) :=
        disjoint_left.mpr fun x h1 h2 => (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
    rw [even_iff_two_dvd] at hAB ⊢
    omega
  have hsd_compl : ∀ L₁ L₂ : Finset (Fin 21), symmDiff L₁ L₂ = symmDiff L₁ᶜ L₂ᶜ := by
    intro L₁ L₂; ext x; simp only [mem_symmDiff, mem_compl]; tauto
  have hno4 : ∀ A ∈ C, A.card ≠ 4 := fun A hAC hAc => by
    have hmem : A ∈ C.filter (fun X => X.card = 4) := mem_filter.mpr ⟨hAC, hAc⟩
    have := card_pos.mpr ⟨A, hmem⟩
    omega
  have hLinter : ∀ L₁ ∈ Lset, ∀ L₂ ∈ Lset, L₁ ≠ L₂ → (L₁ ∩ L₂).card = 1 := by
    intro L₁ hL₁ L₂ hL₂ hne
    have h1 := hLmem L₁ hL₁
    have h2 := hLmem L₂ hL₂
    have hsdC : symmDiff L₁ L₂ ∈ C := by
      rw [hsd_compl]; exact hsymm L₁ᶜ h1.2.1 L₂ᶜ h2.2.1
    have h4sd := h4 (symmDiff L₁ L₂) hsdC
    have hsum := card_symmDiff_add_two_mul_inter L₁ L₂
    have hpos : 0 < (symmDiff L₁ L₂).card := by
      refine card_pos.mpr (nonempty_iff_ne_empty.mpr ?_)
      intro hemp
      apply hne
      ext x
      have hx := Finset.ext_iff.mp hemp x
      simp only [mem_symmDiff, notMem_empty, iff_false] at hx
      by_cases h1 : x ∈ L₁ <;> by_cases h2 : x ∈ L₂ <;> simp [h1, h2] at hx ⊢
    have hn4 := hno4 (symmDiff L₁ L₂) hsdC
    omega
  have hpair_le : ∀ x y : Fin 21, x ≠ y → (Lset.filter (fun L => x ∈ L ∧ y ∈ L)).card ≤ 1 := by
    intro x y hxy
    refine card_le_one.mpr ?_
    intro L₁ h1 L₂ h2
    by_contra hne
    have hi := hLinter L₁ (mem_filter.mp h1).1 L₂ (mem_filter.mp h2).1 hne
    have hsub : ({x, y} : Finset (Fin 21)) ⊆ L₁ ∩ L₂ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
      · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
    have := card_le_card hsub
    rw [card_pair hxy, hi] at this
    omega
  have hpair_eq : ∀ x y : Fin 21, x ≠ y → (Lset.filter (fun L => x ∈ L ∧ y ∈ L)).card = 1 := by
    have hsum : ∑ x : Fin 21, ∑ y ∈ univ.erase x, (Lset.filter (fun L => x ∈ L ∧ y ∈ L)).card = 420 := by
      calc ∑ x : Fin 21, ∑ y ∈ univ.erase x, (Lset.filter (fun L => x ∈ L ∧ y ∈ L)).card
          = ∑ x : Fin 21, ∑ y ∈ univ.erase x, ∑ L ∈ Lset, (if x ∈ L ∧ y ∈ L then 1 else 0) :=
              sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [card_filter]
        _ = ∑ L ∈ Lset, ∑ x : Fin 21, ∑ y ∈ univ.erase x, (if x ∈ L ∧ y ∈ L then 1 else 0) := by
              calc ∑ x : Fin 21, ∑ y ∈ univ.erase x, ∑ L ∈ Lset, (if x ∈ L ∧ y ∈ L then 1 else 0)
                  = ∑ x : Fin 21, ∑ L ∈ Lset, ∑ y ∈ univ.erase x, (if x ∈ L ∧ y ∈ L then 1 else 0) :=
                      sum_congr rfl fun _ _ => sum_comm
                _ = ∑ L ∈ Lset, ∑ x : Fin 21, ∑ y ∈ univ.erase x, (if x ∈ L ∧ y ∈ L then 1 else 0) :=
                      sum_comm
        _ = ∑ L ∈ Lset, 20 := by
              refine sum_congr rfl fun L hL => ?_
              have hLc := (hLmem L hL).1
              calc ∑ x : Fin 21, ∑ y ∈ univ.erase x, (if x ∈ L ∧ y ∈ L then 1 else 0)
                  = ∑ x : Fin 21, (if x ∈ L then 4 else 0) := by
                      refine sum_congr rfl fun x _ => ?_
                      by_cases hx : x ∈ L
                      · simp only [hx, true_and, if_true]
                        rw [← card_filter]
                        have heq : (univ.erase x).filter (fun y => y ∈ L) = L.erase x := by
                          ext y; simp
                        rw [heq, card_erase_of_mem hx, hLc]
                      · simp [hx]
                _ = 20 := by
                      rw [← sum_filter, sum_const, smul_eq_mul]
                      have heq : univ.filter (fun x => x ∈ L) = L := by ext x; simp
                      rw [heq, hLc]
        _ = 420 := by simp [hLcard]
    intro x y hxy
    have hconst : ∑ a : Fin 21, ∑ b ∈ univ.erase a, 1 = 420 := by
      simp [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hdiff : ∑ a : Fin 21, ∑ b ∈ univ.erase a,
        (1 - (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card) = 0 := by
      have h1 : ∀ a : Fin 21, ∀ b ∈ univ.erase a,
          (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card +
          (1 - (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card) = 1 :=
        fun a b hb => Nat.add_sub_cancel' (hpair_le a b (ne_of_mem_erase hb).symm)
      have htot : ∑ a : Fin 21, ∑ b ∈ univ.erase a,
          ((Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card +
           (1 - (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card)) = 420 := by
        calc _ = ∑ a : Fin 21, ∑ b ∈ univ.erase a, 1 :=
                sum_congr rfl fun a _ => sum_congr rfl fun b hb => h1 a b hb
          _ = 420 := hconst
      have hadd : ∑ a : Fin 21, ∑ b ∈ univ.erase a,
          ((Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card +
           (1 - (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card)) =
          (∑ a : Fin 21, ∑ b ∈ univ.erase a, (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card) +
          (∑ a : Fin 21, ∑ b ∈ univ.erase a,
            (1 - (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_add_distrib
      omega
    have hle := hpair_le x y hxy
    have ha := single_le_sum (s := (univ : Finset (Fin 21)))
      (f := fun a => ∑ b ∈ univ.erase a, (1 - (Lset.filter (fun L => a ∈ L ∧ b ∈ L)).card))
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    have hb := single_le_sum (s := univ.erase x)
      (f := fun b => 1 - (Lset.filter (fun L => x ∈ L ∧ b ∈ L)).card)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩)
    omega
  have hdeg : ∀ p : Fin 21, (Lset.filter (fun L => p ∈ L)).card = 5 := by
    intro p
    have hsum : ∑ y ∈ univ.erase p, (Lset.filter (fun L => p ∈ L ∧ y ∈ L)).card =
        4 * (Lset.filter (fun L => p ∈ L)).card := by
      calc ∑ y ∈ univ.erase p, (Lset.filter (fun L => p ∈ L ∧ y ∈ L)).card
          = ∑ y ∈ univ.erase p, ∑ L ∈ Lset, (if p ∈ L ∧ y ∈ L then 1 else 0) :=
              sum_congr rfl fun y _ => by rw [card_filter]
        _ = ∑ L ∈ Lset, ∑ y ∈ univ.erase p, (if p ∈ L ∧ y ∈ L then 1 else 0) := sum_comm
        _ = ∑ L ∈ Lset, (if p ∈ L then 4 else 0) := by
              refine sum_congr rfl fun L hL => ?_
              by_cases hp : p ∈ L
              · simp only [hp, true_and, if_true]
                rw [← card_filter]
                have heq : (univ.erase p).filter (fun y => y ∈ L) = L.erase p := by ext y; simp
                rw [heq, card_erase_of_mem hp, (hLmem L hL).1]
              · simp [hp]
        _ = 4 * (Lset.filter (fun L => p ∈ L)).card := by
              rw [card_filter, mul_sum]; refine sum_congr rfl fun L _ => by split_ifs <;> simp
    have h20 : ∑ y ∈ univ.erase p, (Lset.filter (fun L => p ∈ L ∧ y ∈ L)).card = 20 := by
      calc ∑ y ∈ univ.erase p, (Lset.filter (fun L => p ∈ L ∧ y ∈ L)).card
          = ∑ _y ∈ univ.erase p, 1 :=
              sum_congr rfl fun y hy => hpair_eq p y (ne_of_mem_erase hy).symm
        _ = 20 := by simp [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
    omega
  have hB_decomp : ∀ B ∈ F', ∃ p : Fin 21, ∃ L₁ ∈ Lset, ∃ L₂ ∈ Lset,
      L₁ ≠ L₂ ∧ p ∈ L₁ ∧ p ∈ L₂ ∧ B = symmDiff L₁ L₂ := by
    intro B hBF
    have hB8 := hFsize B hBF
    have h024 : ∀ L ∈ Lset, (B ∩ L).card = 0 ∨ (B ∩ L).card = 2 ∨ (B ∩ L).card = 4 := by
      intro L hL
      have h1 := hLmem L hL
      have hle : (B ∩ L).card ≤ 5 := (card_le_card inter_subset_right).trans h1.1.le
      have hev := h1.2.2 B hBF
      rw [even_iff_two_dvd] at hev
      omega
    let n2 := (Lset.filter (fun L => (B ∩ L).card = 2)).card
    let n4 := (Lset.filter (fun L => (B ∩ L).card = 4)).card
    have hs1 : 2 * n2 + 4 * n4 = 40 := by
      have hlhs : ∑ L ∈ Lset, (B ∩ L).card = 2 * n2 + 4 * n4 := by
        calc ∑ L ∈ Lset, (B ∩ L).card
            = ∑ L ∈ Lset, ((if (B ∩ L).card = 2 then 2 else 0) +
                           (if (B ∩ L).card = 4 then 4 else 0)) :=
                sum_congr rfl fun L hL => by rcases h024 L hL with h | h | h <;> simp [h]
          _ = 2 * n2 + 4 * n4 := by
                rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
                  smul_eq_mul, smul_eq_mul]
                ring
      have hrhs : ∑ L ∈ Lset, (B ∩ L).card = 40 := by
        calc ∑ L ∈ Lset, (B ∩ L).card
            = ∑ L ∈ Lset, ∑ x ∈ B, (if x ∈ L then 1 else 0) :=
                sum_congr rfl fun L _ => by rw [← card_filter]; congr 1
          _ = ∑ x ∈ B, ∑ L ∈ Lset, (if x ∈ L then 1 else 0) := sum_comm
          _ = ∑ x ∈ B, 5 := sum_congr rfl fun x _ => by rw [← card_filter]; exact hdeg x
          _ = 40 := by simp [hB8]
      omega
    have hs2 : 2 * n2 + 12 * n4 = 56 := by
      have hlhs : ∑ L ∈ Lset, (B ∩ L).card * ((B ∩ L).card - 1) = 2 * n2 + 12 * n4 := by
        calc ∑ L ∈ Lset, (B ∩ L).card * ((B ∩ L).card - 1)
            = ∑ L ∈ Lset, ((if (B ∩ L).card = 2 then 2 else 0) +
                           (if (B ∩ L).card = 4 then 12 else 0)) :=
                sum_congr rfl fun L hL => by rcases h024 L hL with h | h | h <;> simp [h]
          _ = 2 * n2 + 12 * n4 := by
                rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
                  smul_eq_mul, smul_eq_mul]
                ring
      have hrhs : ∑ L ∈ Lset, (B ∩ L).card * ((B ∩ L).card - 1) = 56 := by
        calc ∑ L ∈ Lset, (B ∩ L).card * ((B ∩ L).card - 1)
            = ∑ L ∈ Lset, ∑ x ∈ B, ∑ y ∈ B.erase x, (if x ∈ L ∧ y ∈ L then 1 else 0) := by
                refine sum_congr rfl fun L _ => ?_
                calc (B ∩ L).card * ((B ∩ L).card - 1)
                    = ∑ x ∈ B ∩ L, ((B ∩ L).card - 1) := by simp
                  _ = ∑ x ∈ B, (if x ∈ L then ((B ∩ L).card - 1) else 0) := by
                        rw [← sum_filter]; congr 1
                  _ = ∑ x ∈ B, ∑ y ∈ B.erase x, (if x ∈ L ∧ y ∈ L then 1 else 0) := by
                        refine sum_congr rfl fun x hxB => ?_
                        by_cases hxL : x ∈ L
                        · simp only [hxL, true_and, if_true]
                          rw [← card_filter]
                          have heq : (B.erase x).filter (fun y => y ∈ L) = (B ∩ L).erase x := by
                            ext y; simp [and_assoc]
                          rw [heq, card_erase_of_mem (mem_inter.mpr ⟨hxB, hxL⟩)]
                        · simp [hxL]
          _ = ∑ x ∈ B, ∑ y ∈ B.erase x, ∑ L ∈ Lset, (if x ∈ L ∧ y ∈ L then 1 else 0) := by
                rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
          _ = ∑ x ∈ B, ∑ y ∈ B.erase x, 1 := by
                refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
                rw [← card_filter]; exact hpair_eq x y (ne_of_mem_erase hy).symm
          _ = 56 := by
                simp only [sum_const, nsmul_eq_mul, mul_one]
                calc ∑ x ∈ B, (B.erase x).card
                    = ∑ _x ∈ B, 7 := sum_congr rfl fun x hx => by rw [card_erase_of_mem hx, hB8]
                  _ = 56 := by simp [hB8]
      omega
    have hn4 : n4 = 2 := by omega
    obtain ⟨L₁, hL₁f, L₂, hL₂f, hne⟩ := one_lt_card.mp (by omega : 1 < n4)
    rcases mem_filter.mp hL₁f with ⟨hL₁, hB1⟩
    rcases mem_filter.mp hL₂f with ⟨hL₂, hB2⟩
    have h12 := hLinter L₁ hL₁ L₂ hL₂ hne
    obtain ⟨p, hp⟩ := card_eq_one.mp h12
    have hp1 : p ∈ L₁ := (mem_inter.mp (hp ▸ mem_singleton_self p)).1
    have hp2 : p ∈ L₂ := (mem_inter.mp (hp ▸ mem_singleton_self p)).2
    let w := symmDiff L₁ L₂
    have hwC : w ∈ C := by
      change symmDiff L₁ L₂ ∈ C
      rw [hsd_compl]
      exact hsymm L₁ᶜ (hLmem L₁ hL₁).2.1 L₂ᶜ (hLmem L₂ hL₂).2.1
    have hwc : w.card = 8 := by
      have hs := card_symmDiff_add_two_mul_inter L₁ L₂
      have hc1 := (hLmem L₁ hL₁).1
      have hc2 := (hLmem L₂ hL₂).1
      rw [h12] at hs
      dsimp only [w]
      omega
    have hBC : B ∈ C := hFsub B hBF
    have hBw_ge : 6 ≤ (B ∩ w).card := by
      let S₁ := (B ∩ L₁).erase p
      let S₂ := (B ∩ L₂).erase p
      have hS1_sub : S₁ ⊆ B ∩ w := by
        intro x hx
        rcases mem_erase.mp hx with ⟨hxp, hxB1⟩
        rcases mem_inter.mp hxB1 with ⟨hxB, hx1⟩
        have hx2 : x ∉ L₂ := fun h2 => by
          have : x ∈ L₁ ∩ L₂ := mem_inter.mpr ⟨hx1, h2⟩
          rw [hp, mem_singleton] at this
          exact hxp this
        exact mem_inter.mpr ⟨hxB, mem_symmDiff.mpr (Or.inl ⟨hx1, hx2⟩)⟩
      have hS2_sub : S₂ ⊆ B ∩ w := by
        intro x hx
        rcases mem_erase.mp hx with ⟨hxp, hxB2⟩
        rcases mem_inter.mp hxB2 with ⟨hxB, hx2⟩
        have hx1 : x ∉ L₁ := fun h1 => by
          have : x ∈ L₁ ∩ L₂ := mem_inter.mpr ⟨h1, hx2⟩
          rw [hp, mem_singleton] at this
          exact hxp this
        exact mem_inter.mpr ⟨hxB, mem_symmDiff.mpr (Or.inr ⟨hx2, hx1⟩)⟩
      have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun x h1 h2 => by
        rcases mem_erase.mp h1 with ⟨hxp, hxB1⟩
        have hx1 := (mem_inter.mp hxB1).2
        have hx2 := (mem_inter.mp (mem_erase.mp h2).2).2
        have : x ∈ L₁ ∩ L₂ := mem_inter.mpr ⟨hx1, hx2⟩
        rw [hp, mem_singleton] at this
        exact hxp this
      have hc1 : 3 ≤ S₁.card := by
        by_cases hpb : p ∈ B ∩ L₁
        · rw [show S₁ = (B ∩ L₁).erase p from rfl, card_erase_of_mem hpb, hB1]
        · rw [show S₁ = (B ∩ L₁).erase p from rfl, erase_eq_of_notMem hpb, hB1]; norm_num
      have hc2 : 3 ≤ S₂.card := by
        by_cases hpb : p ∈ B ∩ L₂
        · rw [show S₂ = (B ∩ L₂).erase p from rfl, card_erase_of_mem hpb, hB2]
        · rw [show S₂ = (B ∩ L₂).erase p from rfl, erase_eq_of_notMem hpb, hB2]; norm_num
      have := card_le_card (union_subset hS1_sub hS2_sub)
      rw [card_union_of_disjoint hdisj] at this
      omega
    have hdiff_C : symmDiff B w ∈ C := hsymm B hBC w hwC
    have hdiff_4 := h4 (symmDiff B w) hdiff_C
    have hdiff_n4 := hno4 (symmDiff B w) hdiff_C
    have hdiff_sum := card_symmDiff_add_two_mul_inter B w
    have hdiff_zero : (symmDiff B w).card = 0 := by omega
    have hdiff_eq : symmDiff B w = ∅ := card_eq_zero.mp hdiff_zero
    have hBeq : B = w := by
      ext x
      have hx := Finset.ext_iff.mp hdiff_eq x
      simp only [mem_symmDiff, notMem_empty, iff_false] at hx
      by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ w <;> simp [h1, h2] at hx ⊢
    exact ⟨p, L₁, hL₁, L₂, hL₂, hne, hp1, hp2, hBeq⟩
  let Fp : Fin 21 → Finset (Finset (Fin 21)) := fun p =>
    F'.filter (fun B => ∃ L₁ ∈ Lset, ∃ L₂ ∈ Lset, L₁ ≠ L₂ ∧ p ∈ L₁ ∧ p ∈ L₂ ∧ B = symmDiff L₁ L₂)
  have hcover : F' ⊆ univ.biUnion Fp := by
    intro B hBF
    obtain ⟨p, L₁, hL₁, L₂, hL₂, hne, hp1, hp2, hBeq⟩ := hB_decomp B hBF
    exact mem_biUnion.mpr ⟨p, mem_univ p, mem_filter.mpr ⟨hBF, L₁, hL₁, L₂, hL₂, hne, hp1, hp2, hBeq⟩⟩
  have hFp_le : ∀ p : Fin 21, (Fp p).card ≤ 4 := by
    intro p
    let Sp := Lset.filter (fun L => p ∈ L)
    let pairSymm : Finset (Finset (Fin 21)) → Finset (Fin 21) := fun e =>
      univ.filter (fun i => Odd (e.filter (fun L => i ∈ L)).card)
    have hpairSymm_eq : ∀ L₁ L₂ : Finset (Fin 21), L₁ ≠ L₂ → pairSymm {L₁, L₂} = symmDiff L₁ L₂ := by
      intro L₁ L₂ hne
      ext i
      simp only [pairSymm, mem_filter, mem_univ, true_and, mem_symmDiff]
      by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
      · have : ({L₁, L₂} : Finset (Finset (Fin 21))).filter (fun L => i ∈ L) = {L₁, L₂} := by
          ext L; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · exact fun h => h.1
          · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
        rw [this, card_pair hne]; simp [h1, h2]
      · have : ({L₁, L₂} : Finset (Finset (Fin 21))).filter (fun L => i ∈ L) = {L₁} := by
          ext L; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl, hi⟩
            · rfl
            · exact absurd hi h2
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        rw [this, card_singleton]; simp [h1, h2]
      · have : ({L₁, L₂} : Finset (Finset (Fin 21))).filter (fun L => i ∈ L) = {L₂} := by
          ext L; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl, hi⟩
            · exact absurd hi h1
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h2⟩
        rw [this, card_singleton]; simp [h1, h2]
      · have : ({L₁, L₂} : Finset (Finset (Fin 21))).filter (fun L => i ∈ L) = ∅ := by
          ext L; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hi⟩ <;> [exact h1 hi; exact h2 hi]
        rw [this, card_empty]; simp [h1, h2]
    let Pp : Finset (Finset (Finset (Fin 21))) :=
      (Sp.powersetCard 2).filter (fun e => pairSymm e ∈ F')
    have hFp_sub_img : Fp p ⊆ Pp.image pairSymm := by
      intro B hB
      rcases mem_filter.mp hB with ⟨hBF, L₁, hL₁, L₂, hL₂, hne, hp1, hp2, hBeq⟩
      have he_mem : ({L₁, L₂} : Finset (Finset (Fin 21))) ∈ Pp := by
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨?_, card_pair hne⟩, ?_⟩
        · intro L hL
          simp only [mem_insert, mem_singleton] at hL
          rcases hL with rfl | rfl
          · exact mem_filter.mpr ⟨hL₁, hp1⟩
          · exact mem_filter.mpr ⟨hL₂, hp2⟩
        · rw [hpairSymm_eq L₁ L₂ hne, ← hBeq]; exact hBF
      exact mem_image.mpr ⟨{L₁, L₂}, he_mem, by rw [hpairSymm_eq L₁ L₂ hne, ← hBeq]⟩
    have hPp_le : Pp.card ≤ 4 := by
      refine ekr_5_2 Sp (hdeg p) Pp ?_ ?_
      · intro e he
        exact mem_powersetCard.mp (mem_filter.mp he).1
      · intro e₁ he₁ e₂ he₂
        by_contra hnot
        rw [not_nonempty_iff_eq_empty] at hnot
        have hdisj : Disjoint e₁ e₂ := disjoint_iff_inter_eq_empty.mpr hnot
        rcases mem_filter.mp he₁ with ⟨he1p, hB1F⟩
        rcases mem_filter.mp he₂ with ⟨he2p, hB2F⟩
        rcases mem_powersetCard.mp he1p with ⟨he1S, he1c⟩
        rcases mem_powersetCard.mp he2p with ⟨he2S, he2c⟩
        obtain ⟨L₁, L₂, h12, rfl⟩ := card_eq_two.mp he1c
        obtain ⟨L₃, L₄, h34, rfl⟩ := card_eq_two.mp he2c
        have hL₁ : L₁ ∈ Lset ∧ p ∈ L₁ := mem_filter.mp (he1S (by simp))
        have hL₂ : L₂ ∈ Lset ∧ p ∈ L₂ := mem_filter.mp (he1S (by simp))
        have hL₃ : L₃ ∈ Lset ∧ p ∈ L₃ := mem_filter.mp (he2S (by simp))
        have hL₄ : L₄ ∈ Lset ∧ p ∈ L₄ := mem_filter.mp (he2S (by simp))
        have hne13 : L₁ ≠ L₃ := fun h => Finset.disjoint_left.mp hdisj
          (mem_insert_self L₁ {L₂}) (by rw [h]; exact mem_insert_self L₃ {L₄})
        have hne14 : L₁ ≠ L₄ := fun h => Finset.disjoint_left.mp hdisj
          (mem_insert_self L₁ {L₂}) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self L₄))
        have hne23 : L₂ ≠ L₃ := fun h => Finset.disjoint_left.mp hdisj
          (mem_insert_of_mem (mem_singleton_self L₂)) (by rw [h]; exact mem_insert_self L₃ {L₄})
        have hne24 : L₂ ≠ L₄ := fun h => Finset.disjoint_left.mp hdisj
          (mem_insert_of_mem (mem_singleton_self L₂)) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self L₄))
        have hmeet_p : ∀ A ∈ Lset, ∀ B ∈ Lset, A ≠ B → p ∈ A → p ∈ B →
            ∀ x, x ∈ A → x ∈ B → x = p := by
          intro A hA B hB hne hpA hpB x hxA hxB
          have h1 := hLinter A hA B hB hne
          obtain ⟨q, hq⟩ := card_eq_one.mp h1
          have hqp : p = q := by
            have : p ∈ A ∩ B := mem_inter.mpr ⟨hpA, hpB⟩
            rwa [hq, mem_singleton] at this
          have hxq : x = q := by
            have : x ∈ A ∩ B := mem_inter.mpr ⟨hxA, hxB⟩
            rwa [hq, mem_singleton] at this
          exact hxq.trans hqp.symm
        have hinter_empty : (symmDiff L₁ L₂) ∩ (symmDiff L₃ L₄) = ∅ := by
          ext x
          simp only [mem_inter, mem_symmDiff, notMem_empty, iff_false]
          rintro ⟨⟨hx1, hx2⟩ | ⟨hx2, hx1⟩, ⟨hx3, hx4⟩ | ⟨hx4, hx3⟩⟩
          · have hxp := hmeet_p L₁ hL₁.1 L₃ hL₃.1 hne13 hL₁.2 hL₃.2 x hx1 hx3
            exact hx2 (hxp ▸ hL₂.2)
          · have hxp := hmeet_p L₁ hL₁.1 L₄ hL₄.1 hne14 hL₁.2 hL₄.2 x hx1 hx4
            exact hx2 (hxp ▸ hL₂.2)
          · have hxp := hmeet_p L₂ hL₂.1 L₃ hL₃.1 hne23 hL₂.2 hL₃.2 x hx2 hx3
            exact hx1 (hxp ▸ hL₁.2)
          · have hxp := hmeet_p L₂ hL₂.1 L₄ hL₄.1 hne24 hL₂.2 hL₄.2 x hx2 hx4
            exact hx1 (hxp ▸ hL₁.2)
        rw [hpairSymm_eq L₁ L₂ h12] at hB1F
        rw [hpairSymm_eq L₃ L₄ h34] at hB2F
        have hBne : symmDiff L₁ L₂ ≠ symmDiff L₃ L₄ := by
          intro heq
          have hsz := hFsize (symmDiff L₁ L₂) hB1F
          rw [← heq, inter_self] at hinter_empty
          rw [hinter_empty, card_empty] at hsz
          omega
        have hi := hFinter (symmDiff L₁ L₂) hB1F (symmDiff L₃ L₄) hB2F hBne
        rw [hinter_empty, card_empty] at hi
        omega
    calc (Fp p).card ≤ (Pp.image pairSymm).card := card_le_card hFp_sub_img
      _ ≤ Pp.card := card_image_le
      _ ≤ 4 := hPp_le
  have hle84 : F'.card ≤ 84 := by
    calc F'.card ≤ (univ.biUnion Fp).card := card_le_card hcover
      _ ≤ ∑ p : Fin 21, (Fp p).card := card_biUnion_le
      _ ≤ ∑ _p : Fin 21, 4 := sum_le_sum fun p _ => hFp_le p
      _ = 84 := by simp [card_univ, Fintype.card_fin]
  omega

end Mo191526H4

theorem OMA.solution : OMA.R_mo_191526_R2.H4 := by
  intro F hF
  by_contra! hge
  obtain ⟨F', hcard, hsize, hinter⟩ := Mo191526H4.complement_family F hF hge
  obtain ⟨hr, hlam⟩ := Mo191526H4.is_2_design F' hcard hsize hinter
  obtain ⟨C, hFsub, hsymm, h4, hCEven, ha4, ha16, _⟩ :=
    Mo191526H4.code_structure F' hcard hsize hinter hr hlam
  exact Mo191526H4.pg24_contradiction F' C hcard hsize hinter hFsub hsymm h4 hCEven ha4 ha16
