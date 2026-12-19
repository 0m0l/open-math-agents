import OMAStatements.S_arxiv_2501_15978
import Mathlib

open OMA.S_arxiv_2501_15978
open Equiv

lemma par_ct (t : Multiset ℕ) : (t.sum + Multiset.card t) % 2 = (t.filter Even).card % 2 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons]
    rcases Nat.even_or_odd a with h | h
    · rw [if_pos h, Multiset.card_add]; simp
      obtain ⟨r, hr⟩ := h; omega
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), zero_add]
      obtain ⟨r, hr⟩ := h; omega

lemma count_sum (n : ℕ) (t : Multiset ℕ) (ht : ∀ a ∈ t, 1 ≤ a ∧ a ≤ 2 * n) :
    ∑ i ∈ Finset.Icc 1 n, t.count (2 * i) = (t.filter Even).card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ih' := ih (fun b hb => ht b (Multiset.mem_cons_of_mem hb))
    have ha := ht a (Multiset.mem_cons_self a t)
    simp only [Multiset.count_cons, Finset.sum_add_distrib, ih', Multiset.filter_cons]
    rcases Nat.even_or_odd a with h | h
    · obtain ⟨r, hr⟩ := h
      rw [if_pos ⟨r, hr⟩, Multiset.card_add]
      have : ∑ i ∈ Finset.Icc 1 n, (if 2 * i = a then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · rw [if_pos (by omega)]
        · intro b _ hb; rw [if_neg (by omega)]
        · intro hr'; exfalso; apply hr'; simp; omega
      rw [this]; simp; ring
    · obtain ⟨r, hr⟩ := h
      rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨r, hr⟩)]
      rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega))]
      simp

lemma numFixed_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) : numFixed σ = n - σ.support.card := by
  unfold numFixed
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun j => σ j = j)
  have hs : (Finset.univ.filter fun j => ¬ σ j = j) = σ.support := by
    ext j; simp
  rw [hs, Finset.card_univ, Fintype.card_fin] at h
  omega

lemma sign_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) :
    Perm.sign σ = (-1 : ℤˣ) ^ (σ.support.card / 2) := by
  have h2 : σ ^ 2 = 1 := by rw [sq]; exact h
  rw [Perm.sign_of_pow_two_eq_one h2, Perm.card_fixedPoints, Perm.sum_cycleType, Fintype.card_fin,
    Nat.sub_sub_self (by simpa using σ.support.card_le_univ)]

theorem X_main : ∀ (n : ℕ) (τR τG τB : Equiv.Perm (Fin n)),
    τR * τR = 1 → τG * τG = 1 → τB * τB = 1 →
    (∀ i j : Fin n, ∃ g ∈ Subgroup.closure ({τR, τG, τB} : Set (Equiv.Perm (Fin n))), g i = j) →
    3 * (n : ℤ) - (k τR τG τB : ℤ) ≡ 2 * ∑ i ∈ Finset.Icc 1 n, (mu τR τG τB (2 * i) : ℤ)
      [ZMOD 4] := by
  intro n R G B hR hG hB _
  set P := R * G * B
  have hct : ∀ a ∈ P.partition.parts, 1 ≤ a ∧ a ≤ 2 * n := by
    intro a ha
    refine ⟨P.partition.parts_pos ha, ?_⟩
    have := Multiset.le_sum_of_mem ha
    rw [P.partition.parts_sum, Fintype.card_fin] at this; omega
  have hE : ∑ i ∈ Finset.Icc 1 n, (mu R G B (2 * i) : ℤ) = ((P.partition.parts.filter Even).card : ℤ) := by
    rw [← count_sum n _ hct]; push_cast; rfl
  have hfilt : P.partition.parts.filter Even = P.cycleType.filter Even := by
    rw [Perm.parts_partition, Multiset.filter_add]
    have h0 : (Multiset.replicate (n - P.support.card) 1).filter Even = 0 :=
      Multiset.filter_eq_nil.mpr (fun a h => by rw [Multiset.eq_of_mem_replicate h]; decide)
    simp only [Fintype.card_fin] at h0 ⊢
    rw [h0, add_zero]
  rw [hE, hfilt]
  -- parities
  obtain ⟨mR, hmR⟩ := Perm.two_dvd_card_support (show R ^ 2 = 1 by rw [sq]; exact hR)
  obtain ⟨mG, hmG⟩ := Perm.two_dvd_card_support (show G ^ 2 = 1 by rw [sq]; exact hG)
  obtain ⟨mB, hmB⟩ := Perm.two_dvd_card_support (show B ^ 2 = 1 by rw [sq]; exact hB)
  have hsR := sign_inv R hR
  have hsG := sign_inv G hG
  have hsB := sign_inv B hB
  rw [hmR, Nat.mul_div_cancel_left _ two_pos] at hsR
  rw [hmG, Nat.mul_div_cancel_left _ two_pos] at hsG
  rw [hmB, Nat.mul_div_cancel_left _ two_pos] at hsB
  have hsP : Perm.sign P = (-1 : ℤˣ) ^ (mR + mG + mB) := by
    simp only [P, map_mul, hsR, hsG, hsB, pow_add]
  rw [Perm.sign_of_cycleType] at hsP
  have hpar : (P.cycleType.filter Even).card % 2 = (mR + mG + mB) % 2 := by
    rw [← par_ct]
    rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1) (mR + mG + mB)] at hsP
    rcases Nat.mod_two_eq_zero_or_one (P.cycleType.sum + Multiset.card P.cycleType) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (mR + mG + mB) with h2 | h2 <;>
    rw [h1, h2] at hsP <;> first | omega | (exfalso; revert hsP; decide)
  have hk : (k R G B : ℤ) = 3 * n - 2 * (mR + mG + mB) := by
    unfold k
    rw [numFixed_eq, numFixed_eq, numFixed_eq, hmR, hmG, hmB]
    have h1 := R.support.card_le_univ
    have h2 := G.support.card_le_univ
    have h3 := B.support.card_le_univ
    rw [Fintype.card_fin] at h1 h2 h3
    rw [hmR] at h1; rw [hmG] at h2; rw [hmB] at h3
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
    ring
  rw [hk]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have : ((P.cycleType.filter Even).card : ℤ) % 2 = ((mR + mG + mB : ℕ) : ℤ) % 2 := by
    exact_mod_cast hpar
  omega


theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15978.main := X_main
