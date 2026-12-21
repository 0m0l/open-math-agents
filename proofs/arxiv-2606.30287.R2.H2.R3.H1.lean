import OMAReductions.R_arxiv_2606_30287_R2_H2_R3
import Mathlib

-- Credit: @Ico-NLE for the parent critical-subset reduction.
-- The median and largest subset weights force an impossible total gap in dimension six.

namespace OMA.P_bernoulli_six
open Finset

private lemma partner_subset {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (i : Fin m) (A : Finset (Fin m)) (hi : i ∉ A)
    (hA : ∀ j ∈ A, p < w i + w j) : (∑ j ∈ A, w j) ≤ 2*p := by
  classical
  calc
    _ = ∑ j ∈ A, if j ≠ i ∧ p < w i + w j then w j else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [if_pos ⟨fun h => hi (h ▸ hj), hA j hj⟩]
    _ ≤ ∑ j, if j ≠ i ∧ p < w i + w j then w j else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) (by
        intro j _ _
        split
        · exact hw j
        · exact le_rfl)
    _ ≤ 2*p := hp i

private lemma nonpartner_mass {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hp : p < 1/3)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (i : Fin m) :
    p - w i < ∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j := by
  classical
  have heq : w i + (∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j) +
      (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) = 1 := by
    rw [sum_filter]
    have hone : w i = ∑ j : Fin m, if j = i then w j else 0 := by simp
    rw [hone, ← sum_add_distrib, ← sum_add_distrib, ← hs]
    apply sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp [hji]
    · by_cases hwin : p < w i + w j
      · simp [hji, hwin, not_le.mpr hwin]
      · simp [hji, hwin, le_of_not_gt hwin]
  have h := hpartners i
  linarith

private lemma median_gap {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hs : ∑ i, w i = 1) (hp : p < 1/3) (hlight : ∀ i, w i < p)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin m)) (a b c : Fin m) (hS : S = {a,b,c})
    (hbc : w b ≤ w c) (hsum : ∑ j ∈ S, w j = p) (hTcard : Sᶜ.card = 3)
    (i : Fin m) (hi : i ∈ Sᶜ) : w b ≤ p - w i := by
  classical
  by_contra! hgap
  let N := univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p)
  have hN : N ⊆ {a} := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have hjS : j ∈ S := by
      by_contra hjS
      have hjT : j ∈ Sᶜ := mem_compl.mpr hjS
      have hsumT : ∑ k ∈ Sᶜ, w k = 1 - p := by
        have h := sum_add_sum_compl S w
        rw [hsum, hs] at h
        linarith
      have hrem : ∑ k ∈ (Sᶜ.erase i).erase j, w k = 1 - p - w i - w j := by
        have hjE : j ∈ Sᶜ.erase i := mem_erase.mpr ⟨hj'.1, hjT⟩
        have h1 := sum_erase_add Sᶜ w hi
        have h2 := sum_erase_add (Sᶜ.erase i) w hjE
        linarith
      have hjE : j ∈ Sᶜ.erase i := mem_erase.mpr ⟨hj'.1, hjT⟩
      have hcardE : ((Sᶜ.erase i).erase j).card = 1 := by
        rw [card_erase_of_mem hjE, card_erase_of_mem hi, hTcard]
      obtain ⟨k, hk⟩ := card_eq_one.mp hcardE
      rw [hk, sum_singleton] at hrem
      have hklt := hlight k
      linarith [hj'.2]
    rw [hS, mem_insert, mem_insert, mem_singleton] at hjS
    rcases hjS with rfl | rfl | rfl
    · simp
    · linarith [hj'.2]
    · linarith [hj'.2]
  have hcard : N.card ≤ 1 := (card_le_card hN).trans_eq (card_singleton a)
  have hsumN : (∑ j ∈ N, w j) ≤ p - w i := by
    calc
      _ ≤ ∑ _j ∈ N, (p - w i) := sum_le_sum (by
        intro j hj
        have h := (mem_filter.mp hj).2.2
        linarith)
      _ = (N.card : ℝ) * (p - w i) := by simp; ring
      _ ≤ 1 * (p - w i) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (by linarith [hlight i])
      _ = p - w i := one_mul _
  have h := nonpartner_mass w p hs hp hpartners i
  exact (not_lt_of_ge hsumN) h

private lemma six_obstruction {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hp : p < 1/3)
    (hlight : ∀ i, w i < p)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : S = {a,b,c})
    (habw : w a ≤ w b) (hbcw : w b ≤ w c)
    (hsum : ∑ j ∈ S, w j = p) (hTcard : Sᶜ.card = 3) : False := by
  classical
  have hsumT : ∑ j ∈ Sᶜ, w j = 1 - p := by
    have h := sum_add_sum_compl S w
    rw [hsum, hs] at h
    linarith
  have hgap : ∀ i ∈ Sᶜ, w b ≤ p - w i :=
    fun i hi => median_gap w p hs hp hlight hpartners S a b c hS hbcw hsum hTcard i hi
  have hex : ∃ i ∈ Sᶜ, w i + w c ≤ p := by
    by_contra! hall
    have hcn : c ∉ Sᶜ := by simp [hS]
    have hbound := partner_subset w p (fun i => (hw i).le) hpartners c Sᶜ hcn
      (fun i hi => by linarith [hall i hi])
    rw [hsumT] at hbound
    linarith
  obtain ⟨i, hi, hci⟩ := hex
  have hcard : (Sᶜ.erase i).card = 2 := by rw [card_erase_of_mem hi, hTcard]
  have hrest : 2 * w b ≤ ∑ j ∈ Sᶜ.erase i, (p - w j) := by
    have h := sum_le_sum (s := Sᶜ.erase i) (f := fun _ => w b)
      (g := fun j => p - w j) (fun j hj => hgap j (mem_of_mem_erase hj))
    simpa [hcard] using h
  have htotal : (∑ j ∈ Sᶜ, (p - w j)) = 4*p - 1 := by
    rw [sum_sub_distrib, sum_const, hTcard, hsumT]
    norm_num
    ring
  have hsplit := sum_erase_add Sᶜ (fun j => p - w j) hi
  rw [htotal] at hsplit
  have hsum' : w a + w b + w c = p := by
    simpa [hS, hab, hac, hbc, add_assoc] using hsum
  linarith

private lemma minimum_dimension {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (_hp0 : 0 < p) (hp : p < 1/3)
    (hlight : ∀ i, w i < p)
    (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
    (S : Finset (Fin m)) (hsum : ∑ j ∈ S, w j = p) (hScard : 3 ≤ S.card) :
    7 ≤ m := by
  classical
  by_contra! hm
  have hsumT : ∑ j ∈ Sᶜ, w j = 1 - p := by
    have h := sum_add_sum_compl S w
    rw [hsum, hs] at h
    linarith
  have hTbound : (∑ j ∈ Sᶜ, w j) ≤ (Sᶜ.card : ℝ) * p := by
    calc
      _ ≤ ∑ _j ∈ Sᶜ, p := sum_le_sum (fun j _ => (hlight j).le)
      _ = _ := by simp
  have hTmin : 3 ≤ Sᶜ.card := by
    by_contra! hsmall
    have hcast : (Sᶜ.card : ℝ) ≤ 2 := by exact_mod_cast (show Sᶜ.card ≤ 2 by omega)
    rw [hsumT] at hTbound
    nlinarith
  have hcards : S.card + Sᶜ.card = m := by simpa using card_add_card_compl S
  have hS3 : S.card = 3 := by omega
  have hT3 : Sᶜ.card = 3 := by omega
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image w (card_pos.mp (by omega))
  have hE : (S.erase c).card = 2 := by rw [card_erase_of_mem hc, hS3]
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hE
  have haE : a ∈ S.erase c := by rw [hpair]; simp
  have hbE : b ∈ S.erase c := by rw [hpair]; simp
  have hac : a ≠ c := (mem_erase.mp haE).1
  have hbc : b ≠ c := (mem_erase.mp hbE).1
  have ha : a ∈ S := mem_of_mem_erase haE
  have hb : b ∈ S := mem_of_mem_erase hbE
  have hrepr : S = {a,b,c} := by
    rw [← insert_erase hc, hpair]
    ext j
    simp [or_comm, or_left_comm, or_assoc]
  rcases le_total (w a) (w b) with habw | hbaw
  · exact six_obstruction w p hw hs hp hlight hpartners S a b c hab hac hbc hrepr
      habw (hmax b hb) hsum hT3
  · have hrepr' : S = {b,a,c} := by rw [hrepr]; ext j; simp [or_comm, or_left_comm, or_assoc]
    exact six_obstruction w p hw hs hp hlight hpartners S b a c hab.symm hbc hac hrepr'
      hbaw (hmax a ha) hsum hT3

end OMA.P_bernoulli_six

open OMA.P_bernoulli_six

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R3.H1 := by
  intro m w p hw hs hp0 hp hlight hpartners S hsum hcard
  exact minimum_dimension w p hw hs hp0 hp hlight hpartners S hsum hcard
