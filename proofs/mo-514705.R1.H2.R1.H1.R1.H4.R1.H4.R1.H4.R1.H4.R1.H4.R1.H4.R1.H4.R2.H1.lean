import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2
import Mathlib

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H1

open Finset

private def bit {m : ℕ} (A : Finset (Fin m)) (i : Fin m) : ℤ :=
  if i ∈ A then -1 else 1

private def chi {m : ℕ} (A S : Finset (Fin m)) : ℤ :=
  ∏ i ∈ S, bit A i

private def ind {m : ℕ} (F : Finset (Finset (Fin m))) (A : Finset (Fin m)) : ℤ :=
  if A ∈ F then 1 else 0

private def fhat {m : ℕ} (g : Finset (Fin m) → ℤ) (S : Finset (Fin m)) : ℤ :=
  ∑ A : Finset (Fin m), g A * chi A S

private def flip {m : ℕ} (A : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  if i ∈ A then A.erase i else insert i A

private lemma flip_involutive {m : ℕ} (i : Fin m) (A : Finset (Fin m)) :
    flip (flip A i) i = A := by
  unfold flip
  by_cases hi : i ∈ A
  · simp [hi, insert_erase]
  · simp [hi]

private lemma bit_flip {m : ℕ} (A : Finset (Fin m)) (i j : Fin m) :
    bit (flip A i) j = if j = i then -bit A i else bit A j := by
  unfold bit flip
  by_cases hji : j = i
  · subst hji
    by_cases hi : j ∈ A <;> simp [hi]
  · by_cases hi : i ∈ A
    · simp [hi, hji, mem_erase]
    · simp [hi, hji, mem_insert]

private lemma chi_flip {m : ℕ} (A S : Finset (Fin m)) (i : Fin m) :
    chi (flip A i) S = if i ∈ S then -chi A S else chi A S := by
  unfold chi
  by_cases hi : i ∈ S
  · rw [if_pos hi, ← mul_prod_erase S _ hi, ← mul_prod_erase S _ hi]
    rw [bit_flip, if_pos rfl, neg_mul]
    congr 2
    apply prod_congr rfl
    intro j hj
    have hne : j ≠ i := ne_of_mem_erase hj
    rw [bit_flip, if_neg hne]
  · rw [if_neg hi]
    apply prod_congr rfl
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [bit_flip, if_neg hne]

private lemma sum_chi_mul_chi {m : ℕ} (A B : Finset (Fin m)) :
    ∑ S : Finset (Fin m), chi A S * chi B S = if A = B then (2 ^ m : ℤ) else 0 := by
  have h1 : ∀ S : Finset (Fin m), chi A S * chi B S = ∏ i ∈ S, (bit A i * bit B i) := by
    intro S; simp only [chi, prod_mul_distrib]
  simp_rw [h1]
  have h2 : ∑ S : Finset (Fin m), ∏ i ∈ S, (bit A i * bit B i) =
      ∏ i : Fin m, (1 + bit A i * bit B i) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr (by ext S; simp) (fun _ _ => rfl)
  rw [h2]
  by_cases hAB : A = B
  · subst hAB
    rw [if_pos rfl]
    have hterm : ∀ i : Fin m, (1 + bit A i * bit A i : ℤ) = 2 := by
      intro i; unfold bit; split_ifs <;> norm_num
    simp [hterm]
  · rw [if_neg hAB]
    have hex : ∃ i : Fin m, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra hall
      push Not at hall
      exact hAB (Finset.ext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold bit
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB] at hi ⊢

private lemma parseval {m : ℕ} (g : Finset (Fin m) → ℤ) :
    ∑ S : Finset (Fin m), (fhat g S) ^ 2 = (2 ^ m : ℤ) * ∑ A : Finset (Fin m), (g A) ^ 2 := by
  have hsq : ∀ S : Finset (Fin m),
      (fhat g S) ^ 2 = ∑ A : Finset (Fin m), ∑ B : Finset (Fin m), g A * g B * (chi A S * chi B S) := by
    intro S
    rw [sq, fhat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ A : Finset (Fin m),
      ∑ S : Finset (Fin m), ∑ B : Finset (Fin m), g A * g B * (chi A S * chi B S) =
      ∑ B : Finset (Fin m), (g A * g B) * ∑ S : Finset (Fin m), chi A S * chi B S := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hswap, sum_chi_mul_chi]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

private lemma fhat_diff {m : ℕ} (F : Finset (Finset (Fin m))) (i : Fin m) (S : Finset (Fin m)) :
    fhat (fun A => ind F A - ind F (flip A i)) S =
      if i ∈ S then 2 * fhat (ind F) S else 0 := by
  unfold fhat
  have hsub : ∑ A : Finset (Fin m), (ind F A - ind F (flip A i)) * chi A S =
      (∑ A : Finset (Fin m), ind F A * chi A S) -
      (∑ A : Finset (Fin m), ind F (flip A i) * chi A S) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  rw [hsub]
  have hbij : ∑ A : Finset (Fin m), ind F (flip A i) * chi A S =
      ∑ A : Finset (Fin m), ind F A * chi (flip A i) S := by
    refine Fintype.sum_equiv (Equiv.ofBijective (fun A => flip A i)
      (Function.Involutive.bijective (flip_involutive i))) _ _ ?_
    intro A
    simp only [Equiv.ofBijective_apply, flip_involutive]
  rw [hbij]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∑ A : Finset (Fin m), ind F A * chi (flip A i) S =
        -(∑ A : Finset (Fin m), ind F A * chi A S) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [chi_flip, if_pos hi, mul_neg]
    rw [hneg]; ring
  · rw [if_neg hi]
    have hpos : ∑ A : Finset (Fin m), ind F A * chi (flip A i) S =
        ∑ A : Finset (Fin m), ind F A * chi A S := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [chi_flip, if_neg hi]
    rw [hpos, sub_self]

private lemma ind_sq {m : ℕ} (F : Finset (Finset (Fin m))) (A : Finset (Fin m)) :
    (ind F A) ^ 2 = ind F A := by
  unfold ind; split_ifs <;> norm_num

private lemma sum_ind {m : ℕ} (F : Finset (Finset (Fin m))) :
    ∑ A : Finset (Fin m), ind F A = (F.card : ℤ) := by
  simp [ind]

private lemma fhat_empty {m : ℕ} (F : Finset (Finset (Fin m))) :
    fhat (ind F) ∅ = (F.card : ℤ) := by
  simp [fhat, chi, sum_ind]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma fhat_singleton {m : ℕ} (F : Finset (Finset (Fin m))) (i : Fin m) :
    fhat (ind F) {i} = (F.card : ℤ) - 2 * ((F.filter (i ∈ ·)).card : ℤ) := by
  unfold fhat chi bit ind
  simp only [prod_singleton, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun A => i ∈ A)
    (fun A => if i ∈ A then (-1 : ℤ) else 1)
  have h1 : ∑ A ∈ F.filter (fun A => i ∈ A), (if i ∈ A then (-1 : ℤ) else 1) =
      -((F.filter (fun A => i ∈ A)).card : ℤ) := by
    have : ∀ A ∈ F.filter (fun A => i ∈ A), (if i ∈ A then (-1 : ℤ) else 1) = -1 := by
      intro A hA; rw [if_pos (mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ A ∈ F.filter (fun A => ¬ i ∈ A), (if i ∈ A then (-1 : ℤ) else 1) =
      ((F.filter (fun A => ¬ i ∈ A)).card : ℤ) := by
    have : ∀ A ∈ F.filter (fun A => ¬ i ∈ A), (if i ∈ A then (-1 : ℤ) else 1) = 1 := by
      intro A hA; rw [if_neg (mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (F.filter (fun A => i ∈ A)).card + (F.filter (fun A => ¬ i ∈ A)).card = F.card :=
    card_filter_add_not F (fun A => i ∈ A)
  linarith

private lemma dir_boundary_eq {m : ℕ} (F : Finset (Finset (Fin m))) (i : Fin m) :
    ∑ A : Finset (Fin m), (ind F A - ind F (flip A i)) ^ 2 =
      2 * ((2 * ((Finset.univ.filter (fun A : Finset (Fin m) =>
        i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card : ℤ)) - fhat (ind F) {i}) := by
  set U := Finset.univ.filter (fun A : Finset (Fin m) => i ∉ A)
  set V := Finset.univ.filter (fun A : Finset (Fin m) => i ∈ A)
  have hpart : ∑ A : Finset (Fin m), (ind F A - ind F (flip A i)) ^ 2 =
      (∑ A ∈ U, (ind F A - ind F (flip A i)) ^ 2) +
      (∑ A ∈ V, (ind F A - ind F (flip A i)) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset (Fin m) => i ∉ A)]
    congr 1
    apply Finset.sum_congr
    · ext A; simp [V]
    · intro _ _; rfl
  have hUV : ∑ A ∈ V, (ind F A - ind F (flip A i)) ^ 2 =
      ∑ A ∈ U, (ind F A - ind F (flip A i)) ^ 2 := by
    refine Finset.sum_bij (fun A _ => flip A i) ?_ ?_ ?_ ?_
    · intro A hA
      have hi : i ∈ A := (mem_filter.mp hA).2
      simp [U, flip, hi]
    · intro A1 _ A2 _ h
      have := congrArg (fun X => flip X i) h
      simpa [flip_involutive] using this
    · intro B hB
      have hi : i ∉ B := (mem_filter.mp hB).2
      refine ⟨flip B i, ?_, flip_involutive i B⟩
      simp [V, flip, hi]
    · intro A _
      rw [flip_involutive]; ring
  rw [hpart, hUV, ← two_mul]
  congr 1
  -- On U (i ∉ A), flip A i = insert i A.
  set a := (U.filter (fun A => A ∈ F ∧ insert i A ∈ F)).card
  set b := (U.filter (fun A => A ∈ F ∧ insert i A ∉ F)).card
  set c := (U.filter (fun A => A ∉ F ∧ insert i A ∈ F)).card
  have hsumU : ∑ A ∈ U, (ind F A - ind F (flip A i)) ^ 2 = (b : ℤ) + (c : ℤ) := by
    have hterm : ∀ A ∈ U, (ind F A - ind F (flip A i)) ^ 2 =
        (if A ∈ F ∧ insert i A ∉ F then (1 : ℤ) else 0) +
        (if A ∉ F ∧ insert i A ∈ F then (1 : ℤ) else 0) := by
      intro A hA
      have hi : i ∉ A := (mem_filter.mp hA).2
      have hfl : flip A i = insert i A := by simp [flip, hi]
      rw [hfl]
      unfold ind
      by_cases h1 : A ∈ F <;> by_cases h2 : insert i A ∈ F <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [b, c]
  have hFnot : (F.filter (fun A => i ∉ A)).card = a + b := by
    have h1 : F.filter (fun A => i ∉ A) = U.filter (fun A => A ∈ F) := by
      ext A; simp [U, and_comm]
    rw [h1, ← card_filter_add_not (U.filter (fun A => A ∈ F)) (fun A => insert i A ∈ F)]
    simp [a, b, Finset.filter_filter]
  have hFin : (F.filter (fun A => i ∈ A)).card = a + c := by
    have hbij : (F.filter (fun A => i ∈ A)).card = (U.filter (fun A => insert i A ∈ F)).card := by
      refine Finset.card_bij (fun A _ => A.erase i) ?_ ?_ ?_
      · intro A hA
        rcases mem_filter.mp hA with ⟨hAF, hiA⟩
        simp [U, insert_erase hiA, hAF]
      · intro A1 hA1 A2 hA2 h
        have hi1 : i ∈ A1 := (mem_filter.mp hA1).2
        have hi2 : i ∈ A2 := (mem_filter.mp hA2).2
        rw [← insert_erase hi1, ← insert_erase hi2, h]
      · intro B hB
        rcases mem_filter.mp hB with ⟨hBU, hB1⟩
        have hiB : i ∉ B := (mem_filter.mp hBU).2
        exact ⟨insert i B, mem_filter.mpr ⟨hB1, mem_insert_self i B⟩, erase_insert hiB⟩
    rw [hbij, ← card_filter_add_not (U.filter (fun A => insert i A ∈ F)) (fun A => A ∈ F)]
    congr 1
    · congr 1; ext A; simp only [mem_filter]; tauto
    · congr 1; ext A; simp only [mem_filter]; tauto
  have hcard : (F.filter (fun A => i ∈ A)).card + (F.filter (fun A => i ∉ A)).card = F.card :=
    card_filter_add_not F (fun A => i ∈ A)
  have hb_eq : (Finset.univ.filter (fun A : Finset (Fin m) =>
      i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card = b := by
    congr 1; ext A; simp [U]
  rw [hsumU, hb_eq, fhat_singleton]
  have : ((F.filter (fun A => i ∈ A)).card : ℤ) + ((F.filter (fun A => i ∉ A)).card : ℤ) =
      (F.card : ℤ) := by exact_mod_cast hcard
  have h1z : ((F.filter (fun A => i ∉ A)).card : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hFnot
  have h2z : ((F.filter (fun A => i ∈ A)).card : ℤ) = (a : ℤ) + (c : ℤ) := by exact_mod_cast hFin
  linarith

private lemma sum_b_le {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∑ i : Fin m, ((Finset.univ.filter (fun A : Finset (Fin m) =>
        i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card : ℤ) ≤
      (2 ^ m : ℤ) - (F.card : ℤ) := by
  have hcount : ∑ i : Fin m, (Finset.univ.filter (fun A : Finset (Fin m) =>
        i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card =
      ∑ B ∈ Finset.univ \ F, (B.filter (fun i : Fin m => B.erase i ∈ F)).card := by
    have h1 : ∀ i : Fin m, (Finset.univ.filter (fun A : Finset (Fin m) =>
          i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card =
        ((Finset.univ \ F).filter (fun B : Finset (Fin m) => i ∈ B ∧ B.erase i ∈ F)).card := by
      intro i
      refine Finset.card_bij (fun A _ => insert i A) ?_ ?_ ?_
      · intro A hA
        rcases (mem_filter.mp hA).2 with ⟨hi, hAF, hiAF⟩
        simp [mem_sdiff, hiAF, erase_insert hi, hAF]
      · intro A1 hA1 A2 hA2 h
        have hi1 : i ∉ A1 := (mem_filter.mp hA1).2.1
        have hi2 : i ∉ A2 := (mem_filter.mp hA2).2.1
        have := congrArg (fun X => X.erase i) h
        simpa [erase_insert hi1, erase_insert hi2] using this
      · intro B hB
        rcases mem_filter.mp hB with ⟨hBs, hiB, hBer⟩
        have hBnF : B ∉ F := (mem_sdiff.mp hBs).2
        refine ⟨B.erase i, ?_, insert_erase hiB⟩
        simp [mem_filter, hBer, insert_erase hiB, hBnF]
    simp_rw [h1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    have : ∑ i : Fin m, (if i ∈ B ∧ B.erase i ∈ F then 1 else 0) =
        ∑ i ∈ B, (if B.erase i ∈ F then 1 else 0) := by
      rw [← Finset.sum_filter]
      have hsub : Finset.univ.filter (fun i : Fin m => i ∈ B ∧ B.erase i ∈ F) =
          B.filter (fun i => B.erase i ∈ F) := by ext i; simp
      rw [hsub, Finset.sum_filter]
    exact this
  have hle_one : ∀ B ∈ Finset.univ \ F,
      (B.filter (fun i : Fin m => B.erase i ∈ F)).card ≤ 1 := by
    intro B hB
    have hBnF : B ∉ F := (mem_sdiff.mp hB).2
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    by_contra hne
    rcases mem_filter.mp hi with ⟨hiB, hiF⟩
    rcases mem_filter.mp hj with ⟨hjB, hjF⟩
    have hunion : B.erase i ∪ B.erase j = B := by
      ext x
      simp only [mem_union, mem_erase]
      constructor
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      · intro hx
        by_cases hxi : x = i
        · right; exact ⟨hxi ▸ hne, hx⟩
        · left; exact ⟨hxi, hx⟩
    exact hBnF (hunion ▸ huc _ hiF _ hjF)
  have hnat : ∑ i : Fin m, (Finset.univ.filter (fun A : Finset (Fin m) =>
        i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card ≤ (Finset.univ \ F).card := by
    rw [hcount]
    calc ∑ B ∈ Finset.univ \ F, (B.filter (fun i : Fin m => B.erase i ∈ F)).card
        ≤ ∑ _B ∈ Finset.univ \ F, 1 := Finset.sum_le_sum hle_one
      _ = (Finset.univ \ F).card := by simp
  have hsdiff : (Finset.univ \ F).card + F.card = 2 ^ m := by
    have hsub : F ⊆ Finset.univ := Finset.subset_univ F
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    simpa [Fintype.card_finset, Fintype.card_fin] using h1
  have hnat_z : (∑ i : Fin m, ((Finset.univ.filter (fun A : Finset (Fin m) =>
      i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card : ℤ)) ≤ ((Finset.univ \ F).card : ℤ) := by
    exact_mod_cast hnat
  have hsdiff_z : ((Finset.univ \ F).card : ℤ) + (F.card : ℤ) = (2 ^ m : ℤ) := by
    exact_mod_cast hsdiff
  linarith

private lemma two_pow_gt_sq_add_one (m : ℕ) (hm : 5 ≤ m) :
    (m : ℤ) ^ 2 + 1 < (2 ^ m : ℤ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkz : (5 : ℤ) ≤ k := by exact_mod_cast hk
    have hpow : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
    push_cast
    nlinarith

private lemma card_filter_not_mem_le {m : ℕ} (F : Finset (Finset (Fin m))) (i : Fin m) :
    2 * (F.filter (fun A => i ∉ A)).card ≤ 2 ^ m := by
  have hsub : F.filter (fun A => i ∉ A) ⊆ (Finset.univ.erase i).powerset := by
    intro A hA
    rw [mem_powerset]
    intro x hx
    exact mem_erase.mpr ⟨fun h => (mem_filter.mp hA).2 (h ▸ hx), mem_univ x⟩
  have hle : (F.filter (fun A => i ∉ A)).card ≤ ((Finset.univ.erase i).powerset).card :=
    Finset.card_le_card hsub
  rw [Finset.card_powerset, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hle
  have hm_pos : 1 ≤ m := Fin.pos i
  have h2 : 2 * 2 ^ (m - 1) = 2 ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

theorem main : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2.H1 := by
  intro m F hm huc huniv hdens
  by_contra hno
  push Not at hno
  set N : ℤ := (2 ^ m : ℤ)
  set f : ℤ := (F.card : ℤ)
  set x : Fin m → ℤ := fun i => fhat (ind F) {i}
  set b : Fin m → ℤ := fun i =>
    ((Finset.univ.filter (fun A : Finset (Fin m) => i ∉ A ∧ A ∈ F ∧ insert i A ∉ F)).card : ℤ)
  -- Step 1: Parseval for ind F
  have hpars : ∑ S : Finset (Fin m), (fhat (ind F) S) ^ 2 = N * f := by
    have hp := parseval (ind F)
    simp_rw [ind_sq] at hp
    rw [sum_ind] at hp
    exact hp
  -- Step 2: Laplacian identity summed over all i : Fin m
  have hlap_i : ∀ i : Fin m,
      N * (2 * b i - x i) = 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S),
        (fhat (ind F) S) ^ 2 := by
    intro i
    have hp := parseval (fun A => ind F A - ind F (flip A i))
    simp_rw [fhat_diff] at hp
    rw [dir_boundary_eq] at hp
    have hsum_ite : ∑ S : Finset (Fin m), (if i ∈ S then 2 * fhat (ind F) S else 0) ^ 2 =
        4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S),
          (fhat (ind F) S) ^ 2 := by
      have : ∀ S : Finset (Fin m),
          (if i ∈ S then 2 * fhat (ind F) S else 0) ^ 2 =
          if i ∈ S then 4 * (fhat (ind F) S) ^ 2 else 0 := by
        intro S; split_ifs <;> ring
      simp_rw [this, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [hsum_ite] at hp
    linarith
  have hlap : N * ∑ i : Fin m, (2 * b i - x i) =
      2 * ∑ S : Finset (Fin m), (S.card : ℤ) * (fhat (ind F) S) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hlap_i i)
    rw [h1, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : ∑ i : Fin m, (if i ∈ S then (fhat (ind F) S) ^ 2 else 0) =
        ∑ _i ∈ S, (fhat (ind F) S) ^ 2 := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [this, Finset.sum_const, nsmul_eq_mul]
  -- Step 3: Level-2 spectral lower bound
  have hcard1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = 1),
      (fhat (ind F) S) ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
    refine Finset.sum_bij (fun S hS => Classical.choose (Finset.card_eq_one.mp (mem_filter.mp hS).2)) ?_ ?_ ?_ ?_
    · intro S hS; exact mem_univ _
    · intro S1 hS1 S2 hS2 heq
      have h1 := Classical.choose_spec (Finset.card_eq_one.mp (mem_filter.mp hS1).2)
      have h2 := Classical.choose_spec (Finset.card_eq_one.mp (mem_filter.mp hS2).2)
      rw [h1, h2, heq]
    · intro i _
      refine ⟨{i}, mem_filter.mpr ⟨mem_univ _, Finset.card_singleton i⟩, ?_⟩
      have h1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton i))
      exact Finset.singleton_injective h1.symm
    · intro S hS
      have h1 := Classical.choose_spec (Finset.card_eq_one.mp (mem_filter.mp hS).2)
      dsimp only [x]
      conv_lhs => rw [h1]
  have hspec : 2 * (N * f - f ^ 2) - ∑ i : Fin m, (x i) ^ 2 ≤
      ∑ S : Finset (Fin m), (S.card : ℤ) * (fhat (ind F) S) ^ 2 := by
    have hpt : ∀ S : Finset (Fin m),
        2 * (fhat (ind F) S) ^ 2 - (if S = ∅ then 2 * (fhat (ind F) S) ^ 2 else 0) -
        (if S.card = 1 then (fhat (ind F) S) ^ 2 else 0) ≤
        (S.card : ℤ) * (fhat (ind F) S) ^ 2 := by
      intro S
      have hsq_nn : 0 ≤ (fhat (ind F) S) ^ 2 := sq_nonneg _
      by_cases h0 : S = ∅
      · subst h0; simp
      · by_cases h1 : S.card = 1
        · rw [if_neg h0, if_pos h1, h1]; push_cast; linarith
        · have hge2 : (2 : ℤ) ≤ (S.card : ℤ) := by
            have hne0 : S.card ≠ 0 := fun hc => h0 (Finset.card_eq_zero.mp hc)
            have : 2 ≤ S.card := by omega
            exact_mod_cast this
          rw [if_neg h0, if_neg h1]
          nlinarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun S _ => hpt S)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_filter] at hsum
    rw [hpars, fhat_empty, hcard1] at hsum
    linarith
  -- Step 4: Combine spectral lower bound with union-closed upper bound on ∑ b
  have hb_sum : ∑ i : Fin m, b i ≤ N - f := sum_b_le F huc
  have hN_pos : 0 < N := by
    dsimp only [N]; positivity
  have hcomb : ∑ i : Fin m, x i * (N - 2 * x i) ≤ 2 * (N - f) * (N - 2 * f) := by
    have h1 : N * (2 * ∑ i : Fin m, b i - ∑ i : Fin m, x i) =
        N * ∑ i : Fin m, (2 * b i - x i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin m, x i * (N - 2 * x i) =
        N * ∑ i : Fin m, x i - 2 * ∑ i : Fin m, (x i) ^ 2 := by
      have : ∀ i : Fin m, x i * (N - 2 * x i) = N * x i - 2 * (x i) ^ 2 := fun i => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith
  -- Step 5: Lower bound each term x_i * (N - 2 * x_i) ≥ N - 2
  have hterm_lb : ∀ i : Fin m, N - 2 ≤ x i * (N - 2 * x i) := by
    intro i
    have hxi_ge1 : 1 ≤ x i := by
      dsimp only [x]
      rw [fhat_singleton]
      have hlt : 2 * (F.filter (i ∈ ·)).card < F.card := hno i
      have : 2 * ((F.filter (i ∈ ·)).card : ℤ) < (F.card : ℤ) := by exact_mod_cast hlt
      linarith
    have hFi_ge1 : 1 ≤ (F.filter (i ∈ ·)).card :=
      Finset.card_pos.mpr ⟨Finset.univ, mem_filter.mpr ⟨huniv, mem_univ i⟩⟩
    have hFnot_le : 2 * (F.filter (fun A => i ∉ A)).card ≤ 2 ^ m := card_filter_not_mem_le F i
    have hcard : (F.filter (i ∈ ·)).card + (F.filter (fun A => i ∉ A)).card = F.card :=
      card_filter_add_not F (fun A => i ∈ A)
    have h2x_le : 2 * x i ≤ N - 2 := by
      dsimp only [x, N, f]
      rw [fhat_singleton]
      have h1z : (1 : ℤ) ≤ ((F.filter (i ∈ ·)).card : ℤ) := by exact_mod_cast hFi_ge1
      have h2z : 2 * ((F.filter (fun A => i ∉ A)).card : ℤ) ≤ (2 ^ m : ℤ) := by
        exact_mod_cast hFnot_le
      have h3z : ((F.filter (i ∈ ·)).card : ℤ) + ((F.filter (fun A => i ∉ A)).card : ℤ) =
          (F.card : ℤ) := by
        exact_mod_cast hcard
      linarith
    nlinarith
  have hlhs_lb : (m : ℤ) * (N - 2) ≤ ∑ i : Fin m, x i * (N - 2 * x i) := by
    calc (m : ℤ) * (N - 2) = ∑ _i : Fin m, (N - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, x i * (N - 2 * x i) := Finset.sum_le_sum (fun i _ => hterm_lb i)
  -- Step 6: Contradiction with 2^m < 2|F| + m and m ≥ 5
  have hdens_z : N < 2 * f + (m : ℤ) := by
    dsimp only [N, f]; exact_mod_cast hdens
  have hF_le_N : f ≤ N := by
    have : F.card ≤ (Finset.univ : Finset (Finset (Fin m))).card := Finset.card_le_univ F
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    dsimp only [N, f]; exact_mod_cast this
  have hN_gt : (m : ℤ) ^ 2 + 1 < N := two_pow_gt_sq_add_one m hm
  have hm_z : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  by_cases hd : N - 2 * f ≤ 0
  · nlinarith
  · have hd1 : 1 ≤ N - 2 * f := by linarith
    have hd2 : N - 2 * f ≤ (m : ℤ) - 1 := by linarith
    have hrhs_ub : 2 * (N - f) * (N - 2 * f) ≤ (N + (m : ℤ) - 1) * ((m : ℤ) - 1) := by
      have hNf : 2 * (N - f) = N + (N - 2 * f) := by ring
      nlinarith
    nlinarith

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H1

theorem OMA.solution :
    OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H1.main
