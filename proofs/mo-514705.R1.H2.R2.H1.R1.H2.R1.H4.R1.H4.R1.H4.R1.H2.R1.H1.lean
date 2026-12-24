import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dense union-closed families have an abundant coordinate. Induction over the ground set gives the
Poincare inequality and its level-two form for functions on the cube. A nonmember of a union-closed
family has at most one lower neighbour in the family, which bounds the edge boundary from above.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1
open Finset

section Cube
variable {α : Type*} [DecidableEq α]

def En (U : Finset α) (g : Finset α → ℤ) : ℤ :=
  ∑ i ∈ U, ∑ A ∈ U.powerset, (g (insert i A) - g (A.erase i)) ^ 2
def Dd (U : Finset α) (g : Finset α → ℤ) (i : α) : ℤ :=
  ∑ A ∈ U.powerset, (g (insert i A) - g (A.erase i))
def Ss (U : Finset α) (g : Finset α → ℤ) : ℤ := ∑ A ∈ U.powerset, g A ^ 2
def Mm (U : Finset α) (g : Finset α → ℤ) : ℤ := ∑ A ∈ U.powerset, g A

lemma split {U : Finset α} {j : α} (hj : j ∉ U) (h : Finset α → ℤ) :
    ∑ A ∈ (insert j U).powerset, h A = ∑ A ∈ U.powerset, (h A + h (insert j A)) := by
  rw [sum_powerset_insert hj, sum_add_distrib]

lemma nin {U A : Finset α} {j : α} (hj : j ∉ U) (hA : A ∈ U.powerset) : j ∉ A :=
  fun h => hj (mem_powerset.mp hA h)

lemma Ss_insert {U : Finset α} {j : α} (hj : j ∉ U) (g : Finset α → ℤ) :
    2 * Ss (insert j U) g =
      Ss U (fun A => g A + g (insert j A)) + Ss U (fun A => g (insert j A) - g A) := by
  unfold Ss
  rw [split hj, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun A _ => by ring)

lemma Mm_insert {U : Finset α} {j : α} (hj : j ∉ U) (g : Finset α → ℤ) :
    Mm (insert j U) g = Mm U (fun A => g A + g (insert j A)) := split hj g

lemma Dd_self {U : Finset α} {j : α} (hj : j ∉ U) (g : Finset α → ℤ) :
    Dd (insert j U) g j = 2 * Mm U (fun A => g (insert j A) - g A) := by
  unfold Dd Mm
  rw [split hj, mul_sum]
  refine sum_congr rfl (fun A hA => ?_)
  have h := nin hj hA
  rw [insert_idem, erase_insert h, erase_eq_of_notMem h]
  ring

lemma swap_erase {A : Finset α} {i j : α} (h : i ≠ j) :
    (insert j A).erase i = insert j (A.erase i) := erase_insert_of_ne h.symm

lemma Dd_other {U : Finset α} {i j : α} (hj : j ∉ U) (hi : i ∈ U) (g : Finset α → ℤ) :
    Dd (insert j U) g i = Dd U (fun A => g A + g (insert j A)) i := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  unfold Dd
  rw [split hj]
  refine sum_congr rfl (fun A _ => ?_)
  rw [swap_erase hij, Finset.insert_comm i j A]
  ring

lemma En_insert {U : Finset α} {j : α} (hj : j ∉ U) (g : Finset α → ℤ) :
    2 * En (insert j U) g = 4 * Ss U (fun A => g (insert j A) - g A) +
      (En U (fun A => g A + g (insert j A)) + En U (fun A => g (insert j A) - g A)) := by
  unfold En Ss
  rw [sum_insert hj, mul_add]
  congr 1
  · rw [split hj, mul_sum, mul_sum]
    refine sum_congr rfl (fun A hA => ?_)
    have h := nin hj hA
    rw [insert_idem, erase_insert h, erase_eq_of_notMem h]
    ring
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [split hj, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun A _ => ?_)
    rw [swap_erase hij, Finset.insert_comm i j A]
    ring

lemma En_nonneg (U : Finset α) (g : Finset α → ℤ) : 0 ≤ En U g :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

lemma poincare (U : Finset α) : ∀ g : Finset α → ℤ,
    4 * (2 ^ U.card * Ss U g) ≤ 2 ^ U.card * En U g + 4 * Mm U g ^ 2 := by
  induction U using Finset.induction_on with
  | empty => intro g; simp [Ss, En, Mm]
  | insert j U hj ih =>
    intro g
    have h := ih (fun A => g A + g (insert j A))
    have e := mul_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) U.card)
      (En_nonneg U (fun A => g (insert j A) - g A))
    rw [Mm_insert hj, card_insert_of_notMem hj, pow_succ, mul_assoc, mul_assoc, Ss_insert hj,
      En_insert hj]
    linarith

lemma level_two (U : Finset α) : ∀ g : Finset α → ℤ,
    8 * (2 ^ U.card * Ss U g) ≤
      2 ^ U.card * En U g + 8 * Mm U g ^ 2 + ∑ i ∈ U, Dd U g i ^ 2 := by
  induction U using Finset.induction_on with
  | empty => intro g; simp [Ss, En, Mm]
  | insert j U hj ih =>
    intro g
    have h := ih (fun A => g A + g (insert j A))
    have p := poincare U (fun A => g (insert j A) - g A)
    have d : ∑ i ∈ U, Dd (insert j U) g i ^ 2 =
        ∑ i ∈ U, Dd U (fun A => g A + g (insert j A)) i ^ 2 :=
      sum_congr rfl (fun i hi => by rw [Dd_other hj hi])
    rw [sum_insert hj, d, Dd_self hj, Mm_insert hj, card_insert_of_notMem hj, pow_succ, mul_assoc,
      mul_assoc, Ss_insert hj, En_insert hj]
    linarith

end Cube

section Family
variable {m : ℕ}

lemma split_univ (i : Fin m) (h : Finset (Fin m) → ℤ) :
    ∑ A : Finset (Fin m), h A = ∑ A ∈ (univ.erase i).powerset, (h A + h (insert i A)) := by
  rw [← split (notMem_erase i univ) h, insert_erase (mem_univ i), powerset_univ]

lemma pull_insert (i : Fin m) (h : Finset (Fin m) → ℤ) :
    ∑ A : Finset (Fin m), h (insert i A) = 2 * ∑ A : Finset (Fin m), if i ∈ A then h A else 0 := by
  rw [split_univ i, split_univ i, mul_sum]
  refine sum_congr rfl (fun A hA => ?_)
  have hn := nin (notMem_erase i univ) hA
  rw [insert_idem, if_neg hn, if_pos (mem_insert_self i A)]
  ring

lemma pull_erase (i : Fin m) (h : Finset (Fin m) → ℤ) :
    ∑ A : Finset (Fin m), h (A.erase i) = 2 * ∑ A : Finset (Fin m), if i ∈ A then 0 else h A := by
  rw [split_univ i, split_univ i, mul_sum]
  refine sum_congr rfl (fun A hA => ?_)
  have hn := nin (notMem_erase i univ) hA
  rw [erase_insert hn, erase_eq_of_notMem hn, if_neg hn, if_pos (mem_insert_self i A)]
  ring

def ind (F : Finset (Finset (Fin m))) (A : Finset (Fin m)) : ℤ := if A ∈ F then 1 else 0

lemma sum_ind (F : Finset (Finset (Fin m))) : ∑ A : Finset (Fin m), ind F A = F.card := by
  simp [ind]

lemma sum_with (F : Finset (Finset (Fin m))) (i : Fin m) :
    (∑ A : Finset (Fin m), if i ∈ A then ind F A else 0) = ((F.filter (i ∈ ·)).card : ℤ) := by
  rw [card_filter, Nat.cast_sum, ← sum_subset (subset_univ F)]
  · refine sum_congr rfl (fun A hA => ?_)
    simp [ind, hA]
  · intro A _ hA
    simp [ind, hA]

lemma sum_without (F : Finset (Finset (Fin m))) (i : Fin m) :
    (∑ A : Finset (Fin m), if i ∈ A then 0 else ind F A) = (F.card : ℤ) - ((F.filter (i ∈ ·)).card : ℤ) := by
  rw [← sum_with, ← sum_ind, ← sum_sub_distrib]
  refine sum_congr rfl (fun A _ => ?_)
  split_ifs <;> ring

/-- A nonmember has at most one lower neighbour in the family. -/
lemma one_down (F : Finset (Finset (Fin m))) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (A : Finset (Fin m)) :
    (∑ i, if i ∈ A then ind F (A.erase i) * (1 - ind F A) else 0) ≤ 1 - ind F A := by
  by_cases hA : A ∈ F
  · simp [ind, hA]
  · have e : (∑ i, if i ∈ A then ind F (A.erase i) * (1 - ind F A) else 0) =
        ((univ.filter (fun i => i ∈ A ∧ A.erase i ∈ F)).card : ℤ) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl (fun i _ => ?_)
      by_cases h1 : i ∈ A <;> by_cases h2 : A.erase i ∈ F <;> simp [ind, hA, h1, h2]
    rw [e]
    have hc : (univ.filter (fun i => i ∈ A ∧ A.erase i ∈ F)).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨_, hxA, hxF⟩ := mem_filter.mp hx
      obtain ⟨_, hyA, hyF⟩ := mem_filter.mp hy
      by_contra hne
      apply hA
      have := huc _ hxF _ hyF
      have eq : A.erase x ∪ A.erase y = A := by
        ext z
        simp only [mem_union, mem_erase]
        constructor
        · rintro (h | h) <;> exact h.2
        · intro hz
          by_cases hzx : z = x
          · exact Or.inr ⟨fun h => hne (hzx.symm.trans h), hz⟩
          · exact Or.inl ⟨hzx, hz⟩
      rwa [eq] at this
    simp only [ind, hA, if_false, sub_zero]
    exact_mod_cast hc

lemma Dd_ind (F : Finset (Finset (Fin m))) (i : Fin m) :
    Dd univ (ind F) i = 4 * ((F.filter (i ∈ ·)).card : ℤ) - 2 * F.card := by
  unfold Dd
  rw [powerset_univ, sum_sub_distrib, pull_insert i (ind F), pull_erase i (ind F), sum_with,
    sum_without]
  ring

lemma En_ind (F : Finset (Finset (Fin m))) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    En univ (ind F) ≤ 4 * (2 ^ m - (F.card : ℤ)) + ∑ i, Dd univ (ind F) i := by
  have key (i : Fin m) : ∑ A : Finset (Fin m), (ind F (insert i A) - ind F (A.erase i)) ^ 2 =
      4 * (∑ A : Finset (Fin m), if i ∈ A then ind F (A.erase i) * (1 - ind F A) else 0) +
        Dd univ (ind F) i := by
    have h := pull_insert i (fun X => ind F (X.erase i) * (1 - ind F X))
    have h' : 4 * (∑ A : Finset (Fin m), if i ∈ A then ind F (A.erase i) * (1 - ind F A) else 0) =
        2 * ∑ A : Finset (Fin m), ind F (A.erase i) * (1 - ind F (insert i A)) := by
      simp only [erase_insert_eq_erase] at h
      rw [h]; ring
    rw [h', Dd, powerset_univ, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun A _ => ?_)
    unfold ind
    split_ifs <;> norm_num
  have tot : ∑ i, ∑ A : Finset (Fin m), (if i ∈ A then ind F (A.erase i) * (1 - ind F A) else 0) ≤
      2 ^ m - (F.card : ℤ) := by
    rw [sum_comm]
    refine (sum_le_sum (fun A _ => one_down F huc A)).trans ?_
    rw [sum_sub_distrib, sum_ind]
    simp
  unfold En
  rw [powerset_univ, sum_congr rfl (fun i _ => key i), sum_add_distrib, ← mul_sum]
  linarith

lemma growth {m : ℕ} (h : 5 ≤ m) : m ^ 2 + 1 < 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2]; nlinarith

lemma final {m : ℕ} (N c : ℤ) (hm : 5 ≤ m) (hN : (m : ℤ) ^ 2 + 1 < N) (hc : c ≤ N)
    (hd : N < 2 * c + m) (h : (m : ℤ) * (N - 2) ≤ 2 * (N - c) * (N - 2 * c)) : False := by
  have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have pos : 0 < (m : ℤ) * (N - 2) := mul_pos (by linarith) (by nlinarith)
  by_cases hs : N - 2 * c ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * (N - c)) hs
    linarith
  · have h1 : N - 2 * c ≤ m - 1 := by omega
    have h2 : 2 * (N - c) * (N - 2 * c) ≤ (N + (m - 1)) * (m - 1) :=
      mul_le_mul (by linarith) h1 (by linarith) (by nlinarith)
    nlinarith

end Family

lemma dense (m : ℕ) (F : Finset (Finset (Fin m))) (hm : 5 ≤ m)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hu : univ ∈ F) (hd : 2 ^ m < 2 * F.card + m) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  by_contra! no
  have hL := level_two (univ : Finset (Fin m)) (ind F)
  have hE := En_ind F huc
  have hS : Ss univ (ind F) = F.card := by
    rw [← sum_ind, Ss, powerset_univ]
    refine sum_congr rfl (fun A _ => ?_)
    unfold ind; split_ifs <;> norm_num
  have hM : Mm univ (ind F) = F.card := by rw [← sum_ind, Mm, powerset_univ]
  rw [hS, hM, card_univ, Fintype.card_fin] at hL
  have hcard : (F.card : ℤ) ≤ 2 ^ m := by
    have := card_le_univ F
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have term (i : Fin m) : 4 * ((2 : ℤ) ^ m - 2) ≤
      -(2 ^ m * Dd univ (ind F) i) - Dd univ (ind F) i ^ 2 + 2 * ((2 : ℤ) ^ m - 2) := by
    have h1 : 2 * ((F.filter (i ∈ ·)).card : ℤ) + 1 ≤ F.card := by exact_mod_cast no i
    have h2 : (1 : ℤ) ≤ (F.filter (i ∈ ·)).card := by
      exact_mod_cast card_pos.mpr ⟨univ, mem_filter.mpr ⟨hu, mem_univ i⟩⟩
    have h3 : 2 * ((F.card : ℤ) - (F.filter (i ∈ ·)).card) ≤ 2 ^ m := by
      rw [← sum_without, ← pull_erase i (ind F)]
      calc ∑ A : Finset (Fin m), ind F (A.erase i) ≤ ∑ _A : Finset (Fin m), (1 : ℤ) :=
            sum_le_sum (fun A _ => by unfold ind; split_ifs <;> norm_num)
        _ = 2 ^ m := by simp
    rw [Dd_ind]
    have := mul_nonneg
      (by linarith : (0 : ℤ) ≤ (F.card : ℤ) - 2 * (F.filter (i ∈ ·)).card - 1)
      (by linarith : (0 : ℤ) ≤ 2 ^ m - 2 * ((F.card : ℤ) - 2 * (F.filter (i ∈ ·)).card + 1))
    nlinarith
  have hsum := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => term i)
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hNE := mul_le_mul_of_nonneg_left hE (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) m)
  refine final (2 ^ m) F.card hm (by exact_mod_cast growth hm) hcard (by exact_mod_cast hd) ?_
  nlinarith

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.dense
