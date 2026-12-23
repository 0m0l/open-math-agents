import OMAReductions.R_oeis_a236417_R1
-- Step oeis-a236417.R1.H1: hypothesis H1 of reduction oeis-a236417.R1
-- Credit: @lennyRug
-- H1 := (r 13).Prime ∧ (r 23).Prime
namespace OMA.P_oeis_a236417_R1_H1
open OMA.S_oeis_a236417

def c (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, n => if n = 0 then 1 else 0
  | f + 1, k + 1, n =>
      c P f k n + if P (k + 1) && decide (k + 1 ≤ n) then c P f (k + 1) (n - (k + 1)) else 0

def S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

lemma S_zero (P : ℕ → Bool) (n : ℕ) : (S P 0 n).card = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : S P 0 0 = Finset.univ := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i hi
      have h1 := x.parts_pos hi
      have h2 := Nat.Partition.le_of_mem_parts hi
      omega
    rw [this, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, S, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hne : x.parts ≠ 0 := by
      intro h0
      have := x.parts_sum
      rw [h0] at this
      simp at this
      exact h this.symm
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := x.parts_pos hi
    have h2 := (hx i hi).1
    omega

lemma S_succ (P : ℕ → Bool) (k n : ℕ) :
    (S P (k + 1) n).card = (S P k n).card +
      if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
    (fun x => (k + 1) ∉ x.parts)]
  congr 1
  · congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hk⟩ i hi
      have h3 := h i hi
      refine ⟨?_, h3.2⟩
      have : i ≠ k + 1 := fun e => hk (e ▸ hi)
      omega
    · intro h
      refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
      have := (h _ hk).1
      omega
  · split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hP, hle⟩ := hc
      refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
        ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hx.1 i (Multiset.mem_of_mem_erase hi)
      · intro x hx y hy h
        have := (Equiv.injective _) h
        exact congrArg Subtype.val this
      · intro y hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
            = (k + 1) ::ₘ y.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i hi
            rw [hp, Multiset.mem_cons] at hi
            rcases hi with rfl | hi
            · exact ⟨le_rfl, hP⟩
            · exact hy i hi
          · rw [not_not, hp]
            exact Multiset.mem_cons_self _ _
        · exact Equiv.apply_symm_apply _ y
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [not_not] at hk
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

lemma c_eq (P : ℕ → Bool) : ∀ f k n : ℕ, k + n < f → c P f k n = (S P k n).card := by
  intro f
  induction f with
  | zero => intro k n h; omega
  | succ f ih =>
    intro k n h
    cases k with
    | zero => rw [c, S_zero]
    | succ k =>
      rw [c, S_succ, ih k n (by omega)]
      congr 1
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ih (k + 1) (n - (k + 1)) (by omega)
      · rfl

lemma pt_eq (n : ℕ) : pt n = c (fun _ => true) (2 * n + 1) n n := by
  rw [c_eq _ _ _ _ (by omega), pt, ← Finset.card_univ]
  congr 1
  ext x
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
  intro i hi
  exact Nat.Partition.le_of_mem_parts hi

lemma q_eq (n : ℕ) : q n = c (fun i => i % 2 == 1) (2 * n + 1) n n := by
  rw [c_eq _ _ _ _ (by omega), q, ← Nat.Partition.card_odds_eq_card_distincts]
  congr 1
  ext x
  simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
  constructor
  · intro h i hi
    exact ⟨Nat.Partition.le_of_mem_parts hi, h i hi⟩
  · intro h i hi
    exact (h i hi).2

lemma r13 : r 13 = 83 := by
  rw [r, pt_eq, q_eq]
  decide +kernel

lemma r23 : r 23 = 1151 := by
  rw [r, pt_eq, q_eq]
  decide +kernel

end OMA.P_oeis_a236417_R1_H1

open OMA.P_oeis_a236417_R1_H1 OMA.S_oeis_a236417 in
theorem OMA.solution : OMA.R_oeis_a236417_R1.H1 := by
  show (r 13).Prime ∧ (r 23).Prime
  rw [r13, r23]
  constructor <;> norm_num
