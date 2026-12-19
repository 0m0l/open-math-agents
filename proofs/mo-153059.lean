import OMAStatements.S_mo_153059
import Mathlib

private def val3 {n : ℕ} (c : Fin n → ℤ) := ∑ i, (c i + 1) * 3 ^ (i : ℕ)

private def good {n : ℕ} (c : Fin n → ℤ) := ∀ i, -1 ≤ c i ∧ c i ≤ 1

private lemma step3 {n : ℕ} (c : Fin (n+1) → ℤ) : val3 c = c 0 + 1 + 3 * val3 (fun i : Fin n => c i.succ) := by
  unfold val3
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma bij3 (n : ℕ) : Set.BijOn (@val3 n) {c | good c} (Set.Ico 0 (3^n)) := by
  induction n with
  | zero =>
    refine ⟨fun c _ => by simp [val3], fun a _ b _ _ => Subsingleton.elim _ _, ?_⟩
    intro x hx
    change 0 ≤ x ∧ x < 3^0 at hx
    refine ⟨fun _ => 0, fun i => by norm_num, ?_⟩
    simp [val3]; omega
  | succ n ih =>
    obtain ⟨hm, hi, hs⟩ := ih
    have tail (c : Fin (n+1) → ℤ) (h : good c) : good (fun i : Fin n => c i.succ) := fun i => h i.succ
    constructor
    · intro c hc
      obtain ⟨hl, hu⟩ := hm (tail c hc)
      have hd := (show good c from hc) 0
      change 0 ≤ _ ∧ _ < 3^(n+1)
      rw [step3, pow_succ]; omega
    constructor
    · intro a ha b hb he
      rw [step3, step3 b] at he
      have da := (show good a from ha) 0
      have db := (show good b from hb) 0
      have ht := hi (tail a ha) (tail b hb) (by omega)
      funext i
      refine Fin.cases (by omega) (fun j => congrFun ht j) i
    · intro x hx
      change 0 ≤ x ∧ x < 3^(n+1) at hx
      rw [pow_succ] at hx
      obtain ⟨c, hc, he⟩ := hs (show x / 3 ∈ Set.Ico 0 (3^n) by constructor <;> omega)
      refine ⟨Fin.cons (x % 3 - 1) c, ?_, ?_⟩
      · intro i
        refine Fin.cases (by simp; omega) (fun j => ?_) i
        simpa using (show good c from hc) j
      · rw [step3]; simp [he]; omega

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  convert bij3 n using 2
  · simp [val3, add_mul, Finset.sum_add_distrib]
  · ext c
    simp only [Set.mem_setOf_eq, good, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h i <;> specialize h i <;> omega
