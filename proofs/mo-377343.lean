import OMAStatements.S_mo_377343
import Mathlib

private lemma tight {n : ℕ} {f g : Fin n → ℚ} (hle : ∀ i, f i ≤ g i)
    (he : ∑ i, f i = ∑ i, g i) (i : Fin n) : f i = g i := by
  by_contra hn
  have h := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hn⟩
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hs
  have top : r = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i →
      (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0) := by
    intro hr
    rw [Finset.sum_filter] at hr
    have h := tight (f := fun i => c i * x i) (g := fun i => if 0 < c i then c i else 0)
      (by intro i; rcases hx i with e | e <;> rw [e] <;> split <;> simp_all <;> linarith) (hs.trans hr)
    constructor <;> intro i hi <;> specialize h i <;> rcases hx i with e | e <;> simp_all [hi.not_gt] <;> linarith
  have bot : r = ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i →
      (∀ i, c i < 0 → x i = 1) ∧ (∀ i, 0 < c i → x i = 0) := by
    intro hr
    rw [Finset.sum_filter] at hr
    have h := tight (g := fun i => c i * x i) (f := fun i => if c i < 0 then c i else 0)
      (by intro i; rcases hx i with e | e <;> rw [e] <;> split <;> simp_all <;> linarith) (hs.trans hr).symm
    constructor <;> intro i hi <;> specialize h i <;> rcases hx i with e | e <;> simp_all [hi.not_gt] <;> linarith
  refine ⟨top, bot, ?_, ?_⟩
  · intro hr hc
    exact (bot (by simp [hr, fun i => not_lt.mpr (hc i)])).2
  · intro hr hc
    exact (top (by simp [hr, fun i => not_lt.mpr (hc i)])).2
