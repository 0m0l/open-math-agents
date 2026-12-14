import OMAStatements.S_mo_258456
import Mathlib

open OMA.S_mo_258456

namespace MO258456

open Finset

lemma card_eq {n d : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (univ.filter (fun f : Fin n → Fin d => f i = f j)).card = d ^ (n - 1) := by
  classical
  rw [← Fintype.card_subtype]
  let e : {f : Fin n → Fin d // f i = f j} ≃ ({x : Fin n // x ≠ j} → Fin d) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g => ⟨fun x => if h : x = j then g ⟨i, hij⟩ else g ⟨x, h⟩, by simp [hij]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        by_cases h : x = j
        · subst h; simp [f.2]
        · simp [h]
      right_inv := fun g => by
        funext x
        simp [x.2] }
  have hc : Fintype.card {x : Fin n // x ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Fintype.card_congr e, Fintype.card_fun, hc, Fintype.card_fin]

lemma sum_shared {n d : ℕ} :
    ∑ f : Fin n → Fin d, orderedShared f = (n * n - n) * d ^ (n - 1) := by
  classical
  have h1 : ∀ f : Fin n → Fin d, orderedShared f =
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), if f p.1 = f p.2 then 1 else 0 := by
    intro f
    rw [orderedShared, ← Finset.filter_filter, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
      (∑ f : Fin n → Fin d, if f p.1 = f p.2 then 1 else 0) = d ^ (n - 1) := by
    intro p hp
    rw [← Finset.card_filter]
    exact card_eq p.1 p.2 (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  congr 1
  have : univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) = (univ : Finset (Fin n)).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]

lemma shared_lower {n d : ℕ} (f : Fin n → Fin d) : n * n ≤ d * (orderedShared f + n) := by
  classical
  set m : Fin d → ℕ := fun c => (univ.filter (fun i => f i = c)).card with hm
  have hA : (univ.filter (fun p : Fin n × Fin n => f p.1 = f p.2)).card = orderedShared f + n := by
    have hsplit : univ.filter (fun p : Fin n × Fin n => f p.1 = f p.2) =
        univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2) ∪
          univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
      ext p; by_cases h : p.1 = p.2 <;> simp [h]
    have hdisj : Disjoint (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2))
        (univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.1 h2
    have hdiag : (univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      have : univ.filter (fun p : Fin n × Fin n => p.1 = p.2) = (univ : Finset (Fin n)).diag := by
        ext p; simp [Finset.mem_diag]
      rw [this, Finset.diag_card, Finset.card_univ, Fintype.card_fin]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hdiag]
    rfl
  have hB : (univ.filter (fun p : Fin n × Fin n => f p.1 = f p.2)).card = ∑ c, m c * m c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => f p.1) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have : (univ.filter (fun p : Fin n × Fin n => f p.1 = f p.2)).filter (fun p => f p.1 = c) =
        (univ.filter (fun i => f i = c)) ×ˢ (univ.filter (fun i => f i = c)) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
    rw [this, Finset.card_product]
  have hsum : ∑ c, m c = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), Finset.card_univ, Fintype.card_fin]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := m)
  rw [hsum, Finset.card_univ, Fintype.card_fin] at hcs
  rw [← hA, hB]
  simpa [sq] using hcs

theorem solve : ∀ d k n : ℕ, 0 < d → 0 < k →
    ((n : ℝ) ≤ Real.sqrt (k * d) →
      ((Finset.univ.filter (fun f : Fin n → Fin d => 2 * k ≤ orderedShared f)).card : ℝ) /
        (d : ℝ) ^ n < 1 / 2) ∧
    (Real.sqrt (2 * k * d) + d ≤ n → ∀ f : Fin n → Fin d, 2 * k ≤ orderedShared f) := by
  intro d k n hd hk
  constructor
  · intro hn
    have := Real.sq_sqrt (show (0 : ℝ) ≤ k * d by positivity)
    have h : n * n ≤ k * d := by exact_mod_cast (show (n : ℝ) * n ≤ k * d by nlinarith)
    set S := univ.filter (fun f : Fin n → Fin d => 2 * k ≤ orderedShared f)
    have hm : S.card * (2 * k) ≤ (n * n - n) * d ^ (n - 1) := by
      rw [← sum_shared, ← smul_eq_mul]
      exact (card_nsmul_le_sum S _ _ fun f hf => (mem_filter.mp hf).2).trans
        (sum_le_sum_of_subset (subset_univ _))
    have : 2 * S.card < d ^ n := by
      rcases n with _ | n
      · simp [hk.ne'] at hm; simp [hm]
      · have := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.sub_lt (by positivity) n.succ_pos) h)
          (pow_pos hd n)
        simp only [Nat.add_sub_cancel, pow_succ] at hm this ⊢
        nlinarith
    rw [div_lt_iff₀ (by positivity)]
    have : (2 * S.card : ℝ) < d ^ n := by exact_mod_cast this
    linarith
  · intro hn f
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * k * d by positivity)
    have h : (n : ℝ) * n ≤ d * (orderedShared f + n) := by exact_mod_cast shared_lower f
    have : (2 * k : ℝ) ≤ orderedShared f := by
      nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) (show √(2 * k * d) ≤ n - d by linarith),
        mul_nonneg (show (0 : ℝ) ≤ d by positivity) (show (0 : ℝ) ≤ n - d by linarith [Real.sqrt_nonneg (2 * k * d)]),
        (show (0 : ℝ) < d by positivity)]
    exact_mod_cast this

end MO258456

theorem OMA.solution : type_of% @OMA.S_mo_258456.main := MO258456.solve
