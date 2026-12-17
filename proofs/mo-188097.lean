import OMAStatements.S_mo_188097
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8E

lemma two_ne (α β : ℝ) (h : α ≠ β) : (2 : ℝ) ^ α ≠ (2 : ℝ) ^ β := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h).ne
  · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h).ne'

lemma base (α β A B : ℝ) (h : α ≠ β) (hf : ∀ t : ℝ, 0 < t → t ^ α * A + t ^ β * B = 0) :
    A = 0 ∧ B = 0 := by
  have h1 := hf 1 one_pos
  have h2 := hf 2 two_pos
  simp only [Real.one_rpow, one_mul] at h1
  have hB : B = -A := by linarith
  rw [hB] at h2
  have : ((2 : ℝ) ^ α - 2 ^ β) * A = 0 := by linarith
  have hA : A = 0 := by
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (sub_eq_zero.mp h3) (two_ne α β h)
    · exact h3
  exact ⟨hA, by rw [hB, hA, neg_zero]⟩

lemma linind : ∀ (g : ℕ) (α β : Fin g → ℝ), (∀ j, α j ≠ β j) →
    ∀ c : (Fin g → Bool) → ℝ,
      (∀ y : Fin g → ℝ, (∀ i, 0 < y i) →
        ∑ b : Fin g → Bool, c b * ∏ j : Fin g, y j ^ (if b j then α j else β j) = 0) →
      ∀ b, c b = 0 := by
  intro g
  induction g with
  | zero =>
    intro α β _ c hc b
    have := hc (fun i => i.elim0) (fun i => i.elim0)
    simp only [Finset.univ_unique, Fin.prod_univ_zero, mul_one, Finset.sum_singleton] at this
    rw [Subsingleton.elim b default]; convert this
  | succ n ih =>
    intro α β hαβ c hc
    have key : ∀ y' : Fin n → ℝ, (∀ i, 0 < y' i) → ∀ t : ℝ, 0 < t →
        t ^ α 0 * (∑ b' : Fin n → Bool, c (Fin.cons true b') *
          ∏ j : Fin n, y' j ^ (if b' j then α j.succ else β j.succ)) +
        t ^ β 0 * (∑ b' : Fin n → Bool, c (Fin.cons false b') *
          ∏ j : Fin n, y' j ^ (if b' j then α j.succ else β j.succ)) = 0 := by
      intro y' hy' t ht
      have h := hc (Fin.cons t y') (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ht
        · simpa using hy' j)
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool] at h
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, if_true, Bool.false_eq_true, if_false] at h
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← h]
      congr 1 <;> refine Finset.sum_congr rfl (fun b' _ => ?_) <;> ring
    have hT : ∀ b', c (Fin.cons true b') = 0 := by
      refine ih (fun j => α j.succ) (fun j => β j.succ) (fun j => hαβ j.succ) _ ?_
      intro y' hy'
      exact (base _ _ _ _ (hαβ 0) (key y' hy')).1
    have hF : ∀ b', c (Fin.cons false b') = 0 := by
      refine ih (fun j => α j.succ) (fun j => β j.succ) (fun j => hαβ j.succ) _ ?_
      intro y' hy'
      exact (base _ _ _ _ (hαβ 0) (key y' hy')).2
    intro b
    rw [← Fin.cons_self_tail b]
    cases b 0
    · exact hF _
    · exact hT _

lemma upd_prod {g : ℕ} (f : Fin g → ℝ → ℝ) (y : Fin g → ℝ) (j : Fin g) (u : ℝ) :
    ∏ i : Fin g, f i (Function.update y j u i) =
      f j u * ∏ i ∈ Finset.univ.erase j, f i (y i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma second_deriv (C e y0 : ℝ) (hy : 0 < y0) :
    deriv (fun t => deriv (fun u => u ^ e * C) t) y0 = e * (e - 1) * y0 ^ (e - 2) * C := by
  have h1 : (fun t => deriv (fun u => u ^ e * C) t) =ᶠ[nhds y0]
      fun t => e * t ^ (e - 1) * C := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).mul_const C).deriv
  rw [h1.deriv_eq]
  have h2 := (((Real.hasDerivAt_rpow_const (p := e - 1) (Or.inl hy.ne')).const_mul e).mul_const C)
  rw [h2.deriv]
  have : e - 1 - 1 = e - 2 := by ring
  rw [this]; ring

end OMA.X212w8E

open OMA.S_mo_188097 OMA.X212w8E in
theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g s w hs
  refine ⟨?_, ?_⟩
  · intro b j y hy
    set C := ∏ i ∈ Finset.univ.erase j, y i ^ eigenExp s w b i
    have hfun : (fun u => eigenFn s w b (Function.update y j u)) =
        fun u => u ^ eigenExp s w b j * C := by
      funext u
      exact upd_prod (fun i x => x ^ eigenExp s w b i) y j u
    have hy' : eigenFn s w b y = y j ^ eigenExp s w b j * C := by
      have := upd_prod (fun i x => x ^ eigenExp s w b i) y j (y j)
      simp only [Function.update_eq_self] at this
      exact this
    rw [hfun, second_deriv C _ _ (hy j), hy']
    have hyj := hy j
    have hpow : y j ^ eigenExp s w b j = y j ^ (2 : ℝ) * y j ^ (eigenExp s w b j - 2) := by
      rw [← Real.rpow_add hyj]; ring_nf
    rw [hpow, Real.rpow_two]
    unfold eigenExp
    split_ifs <;> ring
  · intro c hc
    exact linind g (fun j => s j - (w j : ℝ) / 2) (fun j => 1 - (s j - (w j : ℝ) / 2))
      (fun j h => hs j (by linarith)) c hc
