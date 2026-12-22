import OMAStatements.S_mo_135439

open OMA.S_mo_135439
open scoped BigOperators

namespace OMA.P_mo_135439

def u : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def v : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def mn (P : Amb 4) (i j k l : Fin 4) : ℝ :=
  P i k * P j l - P i l * P j k

def W (P : Amb 4) : Amb 6 := fun a b => mn P (u a) (v a) (u b) (v b)

def sq (P : Amb 4) (i j : Fin 4) : ℝ := ∑ t, P i t * P t j

lemma sq_eq (P : Amb 4) (h : P ∈ Grass 2 4) (i j : Fin 4) :
    sq P i j = P i j := by
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h.2.1
  simpa [sq, Matrix.mul_apply] using hh

lemma tr_eq (P : Amb 4) (h : P ∈ Grass 2 4) :
    ∑ i, P i i = 2 := by
  simpa [Matrix.trace, Matrix.diag] using h.2.2

lemma mul_mn (P : Amb 4) (i j k l : Fin 4) :
    (∑ a : Fin 6, mn P i j (u a) (v a) * mn P (u a) (v a) k l) =
      sq P i k * sq P j l - sq P i l * sq P j k := by
  simp [Fin.sum_univ_succ, u, v, mn, sq]
  ring

lemma trace_mn (P : Amb 4) :
    2 * (∑ a : Fin 6, W P a a) =
      (∑ i : Fin 4, P i i)^2 - ∑ i : Fin 4, sq P i i := by
  simp [Fin.sum_univ_succ, W, u, v, mn, sq]
  ring

lemma W_mem (P : Amb 4) (h : P ∈ Grass 2 4) : W P ∈ Grass 1 6 := by
  refine ⟨?_, ?_, ?_⟩
  · have hs (i j : Fin 4) : P j i = P i j :=
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h.1
    ext a b
    change mn P (u b) (v b) (u a) (v a) = mn P (u a) (v a) (u b) (v b)
    unfold mn
    rw [hs (u a) (u b), hs (v a) (v b), hs (v a) (u b), hs (u a) (v b)]
    ring
  · ext a b
    change (∑ t : Fin 6, W P a t * W P t b) = W P a b
    unfold W
    rw [mul_mn]
    simp only [sq_eq P h, mn]
  · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Nat.cast_one]
    have hh := trace_mn P
    simp only [sq_eq P h, tr_eq P h] at hh
    linarith

lemma reconstruct (P : Amb 4) (h : P ∈ Grass 2 4) (i k : Fin 4) :
    (∑ j : Fin 4, mn P i j k j) = P i k := by
  simp only [mn, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [tr_eq P h]
  have hh := sq_eq P h i k
  unfold sq at hh
  rw [hh]
  ring

lemma pairs (i j : Fin 4) (h : i ≠ j) :
    ∃ a : Fin 6, (u a = i ∧ v a = j) ∨ (u a = j ∧ v a = i) := by
  have hh : ∀ i j : Fin 4, i ≠ j →
      ∃ a : Fin 6, (u a = i ∧ v a = j) ∨ (u a = j ∧ v a = i) := by decide
  exact hh i j h

lemma neg_row (P : Amb 4) (i j k l : Fin 4) :
    mn P j i k l = -mn P i j k l := by unfold mn; ring
lemma neg_col (P : Amb 4) (i j k l : Fin 4) :
    mn P i j l k = -mn P i j k l := by unfold mn; ring

lemma bound (P Q : Amb 4) (i j k l : Fin 4) :
    ‖mn P i j k l - mn Q i j k l‖ ≤ ‖W P - W Q‖ := by
  by_cases hij : i = j
  · subst j
    simp [mn, mul_comm, norm_nonneg]
  by_cases hkl : k = l
  · subst l
    simp [mn, norm_nonneg]
  obtain ⟨a, ha | ha⟩ := pairs i j hij <;>
    obtain ⟨b, hb | hb⟩ := pairs k l hkl
  all_goals
    have H := (norm_le_pi_norm ((W P - W Q) a) b).trans (norm_le_pi_norm (W P - W Q) a)
    change ‖W P a b - W Q a b‖ ≤ ‖W P - W Q‖ at H
    simp only [W, ha.1, ha.2, hb.1, hb.2] at H
    have hn (x y : ℝ) : ‖-x - -y‖ = ‖x - y‖ := by
      rw [show -x - -y = -(x - y) by ring, norm_neg]
    first
    | exact H
    | simpa only [neg_col P i j k l, neg_col Q i j k l, hn] using H
    | simpa only [neg_row P i j k l, neg_row Q i j k l, hn] using H
    | simpa only [neg_row P i j l k, neg_row Q i j l k,
          neg_col P i j k l, neg_col Q i j k l, neg_neg] using H

lemma lower (P Q : Amb 4) (hp : P ∈ Grass 2 4) (hq : Q ∈ Grass 2 4) :
    ‖P - Q‖ ≤ 4 * ‖W P - W Q‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro k
  change ‖P i k - Q i k‖ ≤ _
  rw [← reconstruct P hp i k, ← reconstruct Q hq i k, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin 4, ‖mn P i j k j - mn Q i j k j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, ‖W P - W Q‖ := Finset.sum_le_sum fun j _ => bound P Q i j k j
    _ = _ := by simp

end OMA.P_mo_135439

open OMA.P_mo_135439

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135439.main) := by
  intro h
  have he : SmoothEmbeds 2 4 0 0 1 6 := by
    refine ⟨fun x => W x.1, ?_, ?_, 1 / 4, by norm_num, ?_⟩
    · intro m
      apply contDiff_pi.2
      intro a
      apply contDiff_pi.2
      intro b
      unfold W mn
      fun_prop
    · intro x hx
      exact W_mem x.1 hx.1
    · intro x hx y hy
      have hb := lower x.1 y.1 hx.1 hy.1
      have hz : x.2 - y.2 = 0 := by ext i; exact Fin.elim0 i
      have hh : ‖x - y‖ ≤ 4 * ‖W x.1 - W y.1‖ := by
        apply norm_prod_le_iff.2
        refine ⟨hb, ?_⟩
        change ‖x.2 - y.2‖ ≤ _
        rw [hz, norm_zero]
        positivity
      linarith
  have hf := h 2 4 0 0 1 6 (by decide) (by decide) (by decide) (by decide) he
  rcases hf with hf | ⟨m, hf, _⟩
  · have := hf.1
    norm_num [IsRP] at this
  · rcases hf with hf | hf
    · have := hf.1
      norm_num [IsRP] at this
    · have := hf.1
      unfold IsRP at this
      omega
