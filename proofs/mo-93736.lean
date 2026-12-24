import OMAStatements.S_mo_93736
import Mathlib

namespace OMA_H_S
open OMA.S_mo_93736

lemma dot_add_left (u v w : Fin 7 → ℤ) : picDot (u + v) w = picDot u w + picDot v w := by
  simp [picDot, Fin.sum_univ_six]; ring
lemma dot_smul_left (c : ℤ) (u w : Fin 7 → ℤ) : picDot (c • u) w = c * picDot u w := by
  simp [picDot, Fin.sum_univ_six]; ring
lemma dot_comm (u w : Fin 7 → ℤ) : picDot u w = picDot w u := by
  simp [picDot, Fin.sum_univ_six]; ring
lemma dot_add_right (u v w : Fin 7 → ℤ) : picDot w (u + v) = picDot w u + picDot w v := by
  rw [dot_comm, dot_add_left, dot_comm u, dot_comm v]
lemma dot_smul_right (c : ℤ) (u w : Fin 7 → ℤ) : picDot w (c • u) = c * picDot w u := by
  rw [dot_comm, dot_smul_left, dot_comm u]
lemma dot_sub_left (u v w : Fin 7 → ℤ) : picDot (u - v) w = picDot u w - picDot v w := by
  simp [picDot, Fin.sum_univ_six]; ring
lemma dot_sub_right (u v w : Fin 7 → ℤ) : picDot w (u - v) = picDot w u - picDot w v := by
  rw [dot_comm, dot_sub_left, dot_comm u, dot_comm v]

lemma kk : picDot antiK antiK = 3 := by decide +kernel

lemma box (v : Fin 7 → ℤ) (S : Finset ℤ) (h : ∀ i : Fin 6, v i.succ ∈ S) :
    ∃ x ∈ Fintype.piFinset (fun _ : Fin 6 => S), v = Fin.cons (v 0) x :=
  ⟨Fin.tail v, Fintype.mem_piFinset.2 h, (Fin.cons_self_tail v).symm⟩

lemma l0 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({0,1} : Finset ℤ)),
    picDot (Fin.cons 0 x) (Fin.cons 0 x) = -1 → picDot antiK (Fin.cons 0 x) = 1 → (Fin.cons 0 x : Fin 7 → ℤ) ∈ lines27 := by
  decide +kernel
lemma l1 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({-1,0} : Finset ℤ)),
    picDot (Fin.cons 1 x) (Fin.cons 1 x) = -1 → picDot antiK (Fin.cons 1 x) = 1 → (Fin.cons 1 x : Fin 7 → ℤ) ∈ lines27 := by
  decide +kernel
lemma l2 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({-1,0} : Finset ℤ)),
    picDot (Fin.cons 2 x) (Fin.cons 2 x) = -1 → picDot antiK (Fin.cons 2 x) = 1 → (Fin.cons 2 x : Fin 7 → ℤ) ∈ lines27 := by
  decide +kernel

lemma r0 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({-1,0,1} : Finset ℤ)),
    picDot (Fin.cons 0 x) (Fin.cons 0 x) = -2 → picDot antiK (Fin.cons 0 x) = 0 → (Fin.cons 0 x : Fin 7 → ℤ) ∈ rootsE6 := by
  decide +kernel
lemma r1 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({-1,0} : Finset ℤ)),
    picDot (Fin.cons 1 x) (Fin.cons 1 x) = -2 → picDot antiK (Fin.cons 1 x) = 0 → (Fin.cons 1 x : Fin 7 → ℤ) ∈ rootsE6 := by
  decide +kernel
lemma rm1 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({0,1} : Finset ℤ)),
    picDot (Fin.cons (-1) x) (Fin.cons (-1) x) = -2 → picDot antiK (Fin.cons (-1) x) = 0 → (Fin.cons (-1) x : Fin 7 → ℤ) ∈ rootsE6 := by
  decide +kernel
lemma r2 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({-1} : Finset ℤ)),
    picDot (Fin.cons 2 x) (Fin.cons 2 x) = -2 → picDot antiK (Fin.cons 2 x) = 0 → (Fin.cons 2 x : Fin 7 → ℤ) ∈ rootsE6 := by
  decide +kernel
lemma rm2 : ∀ x ∈ Fintype.piFinset (fun _ : Fin 6 => ({1} : Finset ℤ)),
    picDot (Fin.cons (-2) x) (Fin.cons (-2) x) = -2 → picDot antiK (Fin.cons (-2) x) = 0 → (Fin.cons (-2) x : Fin 7 → ℤ) ∈ rootsE6 := by
  decide +kernel

lemma sq_sum (v : Fin 7 → ℤ) : (∑ i : Fin 6, v i.succ)^2 ≤ 6 * ∑ i : Fin 6, v i.succ ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 6 => v i.succ)

lemma eqs (v : Fin 7 → ℤ) : picDot v v = v 0 ^ 2 - ∑ i : Fin 6, v i.succ ^ 2 ∧
    picDot antiK v = 3 * v 0 + ∑ i : Fin 6, v i.succ := by
  constructor
  · simp [picDot, sq]
  · simp [picDot, antiK, Fin.sum_univ_six]; ring

lemma zero_each (f : Fin 6 → ℤ) (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i = 0) (i : Fin 6) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).1 h i (Finset.mem_univ _)

lemma consec (t : ℤ) : 0 ≤ t * (t + 1) := by
  rcases le_or_gt 0 t with h | h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma two (t : ℤ) (h : t * (t+1) = 0) : t = -1 ∨ t = 0 := by
  rcases mul_eq_zero.1 h with h | h <;> omega

lemma lines_char (v : Fin 7 → ℤ) (h1 : picDot v v = -1) (h2 : picDot antiK v = 1) : v ∈ lines27 := by
  have h1' := h1
  have h2' := h2
  rw [(eqs v).1] at h1
  rw [(eqs v).2] at h2
  have cs := sq_sum v
  have hs : ∑ i : Fin 6, v i.succ = 1 - 3 * v 0 := by omega
  have hq : ∑ i : Fin 6, v i.succ ^ 2 = v 0 ^ 2 + 1 := by omega
  rw [hs, hq] at cs
  have a1 : 0 ≤ v 0 := by nlinarith
  have a2 : v 0 ≤ 2 := by nlinarith
  have h3 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
  rcases h3 with h | h | h <;> rw [h] at hs hq
  · have z : ∑ i : Fin 6, (-v i.succ) * (-v i.succ + 1) = 0 := by
      have : ∀ i : Fin 6, (-v i.succ) * (-v i.succ + 1) = v i.succ ^ 2 - v i.succ := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, hs, hq]; norm_num
    obtain ⟨x, hx, e⟩ := box v {0,1} (fun i => by
      have := two _ (zero_each _ (fun i => consec _) z i)
      simp; omega)
    rw [h] at e; rw [e] at h1' h2' ⊢; exact l0 x hx h1' h2'
  all_goals
    have z : ∑ i : Fin 6, v i.succ * (v i.succ + 1) = 0 := by
      have : ∀ i : Fin 6, v i.succ * (v i.succ + 1) = v i.succ ^ 2 + v i.succ := fun i => by ring
      simp only [this, Finset.sum_add_distrib, hs, hq]; norm_num
    obtain ⟨x, hx, e⟩ := box v {-1,0} (fun i => by
      have := two _ (zero_each _ (fun i => consec _) z i)
      simpa using this)
    rw [h] at e; rw [e] at h1' h2' ⊢
  · exact l1 x hx h1' h2'
  · exact l2 x hx h1' h2'

lemma roots_char (v : Fin 7 → ℤ) (h1 : picDot v v = -2) (h2 : picDot antiK v = 0) : v ∈ rootsE6 := by
  have h1' := h1
  have h2' := h2
  rw [(eqs v).1] at h1
  rw [(eqs v).2] at h2
  have cs := sq_sum v
  have hs : ∑ i : Fin 6, v i.succ = - 3 * v 0 := by omega
  have hq : ∑ i : Fin 6, v i.succ ^ 2 = v 0 ^ 2 + 2 := by omega
  rw [hs, hq] at cs
  have a1 : -2 ≤ v 0 := by nlinarith
  have a2 : v 0 ≤ 2 := by nlinarith
  have h3 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 ∨ v 0 = -1 ∨ v 0 = -2 := by omega
  rcases h3 with h | h | h | h | h <;> rw [h] at hs hq
  · obtain ⟨x, hx, e⟩ := box v {-1,0,1} (fun i => by
      have : v i.succ ^ 2 ≤ 2 := by
        have := Finset.single_le_sum (f := fun i : Fin 6 => v i.succ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hq] at this; simpa using this
      have b1 : -1 ≤ v i.succ := by nlinarith
      have b2 : v i.succ ≤ 1 := by nlinarith
      simp; omega)
    rw [h] at e; rw [e] at h1' h2' ⊢; exact r0 x hx h1' h2'
  · have z : ∑ i : Fin 6, v i.succ * (v i.succ + 1) = 0 := by
      have : ∀ i : Fin 6, v i.succ * (v i.succ + 1) = v i.succ ^ 2 + v i.succ := fun i => by ring
      simp only [this, Finset.sum_add_distrib, hs, hq]; norm_num
    obtain ⟨x, hx, e⟩ := box v {-1,0} (fun i => by
      have := two _ (zero_each _ (fun i => consec _) z i)
      simpa using this)
    rw [h] at e; rw [e] at h1' h2' ⊢; exact r1 x hx h1' h2'
  · have z : ∑ i : Fin 6, (v i.succ + 1)^2 = 0 := by
      have : ∀ i : Fin 6, (v i.succ + 1)^2 = v i.succ ^ 2 + 2 * v i.succ + 1 := fun i => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hq]; norm_num
    obtain ⟨x, hx, e⟩ := box v {-1} (fun i => by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (zero_each _ (fun i => sq_nonneg _) z i)
      simp; omega)
    rw [h] at e; rw [e] at h1' h2' ⊢; exact r2 x hx h1' h2'
  · have z : ∑ i : Fin 6, (-v i.succ) * (-v i.succ + 1) = 0 := by
      have : ∀ i : Fin 6, (-v i.succ) * (-v i.succ + 1) = v i.succ ^ 2 - v i.succ := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, hs, hq]; norm_num
    obtain ⟨x, hx, e⟩ := box v {0,1} (fun i => by
      have := two _ (zero_each _ (fun i => consec _) z i)
      simp; omega)
    rw [h] at e; rw [e] at h1' h2' ⊢; exact rm1 x hx h1' h2'
  · have z : ∑ i : Fin 6, (v i.succ - 1)^2 = 0 := by
      have : ∀ i : Fin 6, (v i.succ - 1)^2 = v i.succ ^ 2 - 2 * v i.succ + 1 := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hq]; norm_num
    obtain ⟨x, hx, e⟩ := box v {1} (fun i => by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (zero_each _ (fun i => sq_nonneg _) z i)
      simp; omega)
    rw [h] at e; rw [e] at h1' h2' ⊢; exact rm2 x hx h1' h2'

lemma lines_fwd : ∀ v ∈ lines27, picDot v v = -1 ∧ picDot antiK v = 1 := by decide +kernel
lemma roots_fwd : ∀ v ∈ rootsE6, picDot v v = -2 ∧ picDot antiK v = 0 := by decide +kernel

end OMA_H_S

open OMA.S_mo_93736 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_93736.main := by
  refine ⟨?_, kk, by decide +kernel, fun v => ⟨lines_fwd v, fun h => lines_char v h.1 h.2⟩, by decide +kernel, ?_, by decide +kernel, by decide +kernel, fun v => ⟨roots_fwd v, fun h => roots_char v h.1 h.2⟩, ?_, by decide +kernel⟩
  · refine ⟨rfl, rfl, rfl, fun n _ => ?_⟩
    show 3 * (n - 2) ≥ 6 ↔ 4 ≤ n
    omega
  · intro u hu v hv _ huv w
    obtain ⟨u1, u2⟩ := lines_fwd u hu
    obtain ⟨v1, v2⟩ := lines_fwd v hv
    have hw : w = antiK - u - v := rfl
    have vu : picDot v u = 1 := by rw [dot_comm]; exact huv
    have uk : picDot u antiK = 1 := by rw [dot_comm]; exact u2
    have vk : picDot v antiK = 1 := by rw [dot_comm]; exact v2
    have ww : picDot w w = -1 := by
      rw [hw]; simp only [dot_sub_left, dot_sub_right, kk, u1, u2, v1, v2, uk, vk, huv, vu]; norm_num
    have kw : picDot antiK w = 1 := by
      rw [hw]; simp only [dot_sub_right, kk, u2, v2]; norm_num
    have uw : picDot u w = 1 := by
      rw [hw]; simp only [dot_sub_right, uk, u1, huv]; norm_num
    have vw : picDot v w = 1 := by
      rw [hw]; simp only [dot_sub_right, vk, v1, vu]; norm_num
    refine ⟨lines_char w ww kw, ?_, ?_, uw, vw, ?_⟩
    · intro e; rw [e, u1] at uw; omega
    · intro e; rw [e, v1] at vw; omega
    · intro w' _ h
      funext k
      have := congrFun h k
      show w' k = antiK k - u k - v k
      omega
  · intro α hα u v
    obtain ⟨a1, a2⟩ := roots_fwd α hα
    have hr : ∀ x, reflE6 α x = x + picDot x α • α := fun x => by
      funext k; simp [reflE6]
    have iso : ∀ x y, picDot (reflE6 α x) (reflE6 α y) = picDot x y := by
      intro x y
      simp only [hr, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, a1, dot_comm α y]
      ring
    have fix : reflE6 α antiK = antiK := by
      rw [hr, a2, zero_smul, add_zero]
    refine ⟨?_, iso u v, fix, fun hu => ?_⟩
    · have : picDot (reflE6 α u) α = - picDot u α := by
        rw [hr u, dot_add_left, dot_smul_left, a1]; ring
      rw [hr (reflE6 α u), this, hr u, neg_smul, add_neg_cancel_right]
    · obtain ⟨u1, u2⟩ := lines_fwd u hu
      refine lines_char _ (by rw [iso]; exact u1) ?_
      have := iso antiK u
      rw [fix] at this
      rw [this]; exact u2
