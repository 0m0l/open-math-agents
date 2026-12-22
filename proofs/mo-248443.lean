import OMAStatements.S_mo_248443

open OMA.S_mo_248443

namespace OMA.P_mo_248443

def sw {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm ℕ :=
  Equiv.swap i.val (i.val + 1)

set_option maxHeartbeats 4000000 in
def perm (n : ℕ) : Braid n →* Equiv.Perm ℕ :=
  PresentedGroup.toGroup (rels := rels n) (f := @sw n) (by
    intro w hw
    rcases hw with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, sw]
      rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap i.val (i.val + 1)) j.val (j.val + 1)]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega : j.val ≠ i.val) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega : j.val + 1 ≠ i.val) (by omega)]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, sw]
      rw [← h]
      have e : i.val + 1 ≠ i.val := by omega
      have f : i.val + 2 ≠ i.val := by omega
      have g : i.val + 2 ≠ i.val + 1 := by omega
      calc
        _ = Equiv.swap (i.val + 1) i.val * Equiv.swap (i.val + 2) (i.val + 1) *
              Equiv.swap (i.val + 1) i.val := by
                rw [Equiv.swap_comm (i.val + 1) i.val,
                  Equiv.swap_comm (i.val + 2) (i.val + 1)]
        _ = Equiv.swap i.val (i.val + 2) := Equiv.swap_mul_swap_mul_swap g f
        _ = _ := by
          rw [Equiv.swap_mul_swap_mul_swap e.symm f.symm, Equiv.swap_comm])

@[simp] lemma perm_gen {n : ℕ} (i : Fin (n - 1)) :
    perm n (gen i) = sw i := PresentedGroup.toGroup.of _

lemma fix_closure {n : ℕ} {s : Set (Braid n)} {x : ℕ}
    (h : ∀ g ∈ s, perm n g x = x) (g : Braid n) (hg : g ∈ Subgroup.closure s) :
    perm n g x = x := by
  induction hg using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => simp
  | mul a b ha hb ia ib => rw [map_mul, Equiv.Perm.mul_apply, ib, ia]
  | inv a ha ia =>
    rw [map_inv, Equiv.Perm.inv_def]
    exact (congrArg (perm n a).symm ia.symm).trans ((perm n a).symm_apply_apply x)

lemma left_fix {n r x : ℕ} (a : leftTwists n r) (h : r ≤ x) :
    perm n a.val x = x := by
  apply fix_closure _ _ a.property
  rintro _ ⟨i, hi, rfl⟩
  rw [perm_gen, sw, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma right_fix {n : ℕ} (c : rightTwists n) : perm n c.val 0 = 0 := by
  apply fix_closure _ _ c.property
  rintro _ ⟨i, hi, rfl⟩
  rw [perm_gen, sw]
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

lemma sweep_perm (n j : ℕ) (hj : j < n) : perm n (sweep n j) 0 = j := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    have h : j < n - 1 := by omega
    rw [sweep, dif_pos h, map_mul, Equiv.Perm.mul_apply, ih (by omega), perm_gen]
    exact Equiv.swap_apply_left _ _

lemma sweep_left (n r j : ℕ) (hj : j < r) : sweep n j ∈ leftTwists n r := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    rw [sweep]
    split
    · apply Subgroup.mul_mem
      · apply Subgroup.subset_closure
        exact ⟨_, by omega, rfl⟩
      · exact ih (by omega)
    · exact ih (by omega)

lemma sweep_word (n j : ℕ) (hj : j < n) :
    ∃ w : List (Fin (n - 1) × Bool), (w.map letter).prod = sweep n j ∧ w.length = j := by
  induction j with
  | zero => exact ⟨[], by simp [sweep], rfl⟩
  | succ j ih =>
    have h : j < n - 1 := by omega
    obtain ⟨w, hw, hl⟩ := ih (by omega)
    refine ⟨(⟨j,h⟩, true) :: w, ?_, by simp [hl]⟩
    simp [letter, hw, sweep, h]

lemma letter_bound {n : ℕ} (i : Fin (n - 1) × Bool) (x : ℕ) :
    perm n (letter i) x ≤ x + 1 := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [letter, perm_gen, sw, Equiv.swap_inv, Equiv.swap_apply_def] <;>
    split_ifs <;> omega

lemma word_bound {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    perm n (w.map letter).prod 0 ≤ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, List.length_cons]
    have h := letter_bound i (perm n (w.map letter).prod 0)
    omega

lemma summation (r n : ℕ) (hr : r ≤ n) :
    (∑ j ∈ Finset.range n, ((if j < r then 0 else j : ℕ) : ℚ)) =
      ((n : ℚ) - r) * ((n : ℚ) + r - 1) / 2 := by
  induction n, hr using Nat.le_induction with
  | base =>
    have h : (∑ j ∈ Finset.range r, ((if j < r then 0 else j : ℕ) : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [Finset.mem_range.mp hj]
    rw [h]
    ring
  | succ n hn ih =>
    rw [Finset.sum_range_succ, if_neg (not_lt.mpr hn), ih, Nat.cast_succ]
    ring

end OMA.P_mo_248443

open OMA.P_mo_248443

theorem OMA.solution : type_of% @OMA.S_mo_248443.main := by
  intro n r hr hn b hb
  have hl : ∀ j : Fin n, IsLeast (shortestLengths n r (b j)) (if j.val < r then 0 else j.val) := by
    intro j
    obtain ⟨a,c,hbc⟩ := hb j
    by_cases hj : j.val < r
    · rw [if_pos hj]
      constructor
      · let t : leftTwists n r := ⟨sweep n j.val, sweep_left n r j.val hj⟩
        refine ⟨(a*t)⁻¹, c⁻¹, [], ?_, rfl⟩
        simp [hbc, t, mul_assoc]
      · intro l _
        exact Nat.zero_le l
    · rw [if_neg hj]
      constructor
      · obtain ⟨w,hw,hlen⟩ := sweep_word n j.val j.isLt
        refine ⟨a⁻¹,c⁻¹,w,?_,hlen⟩
        simp [hw,hbc,mul_assoc]
      · rintro l ⟨a',c',w,hw,rfl⟩
        have h := congrArg (fun g : Braid n => perm n g 0) hw
        simp only [hbc, map_mul, Equiv.Perm.mul_apply, right_fix,
          sweep_perm n j.val j.isLt, left_fix a (not_lt.mp hj),
          left_fix a' (not_lt.mp hj)] at h
        rw [← h]
        exact word_bound w
  refine ⟨hl, ?_⟩
  simp_rw [(hl _).csInf_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((if j < r then 0 else j : ℕ) : ℚ)), summation r n (by omega)]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
