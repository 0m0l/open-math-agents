import OMAStatements.S_mo_180147
import Mathlib.Tactic

open OMA.S_mo_180147

namespace OMA.P_mo_180147

lemma data (a b : ℤ × ℤ) (h : AxisEdge a b) :
    let v := latticePoint b - latticePoint a
    let L := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    0 < L ∧ v = L • heading a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  rcases h with h | h
  · change ax ≠ bx ∧ ay = by_ at h
    rcases h with ⟨hne, rfl⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hp : (0 : ℝ) < (bx : ℝ) - ax := sub_pos.mpr (by exact_mod_cast hl)
      simp [latticePoint, heading, hl, Real.sqrt_sq_eq_abs, abs_of_pos hp, hp]
    · have hp : (bx : ℝ) - ax < (0 : ℝ) := sub_neg.mpr (by exact_mod_cast hl)
      simp [latticePoint, heading, hl, not_lt_of_gt hl, Real.sqrt_sq_eq_abs,
        abs_of_neg hp, hp]
  · change ax = bx ∧ ay ≠ by_ at h
    rcases h with ⟨rfl, hne⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hp : (0 : ℝ) < (by_ : ℝ) - ay := sub_pos.mpr (by exact_mod_cast hl)
      simp [latticePoint, heading, hl, Real.sqrt_sq_eq_abs, abs_of_pos hp, hp]
    · have hp : (by_ : ℝ) - ay < (0 : ℝ) := sub_neg.mpr (by exact_mod_cast hl)
      simp [latticePoint, heading, hl, not_lt_of_gt hl, Real.sqrt_sq_eq_abs,
        abs_of_neg hp, hp]

lemma left_twice (u : ℝ × ℝ) : left (left u) = -u := by
  ext <;> simp [left]

lemma on_seg (A B u : ℝ × ℝ) (a r : ℝ)
    (ha : 0 < a) (hr : 0 ≤ r) (hra : r ≤ a) (h : B - A = a • u) :
    A + r • u ∈ segment ℝ A B := by
  rw [segment_eq_image']
  refine ⟨r / a, ⟨div_nonneg hr ha.le, (div_le_one ha).mpr hra⟩, ?_⟩
  change A + (r / a) • (B - A) = A + r • u
  rw [h, smul_smul, div_mul_cancel₀ _ ha.ne']

lemma next_lt (n : ℕ) (p : ℕ → ℤ × ℤ)
    (hax : ∀ i, i < n → AxisEdge (p i) (p (i + 1)))
    (ht : ∀ i, i + 1 < n →
      heading (p (i + 1)) (p (i + 2)) = left (heading (p i) (p (i + 1))))
    (hd : ∀ i j, i + 1 < j → j < n → Disjoint (edge p i) (edge p j))
    (i : ℕ) (hi : i + 3 < n)
    (hac : edgeLength p (i + 2) ≤ edgeLength p i) :
    edgeLength p (i + 3) < edgeLength p (i + 1) := by
  by_contra! hbd
  let A := latticePoint (p i)
  let B := latticePoint (p (i + 1))
  let C := latticePoint (p (i + 2))
  let D := latticePoint (p (i + 3))
  let E := latticePoint (p (i + 4))
  let a := edgeLength p i
  let b := edgeLength p (i + 1)
  let c := edgeLength p (i + 2)
  let d := edgeLength p (i + 3)
  let u := heading (p i) (p (i + 1))
  let v := heading (p (i + 1)) (p (i + 2))
  obtain ⟨ha, hAB⟩ : 0 < a ∧ B - A = a • u :=
    data _ _ (hax i (by omega))
  obtain ⟨hb, hBC⟩ : 0 < b ∧ C - B = b • v :=
    data _ _ (hax (i + 1) (by omega))
  obtain ⟨hc, hCD⟩ : 0 < c ∧ D - C = c • (-u) := by
    have H := data _ _ (hax (i + 2) (by omega))
    change 0 < c ∧ D - C = c • heading (p (i + 2)) (p (i + 3)) at H
    rw [ht (i + 1) (by omega), ht i (by omega), left_twice] at H
    exact H
  obtain ⟨hd', hDE⟩ : 0 < d ∧ E - D = d • (-v) := by
    have H := data _ _ (hax (i + 3) hi)
    change 0 < d ∧ E - D = d • heading (p (i + 3)) (p (i + 4)) at H
    rw [ht (i + 2) (by omega), ht (i + 1) (by omega), left_twice] at H
    exact H
  change c ≤ a at hac
  change b ≤ d at hbd
  let X := A + (a - c) • u
  have hx : X ∈ edge p i :=
    on_seg A B u a (a - c) ha (sub_nonneg.mpr hac) (by linarith) hAB
  have hx' : X ∈ edge p (i + 3) := by
    change X ∈ segment ℝ D E
    have heq : D + b • (-v) = X := by
      have h1 := sub_eq_iff_eq_add.mp hAB
      have h2 := sub_eq_iff_eq_add.mp hBC
      have h3 := sub_eq_iff_eq_add.mp hCD
      rw [h3, h2, h1]
      dsimp only [X]
      rw [sub_smul, smul_neg, smul_neg]
      abel
    rw [← heq]
    exact on_seg D E (-v) d b hd' hb.le hbd hDE
  exact (Set.disjoint_left.mp (hd i (i + 3) (by omega) hi)) hx hx'

end OMA.P_mo_180147

theorem OMA.solution : type_of% @OMA.S_mo_180147.main := by
  intro n p hax ht hd i j hij hj hle
  induction j, hij using Nat.le_induction with
  | base =>
    exact OMA.P_mo_180147.next_lt n p hax ht hd i (by omega) hle
  | succ k hk ih =>
    have H := ih (by omega)
    exact OMA.P_mo_180147.next_lt n p hax ht hd k (by omega) H.le
