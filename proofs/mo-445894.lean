import OMAStatements.S_mo_445894
import Mathlib
-- Credit: @pankajarm

namespace OMA.X274w2C
open OMA.S_mo_445894

variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem dpoly (F : Tower K A) (n : ℕ) (a : A) {m : ℕ} (b c : Fin m → A) :
    F.d (poly (F.u n) (F.v n) a b c) = poly (F.u n) (F.v n) (F.d a) (fun r => F.d (b r))
      (fun r => ((r.val : K) + 1) • b r - F.d (c r)) := by
  unfold poly
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_add, F.de, F.do']
  simp only [O, mul_add, mul_neg, sub_eq_add_neg]
  abel

theorem dcoeff (F : Tower K A) (n : ℕ) (q : ℤ) {m : ℕ} (b c : Fin m → A)
    (h : Coeff (F.T n) q b c) :
    Coeff (F.T n) (q + 1) (fun r => F.d (b r))
      (fun r => ((r.val : K) + 1) • b r - F.d (c r)) := by
  intro r
  obtain ⟨hb, hc⟩ := h r
  have e1 : q + 1 + 2 * ((r.val : ℤ) + 1) = q + 2 * ((r.val : ℤ) + 1) + 1 := by ring
  have e2 : q + 1 + 2 * (r.val : ℤ) + 1 = q + 2 * ((r.val : ℤ) + 1) := by ring
  have e3 : q + 1 + 2 * (r.val : ℤ) + 1 = q + 2 * (r.val : ℤ) + 1 + 1 := by ring
  refine ⟨?_, ?_⟩
  · rw [e1]; exact F.diff _ _ _ hb
  · refine Submodule.sub_mem _ ?_ ?_
    · rw [e2]; exact Submodule.smul_mem _ _ hb
    · rw [e3]; exact F.diff _ _ _ hc

theorem poly_sub (u v a a0 : A) {m : ℕ} (b c : Fin m → A) :
    poly u v a b c - a0 = poly u v (a - a0) b c := by
  unfold poly; abel

theorem mono0 (F : Tower K A) (q : ℤ) : ∀ n, F.T 0 q ≤ F.T n q
  | 0 => le_rfl
  | n + 1 => (mono0 F q n).trans (F.nested n q)

theorem part1 (F : Tower K A) (q : ℤ) : ∀ N x, x ∈ F.T N q → F.d x = 0 →
    ∃ a y, a ∈ F.T 0 q ∧ F.d a = 0 ∧ y ∈ F.T N (q - 1) ∧ x = a + F.d y := by
  intro N
  induction N with
  | zero =>
    intro x hx hdx
    exact ⟨x, 0, hx, hdx, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro x hx hdx
    obtain ⟨a, m, b, c, ha, hco, rfl⟩ := F.expand n q x hx
    rw [dpoly] at hdx
    obtain ⟨hda, hdb, hc'⟩ := F.free n (q + 1) _ _ _ (F.diff _ _ _ ha) (dcoeff F n q b c hco) hdx
    let w : A := ∑ r : Fin m, E (F.u n) r.val (((r.val : K) + 1)⁻¹ • c r)
    have hw : w ∈ F.T (n + 1) (q - 1) := by
      refine Submodule.sum_mem _ fun r _ => F.evenMem n (q - 1) r.val _ ?_
      have e : q - 1 + 2 * ((r.val : ℤ) + 1) = q + 2 * (r.val : ℤ) + 1 := by ring
      rw [e]; exact Submodule.smul_mem _ _ (hco r).2
    have hdw : F.d w = ∑ r : Fin m, (E (F.u n) r.val (b r) + O (F.u n) (F.v n) r.val (c r)) := by
      simp only [w, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hne : ((r.val : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r.val
      have hcr : F.d (c r) = ((r.val : K) + 1) • b r := by
        have := hc' r; rw [sub_eq_zero] at this; exact this.symm
      rw [F.de, map_smul, hcr, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul,
        mul_inv_cancel₀ hne, one_smul]
    obtain ⟨a0, y', ha0, hda0, hy', hay⟩ := ih a ha hda
    refine ⟨a0, y' + w, ha0, hda0, Submodule.add_mem _ (F.nested n _ hy') hw, ?_⟩
    rw [map_add, hdw, poly, hay]
    abel

theorem part2 (F : Tower K A) (q : ℤ) : ∀ N a y, a ∈ F.T 0 q → y ∈ F.T N (q - 1) →
    F.d y = a → ∃ z, z ∈ F.T 0 (q - 1) ∧ F.d z = a := by
  intro N
  induction N with
  | zero => intro a y _ hy hdy; exact ⟨y, hy, hdy⟩
  | succ n ih =>
    intro a y ha hy hdy
    obtain ⟨a', m, b, c, ha', hco, rfl⟩ := F.expand n (q - 1) y hy
    rw [dpoly] at hdy
    have h0 := sub_eq_zero.mpr hdy
    rw [poly_sub] at h0
    have hq : q - 1 + 1 = q := by ring
    have hmem : F.d a' - a ∈ F.T n (q - 1 + 1) := by
      refine Submodule.sub_mem _ (F.diff _ _ _ ha') ?_
      rw [hq]; exact mono0 F q n ha
    obtain ⟨h1, -, -⟩ := F.free n (q - 1 + 1) _ _ _ hmem (dcoeff F n (q - 1) b c hco) h0
    exact ih a a' ha ha' (sub_eq_zero.mp h1)

theorem solve (F : Tower K A) (q : ℤ) :
    (∀ x, UnionPart F q x → F.d x = 0 → ∃ a y, a ∈ F.T 0 q ∧ F.d a = 0 ∧
      UnionPart F (q-1) y ∧ x = a + F.d y) ∧
    (∀ a, a ∈ F.T 0 q → (∃ y, UnionPart F (q-1) y ∧ F.d y = a) →
      ∃ z, z ∈ F.T 0 (q-1) ∧ F.d z = a) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨N, hx⟩ hdx
    obtain ⟨a, y, ha, hda, hy, hxy⟩ := part1 F q N x hx hdx
    exact ⟨a, y, ha, hda, ⟨N, hy⟩, hxy⟩
  · rintro a ha ⟨y, ⟨N, hy⟩, hdy⟩
    exact part2 F q N a y ha hy hdy

end OMA.X274w2C

theorem OMA.solution : type_of% @OMA.S_mo_445894.main := by
  intro K A _ _ _ _ F q
  exact OMA.X274w2C.solve F q
