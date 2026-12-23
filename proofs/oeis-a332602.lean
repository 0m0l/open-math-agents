import OMAStatements.S_oeis_a332602
import Mathlib

/- Gary W. Adamson conjectured these matrix identities. The bounded-path
recurrence is adapted from @caa1982. OpenAI Codex and @follperson give
a single transfer formula for strips of arbitrary width. -/
open OMA.S_oeis_a332602


def InStrip (H : ℤ) {L : ℕ} (s : Fin L → Bool) : Prop :=
  ∀ j ≤ L, 0 ≤ ht s j ∧ ht s j ≤ H

instance (H : ℤ) {L : ℕ} (s : Fin L → Bool) : Decidable (InStrip H s) := by
  unfold InStrip
  infer_instance

def cnt (H : ℤ) (L : ℕ) (h : ℤ) : ℕ := (Finset.univ.filter fun s : Fin L → Bool =>
  InStrip H s ∧ ht s L = h).card

def dl (b : Bool) : ℤ := if b then 1 else -1

theorem ht_snoc_le {L : ℕ} (s : Fin L → Bool) (b : Bool) (j : ℕ) (hj : j ≤ L) :
    ht (Fin.snoc s b : Fin (L + 1) → Bool) j = ht s j := by
  simp [ht, Fin.sum_univ_castSucc, not_lt_of_ge hj]

theorem ht_snoc_last {L : ℕ} (s : Fin L → Bool) (b : Bool) :
    ht (Fin.snoc s b : Fin (L + 1) → Bool) (L + 1) = ht s L + dl b := by
  simp [ht, dl, Fin.sum_univ_castSucc, Fin.is_lt]

theorem valid_snoc (H : ℤ) {L : ℕ} (s : Fin L → Bool) (b : Bool) :
    InStrip H (Fin.snoc s b : Fin (L + 1) → Bool) ↔
      InStrip H s ∧ 0 ≤ ht s L + dl b ∧ ht s L + dl b ≤ H := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← ht_snoc_le s b j hj]; exact h j (by omega)
    · rw [← ht_snoc_last]; exact h (L + 1) le_rfl
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_ge j (L + 1) with hl | hl
    · rw [ht_snoc_le s b j (by omega)]; exact h1 j (by omega)
    · obtain rfl : j = L + 1 := by omega
      rw [ht_snoc_last]; exact h2

theorem cnt_zero (H : ℤ) (hH : 0 ≤ H) (h : ℤ) : cnt H 0 h = if h = 0 then 1 else 0 := by
  unfold cnt
  have e : ∀ s : Fin 0 → Bool, ∀ j : ℕ, ht s j = 0 := by
    intro s j; simp [ht]
  simp only [InStrip,e]
  by_cases h0 : h = 0
  · subst h0; simp [hH]
  · simp [h0, Ne.symm h0]

theorem cnt_succ (H : ℤ) (L : ℕ) (h : ℤ) :
    cnt H (L + 1) h = if 0 ≤ h ∧ h ≤ H then cnt H L (h - 1) + cnt H L (h + 1) else 0 := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have step (b : Bool) (s : Fin L → Bool) :
      (InStrip H (Fin.snoc s b : Fin (L+1) → Bool) ∧ ht (Fin.snoc s b) (L+1) = h) ↔
        (InStrip H s ∧ ht s L = h - dl b) ∧ (0 ≤ h ∧ h ≤ H) := by
    rw [valid_snoc, ht_snoc_last]
    constructor
    · rintro ⟨⟨hv, lo, hi⟩, he⟩; exact ⟨⟨hv, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨hv, he⟩, lo, hi⟩; exact ⟨⟨hv, by omega, by omega⟩, by omega⟩
  change (∑ s, if InStrip H (Fin.snoc s true) ∧ ht (Fin.snoc s true) (L+1) = h then 1 else 0) +
    (∑ s, if InStrip H (Fin.snoc s false) ∧ ht (Fin.snoc s false) (L+1) = h then 1 else 0) = _
  simp only [step]
  by_cases hh : 0 ≤ h ∧ h ≤ H
  · rw [if_pos hh]
    simp only [hh, and_true, dl]
    congr 1
  · rw [if_neg hh]
    simp only [hh, and_false, if_false, Finset.sum_const_zero, add_zero]

theorem cnt_outside (H : ℤ) (L : ℕ) (h : ℤ) (hh : h < 0 ∨ H < h) : cnt H L h = 0 := by
  simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s _ ⟨hv, hs⟩
  have := hv L le_rfl
  omega

private lemma sample {N : ℕ} (f : ℤ → ℤ) (r : ℤ)
    (outside : ∀ k, k < 0 ∨ (N : ℤ) ≤ k → f k = 0) :
    (∑ j : Fin N, if (j.val : ℤ) = r then f j.val else 0) = f r := by
  by_cases h : 0 ≤ r ∧ r < N
  · let i : Fin N := ⟨r.toNat, by omega⟩
    have hi : (i.val : ℤ) = r := by dsimp [i]; omega
    rw [← hi]
    simp [Fin.val_inj]
  · have hne (j : Fin N) : (j.val:ℤ) ≠ r := by have := j.isLt; omega
    simp [hne, outside r (by omega)]

private lemma transferRow {N : ℕ} (f : ℤ → ℤ)
    (outside : ∀ k, k < 0 ∨ (N : ℤ) ≤ k → f k = 0) (i : Fin N) :
    ∑ j : Fin N, Msub N i j * f j.val =
      (if i.val = 0 then 1 else 2) * f i.val + f (i.val - 1) + f (i.val + 1) := by
  let a : ℤ := if i.val = 0 then 1 else 2
  have row (j : Fin N) : Msub N i j * f j.val =
      a * (if (j.val:ℤ) = i.val then f j.val else 0) +
      (if (j.val:ℤ) = i.val-1 then f j.val else 0) +
      (if (j.val:ℤ) = i.val+1 then f j.val else 0) := by
    unfold Msub
    by_cases he : i=j
    · subst j
      simp [a, show (i.val:ℤ) ≠ i.val-1 by omega]
    · have h := Fin.val_inj.not.mpr he
      by_cases hl : j.val+1=i.val <;> by_cases hr : i.val+1=j.val <;>
        simp [he,hl,hr, show (j.val:ℤ) ≠ i.val by omega] <;>
        split_ifs <;> omega
  simp only [row, Finset.sum_add_distrib, ← Finset.mul_sum, sample f _ outside]
  rfl

/-- Two path steps on the even heights of a strip give exactly the
tridiagonal matrix, including its one-way return at the bottom. -/
theorem all_widths (N n : ℕ) [NeZero N] (i : Fin N) :
    (Msub N ^ n) i 0 = cnt (2*(N:ℤ)-1) (2*n) (2*i.val) := by
  have hN := NeZero.pos N
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Nat.mul_zero, cnt_zero _ (by omega), Matrix.one_apply]
    have hz : i = 0 ↔ 2*(i.val:ℤ)=0 := by
      rw [← Fin.val_inj]; simp only [Fin.val_zero]; omega
    by_cases he : i = 0
    · simp [he]
    · simp [he, hz.not.mp he]
  | succ n ih =>
    have hi := i.isLt
    let H : ℤ := 2*(N:ℤ)-1
    let f : ℤ → ℤ := fun k => cnt H (2*n) (2*k)
    have outside (k : ℤ) (hk : k < 0 ∨ (N:ℤ) ≤ k) : f k = 0 := by
      dsimp [f]
      rw [cnt_outside H _ _ (by dsimp [H]; omega)]
      simp
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]
    change (∑ j : Fin N, Msub N i j * f j.val) = _
    rw [transferRow f outside, show 2*(n+1) = 2*n+1+1 by omega, cnt_succ, cnt_succ, cnt_succ]
    dsimp [f, H]
    push_cast
    have hb : 0 ≤ 2*(i.val:ℤ) ∧ 2*(i.val:ℤ) ≤ 2*(N:ℤ)-1 := by omega
    have hu : 0 ≤ 2*(i.val:ℤ)+1 ∧ 2*(i.val:ℤ)+1 ≤ 2*(N:ℤ)-1 := by omega
    simp only [if_pos hb, if_pos hu]
    by_cases iz : i.val=0
    · have hm := outside (-1) (by norm_num)
      dsimp [f,H] at hm
      simp [iz] at *
      omega
    · have hd : 0 ≤ 2*(i.val:ℤ)-1 ∧ 2*(i.val:ℤ)-1 ≤ 2*(N:ℤ)-1 := by omega
      simp [iz,hd, mul_sub, mul_add]
      ring_nf
      omega

private lemma two_case (n : ℕ) : (Msub 2 ^ n) 0 0 = A001519 n := by
  have sq : Msub 2 ^ 2 = Msub 2 + Msub 2 + Msub 2 - 1 := by decide
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    rw [pow_add, sq, mul_sub, mul_add, mul_add, mul_one, ← pow_succ]
    simp [A001519, h0, h1]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a332602.main := by
  intro n
  exact ⟨two_case n, by simpa [A080937,cnt,InStrip] using all_widths 3 n 0,
    by simpa [A080938,cnt,InStrip] using all_widths 4 n 0⟩
