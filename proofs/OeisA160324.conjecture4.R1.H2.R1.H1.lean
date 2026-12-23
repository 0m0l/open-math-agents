import OMAReductions.R_OeisA160324_conjecture4_R1_H2_R1

-- Step OeisA160324.conjecture4.R1.H2.R1.H1: hypothesis H1 of reduction OeisA160324.conjecture4.R1.H2.R1
-- Credit: @mkahugu
-- H1 := ∀ q : ℕ, q ≤ 60 → ∀ d : Fin (3*q), 3 ≤ d.val → ∀ t : Fin d.val,   ∃ x y z : Fin (q + 2),     let s := polygonalNumber (d.val+2) x.val + polygonalNumber (d.val+3) y.val +       polygonalNumber (d.val+4) z.val     s ≤ d.val*q+t.val ∧ d.val*q+t.val ≤ s+(d.val-2)
--
-- Method: a kernel-checked computation. For each (q, d), `cover` greedily walks the targets N = d*q + t upward:
-- an untrusted search (`xl`/`yl`, scanning x and y with a decreasing z pointer) proposes a triple (x, y, z) with
-- sum s in [N-(d-2), N]; `cover` re-checks the bounds x, y, z < q+2 and s ≤ N ≤ s+(d-2), so every N up to s+(d-2)
-- is covered, and continues from s+d-1. `cover_sound` turns a `true` result into the Fin witnesses. All q ≤ 60
-- are checked by `decide +kernel` in ten chunks over q (to keep kernel memory low).

namespace OMA.A160324H1

/-- Polygonal number, unfolded to raw `Nat` operations. -/
def pn (k x : ℕ) : ℕ := Nat.add (Nat.mul (Nat.sub k 2) (Nat.div (Nat.mul x (Nat.sub x 1)) 2)) x

theorem pn_eq (k x : ℕ) : pn k x = OeisA160324.polygonalNumber k x := rfl

/-- Raise `z` while `z+1 < lim` and `pn c (z+1) ≤ r`. -/
def zup (c r lim : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | f+1, z => if Nat.blt (z+1) lim && Nat.ble (pn c (z+1)) r then zup c r lim f (z+1) else z

/-- Lower `z` until `pn c z ≤ r`. -/
def zdn (c r : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | f+1, z => if Nat.ble (pn c z) r then z else zdn c r f (Nat.sub z 1)

/-- For fixed `x`, scan `y` upward with a decreasing `z` pointer. -/
def yl (q d x px r0 lo : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, _ => none
  | f+1, y, z =>
    let py := pn (d+3) y
    if Nat.blt y (q+2) && Nat.ble py r0 then
      let z' := zdn (d+4) (Nat.sub r0 py) (z+1) z
      if Nat.ble lo (px + py + pn (d+4) z') then some (x, y, z') else yl q d x px r0 lo f (y+1) z'
    else none

/-- Scan `x` upward. -/
def xl (q d cur lo : ℕ) : ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _ => none
  | f+1, x =>
    let px := pn (d+2) x
    if Nat.blt x (q+2) && Nat.ble px cur then
      let r0 := Nat.sub cur px
      match yl q d x px r0 lo (q+2) 0 (zup (d+4) r0 (q+2) (q+2) 0) with
      | some w => some w
      | none => xl q d cur lo f (x+1)
    else none

/-- Greedy cover of all targets in `[cur, d*q+d)`. -/
def cover (q d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, cur =>
    if Nat.ble (d*q+d) cur then true else
    match xl q d cur (Nat.sub cur (d-2)) (q+2) 0 with
    | none => false
    | some (x, y, z) =>
      let s := pn (d+2) x + pn (d+3) y + pn (d+4) z
      Nat.blt x (q+2) && Nat.blt y (q+2) && Nat.blt z (q+2) && Nat.ble s cur &&
        Nat.ble cur (s + (d-2)) && cover q d f (s+d-1)

theorem cover_sound (q d : ℕ) : ∀ f cur, cover q d f cur = true → ∀ N, cur ≤ N → N < d*q+d →
    ∃ x y z : Fin (q + 2), let s := OeisA160324.polygonalNumber (d+2) x.val +
      OeisA160324.polygonalNumber (d+3) y.val + OeisA160324.polygonalNumber (d+4) z.val
      s ≤ N ∧ N ≤ s+(d-2) := by
  intro f
  induction f with
  | zero => intro cur h; simp [cover] at h
  | succ f ih =>
    intro cur h N h1 h2
    unfold cover at h
    by_cases hc : Nat.ble (d*q+d) cur = true
    · rw [Nat.ble_eq] at hc; omega
    · rw [if_neg hc] at h
      split at h
      · simp at h
      · rename_i x y z _
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
        obtain ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hs1⟩, hs2⟩, hrec⟩ := h
        by_cases hN : N ≤ pn (d+2) x + pn (d+3) y + pn (d+4) z + (d-2)
        · exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, by simp only [← pn_eq]; omega, by simp only [← pn_eq]; omega⟩
        · exact ih _ hrec N (by omega) h2

/-- Check all `d` in `[3, 3q)` (counting down from `d`). -/
def checkD (q : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => (Nat.blt d 3 || cover q d 8 (d*q)) && checkD q d

theorem checkD_sound (q : ℕ) : ∀ n, checkD q n = true → ∀ d, 3 ≤ d → d < n → cover q d 8 (d*q) = true := by
  intro n
  induction n with
  | zero => intro _ d _ h; omega
  | succ n ih =>
    intro h d h3 hd
    simp only [checkD, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
    · exact ih h.2 d h3 hd
    · subst hd; rcases h.1 with h | h
      · omega
      · exact h

/-- Check all `q` in `[lo, lo+n)`. -/
def checkQ (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkD (lo+n) (3*(lo+n)) && checkQ lo n

theorem checkQ_sound (lo : ℕ) : ∀ n, checkQ lo n = true → ∀ q, lo ≤ q → q < lo+n → checkD q (3*q) = true := by
  intro n
  induction n with
  | zero => intro _ q _ h; omega
  | succ n ih =>
    intro h q h1 h2
    simp only [checkQ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show q < (lo+n)+1 by omega) with hq | hq
    · exact ih h.2 q h1 hq
    · subst hq; exact h.1

set_option maxRecDepth 100000 in
theorem chunk0 : checkQ 0 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : checkQ 20 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : checkQ 28 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : checkQ 34 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : checkQ 39 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk5 : checkQ 44 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk6 : checkQ 48 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk7 : checkQ 52 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk8 : checkQ 55 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk9 : checkQ 58 3 = true := by decide +kernel

theorem allQ (q : ℕ) (hq : q < 61) : checkD q (3*q) = true := by
  by_cases h0 : q < 20
  · exact checkQ_sound 0 20 chunk0 q (by omega) (by omega)
  by_cases h1 : q < 28
  · exact checkQ_sound 20 8 chunk1 q (by omega) (by omega)
  by_cases h2 : q < 34
  · exact checkQ_sound 28 6 chunk2 q (by omega) (by omega)
  by_cases h3 : q < 39
  · exact checkQ_sound 34 5 chunk3 q (by omega) (by omega)
  by_cases h4 : q < 44
  · exact checkQ_sound 39 5 chunk4 q (by omega) (by omega)
  by_cases h5 : q < 48
  · exact checkQ_sound 44 4 chunk5 q (by omega) (by omega)
  by_cases h6 : q < 52
  · exact checkQ_sound 48 4 chunk6 q (by omega) (by omega)
  by_cases h7 : q < 55
  · exact checkQ_sound 52 3 chunk7 q (by omega) (by omega)
  by_cases h8 : q < 58
  · exact checkQ_sound 55 3 chunk8 q (by omega) (by omega)
  exact checkQ_sound 58 3 chunk9 q (by omega) (by omega)

end OMA.A160324H1

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H2_R1.H1 := by
  intro q hq d hd t
  exact OMA.A160324H1.cover_sound q d.val 8 (d.val*q)
    (OMA.A160324H1.checkD_sound q _ (OMA.A160324H1.allQ q (by omega)) d.val hd d.isLt)
    (d.val*q+t.val) (by omega) (by have := t.isLt; omega)
