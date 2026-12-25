import OMAStatements.S_mo_199110
import Mathlib

open OMA.S_mo_199110

theorem OMA.solution : type_of% @OMA.S_mo_199110.main := by
  intro K E inst add e f h0 hf he hk ht hu sur
  classical
  obtain ⟨a, n, ha, hn, hper⟩ := ht
  obtain ⟨x, hx⟩ := sur a
  rcases hk with hall | ⟨l, hl⟩
  · exact ha (hx.symm.trans (hall x))
  have hcancel (w : K) (hw : w ≠ 0) : Function.Injective (fun y : K => y * w) := by
    intro y z hy
    change y * w = z * w at hy
    grind
  let r : ℕ → K := rep (· + ·) 0 1
  have rs (i : ℕ) : r (i+1) = r i + 1 := rfl
  have rz : r 0 = 0 := rfl
  have hr (y : K) (i : ℕ) : f (r i * y) = rep add e (f y) i := by
    induction i with
    | zero =>
      rw [rz, show (0 : K) * y = 0 by grind, h0, rep]
    | succ i ih =>
      rw [rs, show (r i + 1) * y = r i * y + y by grind, hf, ih, rep]
  have hpos (i : ℕ) (hi : 0 < i) : r i ≠ 0 := by
    intro hi0
    obtain ⟨b, hb⟩ := hu i hi
    obtain ⟨y, rfl⟩ := sur b
    apply hb
    rw [← hr, hi0, show (0 : K) * y = 0 by grind, h0]
  have ra (i j : ℕ) : r (i+j) = r i + r j := by
    induction j with
    | zero => rw [Nat.add_zero, rz]; grind
    | succ j ih => rw [Nat.add_succ, rs, ih, rs]; grind
  have hlt (i j : ℕ) (h : i < j) : r i ≠ r j := by
    intro hij
    have H := ra i (j-i)
    rw [Nat.add_sub_of_le h.le] at H
    exact hpos (j-i) (by omega) (by grind)
  have hinj : Function.Injective r := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt i j h hij).elim
    · exact h
    · exact (hlt j i h hij.symm).elim
  let w := r n * x
  have hw : w ≠ 0 := by
    intro hw0
    have h : r n * x = 0 * x := by unfold w at hw0; grind
    have hx0 : x ≠ 0 := fun h => ha (hx.symm.trans (h ▸ h0))
    exact hpos n hn (hcancel x hx0 h)
  have fw : f w = e := by unfold w; rw [hr, hx, hper]
  have mem (i : ℕ) : r i * w ∈ l := by
    apply hl
    rw [hr, fw]
    induction i with
    | zero => rfl
    | succ i ih => rw [rep, ih, he]
  let g : ℕ → ↥l.toFinset := fun i => ⟨r i * w, List.mem_toFinset.mpr (mem i)⟩
  have hg : Function.Injective g := fun i j h =>
    hinj (hcancel w hw (congrArg Subtype.val h))
  exact Infinite.not_finite (Finite.of_injective g hg)
