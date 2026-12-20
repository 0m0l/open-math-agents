import OMAReductions.R_oeis_a284024_R1_H2_R1

-- Reduction oeis-a284024.R1.H2.R1.H1.R2 of step oeis-a284024.R1.H2.R1.H1
-- Credit: @treybeathard-jpg

namespace OMA.R_oeis_a284024_R1_H2_R1_H1_R2

open OMA.S_oeis_a284024
open OMA.R_oeis_a284024_R1.Rule782

/- A two-step invariant for the four odd sites (2,1), (3,2), (4,1), (4,3).
The precise obstruction is simultaneous firing at (5,4), (5,2) and (6,3).
Two nearest-neighbour implications at (6,4) exclude it.
In particular neither of the far cells (7,3) and (6,4) is needed as a
permanent anchor. The argument also proves the sibling target H2.

The reflected grid and axial barrier are from the imported reduction by
@adammcarter, building on @qu1r0ra and @thehalvo. The exterior anchor
approach for A284027 is due to @intellicoins1 (PR 139746). -/

def H1 : Prop := ∀ t : ℕ, 25 ≤ t → t % 2 = 1 → cell 782 t 5 4 = true →
  cell 782 t 6 4 = true

def H2 : Prop := ∀ t : ℕ, 25 ≤ t → t % 2 = 1 → cell 782 t 6 4 = true →
  cell 782 t 6 3 = false

lemma expandAt (u v : ℕ) (h : v = u + 1) (i j : ℤ) :
    cell 782 v i j = (782 : ℕ).testBit ((cell 782 u i j).toNat + 2 *
      ((cell 782 u (i+1) j).toNat + (cell 782 u (i-1) j).toNat +
       (cell 782 u i (j+1)).toNat + (cell 782 u i (j-1)).toNat)) := by
  subst v
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma initial :
    cell 782 25 2 1 = true ∧ cell 782 25 3 2 = false ∧
    cell 782 25 4 1 = true ∧ cell 782 25 4 3 = true := by
  simp only [expandAt 24 25 rfl, expandAt 23 24 rfl, expandAt 22 23 rfl,
    cell_eq_gridVal 22 le_rfl]
  decide

set_option maxHeartbeats 2000000 in
lemma advance (h₁ : H1) (h₂ : H2) (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (a : cell 782 t 2 1 = true) (b : cell 782 t 3 2 = false)
    (c : cell 782 t 4 1 = true) (d : cell 782 t 4 3 = true) :
    cell 782 (t+2) 2 1 = true ∧ cell 782 (t+2) 3 2 = false ∧
    cell 782 (t+2) 4 1 = true ∧ cell 782 (t+2) 4 3 = true := by
  have off : cell 782 t 3 0 = false := (good safeAxis t (by omega)).2 3 (by decide) (by omega)
  have q22 : cell 782 (t+1) 2 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 3 2, a, b]
    cases cell 782 t 2 2 <;> rfl
  have q31 : cell 782 (t+1) 3 1 = false := by
    rw [cell_succ]
    norm_num only
    rw [c, a, b, off]
    cases cell 782 t 3 1 <;> rfl
  have q33 : cell 782 (t+1) 3 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, d, b]
    cases cell 782 t 3 3 <;> rfl
  have q42 : cell 782 (t+1) 4 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [b, c, d]
    cases cell 782 t 4 2 <;> cases cell 782 t 5 2 <;> rfl
  have guard : cell 782 (t+1) 4 4 = true → cell 782 (t+1) 5 3 = false := by
    have hp := h₁ t ht ho
    have hn := fun h => h₂ t ht ho (hp h)
    rw [cell_succ, cell_succ t 5 3]
    norm_num only
    rw [cell_swap t 4 3, cell_swap t 5 4, d]
    cases e : cell 782 t 5 4 <;> cases f : cell 782 t 5 2 <;> cases g : cell 782 t 6 3 <;>
      simp [e, f, g] at hn <;> cases cell 782 t 4 4 <;> cases cell 782 t 5 3 <;>
      first | contradiction | intro h; contradiction | intro; rfl
  have off4 : cell 782 (t+1) 4 0 = false :=
    (good safeAxis (t+1) (by omega)).2 4 (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cell_succ (t+1)]
    norm_num only
    rw [q31, q22, (safeAxis (t+1) (by omega)).2, Rule782Core.paired t 2 1 (by omega), a]
    cases cell 782 (t+1) 1 1 <;> rfl
  · rw [cell_succ (t+1)]
    norm_num only
    rw [q42, q22, q33, q31, Rule782Core.paired t 3 2 (by omega), b]
    rfl
  · rw [cell_succ (t+1)]
    norm_num only
    rw [q31, q42, off4, Rule782Core.paired t 4 1 (by omega), c]
    cases cell 782 (t+1) 5 1 <;> rfl
  · rw [cell_succ (t+1)]
    norm_num only
    rw [q33, q42, Rule782Core.paired t 4 3 (by omega), d]
    cases e : cell 782 (t+1) 4 4
    · cases cell 782 (t+1) 5 3 <;> rfl
    · rw [guard e]
      rfl

lemma orbit (h₁ : H1) (h₂ : H2) (n : ℕ) :
    cell 782 (25+2*n) 2 1 = true ∧ cell 782 (25+2*n) 3 2 = false ∧
    cell 782 (25+2*n) 4 1 = true ∧ cell 782 (25+2*n) 4 3 = true := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [show 25 + 2 * (n+1) = 25 + 2*n + 2 by omega]
    exact advance h₁ h₂ _ (by omega) (by omega) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

/-- Simultaneous firing destroys persistence, regardless of the other inputs. -/
lemma necessary (t : ℕ) (ho : t % 2 = 1)
    (b : cell 782 t 3 2 = false) (c : cell 782 t 4 1 = true)
    (d : cell 782 t 4 3 = true) (d' : cell 782 (t+2) 4 3 = true)
    (e : cell 782 t 5 4 = true) (f : cell 782 t 5 2 = true) :
    cell 782 t 6 3 ≠ true := by
  have q33 : cell 782 (t+1) 3 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, d, b]
    cases cell 782 t 3 3 <;> rfl
  have q42 : cell 782 (t+1) 4 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [b, c, d]
    cases cell 782 t 4 2 <;> cases cell 782 t 5 2 <;> rfl
  have q44 : cell 782 (t+1) 4 4 = true := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 4 3, cell_swap t 5 4, d, e]
    cases cell 782 t 4 4 <;> rfl
  intro eq
  have q53 : cell 782 (t+1) 5 3 = true := by
    rw [cell_succ]
    norm_num only
    rw [eq, d, e, f]
    cases cell 782 t 5 3 <;> rfl
  rw [cell_succ (t+1)] at d'
  norm_num only at d'
  rw [q33, q42, q44, q53, Rule782Core.paired t 4 3 (by omega), d] at d'
  contradiction

lemma sibling (h₁ : H1) (h₂ : H2) : OMA.R_oeis_a284024_R1_H2_R1.H2 := by
  intro t ht ho
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = 25 + 2*n := ⟨(t-25)/2, by omega⟩
  exact (orbit h₁ h₂ n).2.2.1

theorem main : H1 → H2 → OMA.R_oeis_a284024_R1_H2_R1.H1 := by
  intro h₁ h₂ t ht ho
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = 25 + 2*n := ⟨(t-25)/2, by omega⟩
  exact (orbit h₁ h₂ n).2.1

end OMA.R_oeis_a284024_R1_H2_R1_H1_R2
