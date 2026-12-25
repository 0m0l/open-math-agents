import OMAReductions.R_oeis_a284027_R1_H2_R1

-- Reduction oeis-a284027.R1.H2.R1.H2.R3
-- Credit: @MacChan1203
-- The two boundary tests maintain unconditional support at (2,1).
namespace OMA.R_oeis_a284027_R1_H2_R1_H2_R3
open OMA.S_oeis_a284027
open OMA.R_oeis_a284027_R1 (cell_succ cell_swap cell_neg_j cell_eq_gridVal
  inv_base inv_step mid_base mid_step)

def H1 : Prop := ∀ t : ℕ, 22 ≤ t →
  cell 782 t 4 1 = true ∨ cell 782 t 3 2 = true

def H2 : Prop := ∀ t : ℕ, 22 ≤ t →
  ¬ (cell 782 t 1 0 = true ∧ cell 782 t 3 2 = true)

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/reductions/oeis-a284027.R1.H2.R1.lean#L21-L29 (via LTS Wiki)
private def gate (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 | 4 => true
  | _ => false

private lemma step (t : ℕ) (i j : ℤ) : cell 782 (t+1) i j =
    gate (cell 782 t i j) (cell 782 t (i+1) j) (cell 782 t (i-1) j)
      (cell 782 t i (j+1)) (cell 782 t i (j-1)) := cell_succ t i j

-- With support lit, the two diagonals copy the axis and the outer input.
private lemma localStep (a b d e f : Bool)
    (cover : e = true ∨ f = true) (avoid : ¬ (a = true ∧ f = true))
    (pair : ¬ (b = true ∧ d = true)) :
    gate false false a true true = false ∧
    gate true false b d false = true ∧
    gate false e true f false = false ∧
    ¬ (gate b true a true a = true ∧ gate d f true f true = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases a <;> rfl
  · cases b <;> cases d <;> simp_all [gate]
  · cases e <;> cases f <;> simp_all [gate]
  · cases a <;> cases f <;> cases b <;> cases d <;> simp_all [gate]

private def stable (t : ℕ) : Prop :=
  cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧
  cell 782 t 3 1 = false ∧ ¬ (cell 782 t 1 1 = true ∧ cell 782 t 2 2 = true)

private lemma initial : stable 22 := by
  unfold stable
  repeat' rw [cell_eq_gridVal 22 le_rfl]
  decide

-- Adapted from the moving-band induction in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/reductions/oeis-a284027.R1.H2.R1.lean#L76-L85 (via LTS Wiki)
private def middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

private lemma advance (t : ℕ) (ht : 22 ≤ t) (hm : middle t)
    (hs : stable t) (hc : H1) (ha : H2) : stable (t+1) := by
  obtain ⟨h20,h21,h31,hpair⟩ := hs
  have h30 : cell 782 t 3 0 = false := hm 3 (by decide) (by omega)
  have h12 : cell 782 t 1 2 = cell 782 t 2 1 := cell_swap t 2 1
  have h01 : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
  have h23 : cell 782 t 2 3 = cell 782 t 3 2 := cell_swap t 3 2
  have hn : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
  unfold stable
  simp only [step, Int.reduceAdd, Int.reduceSub, h12, h01, h23, hn, h20, h21, h31, h30]
  exact localStep _ _ _ _ _ (hc t ht) (ha t ht) hpair

private lemma support {E : ℕ → Prop}
    (nextE : ∀ t, 22 ≤ t → E t → E (t+1)) (startE : E 22)
    (nextM : ∀ t, E t → middle t → cell 782 t 2 0 = false → middle (t+1))
    (hc : H1) (ha : H2) (t : ℕ) (ht : 22 ≤ t) : cell 782 t 2 1 = true := by
  suffices E t ∧ middle t ∧ stable t from this.2.2.2.1
  induction t, ht using Nat.le_induction with
  | base => exact ⟨startE, mid_base, initial⟩
  | succ t ht ih =>
    exact ⟨nextE t ht ih.1, nextM t ih.1 ih.2.1 ih.2.2.1,
      advance t ht ih.2.1 ih.2.2 hc ha⟩

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1_H2_R1.H2 := by
  intro hc ha t ht _
  exact support inv_step inv_base mid_step hc ha t ht

end

end OMA.R_oeis_a284027_R1_H2_R1_H2_R3
