import OMAReductions.R_wpc_x_plus_y_sorting_R1

/-!
# Reducing monotone sum sorting to a finite integer grid

Encode both lists together with one extra label for the value zero. Subtracting
the integer assigned to that label restores the default value of every invalid
read. All branches, memory writes and output steps then agree at every fuel
bound. The integer values serve only as comparison inputs, so their bit size
does not change the word size of the machine.
-/

namespace OMA.R_wpc_x_plus_y_sorting_R1_H2_R1

open OMA.S_wpc_x_plus_y_sorting

private theorem same_run {n : ℕ} (X Y U V : Fin n → ℝ)
    (h : ∀ i j k l : ℕ, readIn X i + readIn Y j ≤ readIn X k + readIn Y l ↔
      readIn U i + readIn V j ≤ readIn U k + readIn V l)
    (P : List Instr) (w fuel : ℕ) (s : State) :
    run P w X Y fuel s = run P w U V fuel s := by
  have step (a : State) (ins : Instr) : exec w X Y a ins = exec w U V a ins := by
    cases ins <;> try rfl
    simp only [exec, h]
  induction fuel generalizing s with
  | zero => rw [run, run]
  | succ k ih =>
    rw [run, run]
    cases current P s with
    | none => rfl
    | some ins => exact (ih _).trans (congrArg (run P w U V k) (step s ins))

/-- Bounded integer realization of a finite weak order on pair sums. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] (z : α → ℝ), ∃ a : α → ℤ,
    (∀ i, |a i| ≤ 8 ^ Fintype.card α) ∧
    ∀ i j k l, z i + z j ≤ z k + z l ↔ a i + a j ≤ a k + a l

/-- A single program, tested at each size on only finitely many monotone pairs. -/
def H2 : Prop :=
  ∃ (P : List Instr) (c : ℕ) (T : ℕ → ℕ),
    (∀ (n : ℕ) (A B : Fin n → ℤ), Monotone A → Monotone B →
      (∀ i, |A i| ≤ 2 * 8 ^ (2 * n + 1)) → (∀ i, |B i| ≤ 2 * 8 ^ (2 * n + 1)) →
      let U : Fin n → ℝ := fun i => A i
      let V : Fin n → ℝ := fun i => B i
      ∃ s : State,
        run P (c * (Nat.log 2 n + 1)) U V (T n) (init n) = some s ∧
        s.out.Perm (List.product (List.range n) (List.range n)) ∧
        s.out.Pairwise (fun p q => readIn U p.1 + readIn V p.2 ≤ readIn U q.1 + readIn V q.2)) ∧
    (fun n : ℕ => (T n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 * Real.log n)

theorem main : H1 → H2 → OMA.R_wpc_x_plus_y_sorting_R1.H2 := by
  intro h₁ h₂
  obtain ⟨P, c, T, hsort, ht⟩ := h₂
  refine ⟨P, c, T, ?_, ht⟩
  intro n X Y hx hy
  let I := Option (Fin n ⊕ Fin n)
  let z : I → ℝ := fun i => Option.elim i 0 (Sum.elim X Y)
  obtain ⟨a, ha, horder⟩ := h₁ I z
  have hcard : Fintype.card I = 2 * n + 1 := by simp [I, two_mul]
  rw [hcard] at ha
  let b := fun i => a i - a none
  have hb (i : I) : |b i| ≤ 2 * 8 ^ (2 * n + 1) :=
    (abs_sub _ _).trans (by linarith [ha i, ha none])
  have hmono (i j : I) (hij : z i ≤ z j) : b i ≤ b j := by
    have e := (horder none i none j).mp (by linarith)
    unfold b
    omega
  let A := fun i : Fin n => b (some (.inl i))
  let B := fun i : Fin n => b (some (.inr i))
  have hA : Monotone A := fun i j hij => hmono (some (.inl i)) (some (.inl j)) (hx hij)
  have hB : Monotone B := fun i j hij => hmono (some (.inr i)) (some (.inr j)) (hy hij)
  obtain ⟨s, hs, hp, ho⟩ := hsort n A B hA hB
    (fun i => hb (some (.inl i))) (fun i => hb (some (.inr i)))
  let U : Fin n → ℝ := fun i => A i
  let V : Fin n → ℝ := fun i => B i
  let ix := fun i : ℕ => if h : i < n then some (Sum.inl (⟨i,h⟩ : Fin n) : Fin n ⊕ Fin n) else none
  let iy := fun i : ℕ => if h : i < n then some (Sum.inr (⟨i,h⟩ : Fin n) : Fin n ⊕ Fin n) else none
  have rx (i : ℕ) : readIn X i = z (ix i) ∧ readIn U i = (b (ix i) : ℝ) := by
    by_cases h : i < n <;> simp [readIn, ix, h, z, U, A, b]
  have ry (i : ℕ) : readIn Y i = z (iy i) ∧ readIn V i = (b (iy i) : ℝ) := by
    by_cases h : i < n <;> simp [readIn, iy, h, z, V, B, b]
  have he (i j k l : ℕ) : readIn X i + readIn Y j ≤ readIn X k + readIn Y l ↔
      readIn U i + readIn V j ≤ readIn U k + readIn V l := by
    rw [(rx i).1, (ry j).1, (rx k).1, (ry l).1, (rx i).2, (ry j).2, (rx k).2, (ry l).2,
      horder]
    suffices a (ix i) + a (iy j) ≤ a (ix k) + a (iy l) ↔
        b (ix i) + b (iy j) ≤ b (ix k) + b (iy l) by exact_mod_cast this
    unfold b
    omega
  refine ⟨s, (same_run X Y U V he P _ _ _).trans hs, hp, ?_⟩
  exact ho.imp fun {p q} h => (he p.1 p.2 q.1 q.2).mpr h

end OMA.R_wpc_x_plus_y_sorting_R1_H2_R1
