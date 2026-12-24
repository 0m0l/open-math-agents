import OMAStatements.S_mo_489440

open OMA.S_mo_489440

namespace BoundedPRA

private theorem fold (g op F : ℕ → ℕ → ℕ) (a : ℕ)
    (hg : Primrec₂ g) (ho : Primrec₂ op)
    (hz : ∀ x, F x 0 = a)
    (hs : ∀ x n, F x (n + 1) = op (F x n) (g x n)) : Primrec₂ F := by
  have step : Primrec₂ (fun x (p : ℕ × ℕ) => op p.2 (g x p.1)) :=
    (ho.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  have e : F = fun x n => Nat.rec (motive := fun _ => ℕ) a
      (fun i r => op r (g x i)) n := by
    funext x n
    induction n with
    | zero => exact hz x
    | succ n ih => rw [hs, ih]
  rw [e]
  exact Primrec.nat_rec (Primrec.const a) step

end BoundedPRA

theorem OMA.solution : type_of% @OMA.S_mo_489440.main := by
  constructor
  · intro g hg
    refine ⟨BoundedPRA.fold g (· + ·) (bAll g) 0 hg Primrec.nat_add
      (fun x => rfl) (fun x n => rfl),
      BoundedPRA.fold g (· * ·) (bEx g) 1 hg Primrec.nat_mul
      (fun x => rfl) (fun x n => rfl), ?_, ?_⟩
    · intro x n
      induction n with
      | zero => simp [bAll]
      | succ n ih => rw [bAll, Nat.add_eq_zero_iff, ih, Nat.forall_lt_succ_right]
    · intro x n
      induction n with
      | zero => simp [bEx]
      | succ n ih => rw [bEx, Nat.mul_eq_zero, ih, Nat.exists_lt_succ_right]
  · intro g hg
    refine ⟨Nat.unpaired g, Primrec₂.unpaired.mpr hg, ?_⟩
    constructor
    · exact fun h n => h _ _
    · intro h x y
      simpa [Nat.unpaired] using h (Nat.pair x y)
