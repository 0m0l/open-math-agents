import OMAStatements.S_oeis_a087304
import Mathlib.Data.Fintype.Pigeonhole

theorem OMA.solution : type_of% @OMA.S_oeis_a087304.main := by
  intro n h
  have ⟨f,z,s⟩ : ∃ f : ℕ → ℕ, f 0 = n ∧ ∀ k, f (k+1) = 1+10*f k := ⟨Nat.rec n fun _ x => 1+10*x, rfl, fun _ => rfl⟩
  have a i k : f (k+i) + 10^i*n = 10^i*f k + f i := by
    induction i <;> grind
  have b k : n+k ≤ f k := by induction k <;> grind
  have d k : Nat.digits 10 (f k) = .replicate k 1 ++ Nat.digits 10 n := by
    induction k
    · simp [z]
    rw [s, Nat.digits_add] <;> simp [*, List.replicate]
  have ⟨i,j,l,e⟩ := (Set.finite_Iio n).exists_lt_map_eq_of_forall_mem (f := (f · % n)) fun _ => Nat.mod_lt _ h
  have A := a i (j-i)
  have H : n < f (j-i) := by grind
  have g k m := @Nat.digits_base_pow_mul 10 k m (by simp)
  have G := g i _ H.pos
  refine ⟨10^i * f (j-i), H.trans_le (Nat.le_mul_of_pos_left _ (by simp)), Nat.modEq_zero_iff_dvd.1 (.add_right_cancel e (by simp [Nat.ModEq, ←A, l.le])), fun r q => ?_, by simp [OMA.S_oeis_a087304.digitProduct, G, d]⟩
  rw [q, g _ _ h, d] at G
  have := congrArg List.sum G
  simp at this
  omega
