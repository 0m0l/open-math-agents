import OMAStatements.S_mo_455844
open Nat OMA.S_mo_455844
theorem OMA.solution : type_of% @OMA.S_mo_455844.main := fun n hn => by
  have z : blue 0 = 0 := rfl
  have A b x : blue (bit b x) = blue x ^^^ bit b (blue x) := by
    unfold blue; rw [binaryRec_eq b x (.inl rfl)]; simp [bit_val, add_comm]
  have B m x : blue (m ^^^ x) = blue m ^^^ blue x := by
    induction m using binaryRec generalizing x with
    | zero => simp [z]
    | bit a m ih => cases x using bitCasesOn with | bit b x => rw [xor_bit, A, ih, A, A, ← xor_bit]; ac_rfl
  have C x : blue (blue x) = x := by
    induction x using binaryRec with
    | zero => rfl
    | bit b x ih => rw [A, B, A, ih, ← Nat.xor_assoc, Nat.xor_self, zero_xor]
  have D k x (h : x < 2 ^ k) : blue x < 2 ^ k := by
    induction k generalizing x with
    | zero => simp [show x = 0 by omega, z]
    | succ k ih =>
      cases x using bitCasesOn with
      | bit b x =>
        have := ih x (by rw [pow_succ, bit_val] at h; omega)
        rw [A]; apply xor_lt_two_pow (by rw [pow_succ]; omega)
        rw [pow_succ, bit_val]; cases b <;> simp <;> omega
  have E k : 2 ^ (k + 1) = bit false (2 ^ k) := by simp [pow_succ, bit_val, mul_comm]
  have F k : blue (2 ^ k) = bit true (blue (2 ^ k - 1)) := by
    induction k with
    | zero => decide
    | succ k ih =>
      conv_lhs => rw [E, A]
      rw [show 2 ^ (k + 1) - 1 = bit true (2 ^ k - 1) by
        rw [pow_succ, bit_val]; have := Nat.two_pow_pos k; simp; omega, A, ih, xor_bit]; rfl
  have G k r (h : r < 2 ^ k) : 2 ^ k ^^^ r = 2 ^ k + r := by
    induction k generalizing r with
    | zero => simp [show r = 0 by omega]
    | succ k ih =>
      cases r using bitCasesOn with
      | bit b r => rw [E, xor_bit, ih r (by rw [pow_succ, bit_val] at h; omega)]; simp [bit_val]; omega
  let k := n.log2
  let f := 2 ^ k
  have p := Nat.two_pow_pos k
  have a : f ≤ n := log2_self_le (by omega)
  have b : n < f * 2 := pow_succ 2 k ▸ lt_log2_self
  have c : f ≤ blue n := by by_contra! h; exact not_lt_of_ge a (by simpa [C] using D k _ h)
  have H x (u : f ≤ x) (v : x < f * 2) : f ^^^ x = x - f := by
    conv_lhs => rw [show x = f + (x - f) by omega]
    rw [← G k _ (by omega), xor_xor_cancel_left]
  have t := H _ c (pow_succ 2 k ▸ D _ _ (pow_succ 2 k ▸ b))
  have gF x (u : leadingPower x = f) : g x = f + (blue f ^^^ x) := by
    simp only [g, u]; rw [show f = 2 ^ k from rfl, F]
    cases x using bitCasesOn with
    | bit e m => rw [xor_bit, bit_div_two, mod_two_of_bodd, bodd_bit, bit_val]; cases e <;> simp [add_comm]
  change blue n = blue (g n - f) + f ∧ blue n = g (blue (n - f) + f)
  refine ⟨by rw [gF n rfl, Nat.add_sub_cancel_left, B, C, t]; omega, ?_⟩
  let y := blue (n - f) + f
  have u : blue (n - f) < f := D k _ (by omega)
  have v : leadingPower y = f :=
    congrArg (2 ^ ·) ((log2_eq_iff (by omega)).mpr ⟨by omega, by rw [pow_succ]; omega⟩)
  rw [gF y v, show y = f ^^^ blue (n - f) by rw [G k _ u, add_comm],
    ← H n a b, B, ← Nat.xor_assoc, Nat.xor_comm _ f, Nat.xor_assoc, xor_xor_cancel_left, t]
  omega
