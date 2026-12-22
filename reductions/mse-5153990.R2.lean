import OMAStatements.S_mse_5153990

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mse_5153990_R2

private lemma three_dvd_area {N : ℕ} (h : OMA.S_mse_5153990.IsPythagorean N) :
    3 ∣ N := by
  rcases h with ⟨_, a, b, c, _, _, _, hsq, hab⟩
  -- Two nonzero squares would sum to 2, which is not a square modulo 3.
  have residues : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 = z ^ 2 → x * y = 0 := by
    decide
  have hsq' : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 = (c : ZMod 3) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ZMod 3)) hsq
  have hp : 3 ∣ a * b := (ZMod.natCast_eq_zero_iff (a * b) 3).mp (by
    push_cast
    exact residues _ _ _ hsq')
  rw [hab] at hp
  omega

private lemma four_dvd_index {n : ℕ} (hf : 3 ∣ Nat.fib n) : 4 ∣ n := by
  have hf4 : 3 ∣ Nat.fib 4 := by decide
  have hg : 3 ∣ Nat.fib (Nat.gcd 4 n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hf4 hf
  by_contra hn
  have hle : Nat.gcd 4 n ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 4 n)
  have hne : Nat.gcd 4 n ≠ 4 := by
    intro he
    apply hn
    simpa only [he] using Nat.gcd_dvd_right 4 n
  have hpos : 0 < Nat.gcd 4 n := by
    by_contra! h
    have hz : Nat.gcd 4 n = 0 := by omega
    have hd := Nat.gcd_dvd_left 4 n
    rw [hz] at hd
    norm_num at hd
  have small : ∀ d : Fin 4, 0 < d.val → ¬ (3 ∣ Nat.fib d.val) := by decide
  exact small ⟨Nat.gcd 4 n, by omega⟩ hpos hg

/-- The index classes excluded by divisibility modulo three. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ (4 ∣ n) → ¬ OMA.S_mse_5153990.IsPythagorean (Nat.fib n)

/-- The nonmultiples of four are ruled out unconditionally. -/
theorem prove_H1 : H1 := by
  intro n hn harea
  exact hn (four_dvd_index (three_dvd_area harea))

/-- The remaining index family, consisting of multiples of four. -/
def H2 : Prop :=
  ∀ k : ℕ, ¬ OMA.S_mse_5153990.IsPythagorean (Nat.fib (4 * k))

theorem main : H1 → H2 → type_of% @OMA.S_mse_5153990.main := by
  intro h1 h2 n
  by_cases hn : 4 ∣ n
  · obtain ⟨k, hk⟩ := hn
    rw [hk]
    exact h2 k
  · exact h1 n hn

end OMA.R_mse_5153990_R2
