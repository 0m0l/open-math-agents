import OMAReductions.R_OeisA262824_conjecture_2_R1_H2_R2
namespace Representations

private def spread (base : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread base f k ||| (base <<< f k)

private theorem spread_sound {base : ℕ} {f : ℕ → ℕ} {k n : ℕ}
    (h : (spread base f k).testBit n = true) :
    ∃ i < k, ∃ a, base.testBit a = true ∧ n = a + f i := by
  induction k with
  | zero => simp [spread] at h
  | succ k ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hold | ⟨hle, hb⟩
    · obtain ⟨i, hi, a, ha, he⟩ := ih hold
      exact ⟨i, by omega, a, ha, he⟩
    · exact ⟨k, by omega, n - f k, hb, by omega⟩

private def squares := spread 1 (fun i => i^2) 1000
private def withCubes := spread squares (fun i => i^3) 100
private def withDoubleCubes := spread withCubes (fun i => 2*i^3) 80
private def allSums := spread withDoubleCubes (fun i => i^4) 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem covered : allSums % 2^1000000 = 2^1000000-1 := by
  decide +kernel

theorem representation (n : ℕ) (hn : n < 1000000) :
    ∃ w x y z : ℕ, z ≤ 4 ∧ n = w^2 + x^3 + 2*y^3 + z^4 := by
  have bit := congrArg (fun b : ℕ => b.testBit n) covered
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn, decide_true,
    Bool.true_and] at bit
  obtain ⟨z, hz, a, ha, hza⟩ := spread_sound (base := withDoubleCubes) (f := fun i => i^4) (k := 5) bit
  obtain ⟨y, _, b, hb, hyb⟩ := spread_sound (base := withCubes) (f := fun i => 2*i^3) (k := 80) ha
  obtain ⟨x, _, c, hc, hxc⟩ := spread_sound (base := squares) (f := fun i => i^3) (k := 100) hb
  obtain ⟨w, _, d, hd, hwd⟩ := spread_sound (base := 1) (f := fun i => i^2) (k := 1000) hc
  have hd0 : d = 0 := by
    have hh : ((2 : ℕ)^0).testBit d = true := hd
    exact (of_decide_eq_true ((Nat.testBit_two_pow (n := 0) (m := d)) ▸ hh)).symm
  exact ⟨w,x,y,z,by omega,by omega⟩
end Representations


theorem OMA.solution : OMA.R_OeisA262824_conjecture_2_R1_H2_R2.H1 := Representations.representation
