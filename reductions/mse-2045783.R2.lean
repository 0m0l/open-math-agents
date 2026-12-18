import OMAStatements.S_mse_2045783

/-! Credit: @bigdegenenergy. The even case reduces to cancellation under
negation modulo `n`; the odd case is the open remainder of Giuga's conjecture. -/

namespace OMA.R_mse_2045783_R2

/-- The only even candidate is two. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Even n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n = 2

/-- The odd case of Giuga's conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n.Prime

theorem even_case : H1 := by
  intro n hn he hd
  classical
  let _ : NeZero n := ⟨by omega⟩
  have ho : Odd (n - 1) := by
    obtain ⟨m, hm⟩ := he
    exact ⟨m - 1, by omega⟩
  let S : ZMod n := ∑ x : ZMod n, x ^ (n - 1)
  have hrange : (∑ k ∈ Finset.range n, (k : ZMod n) ^ (n - 1)) = S := by
    dsimp only [S]
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb hab
      have h := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  have hneg : -S = S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib]
    simpa only [Equiv.neg_apply, ho.neg_pow] using
      (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun x : ZMod n ↦ x ^ (n - 1)))
  have hs : 1 + S = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    rwa [hrange] at hz
  have htwo : (2 : ZMod n) = 0 := by
    linear_combination 2 * hs + hneg
  have hd2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).1 (by simpa using htwo)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_2045783.main := by
  intro h1 h2 n hn hd
  rcases Nat.even_or_odd n with he | ho
  · rw [h1 n hn he hd]
    exact Nat.prime_two
  · exact h2 n hn ho hd

end OMA.R_mse_2045783_R2
