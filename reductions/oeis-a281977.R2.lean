import OMAStatements.S_oeis_a281977

-- Reduction oeis-a281977.R2 of A281977: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers such that both x and -7*x - 8*y + 8*z + 16*w 
-- Credit: @bravehon8690
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a281977_R2
/-- For n not divisible by eight, seek a binary quadratic representation
in the cone that enforces the three nonnegative coordinates. -/
def H1 : Prop := ∀ n : ℕ, ¬ 8 ∣ n → ∃ u v T A B : ℤ,
    8*T = 7*u^2 + v^2 ∧ 6*(n:ℤ) = 6*u^4 + T^2 + 3*A^2 + 2*B^2 ∧
    3 ∣ T+B ∧ A % 2 = T % 2 ∧ 0 ≤ T+B ∧ -3*A ≤ T-2*B ∧ T-2*B ≤ 3*A

/-- At valuation exactly three, remove the forced factors from all four
coordinates. The first fourth power is then weighted by 4. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ∃ u Y Z W : ℕ,
    4*u^4 + Y^2 + Z^2 + W^2 = 2*m ∧
    IsSquare (4*(-(Y:ℤ) + Z + 2*W) - 7*(u:ℤ)^2)

lemma reconstruct {n : ℕ} {u v T A B : ℤ}
    (ht : 8*T = 7*u^2 + v^2)
    (hn : 6*(n:ℤ) = 6*u^4 + T^2 + 3*A^2 + 2*B^2)
    (h3 : 3 ∣ T+B) (h2 : A % 2 = T % 2)
    (hw : 0 ≤ T+B) (hy : -3*A ≤ T-2*B) (hz : T-2*B ≤ 3*A) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
      IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
  let w := ((T+B)/3).toNat
  let y := ((3*A-T+2*B)/6).toNat
  let z := ((3*A+T-2*B)/6).toNat
  have e1 : T = -(y:ℤ)+z+2*w := by unfold y z w; omega
  have e2 : A = (y:ℤ)+z := by unfold y z; omega
  have e3 : B = (y:ℤ)-z+w := by unfold y z w; omega
  rw [e1] at ht hn
  rw [e2,e3] at hn
  refine ⟨u.natAbs^2,y,z,w,?_,⟨u.natAbs, by ring⟩,v,?_⟩
  · zify
    rw [sq_abs]
    apply mul_left_cancel₀ (by norm_num : (6:ℤ) ≠ 0)
    linear_combination -hn
  · push_cast
    rw [sq_abs]
    linear_combination ht

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281977.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · exact ⟨0,0,0,0,by simp [h0],⟨0,rfl⟩,⟨0,by norm_num⟩⟩
    by_cases h16 : 16 ∣ n
    · obtain ⟨m,rfl⟩ := h16
      obtain ⟨x,y,z,w,hs,⟨u,hu⟩,⟨v,hv⟩⟩ := ih m (by omega)
      refine ⟨4*x,4*y,4*z,4*w,?_,⟨2*u,?_⟩,2*v,?_⟩
      · linear_combination 16*hs
      · rw [hu]; ring
      · push_cast
        linear_combination 4*hv
    by_cases h8 : 8 ∣ n
    · obtain ⟨m,rfl⟩ := h8
      have hm : Odd m := by refine ⟨m/2,?_⟩; omega
      obtain ⟨u,Y,Z,W,hs,⟨v,hv⟩⟩ := h2 m hm
      refine ⟨4*u^2,2*Y,2*Z,2*W,?_,⟨2*u, by ring⟩,2*v,?_⟩
      · linear_combination 4*hs
      · push_cast
        linear_combination 4*hv
    obtain ⟨u,v,T,A,B,ht,hn,h3,hpar,hw,hy,hz⟩ := h1 n h8
    exact reconstruct ht hn h3 hpar hw hy hz

end OMA.R_oeis_a281977_R2
