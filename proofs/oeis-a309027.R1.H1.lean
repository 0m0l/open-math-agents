import OMAReductions.R_oeis_a309027_R1

-- Credit: @damred
/-!
The useful modulus is not fixed: take p+2. If p ≡ 3 mod 8 then
p+2 ≡ 5 mod 8, so the Jacobi symbol of -32 = (-2)^5 is -1.
But the cubic equation would make -32 a square modulo p+2.
-/

open NumberTheorySymbols

lemma A309027_no_cube (c : ℤ) (p : ℕ) (hp : p%8=3) :
    (p:ℤ)^3 ≠ 12*c^2+4*c+3 := by
  have hn : Odd (p+2) := Nat.odd_iff.mpr (by omega)
  have hj : J(-32 | p+2) = -1 := by
    rw [show (-32:ℤ)=(-2)^5 by decide, jacobiSym.pow_left, jacobiSym.at_neg_two hn,
      ZMod.χ₈'_nat_eq_if_mod_eight, show (p+2)%2=1 by omega, show (p+2)%8=5 by omega]
    norm_num
  intro he
  have hd : (↑(p+2:ℕ):ℤ) ∣ (6*c+1)^2+32 := by
    refine ⟨3*((p:ℤ)^2-2*p+4),?_⟩
    push_cast
    linear_combination -3*he
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at hz
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨6*(c:ZMod (p+2))+1,?_⟩
  push_cast
  linear_combination -hz

theorem OMA.solution : OMA.R_oeis_a309027_R1.H1 := by
  intro c p _ hp _ _ _
  exact A309027_no_cube c p hp
