import OMAStatements.S_mo_480781
import Mathlib

/-!
Group properties: multiplication, inversion, scalar multiples, subtraction and the bracket are
coordinatewise formulas (all by rfl on vec a b c), so x^n = n • x follows by integer induction
and the other three identities by comparing coordinates with ring.
Part two: w = (p,0,2) is not p • v since p does not divide 2; (0,0,2) is the bracket of
(1,0,0) and (0,1,0), so its image under a Lie map is a bracket, and a space of rank at most one
has only zero brackets; finally the first coordinate map to ZMod (p^3) is a Lie map sending
p • w to p^2, which is nonzero, and p^3 < p^4.
-/

open OMA.S_mo_480781 in
theorem OMA.solution : type_of% @OMA.S_mo_480781.main := by
  have hs : ∀ k a b c : ℤ, k • (vec a b c : H ℤ) = vec (k * a) (k * b) (k * c) :=
    fun _ _ _ _ => rfl
  have hm : ∀ a b c d e f : ℤ, (vec a b c : H ℤ) * vec d e f
      = vec (a + d) (b + e) (c + f + a * e - b * d) := fun _ _ _ _ _ _ => rfl
  have hinv : ∀ a b c : ℤ, (vec a b c : H ℤ)⁻¹ = vec (-a) (-b) (-c) := fun _ _ _ => rfl
  have hsub : ∀ a b c d e f : ℤ, (vec a b c : H ℤ) - vec d e f = vec (a - d) (b - e) (c - f) :=
    fun _ _ _ _ _ _ => rfl
  have hbr : ∀ a b c d e f : ℤ, bracket (vec a b c : H ℤ) (vec d e f)
      = vec 0 0 (2 * (a * e - b * d)) := fun _ _ _ _ _ _ => rfl
  have h1a : ∀ (n : ℤ) (x : H ℤ), x ^ n = n • x := by
    intro n x
    obtain ⟨a, b, c⟩ := x
    change (vec a b c : H ℤ) ^ n = n • vec a b c
    induction n with
    | zero => exact (zpow_zero _).trans (zero_smul ℤ (vec a b c : H ℤ)).symm
    | succ i ih =>
      rw [zpow_add_one, ih, hs, hs, hm]
      congr 1 <;> ring
    | pred i ih =>
      rw [zpow_sub_one, ih, hs, hs, hinv, hm]
      congr 1 <;> ring
  refine ⟨?_, ?_⟩
  · unfold groupProperties
    refine ⟨h1a, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨a, b, c⟩ := x
      change (vec (1 : ℤ) 0 0 : H ℤ) ^ a * (vec (0 : ℤ) 1 0 : H ℤ) ^ b
        * (vec (0 : ℤ) 0 1 : H ℤ) ^ (c - a * b) = vec a b c
      rw [h1a, h1a, h1a, hs, hs, hs, hm, hm]
      congr 1 <;> ring
    · intro x y z
      obtain ⟨a, b, c⟩ := x
      obtain ⟨d, e, f⟩ := y
      obtain ⟨g, h, i⟩ := z
      change bracket (vec a b c : H ℤ) (bracket (vec d e f : H ℤ) (vec g h i)) = vec 0 0 0
      rw [hbr, hbr]
      simp
    · intro x y
      obtain ⟨a, b, c⟩ := x
      obtain ⟨d, e, f⟩ := y
      change (2 : ℤ) • ((vec a b c : H ℤ) * vec d e f - vec a b c - vec d e f)
        = bracket (vec a b c : H ℤ) (vec d e f)
      rw [hm, hsub, hsub, hs, hbr]
      congr 1 <;> ring
  · intro p _ hp w
    have hp0 : 0 < p := by omega
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨v, hv⟩
      have h : (2 : ℤ) = p • v.2.2 := congrArg (fun t : H ℤ => t.2.2) hv
      rw [nsmul_eq_mul] at h
      have h3 : (p : ℤ) ∣ 2 := ⟨_, h⟩
      have h4 : p ∣ 2 := by exact_mod_cast h3
      have := Nat.le_of_dvd two_pos h4
      omega
    · intro A _ _ ψ hψ
      rw [Cardinal.two_le_iff_one_lt]
      by_contra h
      rw [not_lt] at h
      obtain ⟨v0, hv0⟩ := rank_le_one_iff.mp h
      apply hψ
      have e : ((0, 0, 2) : H (ZMod p)) = ⁅vec (1 : ZMod p) 0 0, vec 0 1 0⁆ := by
        show vec (0 : ZMod p) 0 2 = vec 0 0 (2 * (1 * 1 - 0 * 0))
        simp
      rw [e, LieHom.map_lie]
      obtain ⟨r, hr⟩ := hv0 (ψ (vec 1 0 0))
      obtain ⟨s, hs'⟩ := hv0 (ψ (vec 0 1 0))
      rw [← hr, ← hs', smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    · let _ : LieRing (ZMod (p ^ 3)) := LieRing.ofAssociativeRing
      refine ⟨{ toFun := (fun x => ((x.1 : ℤ) : ZMod (p ^ 3)))
                map_add' := ?_
                map_smul' := ?_
                map_lie' := ?_ }, ?_, ?_, ?_⟩
      · intro x y
        exact Int.cast_add _ _
      · intro m x
        show ((m * x.1 : ℤ) : ZMod (p ^ 3)) = m • ((x.1 : ℤ) : ZMod (p ^ 3))
        rw [Int.cast_mul, zsmul_eq_mul]
      · intro x y
        show ((0 : ℤ) : ZMod (p ^ 3)) = ((x.1 : ℤ) : ZMod (p ^ 3)) * ((y.1 : ℤ) : ZMod (p ^ 3))
          - ((y.1 : ℤ) : ZMod (p ^ 3)) * ((x.1 : ℤ) : ZMod (p ^ 3))
        rw [Int.cast_zero, mul_comm, sub_self]
      · show (((p • w).1 : ℤ) : ZMod (p ^ 3)) ≠ 0
        have e : (p • w).1 = p • (p : ℤ) := rfl
        rw [e, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← Nat.cast_mul, Ne,
          ZMod.natCast_eq_zero_iff]
        intro hd
        have h6 := Nat.le_of_dvd (Nat.mul_pos hp0 hp0) hd
        have h5 : p * p * 3 ≤ p * p * p := Nat.mul_le_mul_left _ hp
        nlinarith [Nat.mul_pos hp0 hp0]
      · exact Nat.card_zmod _
      · rw [Nat.card_zmod]
        exact Nat.pow_lt_pow_right (by omega) (by norm_num)
