import OMAReductions.R_oeis_a273432_R1_H4_R1
import Mathlib.Algebra.Quaternion

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

namespace A273432Norm

/-- The linear functional is the real part of right multiplication by
`1 + i - j`. Diagonalizing the three remaining coordinates gives ⟨1,3,6⟩. -/
private theorem norm_identity (x y z w s : ℤ) (height : x - y + z = s) :
    (s - 3*z)^2 + 3*(x+y)^2 + 6*w^2 + 2*s^2 = 6*(x^2 + y^2 + z^2 + w^2) := by
  let q : Quaternion ℤ := ⟨x, y, z, w⟩
  let u : Quaternion ℤ := ⟨1, 1, -1, 0⟩
  have product : q * u = ⟨s, w+x+y, w-x+z, w-y-z⟩ := by
    apply Quaternion.ext
    · exact (Quaternion.re_mul q u).trans (by dsimp [q, u]; linarith)
    · exact (Quaternion.imI_mul q u).trans (by dsimp [q, u]; ring)
    · exact (Quaternion.imJ_mul q u).trans (by dsimp [q, u]; ring)
    · exact (Quaternion.imK_mul q u).trans (by dsimp [q, u]; ring)
  have multiplicative := map_mul Quaternion.normSq q u
  rw [product] at multiplicative
  have squares := (Quaternion.normSq_def' (⟨s,w+x+y,w-x+z,w-y-z⟩ : Quaternion ℤ)).symm.trans
    (multiplicative.trans (congrArg₂ (· * ·) (Quaternion.normSq_def' q) (Quaternion.normSq_def' u)))
  dsimp [q, u] at squares
  calc
    _ = 2*(s^2 + (w+x+y)^2 + (w-x+z)^2 + (w-y-z)^2) := by rw [← height]; ring
    _ = _ := by linarith only [squares]

/-- Divide the inverse transformation by three and by two. Its parity condition
follows from the norm equation modulo two. -/
private theorem lift_signed (n s D B W : ℤ) (hs : 0 < s) (hs' : s ≤ 2)
    (hN : D^2 + 3*B^2 + 6*W^2 + 2*s^2 = 6*n)
    (low : -B ≤ D) (high : D ≤ B) (sign : -2*s ≤ D) (res : D % 3 = s % 3) :
    ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      n = x^2 + y^2 + z^2 + w^2 ∧ x-y+z = s := by
  have eq2 := congrArg (fun m : ℤ => (m : ZMod 2)) hN
  push_cast at eq2
  have parity : ∀ d b w t m : ZMod 2,
      d^2 + 3*b^2 + 6*w^2 + 2*t^2 = 6*m → d = b := by decide
  have hpar := (ZMod.intCast_eq_intCast_iff' D B 2).mp (parity _ _ _ _ _ eq2)
  let z := (s-D)/3
  let x := (B+s-z)/2
  let y := (B-s+z)/2
  have hz : 3*z = s-D := by dsimp [z]; omega
  have hx : 2*x = B+s-z := by dsimp [x]; omega
  have hy : 2*y = B-s+z := by dsimp [y]; omega
  have hheight : x-y+z = s := by omega
  have hsum : x+y = B := by omega
  refine ⟨x, y, z, W, by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, ?_, hheight⟩
  have norm := norm_identity x y z W s hheight
  rw [hsum, show s-3*z = D by omega] at norm
  linarith only [hN, norm]

/-- Among the two signed coordinates `-y,z`, put the smaller one first. Then
`D = s - 3z` satisfies `|D| ≤ x+y`, and the ordering gives `D ≥ -2s`. -/
private theorem extract (n s : ℕ) (x y z w : ℤ)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hz : |z| ≤ x) (horder : -y ≤ z)
    (hN : (n : ℤ) = x^2 + y^2 + z^2 + w^2) (height : x-y+z = (s : ℤ)) :
    ∃ A B W : ℕ, A^2 + 3*B^2 + 6*W^2 + 2*s^2 = 6*n ∧
      A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2*s) := by
  let D := (s : ℤ) - 3*z
  have hB : 0 ≤ x+y := by omega
  have bound : |D| ≤ x+y := by
    obtain ⟨_, hz'⟩ := abs_le.mp hz
    dsimp [D]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have norm := norm_identity x y z w s height
  refine ⟨D.natAbs, (x+y).toNat, w.natAbs, ?_, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa [D, Int.toNat_of_nonneg hB, sq_abs, hN] using norm
  · exact_mod_cast (show (D.natAbs : ℤ) ≤ ((x+y).toNat : ℤ) by
      simpa [Int.toNat_of_nonneg hB] using bound)
  · by_cases hd : 0 ≤ D
    · left
      have e : (D.natAbs : ℤ) = D := by simp [abs_of_nonneg hd]
      dsimp [D] at e
      omega
    · right
      have e : (D.natAbs : ℤ) = -D := by simp [abs_of_neg (lt_of_not_ge hd)]
      dsimp [D] at e
      omega

theorem transfer : OMA.R_oeis_a273432_R1_H4_R1.H3 := by
  intro n s hs hs'
  constructor
  · rintro ⟨A, B, W, hN, hAB, hsign⟩
    have e : (A : ℤ)^2 + 3*(B : ℤ)^2 + 6*(W : ℤ)^2 + 2*(s : ℤ)^2 = 6*(n : ℤ) := by
      exact_mod_cast hN
    by_cases h : A % 3 = s % 3
    · exact lift_signed n s A B W (by omega) (by omega) e (by omega) (by omega)
        (by omega) (by omega)
    · have eq3 := congrArg (fun m : ℤ => (m : ZMod 3)) e
      push_cast at eq3
      have residues : ∀ a b w t m : ZMod 3,
          a^2 + 3*b^2 + 6*w^2 + 2*t^2 = 6*m → a = t ∨ -a = t := by decide
      have alternatives := residues _ _ _ _ _ eq3
      have neg : - (A : ZMod 3) = s :=
        alternatives.resolve_left (fun h' => h ((ZMod.natCast_eq_natCast_iff' A s 3).mp h'))
      have res : (-(A : ℤ)) % 3 = (s : ℤ) % 3 :=
        (ZMod.intCast_eq_intCast_iff' _ _ 3).mp (by simpa using neg)
      exact lift_signed n s (-(A : ℤ)) B W (by omega) (by omega) (by simpa using e)
        (by omega) (by omega) (by omega) res
  · rintro ⟨x, y, z, w, hy, hyx, hz, hN, height⟩
    by_cases h : -y ≤ z
    · exact extract n s x y z w hy hyx hz h hN height
    · obtain ⟨hz', _⟩ := abs_le.mp hz
      exact extract n s x (-z) (-y) w (by omega) (by omega)
        (by simpa [abs_of_nonneg hy] using hyx) (by omega)
        (by rw [hN]; ring) (by omega)

end A273432Norm

theorem OMA.solution : OMA.R_oeis_a273432_R1_H4_R1.H3 :=
  A273432Norm.transfer
