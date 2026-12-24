import OMAReductions.R_mo_152889_R2_H1_R1
import Mathlib

/-!
# Congruence transfers for the discriminant 232 forms of Jagy

Following the matrix method of @Oceanswave in mo-152889.R2, we use
integer matrices M whose application multiplies the target value by D^2.
The new pairs of primes are (7,13), (5,13) and (5,7), giving the three families
in the statement. Each direction is proved without a restriction at 3.

For a prime p, the relevant linear conditions are the planes orthogonal
to isotropic vectors for the polar form modulo p. When the source value is
a nonsquare at p, a vector belongs to two of these planes. The tables here
verify the precise disjunctions needed directly. Conjunctions of two
congruences allow the use of transfers of denominator equal to the product
of the primes, or twice that product after the parity test.

The table lemmas cover just one prime each. The rows lemmas lift the
finite computations to arbitrary integers, and the remaining lemmas
remove the direct transfers. Each branch of the final case splits
either provides a specific integral representation or yields both of
the congruences needed for a rotation and its inverse. The argument
with the two rotations follows the descent of PR 270365. Here the
new input is that the two-prime table for 5 and 7 forces exactly
those congruences.
-/

open OMA.S_mo_152889
namespace JagyPairs

private theorem viaA (x y z D a b c d e f g h i : ℤ) (pos : 0 < D)
    (norm : ∀ r s t : ℤ, Q₂ (a*r+b*s+c*t) (d*r+e*s+f*t) (g*r+h*s+i*t) = D^2 * Q₁ r s t)
    (u : D ∣ a*x+b*y+c*z) (v : D ∣ d*x+e*y+f*z) (w : D ∣ g*x+h*y+i*z) :
    Q₁ x y z ∈ Rep Q₂ := by
  obtain ⟨r, hr⟩ := u
  obtain ⟨s, hs⟩ := v
  obtain ⟨t, ht⟩ := w
  refine ⟨r,s,t,?_⟩
  have E := norm x y z
  have scale : Q₂ (D*r) (D*s) (D*t) = D^2 * Q₂ r s t := by unfold Q₂; ring
  rw [hr,hs,ht,scale] at E
  exact mul_left_cancel₀ (show D^2 ≠ 0 by positivity) E

private theorem parityA (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂) : (2 ∣ x + z) := by
  by_contra hn
  have E : (2 ∣ x + y + z) ∨ (2 ∣ y) := by omega
  apply miss
  rcases E with h|h
  · exact viaA x y z 2 1 1 3 1 (-1) (-1) (-1) (-1) 1 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  exact viaA x y z 2 2 1 0 0 (-1) 2 0 (-1) (-2) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableA7 : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 → ∀ z : ℕ, z < 7 →
    (Q₁ x y z % 7 = 0 ∨ Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6) →
    (7 ∣ z) ∨
    (7 ∣ x + 4*y) ∨
    (7 ∣ x + 6*z) ∨
    (7 ∣ x + y + 3*z) ∨
    (7 ∣ y + 3*z) ∨
    (7 ∣ x + 3*y + 6*z) ∨
    ((7 ∣ x + 2*y + 4*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    (Q₁ x y z % 7 = 0 ∧ ((7 ∣ x + 2*y + 4*z) ∨ (7 ∣ x + 5*y + 4*z))) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsA7 (x y z : ℤ)
    (h : (Q₁ x y z % 7 = 0 ∨ Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6)) :
    (7 ∣ z) ∨
    (7 ∣ x + 4*y) ∨
    (7 ∣ x + 6*z) ∨
    (7 ∣ x + y + 3*z) ∨
    (7 ∣ y + 3*z) ∨
    (7 ∣ x + 3*y + 6*z) ∨
    ((7 ∣ x + 2*y + 4*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    (Q₁ x y z % 7 = 0 ∧ ((7 ∣ x + 2*y + 4*z) ∨ (7 ∣ x + 5*y + 4*z))) := by
  let a := (x % 7).toNat
  let b := (y % 7).toNat
  let c := (z % 7).toNat
  have xa : x % 7 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 7 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 7 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₁ x y z ≡ Q₁ a b c [ZMOD 7] := by
    have X : x ≡ (a : ℤ) [ZMOD 7] := xa ▸ (Int.mod_modEq x 7).symm
    have Y : y ≡ (b : ℤ) [ZMOD 7] := yb ▸ (Int.mod_modEq y 7).symm
    have Z : z ≡ (c : ℤ) [ZMOD 7] := zc ▸ (Int.mod_modEq z 7).symm
    unfold Q₁
    gcongr
  change Q₁ x y z % 7 = Q₁ a b c % 7 at he
  rw [he] at h
  have choices := tableA7 a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (7 ∣ z) ↔ (7 ∣ c) := by omega
  have l1 : (7 ∣ x + 4*y) ↔ (7 ∣ a + 4*b) := by omega
  have l2 : (7 ∣ x + 6*z) ↔ (7 ∣ a + 6*c) := by omega
  have l3 : (7 ∣ x + y + 3*z) ↔ (7 ∣ a + b + 3*c) := by omega
  have l4 : (7 ∣ y + 3*z) ↔ (7 ∣ b + 3*c) := by omega
  have l5 : (7 ∣ x + 3*y + 6*z) ↔ (7 ∣ a + 3*b + 6*c) := by omega
  have l6 : (7 ∣ x + 2*y + 4*z) ↔ (7 ∣ a + 2*b + 4*c) := by omega
  have l7 : (7 ∣ x + 5*y + 4*z) ↔ (7 ∣ a + 5*b + 4*c) := by omega
  simp only [he, l0, l1, l2, l3, l4, l5, l6, l7]
  exact choices

private theorem remainingA7 (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂)
    (h : (Q₁ x y z % 7 = 0 ∨ Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6)) :
    ((7 ∣ y + 3*z)) ∨
    ((7 ∣ x + 3*y + 6*z)) ∨
    ((7 ∣ x + 2*y + 4*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    (Q₁ x y z % 7 = 0 ∧ (7 ∣ x + 2*y + 4*z)) ∨
    (Q₁ x y z % 7 = 0 ∧ (7 ∣ x + 5*y + 4*z)) := by
  have hr := parityA x y z miss
  rcases rowsA7 x y z h with h|h|h|h|h|h|h|⟨he,h|h⟩
  · exact (miss (viaA x y z 14 7 14 9 (-7) 0 (-17) (-7) 0 11 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 14 (-1) (-4) 21 (-9) 6 (-7) 9 8 7 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 7 4 7 3 (-6) 0 (-1) 1 0 (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 7 5 (-2) (-6) (-4) 3 (-5) 4 4 5 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he,h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨he,h⟩))))

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableA13 : ∀ x : ℕ, x < 13 → ∀ y : ℕ, y < 13 → ∀ z : ℕ, z < 13 →
    (Q₁ x y z % 13 = 0 ∨ Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11) →
    (13 ∣ x + 10*y + 3*z) ∨
    (13 ∣ x + 12*y + z) ∨
    (13 ∣ x + 4*y + 5*z) ∨
    (13 ∣ x + 8*y + 9*z) ∨
    (13 ∣ x + 10*y + 4*z) ∨
    (13 ∣ x + 7*y) ∨
    (13 ∣ x + 5*y) ∨
    (13 ∣ x + 12*y + 2*z) ∨
    (13 ∣ x + y + 3*z) ∨
    (13 ∣ x + y + 9*z) ∨
    (13 ∣ x + 4*y + z) ∨
    (13 ∣ x + 8*y + 2*z) ∨
    ((13 ∣ x + 2*y + 5*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    (Q₁ x y z % 13 = 0 ∧ ((13 ∣ x + 2*y + 5*z) ∨ (13 ∣ x + 5*y + 4*z))) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsA13 (x y z : ℤ)
    (h : (Q₁ x y z % 13 = 0 ∨ Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11)) :
    (13 ∣ x + 10*y + 3*z) ∨
    (13 ∣ x + 12*y + z) ∨
    (13 ∣ x + 4*y + 5*z) ∨
    (13 ∣ x + 8*y + 9*z) ∨
    (13 ∣ x + 10*y + 4*z) ∨
    (13 ∣ x + 7*y) ∨
    (13 ∣ x + 5*y) ∨
    (13 ∣ x + 12*y + 2*z) ∨
    (13 ∣ x + y + 3*z) ∨
    (13 ∣ x + y + 9*z) ∨
    (13 ∣ x + 4*y + z) ∨
    (13 ∣ x + 8*y + 2*z) ∨
    ((13 ∣ x + 2*y + 5*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    (Q₁ x y z % 13 = 0 ∧ ((13 ∣ x + 2*y + 5*z) ∨ (13 ∣ x + 5*y + 4*z))) := by
  let a := (x % 13).toNat
  let b := (y % 13).toNat
  let c := (z % 13).toNat
  have xa : x % 13 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 13 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 13 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₁ x y z ≡ Q₁ a b c [ZMOD 13] := by
    have X : x ≡ (a : ℤ) [ZMOD 13] := xa ▸ (Int.mod_modEq x 13).symm
    have Y : y ≡ (b : ℤ) [ZMOD 13] := yb ▸ (Int.mod_modEq y 13).symm
    have Z : z ≡ (c : ℤ) [ZMOD 13] := zc ▸ (Int.mod_modEq z 13).symm
    unfold Q₁
    gcongr
  change Q₁ x y z % 13 = Q₁ a b c % 13 at he
  rw [he] at h
  have choices := tableA13 a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (13 ∣ x + 10*y + 3*z) ↔ (13 ∣ a + 10*b + 3*c) := by omega
  have l1 : (13 ∣ x + 12*y + z) ↔ (13 ∣ a + 12*b + c) := by omega
  have l2 : (13 ∣ x + 4*y + 5*z) ↔ (13 ∣ a + 4*b + 5*c) := by omega
  have l3 : (13 ∣ x + 8*y + 9*z) ↔ (13 ∣ a + 8*b + 9*c) := by omega
  have l4 : (13 ∣ x + 10*y + 4*z) ↔ (13 ∣ a + 10*b + 4*c) := by omega
  have l5 : (13 ∣ x + 7*y) ↔ (13 ∣ a + 7*b) := by omega
  have l6 : (13 ∣ x + 5*y) ↔ (13 ∣ a + 5*b) := by omega
  have l7 : (13 ∣ x + 12*y + 2*z) ↔ (13 ∣ a + 12*b + 2*c) := by omega
  have l8 : (13 ∣ x + y + 3*z) ↔ (13 ∣ a + b + 3*c) := by omega
  have l9 : (13 ∣ x + y + 9*z) ↔ (13 ∣ a + b + 9*c) := by omega
  have l10 : (13 ∣ x + 4*y + z) ↔ (13 ∣ a + 4*b + c) := by omega
  have l11 : (13 ∣ x + 8*y + 2*z) ↔ (13 ∣ a + 8*b + 2*c) := by omega
  have l12 : (13 ∣ x + 2*y + 5*z) ↔ (13 ∣ a + 2*b + 5*c) := by omega
  have l13 : (13 ∣ x + 5*y + 4*z) ↔ (13 ∣ a + 5*b + 4*c) := by omega
  simp only [he, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13]
  exact choices

private theorem remainingA13 (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂)
    (h : (Q₁ x y z % 13 = 0 ∨ Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11)) :
    ((13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y + z)) ∨
    ((13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + 2*y + 5*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    (Q₁ x y z % 13 = 0 ∧ (13 ∣ x + 2*y + 5*z)) ∨
    (Q₁ x y z % 13 = 0 ∧ (13 ∣ x + 5*y + 4*z)) := by
  have hr := parityA x y z miss
  rcases rowsA13 x y z h with h|h|h|h|h|h|h|h|h|h|h|h|h|⟨he,h|h⟩
  · exact (miss (viaA x y z 26 (-11) 20 19 (-11) (-6) (-33) 17 14 (-1) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 2 11 15 (-3) 3 (-16) (-9) (-4) 4 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 14 4 5 (-5) 6 (-12) 1 (-9) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 26 (-5) (-14) 33 21 12 7 1 (-18) (-17) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 4 14 3 (-3) (-4) 14 (-9) 1 (-10) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 26 17 2 39 1 20 (-13) (-17) (-2) 13 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 2 10 (-13) (-11) (-3) 0 4 7 13 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 7 (-7) (-12) 7 6 14 (-4) (-9) 5 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 14 1 3 (-3) 10 4 (-1) (-1) (-16) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he,h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨he,h⟩)))))

private theorem useA70_13_0 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ y + 3*z)) (hq : (13 ∣ x + y + 9*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 119 (-76) 213 7 (-58) (-223) (-119) (-80) 47 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA70_13_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ y + 3*z)) (hq : (13 ∣ x + 2*y + 5*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 (-35) (-44) 267 147 (-18) (-19) 7 144 61 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA70_13_2 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ y + 3*z)) (hq : (13 ∣ x + 4*y + z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 49 92 10 49 (-51) 36 (-28) 18 89 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA70_13_3 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ y + 3*z)) (hq : (13 ∣ x + 5*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 77 190 87 77 (-96) 139 (-119) 16 83 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA70_13_4 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ y + 3*z)) (hq : (13 ∣ x + 8*y + 2*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 14 (-5) (-141) (-77) (-18) 2 28 (-62) 17 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA71_13_0 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 2*y + 4*z)) (hq : (13 ∣ x + y + 9*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 131 (-116) (-43) 63 154 21 (-73) (-34) (-215) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA71_13_2 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 2*y + 4*z)) (hq : (13 ∣ x + 4*y + z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 62 40 (-81) 28 21 119 (-47) 46 (-34) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA71_13_3 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 2*y + 4*z)) (hq : (13 ∣ x + 5*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 181 (-44) 87 (-37) 10 (-239) (-61) (-136) 29 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA71_13_4 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 2*y + 4*z)) (hq : (13 ∣ x + 8*y + 2*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 25 148 219 (-63) 42 (-217) (-113) (-72) 73 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA72_13_0 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 3*y + 6*z)) (hq : (13 ∣ x + y + 9*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 (-127) (-10) 183 (-75) (-36) (-233) 45 (-124) 67 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA72_13_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 3*y + 6*z)) (hq : (13 ∣ x + 2*y + 5*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 41 95 36 54 (-48) 23 (-9) 8 (-110) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA72_13_2 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 3*y + 6*z)) (hq : (13 ∣ x + 4*y + z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 59 184 137 85 (-102) 111 61 36 (-173) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA72_13_3 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 3*y + 6*z)) (hq : (13 ∣ x + 5*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 58 (-22) (-93) 32 (-9) 115 17 72 (-10) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA72_13_4 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 3*y + 6*z)) (hq : (13 ∣ x + 8*y + 2*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 83 (-38) 36 (-54) (-29) 61 (-18) (-40) (-101) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA73_13_0 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 5*y + 4*z)) (hq : (13 ∣ x + y + 9*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 61 74 (-36) (-70) 21 7 (-10) (-36) (-103) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA73_13_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 5*y + 4*z)) (hq : (13 ∣ x + 2*y + 5*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 67 (-22) 114 (-69) 5 32 (-8) (-68) (-53) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA73_13_2 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 5*y + 4*z)) (hq : (13 ∣ x + 4*y + z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 182 (-19) 80 267 147 42 (-35) (-81) 92 (-107) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA73_13_4 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (7 ∣ x + 5*y + 4*z)) (hq : (13 ∣ x + 8*y + 2*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 91 22 (-58) 109 21 77 42 (-72) (-17) (-1) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- Neither of the two uncovered pairs shares a coordinate with the other.
At least one modulus gives two distinct choices, so a transfer exists. -/
private theorem fromA (x y z : ℤ)
    (hp : (Q₁ x y z % 7 = 0 ∨ Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6)) (hq : (Q₁ x y z % 13 = 0 ∨ Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11))
    (hne : ¬ 91 ∣ Q₁ x y z) : Q₁ x y z ∈ Rep Q₂ := by
  by_contra miss
  have hr := parityA x y z miss
  have lhs := remainingA7 x y z miss hp
  have rhs := remainingA13 x y z miss hq
  clear hp hq
  apply miss
  rcases lhs with u0|u0|⟨u0,u1⟩|⟨hzu,u0⟩|⟨hzu,u0⟩ <;>
    rcases rhs with v0|v0|v0|⟨v0,v1⟩|⟨hzv,v0⟩|⟨hzv,v0⟩
  · exact useA70_13_0 x y z hr u0 v0
  · exact useA70_13_2 x y z hr u0 v0
  · exact useA70_13_4 x y z hr u0 v0
  · exact useA70_13_1 x y z hr u0 v0
  · exact useA70_13_1 x y z hr u0 v0
  · exact useA70_13_3 x y z hr u0 v0
  · exact useA72_13_0 x y z hr u0 v0
  · exact useA72_13_2 x y z hr u0 v0
  · exact useA72_13_4 x y z hr u0 v0
  · exact useA72_13_1 x y z hr u0 v0
  · exact useA72_13_1 x y z hr u0 v0
  · exact useA72_13_3 x y z hr u0 v0
  · exact useA71_13_0 x y z hr u0 v0
  · exact useA71_13_2 x y z hr u0 v0
  · exact useA71_13_4 x y z hr u0 v0
  · exact useA71_13_3 x y z hr u0 v1
  · exact useA73_13_1 x y z hr u1 v0
  · exact useA71_13_3 x y z hr u0 v0
  · exact useA71_13_0 x y z hr u0 v0
  · exact useA71_13_2 x y z hr u0 v0
  · exact useA71_13_4 x y z hr u0 v0
  · exact useA71_13_3 x y z hr u0 v1
  · exact (hne (by omega)).elim
  · exact (hne (by omega)).elim
  · exact useA73_13_0 x y z hr u0 v0
  · exact useA73_13_2 x y z hr u0 v0
  · exact useA73_13_4 x y z hr u0 v0
  · exact useA73_13_1 x y z hr u0 v0
  · exact (hne (by omega)).elim
  · exact (hne (by omega)).elim

private theorem viaB (x y z D a b c d e f g h i : ℤ) (pos : 0 < D)
    (norm : ∀ r s t : ℤ, Q₁ (a*r+b*s+c*t) (d*r+e*s+f*t) (g*r+h*s+i*t) = D^2 * Q₂ r s t)
    (u : D ∣ a*x+b*y+c*z) (v : D ∣ d*x+e*y+f*z) (w : D ∣ g*x+h*y+i*z) :
    Q₂ x y z ∈ Rep Q₁ := by
  obtain ⟨r, hr⟩ := u
  obtain ⟨s, hs⟩ := v
  obtain ⟨t, ht⟩ := w
  refine ⟨r,s,t,?_⟩
  have E := norm x y z
  have scale : Q₁ (D*r) (D*s) (D*t) = D^2 * Q₁ r s t := by unfold Q₁; ring
  rw [hr,hs,ht,scale] at E
  exact mul_left_cancel₀ (show D^2 ≠ 0 by positivity) E

private theorem parityB (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁) : (2 ∣ x + y) := by
  by_contra hn
  have E : (2 ∣ x + z) ∨ (2 ∣ y + z) := by omega
  apply miss
  rcases E with h|h
  · exact viaB x y z 2 1 2 (-1) 0 (-2) (-2) 1 0 1 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)
  exact viaB x y z 2 2 1 1 0 (-2) (-2) 0 1 (-1) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableB7 : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 → ∀ z : ℕ, z < 7 →
    (Q₂ x y z % 7 = 0 ∨ Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6) →
    (7 ∣ x + z) ∨
    (7 ∣ x) ∨
    (7 ∣ y + 6*z) ∨
    (7 ∣ x + y + 5*z) ∨
    (7 ∣ y + 2*z) ∨
    (7 ∣ x + 4*y + 5*z) ∨
    ((7 ∣ x + y + 4*z) ∧ (7 ∣ x + 4*y)) ∨
    (Q₂ x y z % 7 = 0 ∧ ((7 ∣ x + y + 4*z) ∨ (7 ∣ x + 4*y))) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsB7 (x y z : ℤ)
    (h : (Q₂ x y z % 7 = 0 ∨ Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6)) :
    (7 ∣ x + z) ∨
    (7 ∣ x) ∨
    (7 ∣ y + 6*z) ∨
    (7 ∣ x + y + 5*z) ∨
    (7 ∣ y + 2*z) ∨
    (7 ∣ x + 4*y + 5*z) ∨
    ((7 ∣ x + y + 4*z) ∧ (7 ∣ x + 4*y)) ∨
    (Q₂ x y z % 7 = 0 ∧ ((7 ∣ x + y + 4*z) ∨ (7 ∣ x + 4*y))) := by
  let a := (x % 7).toNat
  let b := (y % 7).toNat
  let c := (z % 7).toNat
  have xa : x % 7 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 7 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 7 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₂ x y z ≡ Q₂ a b c [ZMOD 7] := by
    have X : x ≡ (a : ℤ) [ZMOD 7] := xa ▸ (Int.mod_modEq x 7).symm
    have Y : y ≡ (b : ℤ) [ZMOD 7] := yb ▸ (Int.mod_modEq y 7).symm
    have Z : z ≡ (c : ℤ) [ZMOD 7] := zc ▸ (Int.mod_modEq z 7).symm
    unfold Q₂
    gcongr
  change Q₂ x y z % 7 = Q₂ a b c % 7 at he
  rw [he] at h
  have choices := tableB7 a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (7 ∣ x + z) ↔ (7 ∣ a + c) := by omega
  have l1 : (7 ∣ x) ↔ (7 ∣ a) := by omega
  have l2 : (7 ∣ y + 6*z) ↔ (7 ∣ b + 6*c) := by omega
  have l3 : (7 ∣ x + y + 5*z) ↔ (7 ∣ a + b + 5*c) := by omega
  have l4 : (7 ∣ y + 2*z) ↔ (7 ∣ b + 2*c) := by omega
  have l5 : (7 ∣ x + 4*y + 5*z) ↔ (7 ∣ a + 4*b + 5*c) := by omega
  have l6 : (7 ∣ x + y + 4*z) ↔ (7 ∣ a + b + 4*c) := by omega
  have l7 : (7 ∣ x + 4*y) ↔ (7 ∣ a + 4*b) := by omega
  simp only [he, l0, l1, l2, l3, l4, l5, l6, l7]
  exact choices

private theorem remainingB7 (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁)
    (h : (Q₂ x y z % 7 = 0 ∨ Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6)) :
    ((7 ∣ y + 2*z)) ∨
    ((7 ∣ x + 4*y + 5*z)) ∨
    ((7 ∣ x + y + 4*z) ∧ (7 ∣ x + 4*y)) ∨
    (Q₂ x y z % 7 = 0 ∧ (7 ∣ x + y + 4*z)) ∨
    (Q₂ x y z % 7 = 0 ∧ (7 ∣ x + 4*y)) := by
  have hr := parityB x y z miss
  rcases rowsB7 x y z h with h|h|h|h|h|h|h|⟨he,h|h⟩
  · exact (miss (viaB x y z 14 (-9) (-7) (-16) 10 14 (-4) 5 (-7) (-2) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 14 (-1) 7 (-14) 0 14 14 (-9) (-7) 0 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 7 0 (-8) 1 7 5 2 0 (-1) (-6) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 7 5 (-2) 4 0 7 7 (-4) (-4) 1 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he,h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨he,h⟩))))

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableB13 : ∀ x : ℕ, x < 13 → ∀ y : ℕ, y < 13 → ∀ z : ℕ, z < 13 →
    (Q₂ x y z % 13 = 0 ∨ Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11) →
    (13 ∣ x + 12*y + 7*z) ∨
    (13 ∣ x + 9*y + 7*z) ∨
    (13 ∣ x + 2*y + z) ∨
    (13 ∣ x + 5*y + 2*z) ∨
    (13 ∣ x) ∨
    (13 ∣ x + 12*y + 8*z) ∨
    (13 ∣ x + 10*y + z) ∨
    (13 ∣ x + 2*y + 2*z) ∨
    (13 ∣ x + y + 11*z) ∨
    (13 ∣ x + 11*z) ∨
    (13 ∣ x + 4*y + 8*z) ∨
    (13 ∣ x + 10*y + 9*z) ∨
    ((13 ∣ x + 4*y) ∧ (13 ∣ x + y + 9*z)) ∨
    (Q₂ x y z % 13 = 0 ∧ ((13 ∣ x + 4*y) ∨ (13 ∣ x + y + 9*z))) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsB13 (x y z : ℤ)
    (h : (Q₂ x y z % 13 = 0 ∨ Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11)) :
    (13 ∣ x + 12*y + 7*z) ∨
    (13 ∣ x + 9*y + 7*z) ∨
    (13 ∣ x + 2*y + z) ∨
    (13 ∣ x + 5*y + 2*z) ∨
    (13 ∣ x) ∨
    (13 ∣ x + 12*y + 8*z) ∨
    (13 ∣ x + 10*y + z) ∨
    (13 ∣ x + 2*y + 2*z) ∨
    (13 ∣ x + y + 11*z) ∨
    (13 ∣ x + 11*z) ∨
    (13 ∣ x + 4*y + 8*z) ∨
    (13 ∣ x + 10*y + 9*z) ∨
    ((13 ∣ x + 4*y) ∧ (13 ∣ x + y + 9*z)) ∨
    (Q₂ x y z % 13 = 0 ∧ ((13 ∣ x + 4*y) ∨ (13 ∣ x + y + 9*z))) := by
  let a := (x % 13).toNat
  let b := (y % 13).toNat
  let c := (z % 13).toNat
  have xa : x % 13 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 13 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 13 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₂ x y z ≡ Q₂ a b c [ZMOD 13] := by
    have X : x ≡ (a : ℤ) [ZMOD 13] := xa ▸ (Int.mod_modEq x 13).symm
    have Y : y ≡ (b : ℤ) [ZMOD 13] := yb ▸ (Int.mod_modEq y 13).symm
    have Z : z ≡ (c : ℤ) [ZMOD 13] := zc ▸ (Int.mod_modEq z 13).symm
    unfold Q₂
    gcongr
  change Q₂ x y z % 13 = Q₂ a b c % 13 at he
  rw [he] at h
  have choices := tableB13 a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (13 ∣ x + 12*y + 7*z) ↔ (13 ∣ a + 12*b + 7*c) := by omega
  have l1 : (13 ∣ x + 9*y + 7*z) ↔ (13 ∣ a + 9*b + 7*c) := by omega
  have l2 : (13 ∣ x + 2*y + z) ↔ (13 ∣ a + 2*b + c) := by omega
  have l3 : (13 ∣ x + 5*y + 2*z) ↔ (13 ∣ a + 5*b + 2*c) := by omega
  have l4 : (13 ∣ x) ↔ (13 ∣ a) := by omega
  have l5 : (13 ∣ x + 12*y + 8*z) ↔ (13 ∣ a + 12*b + 8*c) := by omega
  have l6 : (13 ∣ x + 10*y + z) ↔ (13 ∣ a + 10*b + c) := by omega
  have l7 : (13 ∣ x + 2*y + 2*z) ↔ (13 ∣ a + 2*b + 2*c) := by omega
  have l8 : (13 ∣ x + y + 11*z) ↔ (13 ∣ a + b + 11*c) := by omega
  have l9 : (13 ∣ x + 11*z) ↔ (13 ∣ a + 11*c) := by omega
  have l10 : (13 ∣ x + 4*y + 8*z) ↔ (13 ∣ a + 4*b + 8*c) := by omega
  have l11 : (13 ∣ x + 10*y + 9*z) ↔ (13 ∣ a + 10*b + 9*c) := by omega
  have l12 : (13 ∣ x + 4*y) ↔ (13 ∣ a + 4*b) := by omega
  have l13 : (13 ∣ x + y + 9*z) ↔ (13 ∣ a + b + 9*c) := by omega
  simp only [he, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13]
  exact choices

private theorem remainingB13 (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁)
    (h : (Q₂ x y z % 13 = 0 ∨ Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11)) :
    ((13 ∣ x + 11*z)) ∨
    ((13 ∣ x + 4*y + 8*z)) ∨
    ((13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 4*y) ∧ (13 ∣ x + y + 9*z)) ∨
    (Q₂ x y z % 13 = 0 ∧ (13 ∣ x + 4*y)) ∨
    (Q₂ x y z % 13 = 0 ∧ (13 ∣ x + y + 9*z)) := by
  have hr := parityB x y z miss
  rcases rowsB13 x y z h with h|h|h|h|h|h|h|h|h|h|h|h|h|⟨he,h|h⟩
  · exact (miss (viaB x y z 13 12 1 6 4 9 (-11) (-3) (-10) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 26 17 23 28 (-6) (-28) 10 11 (-5) (-14) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 4 8 17 (-12) (-11) 1 (-3) 7 (-3) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 26 25 21 (-2) 6 (-22) 12 (-3) 11 20 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 26 9 13 (-26) 16 26 26 9 (-13) 0 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 2 11 16 (-12) (-1) (-5) (-3) (-10) 2 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 3 17 3 (-11) (-6) (-11) 5 (-2) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 12 11 (-2) (-7) (-1) (-14) (-3) 7 7 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 12 (-1) 2 4 17 5 (-1) (-1) (-11) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he,h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨he,h⟩)))))

private theorem useB70_13_0 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ y + 2*z)) (hq : (13 ∣ x + 11*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 84 91 14 (-49) 65 46 (-21) (-13) (-75) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB70_13_1 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ y + 2*z)) (hq : (13 ∣ x + y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 21 73 (-71) (-77) 14 35 35 48 68 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB70_13_2 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ y + 2*z)) (hq : (13 ∣ x + 4*y)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 175 167 26 42 (-170) 52 (-21) (-71) (-156) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB70_13_3 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ y + 2*z)) (hq : (13 ∣ x + 4*y + 8*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 63 239 114 112 6 (-170) 63 (-47) 88 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB70_13_4 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ y + 2*z)) (hq : (13 ∣ x + 10*y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 119 (-19) (-164) (-42) (-212) 38 77 81 134 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB71_13_0 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + y + 4*z)) (hq : (13 ∣ x + 11*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 68 26 (-71) 51 65 106 (-25) 52 (-2) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB71_13_1 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + y + 4*z)) (hq : (13 ∣ x + y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 57 239 32 154 (-28) (-70) (-61) (-61) (-146) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB71_13_3 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + y + 4*z)) (hq : (13 ∣ x + 4*y + 8*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 21 (-98) (-14) 80 73 (-23) (-30) (-16) (-71) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB71_13_4 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + y + 4*z)) (hq : (13 ∣ x + 10*y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 7 (-21) (-119) (-33) 86 15 57 50 32 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB72_13_0 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y)) (hq : (13 ∣ x + 11*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 (-63) (-91) (-238) 176 130 (-14) 25 (-117) 28 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB72_13_2 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y)) (hq : (13 ∣ x + 4*y)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 66 82 91 49 14 (-91) 6 (-67) 0 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB72_13_3 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y)) (hq : (13 ∣ x + 4*y + 8*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 165 23 (-84) 10 222 28 29 25 154 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB72_13_4 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y)) (hq : (13 ∣ x + 10*y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 105 (-133) (-56) 38 68 238 75 139 (-14) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB73_13_0 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y + 5*z)) (hq : (13 ∣ x + 11*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 47 104 88 72 (-13) (-53) (-18) 26 (-55) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB73_13_1 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y + 5*z)) (hq : (13 ∣ x + y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 79 92 (-4) (-45) (-19) (-106) 16 (-62) (-25) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB73_13_2 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y + 5*z)) (hq : (13 ∣ x + 4*y)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 165 23 104 (-98) (-28) 182 15 151 26 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB73_13_3 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y + 5*z)) (hq : (13 ∣ x + 4*y + 8*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 182 161 189 14 (-30) 62 228 41 (-109) 16 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB73_13_4 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (7 ∣ x + 4*y + 5*z)) (hq : (13 ∣ x + 10*y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 91 66 (-16) (-69) (-73) (-54) (-85) 6 73 2 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- Neither of the two uncovered pairs shares a coordinate with the other.
At least one modulus gives two distinct choices, so a transfer exists. -/
private theorem fromB (x y z : ℤ)
    (hp : (Q₂ x y z % 7 = 0 ∨ Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6)) (hq : (Q₂ x y z % 13 = 0 ∨ Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11))
    (hne : ¬ 91 ∣ Q₂ x y z) : Q₂ x y z ∈ Rep Q₁ := by
  by_contra miss
  have hr := parityB x y z miss
  have lhs := remainingB7 x y z miss hp
  have rhs := remainingB13 x y z miss hq
  clear hp hq
  apply miss
  rcases lhs with u0|u0|⟨u0,u1⟩|⟨hzu,u0⟩|⟨hzu,u0⟩ <;>
    rcases rhs with v0|v0|v0|⟨v0,v1⟩|⟨hzv,v0⟩|⟨hzv,v0⟩
  · exact useB70_13_0 x y z hr u0 v0
  · exact useB70_13_3 x y z hr u0 v0
  · exact useB70_13_4 x y z hr u0 v0
  · exact useB70_13_2 x y z hr u0 v0
  · exact useB70_13_2 x y z hr u0 v0
  · exact useB70_13_1 x y z hr u0 v0
  · exact useB73_13_0 x y z hr u0 v0
  · exact useB73_13_3 x y z hr u0 v0
  · exact useB73_13_4 x y z hr u0 v0
  · exact useB73_13_2 x y z hr u0 v0
  · exact useB73_13_2 x y z hr u0 v0
  · exact useB73_13_1 x y z hr u0 v0
  · exact useB71_13_0 x y z hr u0 v0
  · exact useB71_13_3 x y z hr u0 v0
  · exact useB71_13_4 x y z hr u0 v0
  · exact useB71_13_1 x y z hr u0 v1
  · exact useB72_13_2 x y z hr u1 v0
  · exact useB71_13_1 x y z hr u0 v0
  · exact useB71_13_0 x y z hr u0 v0
  · exact useB71_13_3 x y z hr u0 v0
  · exact useB71_13_4 x y z hr u0 v0
  · exact useB71_13_1 x y z hr u0 v1
  · exact (hne (by omega)).elim
  · exact (hne (by omega)).elim
  · exact useB72_13_0 x y z hr u0 v0
  · exact useB72_13_3 x y z hr u0 v0
  · exact useB72_13_4 x y z hr u0 v0
  · exact useB72_13_2 x y z hr u0 v0
  · exact (hne (by omega)).elim
  · exact (hne (by omega)).elim


set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableA5Pair : ∀ x : ℕ, x < 5 → ∀ y : ℕ, y < 5 → ∀ z : ℕ, z < 5 →
    (Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3) →
    (5 ∣ z) ∨
    (5 ∣ y) ∨
    (5 ∣ x + 4*z) ∨
    ((5 ∣ x + 2*y) ∧ (5 ∣ x + 3*y + z)) ∨
    ((5 ∣ x + 2*y) ∧ (5 ∣ x + 4*y + 3*z)) ∨
    ((5 ∣ x + 3*y + z) ∧ (5 ∣ x + 4*y + 3*z)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsA5Pair (x y z : ℤ)
    (h : (Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3)) :
    (5 ∣ z) ∨
    (5 ∣ y) ∨
    (5 ∣ x + 4*z) ∨
    ((5 ∣ x + 2*y) ∧ (5 ∣ x + 3*y + z)) ∨
    ((5 ∣ x + 2*y) ∧ (5 ∣ x + 4*y + 3*z)) ∨
    ((5 ∣ x + 3*y + z) ∧ (5 ∣ x + 4*y + 3*z)) := by
  let a := (x % 5).toNat
  let b := (y % 5).toNat
  let c := (z % 5).toNat
  have xa : x % 5 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 5 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 5 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₁ x y z ≡ Q₁ a b c [ZMOD 5] := by
    have X : x ≡ (a : ℤ) [ZMOD 5] := xa ▸ (Int.mod_modEq x 5).symm
    have Y : y ≡ (b : ℤ) [ZMOD 5] := yb ▸ (Int.mod_modEq y 5).symm
    have Z : z ≡ (c : ℤ) [ZMOD 5] := zc ▸ (Int.mod_modEq z 5).symm
    unfold Q₁
    gcongr
  change Q₁ x y z % 5 = Q₁ a b c % 5 at he
  rw [he] at h
  have choices := tableA5Pair a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (5 ∣ z) ↔ (5 ∣ c) := by omega
  have l1 : (5 ∣ y) ↔ (5 ∣ b) := by omega
  have l2 : (5 ∣ x + 4*z) ↔ (5 ∣ a + 4*c) := by omega
  have l3 : (5 ∣ x + 2*y) ↔ (5 ∣ a + 2*b) := by omega
  have l4 : (5 ∣ x + 3*y + z) ↔ (5 ∣ a + 3*b + c) := by omega
  have l5 : (5 ∣ x + 4*y + 3*z) ↔ (5 ∣ a + 4*b + 3*c) := by omega
  simp only [l0, l1, l2, l3, l4, l5]
  exact choices

private theorem remainingA5Pair (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂)
    (h : (Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3)) :
    ((5 ∣ x + 2*y) ∧ (5 ∣ x + 3*y + z)) ∨
    ((5 ∣ x + 2*y) ∧ (5 ∣ x + 4*y + 3*z)) ∨
    ((5 ∣ x + 3*y + z) ∧ (5 ∣ x + 4*y + 3*z)) := by
  have hr := parityA x y z miss
  rcases rowsA5Pair x y z h with h|h|h|h
  · exact (miss (viaA x y z 10 5 10 (-1) (-5) 0 9 (-5) 0 (-11) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 5 5 (-1) 0 0 3 5 0 2 (-5) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 5 1 5 4 1 0 (-6) (-4) 0 (-1) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  exact h

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableA13Pair : ∀ x : ℕ, x < 13 → ∀ y : ℕ, y < 13 → ∀ z : ℕ, z < 13 →
    (Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11) →
    (13 ∣ x + 10*y + 3*z) ∨
    (13 ∣ x + 12*y + z) ∨
    (13 ∣ x + 4*y + 5*z) ∨
    (13 ∣ x + 8*y + 9*z) ∨
    (13 ∣ x + 10*y + 4*z) ∨
    (13 ∣ x + 7*y) ∨
    (13 ∣ x + 5*y) ∨
    (13 ∣ x + 12*y + 2*z) ∨
    (13 ∣ x + y + 3*z) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 4*y + z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 8*y + 2*z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + 8*y + 2*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 2*y + 5*z) ∧ (13 ∣ x + 5*y + 4*z)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsA13Pair (x y z : ℤ)
    (h : (Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11)) :
    (13 ∣ x + 10*y + 3*z) ∨
    (13 ∣ x + 12*y + z) ∨
    (13 ∣ x + 4*y + 5*z) ∨
    (13 ∣ x + 8*y + 9*z) ∨
    (13 ∣ x + 10*y + 4*z) ∨
    (13 ∣ x + 7*y) ∨
    (13 ∣ x + 5*y) ∨
    (13 ∣ x + 12*y + 2*z) ∨
    (13 ∣ x + y + 3*z) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 4*y + z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 8*y + 2*z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + 8*y + 2*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 2*y + 5*z) ∧ (13 ∣ x + 5*y + 4*z)) := by
  let a := (x % 13).toNat
  let b := (y % 13).toNat
  let c := (z % 13).toNat
  have xa : x % 13 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 13 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 13 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₁ x y z ≡ Q₁ a b c [ZMOD 13] := by
    have X : x ≡ (a : ℤ) [ZMOD 13] := xa ▸ (Int.mod_modEq x 13).symm
    have Y : y ≡ (b : ℤ) [ZMOD 13] := yb ▸ (Int.mod_modEq y 13).symm
    have Z : z ≡ (c : ℤ) [ZMOD 13] := zc ▸ (Int.mod_modEq z 13).symm
    unfold Q₁
    gcongr
  change Q₁ x y z % 13 = Q₁ a b c % 13 at he
  rw [he] at h
  have choices := tableA13Pair a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (13 ∣ x + 10*y + 3*z) ↔ (13 ∣ a + 10*b + 3*c) := by omega
  have l1 : (13 ∣ x + 12*y + z) ↔ (13 ∣ a + 12*b + c) := by omega
  have l2 : (13 ∣ x + 4*y + 5*z) ↔ (13 ∣ a + 4*b + 5*c) := by omega
  have l3 : (13 ∣ x + 8*y + 9*z) ↔ (13 ∣ a + 8*b + 9*c) := by omega
  have l4 : (13 ∣ x + 10*y + 4*z) ↔ (13 ∣ a + 10*b + 4*c) := by omega
  have l5 : (13 ∣ x + 7*y) ↔ (13 ∣ a + 7*b) := by omega
  have l6 : (13 ∣ x + 5*y) ↔ (13 ∣ a + 5*b) := by omega
  have l7 : (13 ∣ x + 12*y + 2*z) ↔ (13 ∣ a + 12*b + 2*c) := by omega
  have l8 : (13 ∣ x + y + 3*z) ↔ (13 ∣ a + b + 3*c) := by omega
  have l9 : (13 ∣ x + y + 9*z) ↔ (13 ∣ a + b + 9*c) := by omega
  have l10 : (13 ∣ x + 4*y + z) ↔ (13 ∣ a + 4*b + c) := by omega
  have l11 : (13 ∣ x + 8*y + 2*z) ↔ (13 ∣ a + 8*b + 2*c) := by omega
  have l12 : (13 ∣ x + 2*y + 5*z) ↔ (13 ∣ a + 2*b + 5*c) := by omega
  have l13 : (13 ∣ x + 5*y + 4*z) ↔ (13 ∣ a + 5*b + 4*c) := by omega
  simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13]
  exact choices

private theorem remainingA13Pair (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂)
    (h : (Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11)) :
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 4*y + z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + y + 9*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 8*y + 2*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + 4*y + z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 8*y + 2*z) ∧ (13 ∣ x + 2*y + 5*z)) ∨
    ((13 ∣ x + 8*y + 2*z) ∧ (13 ∣ x + 5*y + 4*z)) ∨
    ((13 ∣ x + 2*y + 5*z) ∧ (13 ∣ x + 5*y + 4*z)) := by
  have hr := parityA x y z miss
  rcases rowsA13Pair x y z h with h|h|h|h|h|h|h|h|h|h
  · exact (miss (viaA x y z 26 (-11) 20 19 (-11) (-6) (-33) 17 14 (-1) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 2 11 15 (-3) 3 (-16) (-9) (-4) 4 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 14 4 5 (-5) 6 (-12) 1 (-9) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 26 (-5) (-14) 33 21 12 7 1 (-18) (-17) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 4 14 3 (-3) (-4) 14 (-9) 1 (-10) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 26 17 2 39 1 20 (-13) (-17) (-2) 13 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 2 10 (-13) (-11) (-3) 0 4 7 13 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 7 (-7) (-12) 7 6 14 (-4) (-9) 5 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 13 14 1 3 (-3) 10 4 (-1) (-1) (-16) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  exact h

private theorem useA50_13_0 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 2*y)) (hq : (13 ∣ x + y + 9*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 65 49 23 90 (-50) 15 5 23 36 (-40) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA50_13_3 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 2*y)) (hq : (13 ∣ x + 5*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 65 23 11 (-90) (-14) 47 35 49 (-2) 40 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA51_13_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 3*y + z)) (hq : (13 ∣ x + 2*y + 5*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 65 46 53 61 (-9) 8 (-84) 36 (-32) 11 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA51_13_2 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 3*y + z)) (hq : (13 ∣ x + 4*y + z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 65 29 (-53) (-36) 20 15 85 28 34 (-37) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA51_13_3 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 3*y + z)) (hq : (13 ∣ x + 5*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 130 107 106 77 (-93) 16 57 47 (-64) 97 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA52_13_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 4*y + 3*z)) (hq : (13 ∣ x + 2*y + 5*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 65 56 (-31) 33 (-33) (-27) (-74) (-22) (-18) 59 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA52_13_4 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 4*y + 3*z)) (hq : (13 ∣ x + 8*y + 2*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 65 32 (-17) (-79) 15 55 30 (-46) (-4) (-53) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- Among any two possible lines on each side, some pair gives a transfer. -/
private theorem bonusA (x y z : ℤ)
    (hp : (Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3)) (hq : (Q₁ x y z % 13 = 2 ∨ Q₁ x y z % 13 = 5 ∨ Q₁ x y z % 13 = 6 ∨ Q₁ x y z % 13 = 7 ∨ Q₁ x y z % 13 = 8 ∨ Q₁ x y z % 13 = 11)) :
    Q₁ x y z ∈ Rep Q₂ := by
  by_contra miss
  have hr := parityA x y z miss
  have lhs := remainingA5Pair x y z miss hp
  have rhs := remainingA13Pair x y z miss hq
  clear hp hq
  apply miss
  rcases lhs with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1⟩ <;>
    rcases rhs with ⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA51_13_2 x y z hr u1 v0
  · exact useA51_13_2 x y z hr u1 v0
  · exact useA50_13_3 x y z hr u0 v1
  · exact useA51_13_1 x y z hr u1 v1
  · exact useA50_13_3 x y z hr u0 v1
  · exact useA50_13_3 x y z hr u0 v1
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA50_13_0 x y z hr u0 v0
  · exact useA52_13_4 x y z hr u1 v1
  · exact useA52_13_1 x y z hr u1 v1
  · exact useA50_13_3 x y z hr u0 v1
  · exact useA52_13_4 x y z hr u1 v0
  · exact useA50_13_3 x y z hr u0 v1
  · exact useA50_13_3 x y z hr u0 v1
  · exact useA51_13_2 x y z hr u0 v1
  · exact useA52_13_4 x y z hr u1 v1
  · exact useA51_13_1 x y z hr u0 v1
  · exact useA51_13_3 x y z hr u0 v1
  · exact useA51_13_2 x y z hr u0 v0
  · exact useA51_13_2 x y z hr u0 v0
  · exact useA51_13_2 x y z hr u0 v0
  · exact useA51_13_1 x y z hr u0 v1
  · exact useA51_13_3 x y z hr u0 v1
  · exact useA51_13_1 x y z hr u0 v0

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableB5Pair : ∀ x : ℕ, x < 5 → ∀ y : ℕ, y < 5 → ∀ z : ℕ, z < 5 →
    (Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3) →
    (5 ∣ x + z) ∨
    (5 ∣ y + z) ∨
    (5 ∣ y + 4*z) ∨
    ((5 ∣ x + y + z) ∧ (5 ∣ x + 3*y)) ∨
    ((5 ∣ x + y + z) ∧ (5 ∣ x + 3*y + 2*z)) ∨
    ((5 ∣ x + 3*y) ∧ (5 ∣ x + 3*y + 2*z)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsB5Pair (x y z : ℤ)
    (h : (Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3)) :
    (5 ∣ x + z) ∨
    (5 ∣ y + z) ∨
    (5 ∣ y + 4*z) ∨
    ((5 ∣ x + y + z) ∧ (5 ∣ x + 3*y)) ∨
    ((5 ∣ x + y + z) ∧ (5 ∣ x + 3*y + 2*z)) ∨
    ((5 ∣ x + 3*y) ∧ (5 ∣ x + 3*y + 2*z)) := by
  let a := (x % 5).toNat
  let b := (y % 5).toNat
  let c := (z % 5).toNat
  have xa : x % 5 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 5 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 5 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₂ x y z ≡ Q₂ a b c [ZMOD 5] := by
    have X : x ≡ (a : ℤ) [ZMOD 5] := xa ▸ (Int.mod_modEq x 5).symm
    have Y : y ≡ (b : ℤ) [ZMOD 5] := yb ▸ (Int.mod_modEq y 5).symm
    have Z : z ≡ (c : ℤ) [ZMOD 5] := zc ▸ (Int.mod_modEq z 5).symm
    unfold Q₂
    gcongr
  change Q₂ x y z % 5 = Q₂ a b c % 5 at he
  rw [he] at h
  have choices := tableB5Pair a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (5 ∣ x + z) ↔ (5 ∣ a + c) := by omega
  have l1 : (5 ∣ y + z) ↔ (5 ∣ b + c) := by omega
  have l2 : (5 ∣ y + 4*z) ↔ (5 ∣ b + 4*c) := by omega
  have l3 : (5 ∣ x + y + z) ↔ (5 ∣ a + b + c) := by omega
  have l4 : (5 ∣ x + 3*y) ↔ (5 ∣ a + 3*b) := by omega
  have l5 : (5 ∣ x + 3*y + 2*z) ↔ (5 ∣ a + 3*b + 2*c) := by omega
  simp only [l0, l1, l2, l3, l4, l5]
  exact choices

private theorem remainingB5Pair (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁)
    (h : (Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3)) :
    ((5 ∣ x + y + z) ∧ (5 ∣ x + 3*y)) ∨
    ((5 ∣ x + y + z) ∧ (5 ∣ x + 3*y + 2*z)) ∨
    ((5 ∣ x + 3*y) ∧ (5 ∣ x + 3*y + 2*z)) := by
  have hr := parityB x y z miss
  rcases rowsB5Pair x y z h with h|h|h|h
  · exact (miss (viaB x y z 10 7 (-5) 2 6 10 (-4) (-3) (-5) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 5 5 1 1 0 5 5 0 2 (-3) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 5 0 1 (-6) 5 3 2 0 (-4) (-1) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  exact h

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableB13Pair : ∀ x : ℕ, x < 13 → ∀ y : ℕ, y < 13 → ∀ z : ℕ, z < 13 →
    (Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11) →
    (13 ∣ x + 12*y + 7*z) ∨
    (13 ∣ x + 9*y + 7*z) ∨
    (13 ∣ x + 2*y + z) ∨
    (13 ∣ x + 5*y + 2*z) ∨
    (13 ∣ x) ∨
    (13 ∣ x + 12*y + 8*z) ∨
    (13 ∣ x + 10*y + z) ∨
    (13 ∣ x + 2*y + 2*z) ∨
    (13 ∣ x + y + 11*z) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 4*y + 8*z)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 10*y + 9*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 10*y + 9*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y) ∧ (13 ∣ x + y + 9*z)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsB13Pair (x y z : ℤ)
    (h : (Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11)) :
    (13 ∣ x + 12*y + 7*z) ∨
    (13 ∣ x + 9*y + 7*z) ∨
    (13 ∣ x + 2*y + z) ∨
    (13 ∣ x + 5*y + 2*z) ∨
    (13 ∣ x) ∨
    (13 ∣ x + 12*y + 8*z) ∨
    (13 ∣ x + 10*y + z) ∨
    (13 ∣ x + 2*y + 2*z) ∨
    (13 ∣ x + y + 11*z) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 4*y + 8*z)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 10*y + 9*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 10*y + 9*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y) ∧ (13 ∣ x + y + 9*z)) := by
  let a := (x % 13).toNat
  let b := (y % 13).toNat
  let c := (z % 13).toNat
  have xa : x % 13 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 13 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 13 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₂ x y z ≡ Q₂ a b c [ZMOD 13] := by
    have X : x ≡ (a : ℤ) [ZMOD 13] := xa ▸ (Int.mod_modEq x 13).symm
    have Y : y ≡ (b : ℤ) [ZMOD 13] := yb ▸ (Int.mod_modEq y 13).symm
    have Z : z ≡ (c : ℤ) [ZMOD 13] := zc ▸ (Int.mod_modEq z 13).symm
    unfold Q₂
    gcongr
  change Q₂ x y z % 13 = Q₂ a b c % 13 at he
  rw [he] at h
  have choices := tableB13Pair a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (13 ∣ x + 12*y + 7*z) ↔ (13 ∣ a + 12*b + 7*c) := by omega
  have l1 : (13 ∣ x + 9*y + 7*z) ↔ (13 ∣ a + 9*b + 7*c) := by omega
  have l2 : (13 ∣ x + 2*y + z) ↔ (13 ∣ a + 2*b + c) := by omega
  have l3 : (13 ∣ x + 5*y + 2*z) ↔ (13 ∣ a + 5*b + 2*c) := by omega
  have l4 : (13 ∣ x) ↔ (13 ∣ a) := by omega
  have l5 : (13 ∣ x + 12*y + 8*z) ↔ (13 ∣ a + 12*b + 8*c) := by omega
  have l6 : (13 ∣ x + 10*y + z) ↔ (13 ∣ a + 10*b + c) := by omega
  have l7 : (13 ∣ x + 2*y + 2*z) ↔ (13 ∣ a + 2*b + 2*c) := by omega
  have l8 : (13 ∣ x + y + 11*z) ↔ (13 ∣ a + b + 11*c) := by omega
  have l9 : (13 ∣ x + 11*z) ↔ (13 ∣ a + 11*c) := by omega
  have l10 : (13 ∣ x + 4*y + 8*z) ↔ (13 ∣ a + 4*b + 8*c) := by omega
  have l11 : (13 ∣ x + 10*y + 9*z) ↔ (13 ∣ a + 10*b + 9*c) := by omega
  have l12 : (13 ∣ x + 4*y) ↔ (13 ∣ a + 4*b) := by omega
  have l13 : (13 ∣ x + y + 9*z) ↔ (13 ∣ a + b + 9*c) := by omega
  simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13]
  exact choices

private theorem remainingB13Pair (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁)
    (h : (Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11)) :
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 4*y + 8*z)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 11*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + 10*y + 9*z)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 4*y + 8*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 10*y + 9*z) ∧ (13 ∣ x + 4*y)) ∨
    ((13 ∣ x + 10*y + 9*z) ∧ (13 ∣ x + y + 9*z)) ∨
    ((13 ∣ x + 4*y) ∧ (13 ∣ x + y + 9*z)) := by
  have hr := parityB x y z miss
  rcases rowsB13Pair x y z h with h|h|h|h|h|h|h|h|h|h
  · exact (miss (viaB x y z 13 12 1 6 4 9 (-11) (-3) (-10) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 26 17 23 28 (-6) (-28) 10 11 (-5) (-14) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 4 8 17 (-12) (-11) 1 (-3) 7 (-3) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 26 25 21 (-2) 6 (-22) 12 (-3) 11 20 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 26 9 13 (-26) 16 26 26 9 (-13) 0 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 2 11 16 (-12) (-1) (-5) (-3) (-10) 2 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 3 17 3 (-11) (-6) (-11) 5 (-2) (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 12 11 (-2) (-7) (-1) (-14) (-3) 7 7 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 13 12 (-1) 2 4 17 5 (-1) (-1) (-11) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  exact h

private theorem useB50_13_2 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + y + z)) (hq : (13 ∣ x + 4*y)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 65 27 82 52 35 10 (-65) (-36) (-1) (-26) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB50_13_3 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + y + z)) (hq : (13 ∣ x + 4*y + 8*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 65 37 (-8) 62 (-27) (-82) (-47) (-36) (-1) 24 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB51_13_0 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y)) (hq : (13 ∣ x + 11*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 65 54 (-13) (-30) 31 78 55 (-7) (-26) 40 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB51_13_1 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y)) (hq : (13 ∣ x + y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 65 6 (-7) 80 55 (-10) (-25) 17 56 10 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB52_13_1 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y + 2*z)) (hq : (13 ∣ x + y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 65 4 82 23 27 1 74 (-41) (-28) 8 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB52_13_2 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y + 2*z)) (hq : (13 ∣ x + 4*y)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 130 63 109 156 (-46) 102 (-52) (-77) (-61) 26 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB52_13_4 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y + 2*z)) (hq : (13 ∣ x + 10*y + 9*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 65 53 49 61 (-48) 1 49 (-4) 38 (-23) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- Among any two possible lines on each side, some pair gives a transfer. -/
private theorem bonusB (x y z : ℤ)
    (hp : (Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3)) (hq : (Q₂ x y z % 13 = 2 ∨ Q₂ x y z % 13 = 5 ∨ Q₂ x y z % 13 = 6 ∨ Q₂ x y z % 13 = 7 ∨ Q₂ x y z % 13 = 8 ∨ Q₂ x y z % 13 = 11)) :
    Q₂ x y z ∈ Rep Q₁ := by
  by_contra miss
  have hr := parityB x y z miss
  have lhs := remainingB5Pair x y z miss hp
  have rhs := remainingB13Pair x y z miss hq
  clear hp hq
  apply miss
  rcases lhs with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1⟩ <;>
    rcases rhs with ⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩
  · exact useB50_13_3 x y z hr u0 v1
  · exact useB51_13_0 x y z hr u1 v0
  · exact useB50_13_2 x y z hr u0 v1
  · exact useB51_13_0 x y z hr u1 v0
  · exact useB50_13_3 x y z hr u0 v0
  · exact useB50_13_3 x y z hr u0 v0
  · exact useB50_13_3 x y z hr u0 v0
  · exact useB50_13_2 x y z hr u0 v1
  · exact useB51_13_1 x y z hr u1 v1
  · exact useB50_13_2 x y z hr u0 v0
  · exact useB50_13_3 x y z hr u0 v1
  · exact useB52_13_4 x y z hr u1 v1
  · exact useB50_13_2 x y z hr u0 v1
  · exact useB52_13_1 x y z hr u1 v1
  · exact useB50_13_3 x y z hr u0 v0
  · exact useB50_13_3 x y z hr u0 v0
  · exact useB50_13_3 x y z hr u0 v0
  · exact useB50_13_2 x y z hr u0 v1
  · exact useB52_13_4 x y z hr u1 v0
  · exact useB50_13_2 x y z hr u0 v0
  · exact useB51_13_0 x y z hr u0 v0
  · exact useB51_13_0 x y z hr u0 v0
  · exact useB51_13_0 x y z hr u0 v0
  · exact useB51_13_0 x y z hr u0 v0
  · exact useB52_13_4 x y z hr u1 v1
  · exact useB52_13_2 x y z hr u1 v1
  · exact useB51_13_1 x y z hr u0 v1
  · exact useB52_13_4 x y z hr u1 v0
  · exact useB51_13_1 x y z hr u0 v1
  · exact useB51_13_1 x y z hr u0 v1


set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableA7Pair : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 → ∀ z : ℕ, z < 7 →
    (Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6) →
    (7 ∣ z) ∨
    (7 ∣ x + 4*y) ∨
    (7 ∣ x + 6*z) ∨
    (7 ∣ x + y + 3*z) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 3*y + 6*z)) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 2*y + 4*z)) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    ((7 ∣ x + 3*y + 6*z) ∧ (7 ∣ x + 2*y + 4*z)) ∨
    ((7 ∣ x + 3*y + 6*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    ((7 ∣ x + 2*y + 4*z) ∧ (7 ∣ x + 5*y + 4*z)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsA7Pair (x y z : ℤ)
    (h : (Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6)) :
    (7 ∣ z) ∨
    (7 ∣ x + 4*y) ∨
    (7 ∣ x + 6*z) ∨
    (7 ∣ x + y + 3*z) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 3*y + 6*z)) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 2*y + 4*z)) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    ((7 ∣ x + 3*y + 6*z) ∧ (7 ∣ x + 2*y + 4*z)) ∨
    ((7 ∣ x + 3*y + 6*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    ((7 ∣ x + 2*y + 4*z) ∧ (7 ∣ x + 5*y + 4*z)) := by
  let a := (x % 7).toNat
  let b := (y % 7).toNat
  let c := (z % 7).toNat
  have xa : x % 7 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 7 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 7 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₁ x y z ≡ Q₁ a b c [ZMOD 7] := by
    have X : x ≡ (a : ℤ) [ZMOD 7] := xa ▸ (Int.mod_modEq x 7).symm
    have Y : y ≡ (b : ℤ) [ZMOD 7] := yb ▸ (Int.mod_modEq y 7).symm
    have Z : z ≡ (c : ℤ) [ZMOD 7] := zc ▸ (Int.mod_modEq z 7).symm
    unfold Q₁
    gcongr
  change Q₁ x y z % 7 = Q₁ a b c % 7 at he
  rw [he] at h
  have choices := tableA7Pair a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (7 ∣ z) ↔ (7 ∣ c) := by omega
  have l1 : (7 ∣ x + 4*y) ↔ (7 ∣ a + 4*b) := by omega
  have l2 : (7 ∣ x + 6*z) ↔ (7 ∣ a + 6*c) := by omega
  have l3 : (7 ∣ x + y + 3*z) ↔ (7 ∣ a + b + 3*c) := by omega
  have l4 : (7 ∣ y + 3*z) ↔ (7 ∣ b + 3*c) := by omega
  have l5 : (7 ∣ x + 3*y + 6*z) ↔ (7 ∣ a + 3*b + 6*c) := by omega
  have l6 : (7 ∣ x + 2*y + 4*z) ↔ (7 ∣ a + 2*b + 4*c) := by omega
  have l7 : (7 ∣ x + 5*y + 4*z) ↔ (7 ∣ a + 5*b + 4*c) := by omega
  simp only [l0, l1, l2, l3, l4, l5, l6, l7]
  exact choices

private theorem remainingA7Pair (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂)
    (h : (Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6)) :
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 3*y + 6*z)) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 2*y + 4*z)) ∨
    ((7 ∣ y + 3*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    ((7 ∣ x + 3*y + 6*z) ∧ (7 ∣ x + 2*y + 4*z)) ∨
    ((7 ∣ x + 3*y + 6*z) ∧ (7 ∣ x + 5*y + 4*z)) ∨
    ((7 ∣ x + 2*y + 4*z) ∧ (7 ∣ x + 5*y + 4*z)) := by
  have hr := parityA x y z miss
  rcases rowsA7Pair x y z h with h|h|h|h|h
  · exact (miss (viaA x y z 14 7 14 9 (-7) 0 (-17) (-7) 0 11 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 14 (-1) (-4) 21 (-9) 6 (-7) 9 8 7 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 7 4 7 3 (-6) 0 (-1) 1 0 (-8) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaA x y z 7 5 (-2) (-6) (-4) 3 (-5) 4 4 5 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  exact h

private theorem useA50_7_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 2*y)) (hq : (7 ∣ x + 2*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 35 2 4 (-55) 25 15 30 4 (-27) (-5) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA51_7_0 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 3*y + z)) (hq : (7 ∣ y + 3*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 35 7 (-34) (-18) 7 21 (-28) (-28) (-9) (-13) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA51_7_1 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 3*y + z)) (hq : (7 ∣ x + 2*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 70 61 38 (-29) (-45) (-20) (-75) 27 (-44) 17 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA51_7_2 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 3*y + z)) (hq : (7 ∣ x + 3*y + 6*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 70 (-11) (-68) 39 (-21) 42 49 (-41) (-18) (-71) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useA52_7_3 (x y z : ℤ) (hr : (2 ∣ x + z))
    (hp : (5 ∣ x + 4*y + 3*z)) (hq : (7 ∣ x + 5*y + 4*z)) : Q₁ x y z ∈ Rep Q₂ := by
  exact viaA x y z 70 (-53) 8 61 55 30 45 (-1) (-54) 17 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- The sole remaining rectangle forces both congruences at five. -/
private theorem exceptionalA (x y z : ℤ)
    (miss : Q₁ x y z ∉ Rep Q₂)
    (hp : (Q₁ x y z % 5 = 2 ∨ Q₁ x y z % 5 = 3)) (hq : (Q₁ x y z % 7 = 3 ∨ Q₁ x y z % 7 = 5 ∨ Q₁ x y z % 7 = 6)) :
    (5 ∣ x + 2*y) ∧ (5 ∣ x + 4*y + 3*z) := by
  have hr := parityA x y z miss
  have lhs := remainingA5Pair x y z miss hp
  have rhs := remainingA7Pair x y z miss hq
  clear hp hq
  rcases lhs with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1⟩ <;>
    rcases rhs with ⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩
  · exact (miss (useA51_7_0 x y z hr u1 v0)).elim
  · exact (miss (useA50_7_1 x y z hr u0 v1)).elim
  · exact (miss (useA51_7_0 x y z hr u1 v0)).elim
  · exact (miss (useA50_7_1 x y z hr u0 v1)).elim
  · exact (miss (useA51_7_2 x y z hr u1 v0)).elim
  · exact (miss (useA50_7_1 x y z hr u0 v0)).elim
  · exact ⟨u0,u1⟩
  · exact (miss (useA50_7_1 x y z hr u0 v1)).elim
  · exact (miss (useA52_7_3 x y z hr u1 v1)).elim
  · exact (miss (useA50_7_1 x y z hr u0 v1)).elim
  · exact (miss (useA52_7_3 x y z hr u1 v1)).elim
  · exact (miss (useA50_7_1 x y z hr u0 v0)).elim
  · exact (miss (useA51_7_0 x y z hr u0 v0)).elim
  · exact (miss (useA51_7_0 x y z hr u0 v0)).elim
  · exact (miss (useA51_7_0 x y z hr u0 v0)).elim
  · exact (miss (useA51_7_2 x y z hr u0 v0)).elim
  · exact (miss (useA51_7_2 x y z hr u0 v0)).elim
  · exact (miss (useA51_7_1 x y z hr u0 v0)).elim

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem tableB7Pair : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 → ∀ z : ℕ, z < 7 →
    (Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6) →
    (7 ∣ x + z) ∨
    (7 ∣ x) ∨
    (7 ∣ y + 6*z) ∨
    (7 ∣ x + y + 5*z) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + 4*y + 5*z)) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + y + 4*z)) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + 4*y)) ∨
    ((7 ∣ x + 4*y + 5*z) ∧ (7 ∣ x + y + 4*z)) ∨
    ((7 ∣ x + 4*y + 5*z) ∧ (7 ∣ x + 4*y)) ∨
    ((7 ∣ x + y + 4*z) ∧ (7 ∣ x + 4*y)) := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem rowsB7Pair (x y z : ℤ)
    (h : (Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6)) :
    (7 ∣ x + z) ∨
    (7 ∣ x) ∨
    (7 ∣ y + 6*z) ∨
    (7 ∣ x + y + 5*z) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + 4*y + 5*z)) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + y + 4*z)) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + 4*y)) ∨
    ((7 ∣ x + 4*y + 5*z) ∧ (7 ∣ x + y + 4*z)) ∨
    ((7 ∣ x + 4*y + 5*z) ∧ (7 ∣ x + 4*y)) ∨
    ((7 ∣ x + y + 4*z) ∧ (7 ∣ x + 4*y)) := by
  let a := (x % 7).toNat
  let b := (y % 7).toNat
  let c := (z % 7).toNat
  have xa : x % 7 = (a : ℤ) := by dsimp [a]; omega
  have yb : y % 7 = (b : ℤ) := by dsimp [b]; omega
  have zc : z % 7 = (c : ℤ) := by dsimp [c]; omega
  have he : Q₂ x y z ≡ Q₂ a b c [ZMOD 7] := by
    have X : x ≡ (a : ℤ) [ZMOD 7] := xa ▸ (Int.mod_modEq x 7).symm
    have Y : y ≡ (b : ℤ) [ZMOD 7] := yb ▸ (Int.mod_modEq y 7).symm
    have Z : z ≡ (c : ℤ) [ZMOD 7] := zc ▸ (Int.mod_modEq z 7).symm
    unfold Q₂
    gcongr
  change Q₂ x y z % 7 = Q₂ a b c % 7 at he
  rw [he] at h
  have choices := tableB7Pair a (by omega) b (by omega) c (by omega) h
  clear h
  have l0 : (7 ∣ x + z) ↔ (7 ∣ a + c) := by omega
  have l1 : (7 ∣ x) ↔ (7 ∣ a) := by omega
  have l2 : (7 ∣ y + 6*z) ↔ (7 ∣ b + 6*c) := by omega
  have l3 : (7 ∣ x + y + 5*z) ↔ (7 ∣ a + b + 5*c) := by omega
  have l4 : (7 ∣ y + 2*z) ↔ (7 ∣ b + 2*c) := by omega
  have l5 : (7 ∣ x + 4*y + 5*z) ↔ (7 ∣ a + 4*b + 5*c) := by omega
  have l6 : (7 ∣ x + y + 4*z) ↔ (7 ∣ a + b + 4*c) := by omega
  have l7 : (7 ∣ x + 4*y) ↔ (7 ∣ a + 4*b) := by omega
  simp only [l0, l1, l2, l3, l4, l5, l6, l7]
  exact choices

private theorem remainingB7Pair (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁)
    (h : (Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6)) :
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + 4*y + 5*z)) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + y + 4*z)) ∨
    ((7 ∣ y + 2*z) ∧ (7 ∣ x + 4*y)) ∨
    ((7 ∣ x + 4*y + 5*z) ∧ (7 ∣ x + y + 4*z)) ∨
    ((7 ∣ x + 4*y + 5*z) ∧ (7 ∣ x + 4*y)) ∨
    ((7 ∣ x + y + 4*z) ∧ (7 ∣ x + 4*y)) := by
  have hr := parityB x y z miss
  rcases rowsB7Pair x y z h with h|h|h|h|h
  · exact (miss (viaB x y z 14 (-9) (-7) (-16) 10 14 (-4) 5 (-7) (-2) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 14 (-1) 7 (-14) 0 14 14 (-9) (-7) 0 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 7 0 (-8) 1 7 5 2 0 (-1) (-6) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  · exact (miss (viaB x y z 7 5 (-2) 4 0 7 7 (-4) (-4) 1 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega))).elim
  exact h

private theorem useB50_7_2 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + y + z)) (hq : (7 ∣ x + 4*y)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 35 24 (-16) (-21) (-29) (-39) (-14) 3 (-2) 28 (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB51_7_1 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y)) (hq : (7 ∣ x + y + 4*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 70 29 (-13) (-80) (-54) (-82) (-20) (-27) 29 (-10) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB52_7_0 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y + 2*z)) (hq : (7 ∣ y + 2*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 70 (-49) 23 (-38) (-42) (-86) (-4) 21 (-17) (-48) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem useB52_7_3 (x y z : ℤ) (hr : (2 ∣ x + y))
    (hp : (5 ∣ x + 3*y + 2*z)) (hq : (7 ∣ x + 4*y + 5*z)) : Q₂ x y z ∈ Rep Q₁ := by
  exact viaB x y z 35 3 (-16) 36 (-31) (-33) (-22) 13 (-11) (-19) (by decide)
      (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

/-- The sole remaining rectangle forces both congruences at five. -/
private theorem exceptionalB (x y z : ℤ)
    (miss : Q₂ x y z ∉ Rep Q₁)
    (hp : (Q₂ x y z % 5 = 2 ∨ Q₂ x y z % 5 = 3)) (hq : (Q₂ x y z % 7 = 3 ∨ Q₂ x y z % 7 = 5 ∨ Q₂ x y z % 7 = 6)) :
    (5 ∣ x + y + z) ∧ (5 ∣ x + 3*y) := by
  have hr := parityB x y z miss
  have lhs := remainingB5Pair x y z miss hp
  have rhs := remainingB7Pair x y z miss hq
  clear hp hq
  rcases lhs with ⟨u0,u1⟩|⟨u0,u1⟩|⟨u0,u1⟩ <;>
    rcases rhs with ⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩|⟨v0,v1⟩
  · exact ⟨u0,u1⟩
  · exact (miss (useB51_7_1 x y z hr u1 v1)).elim
  · exact (miss (useB50_7_2 x y z hr u0 v1)).elim
  · exact (miss (useB51_7_1 x y z hr u1 v1)).elim
  · exact (miss (useB50_7_2 x y z hr u0 v1)).elim
  · exact (miss (useB50_7_2 x y z hr u0 v1)).elim
  · exact (miss (useB52_7_0 x y z hr u1 v0)).elim
  · exact (miss (useB52_7_0 x y z hr u1 v0)).elim
  · exact (miss (useB50_7_2 x y z hr u0 v1)).elim
  · exact (miss (useB52_7_3 x y z hr u1 v0)).elim
  · exact (miss (useB50_7_2 x y z hr u0 v1)).elim
  · exact (miss (useB50_7_2 x y z hr u0 v1)).elim
  · exact (miss (useB52_7_0 x y z hr u1 v0)).elim
  · exact (miss (useB51_7_1 x y z hr u0 v1)).elim
  · exact (miss (useB52_7_0 x y z hr u1 v0)).elim
  · exact (miss (useB51_7_1 x y z hr u0 v1)).elim
  · exact (miss (useB52_7_3 x y z hr u1 v0)).elim
  · exact (miss (useB51_7_1 x y z hr u0 v0)).elim


/-- If every point of a level set has two successors with this relation
on the values of L, then L vanishes on that level set. The descent is
the divisibility method used for the other modulo-three class in PR 270365. -/
private theorem vanish (Q L : ℤ → ℤ → ℤ → ℤ) (n : ℤ)
    (step : ∀ x y z, Q x y z = n → ∃ a b c u v w,
      Q a b c = n ∧ Q u v w = n ∧
        5 * (L a b c + L u v w) = -2 * L x y z)
    (x y z : ℤ) (eq : Q x y z = n) : L x y z = 0 := by
  have div (j : ℕ) : ∀ i k l, Q i k l = n → (5:ℤ)^j ∣ L i k l := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro i k l h
      obtain ⟨a,b,c,u,v,w,p,q,e⟩ := step i k l h
      obtain ⟨r,hr⟩ := ih a b c p
      obtain ⟨s,hs⟩ := ih u v w q
      obtain ⟨t,ht⟩ := ih i k l h
      refine ⟨t + 2*(r+s), ?_⟩
      rw [pow_succ]
      linarith only [e,hr,hs,ht]
  by_contra hn
  have hd := div (L x y z).natAbs x y z eq
  have positive : (5:ℤ)^(L x y z).natAbs ∣ |L x y z| := by
    rcases le_total 0 (L x y z) with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact dvd_neg.mpr hd
  have bound := Int.le_of_dvd (abs_pos.mpr hn) positive
  have eg (j : ℕ) : (j:ℤ) < 5^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      push_cast
      omega
  have := eg (L x y z).natAbs
  rw [Int.natCast_natAbs] at this
  omega

private theorem descendA (n : ℤ)
    (miss : n ∉ Rep Q₂) (hp : n % 5 = 2 ∨ n % 5 = 3)
    (hq : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (x y z : ℤ) (eq : Q₁ x y z = n) : False := by
  have step (i j k : ℤ) (e : Q₁ i j k = n) :
      ∃ a b c u v w, Q₁ a b c = n ∧ Q₁ u v w = n ∧
        5*((2*a+9*b)+(2*u+9*v)) = -2*(2*i+9*j) := by
    obtain ⟨hl,hr⟩ := exceptionalA i j k (by rwa [e]) (by rwa [e]) (by rwa [e])
    obtain ⟨a,ha⟩ : (5:ℤ) ∣ 3*i-3*j+4*k := by omega
    obtain ⟨b,hb⟩ : (5:ℤ) ∣ i-j-7*k := by omega
    obtain ⟨c,hc⟩ : (5:ℤ) ∣ 2*i+3*j+k := by omega
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ 4*i+3*j+5*k := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ -3*i-j+5*k := by omega
    obtain ⟨w,hw⟩ : (5:ℤ) ∣ i-3*j := by omega
    have left : Q₁ (3*i-3*j+4*k) (i-j-7*k) (2*i+3*j+k) = 25*Q₁ i j k := by
      unfold Q₁; ring
    have right : Q₁ (4*i+3*j+5*k) (-3*i-j+5*k) (i-3*j) = 25*Q₁ i j k := by
      unfold Q₁; ring
    have scale (r s t : ℤ) : Q₁ (5*r) (5*s) (5*t) = 25*Q₁ r s t := by unfold Q₁; ring
    rw [ha,hb,hc,scale,e] at left
    rw [hu,hv,hw,scale,e] at right
    exact ⟨a,b,c,u,v,w,by omega,by omega,by omega⟩
  have zero : 2*x+9*y = 0 := vanish Q₁ (fun a b _ => 2*a+9*b) n step x y z eq
  apply miss
  rw [← eq]
  exact viaA x y z 2 2 1 0 0 (-1) 2 0 (-1) (-2) (by decide)
    (by intros; unfold Q₁ Q₂; ring) (by omega) (by omega) (by omega)

private theorem descendB (n : ℤ)
    (miss : n ∉ Rep Q₁) (hp : n % 5 = 2 ∨ n % 5 = 3)
    (hq : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (x y z : ℤ) (eq : Q₂ x y z = n) : False := by
  have step (i j k : ℤ) (e : Q₂ i j k = n) :
      ∃ a b c u v w, Q₂ a b c = n ∧ Q₂ u v w = n ∧
        5*((a-2*b)+(u-2*v)) = -2*(i-2*j) ∧
        5*((b+2*c)+(v+2*w)) = -2*(j+2*k) := by
    obtain ⟨hl,hr⟩ := exceptionalB i j k (by rwa [e]) (by rwa [e]) (by rwa [e])
    have even := parityB i j k (by rwa [e])
    obtain ⟨a,ha⟩ : (10:ℤ) ∣ 5*i+5*j-10*k := by omega
    obtain ⟨b,hb⟩ : (10:ℤ) ∣ 5*i+5*j+10*k := by omega
    obtain ⟨c,hc⟩ : (10:ℤ) ∣ i-9*j-4*k := by omega
    obtain ⟨u,hu⟩ : (10:ℤ) ∣ 7*i+11*j+10*k := by omega
    obtain ⟨v,hv⟩ : (10:ℤ) ∣ 3*i-j-10*k := by omega
    obtain ⟨w,hw⟩ : (10:ℤ) ∣ -5*i+5*j := by omega
    have left : Q₂ (5*i+5*j-10*k) (5*i+5*j+10*k) (i-9*j-4*k) = 100*Q₂ i j k := by
      unfold Q₂; ring
    have right : Q₂ (7*i+11*j+10*k) (3*i-j-10*k) (-5*i+5*j) = 100*Q₂ i j k := by
      unfold Q₂; ring
    have scale (r s t : ℤ) : Q₂ (10*r) (10*s) (10*t) = 100*Q₂ r s t := by unfold Q₂; ring
    rw [ha,hb,hc,scale,e] at left
    rw [hu,hv,hw,scale,e] at right
    exact ⟨a,b,c,u,v,w,by omega,by omega,by omega,by omega⟩
  have first : x-2*y = 0 := by
    apply vanish Q₂ (fun a b _ => a-2*b) n _ x y z eq
    intro i j k e
    obtain ⟨a,b,c,u,v,w,l,r,h,_⟩ := step i j k e
    exact ⟨a,b,c,u,v,w,l,r,h⟩
  have second : y+2*z = 0 := by
    apply vanish Q₂ (fun _ b c => b+2*c) n _ x y z eq
    intro i j k e
    obtain ⟨a,b,c,u,v,w,l,r,_,h⟩ := step i j k e
    exact ⟨a,b,c,u,v,w,l,r,h⟩
  apply miss
  refine ⟨2*z,0,3*z,?_⟩
  rw [← eq, show x = -4*z by omega, show y = -2*z by omega]
  unfold Q₁ Q₂
  ring

end JagyPairs

open JagyPairs

theorem OMA.solution : OMA.R_mo_152889_R2_H1_R1.H1 := by
  intro n eligible
  constructor
  · rintro ⟨x,y,z,rfl⟩
    rcases eligible with ⟨hp,hq,hne⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact fromA x y z hp hq hne
    · exact bonusA x y z hp hq
    by_contra miss
    exact descendA _ miss hp hq x y z rfl
  · rintro ⟨x,y,z,rfl⟩
    rcases eligible with ⟨hp,hq,hne⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact fromB x y z hp hq hne
    · exact bonusB x y z hp hq
    by_contra miss
    exact descendB _ miss hp hq x y z rfl
