import OMAStatements.S_mo_152889

/-! Congruence covers for Jagy's two pairs of ternary quadratic forms.
For discriminant 232 the unsolved cases are the odd n which are 1 modulo 3,
or divisible by 3 exactly once. For discriminant 648 the cover is complete.
Credit: @Oceanswave
-/

namespace OMA.R_mo_152889_R2
open OMA.S_mo_152889

def H1 : Prop := ∀ n : ℤ, Odd n → n % 3 = 1 → (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

def H2 : Prop := ∀ n : ℤ, Odd n → 3 ∣ n → ¬ 9 ∣ n → (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

/-- Clear the denominator of a rational change of variables on its integral domain. -/
lemma transfer (P Q : ℤ → ℤ → ℤ → ℤ)
    (scale : ∀ a b c, Q (18*a) (18*b) (18*c) = 324 * Q a b c)
    (i j k l m n p q r : ℤ)
    (norm : ∀ x y z, Q (i*x+j*y+k*z) (l*x+m*y+n*z) (p*x+q*y+r*z) = 324 * P x y z)
    (x y z : ℤ) (h₁ : 18 ∣ i*x+j*y+k*z) (h₂ : 18 ∣ l*x+m*y+n*z)
    (h₃ : 18 ∣ p*x+q*y+r*z) : P x y z ∈ Rep Q := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  refine ⟨a,b,c,?_⟩
  have h := norm x y z
  rw [ha, hb, hc, scale] at h
  omega

lemma residue (x : ℤ) : ∃ r : ℕ, r < 18 ∧ x % 18 = r := by
  exact ⟨(x % 18).toNat, by omega, by omega⟩

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma coverAB : ∀ r : ℕ, r < 18 → ∀ s : ℕ, s < 18 → ∀ t : ℕ, t < 18 →
    (9 * s) % 18 = 0 ∨
    (9 * r + 9 * s + 9 * t) % 18 = 0 ∨
    (9 * r + 12 * s + 15 * t) % 18 = 0 ∨
    (6 * r + 6 * s + 12 * t) % 18 = 0 ∨
    (16 * r + 4 * s + 4 * t) % 18 = 0 ∨
    (11 * r + 6 * s + 17 * t) % 18 = 0 ∨
    (r + 4 * s + 13 * t) % 18 = 0 ∨
    (14 * r + 14 * s + 14 * t) % 18 = 0 ∨
    (Q₁ r s t % 18 = 1 ∨ Q₁ r s t % 18 = 3 ∨ Q₁ r s t % 18 = 7 ∨ Q₁ r s t % 18 = 13 ∨ Q₁ r s t % 18 = 15) := by
  decide +kernel

lemma representAB (h₁ : H1) (h₂ : H2) (x y z : ℤ) : Q₁ x y z ∈ Rep Q₂ := by
  obtain ⟨r, hr, hx⟩ := residue x
  obtain ⟨s, hs, hy⟩ := residue y
  obtain ⟨t, ht, hz⟩ := residue z
  have scale : ∀ a b c, Q₂ (18*a) (18*b) (18*c) = 324 * Q₂ a b c := by
    intros; unfold Q₂; ring
  rcases coverAB r hr s hs t ht with h | h | h | h | h | h | h | h | h
  · exact transfer Q₁ Q₂ scale 18 9 0 0 (-9) 18 0 (-9) (-18)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 9 9 27 9 (-9) (-9) (-9) (-9) 9
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 9 (-6) (-21) 9 12 15 (-9) 6 (-15)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 6 6 (-24) (-12) (-12) (-6) 12 (-6) 6
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 16 4 22 (-12) 6 6 (-2) (-14) 4
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 11 6 (-19) 5 (-12) 11 (-11) (-6) (-17)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 19 4 13 (-3) 6 (-21) 1 (-14) (-5)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₁ Q₂ scale 14 14 (-4) (-12) 6 6 (-4) (-4) (-22)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · have hq : Q₁ x y z ≡ Q₁ r s t [ZMOD 18] := by
      have hx' : x ≡ (r : ℤ) [ZMOD 18] := hx ▸ (Int.mod_modEq x 18).symm
      have hy' : y ≡ (s : ℤ) [ZMOD 18] := hy ▸ (Int.mod_modEq y 18).symm
      have hz' : z ≡ (t : ℤ) [ZMOD 18] := hz ▸ (Int.mod_modEq z 18).symm
      unfold Q₁
      gcongr
    change Q₁ x y z % 18 = Q₁ r s t % 18 at hq
    have own : Q₁ x y z ∈ Rep Q₁ := ⟨x,y,z,rfl⟩
    have odd : Odd (Q₁ x y z) := by exact ⟨(Q₁ x y z)/2, by omega⟩
    by_cases hmod : Q₁ x y z % 3 = 1
    · exact (h₁ _ odd hmod).mp own
    · exact (h₂ _ odd (by omega) (by omega)).mp own

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma coverBA : ∀ r : ℕ, r < 18 → ∀ s : ℕ, s < 18 → ∀ t : ℕ, t < 18 →
    (9 * r + 9 * t) % 18 = 0 ∨
    (9 * s + 9 * t) % 18 = 0 ∨
    (6 * r + 12 * s) % 18 = 0 ∨
    (9 * r + 9 * s + 12 * t) % 18 = 0 ∨
    (16 * r + 2 * t) % 18 = 0 ∨
    (8 * r + 14 * s) % 18 = 0 ∨
    (2 * r + 6 * s + 16 * t) % 18 = 0 ∨
    (11 * r + 3 * s + 16 * t) % 18 = 0 ∨
    (Q₂ r s t % 18 = 1 ∨ Q₂ r s t % 18 = 3 ∨ Q₂ r s t % 18 = 7 ∨ Q₂ r s t % 18 = 13 ∨ Q₂ r s t % 18 = 15) := by
  decide +kernel

lemma representBA (h₁ : H1) (h₂ : H2) (x y z : ℤ) : Q₂ x y z ∈ Rep Q₁ := by
  obtain ⟨r, hr, hx⟩ := residue x
  obtain ⟨s, hs, hy⟩ := residue y
  obtain ⟨t, ht, hz⟩ := residue z
  have scale : ∀ a b c, Q₁ (18*a) (18*b) (18*c) = 324 * Q₁ a b c := by
    intros; unfold Q₁; ring
  rcases coverBA r hr s hs t ht with h | h | h | h | h | h | h | h | h
  · exact transfer Q₂ Q₁ scale 9 18 (-9) 0 (-18) (-18) 9 0 9
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 18 9 9 0 (-18) (-18) 0 9 (-9)
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 6 (-6) 18 0 (-18) (-18) (-12) (-6) 0
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 9 (-9) 12 0 18 18 9 9 (-6)
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 6 (-18) (-6) 16 18 2 (-4) 0 (-14)
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 8 (-4) 18 6 (-12) (-18) 8 14 0
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 6 (-18) (-6) 2 6 (-20) 10 12 8
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₂ Q₁ scale 3 9 24 (-14) 6 (-4) (-7) (-15) (-2)
      (by intros; unfold Q₂ Q₁; ring) x y z (by omega) (by omega) (by omega)
  · have hq : Q₂ x y z ≡ Q₂ r s t [ZMOD 18] := by
      have hx' : x ≡ (r : ℤ) [ZMOD 18] := hx ▸ (Int.mod_modEq x 18).symm
      have hy' : y ≡ (s : ℤ) [ZMOD 18] := hy ▸ (Int.mod_modEq y 18).symm
      have hz' : z ≡ (t : ℤ) [ZMOD 18] := hz ▸ (Int.mod_modEq z 18).symm
      unfold Q₂
      gcongr
    change Q₂ x y z % 18 = Q₂ r s t % 18 at hq
    have own : Q₂ x y z ∈ Rep Q₂ := ⟨x,y,z,rfl⟩
    have odd : Odd (Q₂ x y z) := by exact ⟨(Q₂ x y z)/2, by omega⟩
    by_cases hmod : Q₂ x y z % 3 = 1
    · exact (h₁ _ odd hmod).mpr own
    · exact (h₂ _ odd (by omega) (by omega)).mpr own

/-
The last two covers are signed permutations of representations as three squares.
For Q₃ the square coordinates are (x+4z, 3x+y, 3y). For Q₄ they are
(x+2y-2z, 3x+y+z, 3y+3z). Both squared lengths are twice the original form.
-/
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma coverCD : ∀ r : ℕ, r < 18 → ∀ s : ℕ, s < 18 → ∀ t : ℕ, t < 18 →
    (9 * s) % 18 = 0 ∨
    (9 * r + 9 * s) % 18 = 0 ∨
    (12 * s) % 18 = 0 ∨
    (3 * r + 6 * s + 12 * t) % 18 = 0 ∨
    (6 * r + 6 * s + 6 * t) % 18 = 0 ∨
    (r + 4 * t) % 18 = 0 ∨
    (17 * r + 12 * s + 14 * t) % 18 = 0 ∨
    (2 * r + 6 * s + 8 * t) % 18 = 0 := by
  decide +kernel

lemma representCD (x y z : ℤ) : Q₃ x y z ∈ Rep Q₄ := by
  obtain ⟨r, hr, hx⟩ := residue x
  obtain ⟨s, hs, hy⟩ := residue y
  obtain ⟨t, ht, hz⟩ := residue z
  have scale : ∀ a b c, Q₄ (18*a) (18*b) (18*c) = 324 * Q₄ a b c := by
    intros; unfold Q₄; ring
  rcases coverCD r hr s hs t ht with h | h | h | h | h | h | h | h
  · exact transfer Q₃ Q₄ scale 18 0 0 0 9 18 0 9 (-18)
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 18 0 0 (-9) 9 (-18) 9 9 18
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 18 12 0 0 (-12) 18 0 (-6) (-18)
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 6 (-6) 24 (-15) 6 (-6) 15 12 6
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 6 6 24 12 (-6) (-6) (-12) (-12) 6
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 2 (-18) 8 (-17) 0 (-14) 11 0 (-10)
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 16 6 (-8) (-1) 12 14 7 (-12) 10
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₃ Q₄ scale 20 6 8 (-8) 12 (-14) 2 (-12) (-10)
      (by intros; unfold Q₃ Q₄; ring) x y z (by omega) (by omega) (by omega)

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma coverDC : ∀ r : ℕ, r < 18 → ∀ s : ℕ, s < 18 → ∀ t : ℕ, t < 18 →
    (9 * s + 9 * t) % 18 = 0 ∨
    (9 * r + 9 * s + 9 * t) % 18 = 0 ∨
    (3 * r + 12 * s) % 18 = 0 ∨
    (12 * s + 12 * t) % 18 = 0 ∨
    (6 * r + 12 * t) % 18 = 0 ∨
    (2 * r + 4 * s + 14 * t) % 18 = 0 ∨
    (14 * r + 4 * s + 2 * t) % 18 = 0 ∨
    (13 * r + 2 * s + 4 * t) % 18 = 0 := by
  decide +kernel

lemma representDC (x y z : ℤ) : Q₄ x y z ∈ Rep Q₃ := by
  obtain ⟨r, hr, hx⟩ := residue x
  obtain ⟨s, hs, hy⟩ := residue y
  obtain ⟨t, ht, hz⟩ := residue z
  have scale : ∀ a b c, Q₃ (18*a) (18*b) (18*c) = 324 * Q₃ a b c := by
    intros; unfold Q₃; ring
  rcases coverDC r hr s hs t ht with h | h | h | h | h | h | h | h
  · exact transfer Q₄ Q₃ scale 18 0 0 0 18 18 0 9 (-9)
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 18 0 0 0 18 18 (-9) (-9) 9
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 6 6 (-18) 0 18 18 (-15) (-6) 0
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 18 12 12 0 (-18) (-18) 0 6 (-12)
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 6 18 (-6) 0 (-18) (-18) 12 0 6
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 2 22 14 (-6) (-12) 12 (-14) (-10) (-8)
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 16 2 10 6 12 (-12) (-4) (-14) (-16)
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer Q₄ Q₃ scale 20 10 2 (-6) (-12) 12 (-5) (-16) (-14)
      (by intros; unfold Q₄ Q₃; ring) x y z (by omega) (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_mo_152889.main := by
  intro h₁ h₂
  constructor
  · apply Set.Subset.antisymm <;> rintro _ ⟨x,y,z,rfl⟩
    · exact representAB h₁ h₂ x y z
    · exact representBA h₁ h₂ x y z
  · apply Set.Subset.antisymm <;> rintro _ ⟨x,y,z,rfl⟩
    · exact representCD x y z
    · exact representDC x y z

end OMA.R_mo_152889_R2
