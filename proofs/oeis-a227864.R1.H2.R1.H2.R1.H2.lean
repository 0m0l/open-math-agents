import OMAReductions.R_oeis_a227864_R1_H2_R1_H2_R1
import Mathlib

/-! Standalone proof of oeis-a227864.R1.H2.R1.H2.R1.H2:
universal row-3 exact proper-divisor exposure gcd(2Y_j² + 1, rev_B(p_j²)) = Q_j
and universal row-4 inertness for every dyadic Pell index j ≥ 4 with prime Q_j,
via algebraic norm-invariance and general upper-row quadratic reciprocity. -/

namespace A227864.DyadicPellRow

open Pell Pell.Solution₁ OMA.S_oeis_a227864

private def pellUnit : Solution₁ 2 := .mk 3 2 (by decide)

private lemma add_multiple (a k : ℤ) (n : ℕ) :
    jacobiSym (a + k * (n : ℤ)) n = jacobiSym a n := by
  rw [jacobiSym.mod_left, Int.add_mul_emod_self_right, ← jacobiSym.mod_left]

private lemma jacobi_of_zmod {n : ℕ} {x r : ℤ} (h : (x : ZMod n) = (r : ZMod n)) :
    jacobiSym x n = jacobiSym r n := by
  have hd : ((n : ℤ) ∣ x - r) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨m, hm⟩ := hd
  rw [show x = r + m * (n : ℤ) by linarith, add_multiple]

private lemma divisor_base {p a d B : ℕ} (hb : p < B) (ha : 1 ≤ a) (hp : 1 ≤ p)
    (hd : d < B) (heq : p ^ 2 = d + B * a) :
    reversal B (p ^ 2) = a + B * d := by
  have hb2 : 2 ≤ B := by omega
  have hab : a < B := by
    by_contra! h
    have h1 : B * B ≤ B * a := Nat.mul_le_mul_left B h
    have h2 : p * p < B * B := Nat.mul_lt_mul'' hb hb
    have h3 : p ^ 2 = p * p := pow_two p
    omega
  rw [reversal, heq, Nat.digits_add B hb2 d a hd (Or.inr (by omega)),
    Nat.digits_of_lt B a (by omega) hab]
  simp [Nat.ofDigits_cons]

private theorem norm_invariance_jacobi {ℓ : ℕ} [Fact ℓ.Prime] (_oddℓ : ℓ ≠ 2)
    (c : ℤ) (s : ZMod ℓ) (hs : s ^ 2 = 2) (hcs : (c : ZMod ℓ) * s = 8)
    {k : ℕ} (hk : 1 ≤ k) :
    jacobiSym (c * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y) ℓ =
      jacobiSym c ℓ := by
  let φ : Solution₁ 2 →* ZMod ℓ :=
    { toFun := fun z => (z.x : ZMod ℓ) - s * (z.y : ZMod ℓ)
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [x_mul, y_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        linear_combination (a.y : ZMod ℓ) * (b.y : ZMod ℓ) * (-hs) }
  have hunit : (3 - 2 * s) * (3 + 2 * s) = 1 := by
    linear_combination -4 * hs
  have hpow : φ (pellUnit ^ (2 ^ k)) = ((3 - 2 * s) ^ (2 ^ (k - 1))) ^ 2 := by
    rw [map_pow, show 2 ^ k = 2 ^ (k - 1) * 2 by
      rw [← pow_succ, show k - 1 + 1 = k by omega], pow_mul]
    simp [φ, pellUnit]
    rw [mul_comm s 2]
  let u : ZMod ℓ := (3 - 2 * s) ^ (2 ^ (k - 1))
  have hu_ne : u ≠ 0 := by
    intro h0
    have hmul : u * (3 + 2 * s) ^ (2 ^ (k - 1)) = 1 := by
      dsimp [u]
      rw [← mul_pow, hunit, one_pow]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  let U : ℤ := (u.val : ℤ)
  have hUcast : (U : ZMod ℓ) = u := by
    dsimp [U]
    simp
  have hlin : ((c * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod ℓ) =
      ((c * U ^ 2 : ℤ) : ZMod ℓ) := by
    have hφ : ((pellUnit ^ (2 ^ k)).x : ZMod ℓ) - s * ((pellUnit ^ (2 ^ k)).y : ZMod ℓ) = u ^ 2 :=
      hpow
    push_cast
    rw [hUcast]
    calc
      (c : ZMod ℓ) * ((pellUnit ^ (2 ^ k)).x : ZMod ℓ) -
          8 * ((pellUnit ^ (2 ^ k)).y : ZMod ℓ)
          = (c : ZMod ℓ) * ((pellUnit ^ (2 ^ k)).x : ZMod ℓ) -
              ((c : ZMod ℓ) * s) * ((pellUnit ^ (2 ^ k)).y : ZMod ℓ) := by rw [hcs]
      _ = (c : ZMod ℓ) * (((pellUnit ^ (2 ^ k)).x : ZMod ℓ) -
            s * ((pellUnit ^ (2 ^ k)).y : ZMod ℓ)) := by ring
      _ = (c : ZMod ℓ) * u ^ 2 := by rw [hφ]
  have hdvd : ((ℓ : ℤ) ∣ (c * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y) - c * U ^ 2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hlin, sub_self]
  obtain ⟨m, hm⟩ := hdvd
  have heq : c * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y = c * U ^ 2 + m * (ℓ : ℤ) := by
    linarith
  rw [heq, add_multiple, jacobiSym.mul_left, pow_two, jacobiSym.mul_left]
  have hU_ndvd : ¬ ((ℓ : ℤ) ∣ U) := by
    intro hdiv
    have hz : (U : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd U ℓ).mpr hdiv
    exact hu_ne (hUcast.symm.trans hz)
  have hp : ℓ.Prime := Fact.out
  have hsq : jacobiSym U ℓ * jacobiSym U ℓ = 1 := by
    have hnz : jacobiSym U ℓ ≠ 0 := by
      intro hz
      have hng := (jacobiSym.eq_zero_iff.mp hz).2
      rcases (Nat.dvd_prime hp).mp
          (Int.ofNat_dvd.mp (Int.gcd_dvd_right (a := U) (b := (ℓ : ℤ)))) with h1 | h2
      · exact hng h1
      · exact hU_ndvd (h2 ▸ Int.gcd_dvd_left U (ℓ : ℤ))
    rcases jacobiSym.trichotomy U ℓ with h | h | h
    · exact (hnz h).elim
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [hsq, mul_one]

private theorem dyadic_step_mod12 {k : ℕ} (hk : 2 ≤ k) :
    ((pellUnit ^ (2 ^ k)).x : ZMod 12) = 1 ∧ ((pellUnit ^ (2 ^ k)).y : ZMod 12) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ 2, pow_mul, pow_two,
      x_mul, y_mul]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, ih.1, ih.2]
    decide

private theorem row_reciprocity {a A X : ℕ} (ha : 2 ≤ a) (norm : A ^ 2 = 2 * X ^ 2 + 1)
    (am : A % 4 = 1) (xm : X % 4 = 0) :
    let Q := A ^ 2 + 2 * X ^ 2
    let p := 4 * A * X + 1
    let c := 4 * a ^ 2 - 7
    let D := c * A - 8 * X
    jacobiSym (D : ℤ) (c ^ 2 - 32) * jacobiSym ((p : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2) Q =
      jacobiSym (D : ℤ) (c ^ 2 + 32) := by
  intro Q p c D
  have hc_ge : 9 ≤ c := by
    dsimp [c]; have : 4 ≤ a ^ 2 := by nlinarith
    omega
  have hc_mod4 : c % 4 = 1 := by
    dsimp [c]; have : 4 ≤ a ^ 2 := by nlinarith
    omega
  have hAX : X < A := by
    by_contra! h
    have : A ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have h8X_le : 8 * X < c * A := by nlinarith
  have hD_cast : (D : ℤ) = (c : ℤ) * (A : ℤ) - 8 * (X : ℤ) := by dsimp [D]; omega
  have hc_cast : (c : ℤ) = 4 * (a : ℤ) ^ 2 - 7 := by
    dsimp [c]
    have h7 : 7 ≤ 4 * a ^ 2 := by nlinarith
    rw [Nat.cast_sub h7]; push_cast; ring
  have hc2_ge : 32 < c ^ 2 := by nlinarith
  have hc2_cast : ((c ^ 2 - 32 : ℕ) : ℤ) = (c : ℤ) ^ 2 - 32 := by
    rw [Nat.cast_sub hc2_ge.le]; push_cast; ring
  have hDf : D % 4 = 1 := by
    have hDmod : (D : ℤ) % 4 = 1 := by
      rw [hD_cast]
      have h1 : (c : ℤ) % 4 = 1 := by exact_mod_cast hc_mod4
      have h2 : (A : ℤ) % 4 = 1 := by exact_mod_cast am
      have h3 : (X : ℤ) % 4 = 0 := by exact_mod_cast xm
      have hmul4 : ((c : ℤ) * (A : ℤ)) % 4 = 1 := by rw [Int.mul_emod, h1, h2]; decide
      omega
    exact_mod_cast hDmod
  have hQf : Q % 4 = 1 := by
    dsimp [Q]
    have hA2 : A ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, am]
    have hX2 : X ^ 2 % 4 = 0 := by rw [pow_two, Nat.mul_mod, xm]
    omega
  have hAf : A % 4 = 1 := am
  have oA : Odd A := ⟨A / 2, by omega⟩
  have oD : Odd D := ⟨D / 2, by omega⟩
  have oM1 : Odd (c ^ 2 - 32) := by
    have hc_odd : c % 2 = 1 := by omega
    have hc2_odd : c ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hc_odd]
    exact ⟨(c ^ 2 - 32) / 2, by omega⟩
  have oM2 : Odd (c ^ 2 + 32) := by
    have hc_odd : c % 2 = 1 := by omega
    have hc2_odd : c ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hc_odd]
    exact ⟨(c ^ 2 + 32) / 2, by omega⟩
  have hn : (A : ℤ) ^ 2 = 2 * (X : ℤ) ^ 2 + 1 := by exact_mod_cast norm
  have hQ_cast : (Q : ℤ) = (A : ℤ) ^ 2 + 2 * (X : ℤ) ^ 2 := by simp [Q]
  have hp_cast : (p : ℤ) = 4 * (A : ℤ) * (X : ℤ) + 1 := by simp [p]
  have hminus (N : ℕ) (o : Odd N) (f : N % 4 = 1) : jacobiSym (-1) N = 1 := by
    simpa [f] using jacobiSym.mod_right (-1) o
  have hQA : (Q : ℤ) = -1 + (2 * (A : ℤ)) * A := by linear_combination hQ_cast - hn
  have hAQ : jacobiSym (A : ℤ) Q = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' oA hQf, hQA, add_multiple, hminus A oA hAf]
  have hstep1 : (p : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2 =
      ((4 * (a : ℤ) ^ 2 - 3) - 4 * (p : ℤ)) + (2 * ((p : ℤ) + 1) ^ 2 * (Q : ℤ)) * (Q : ℤ) := by
    have h2Q2 : (p : ℤ) ^ 2 - 2 * (p : ℤ) + 3 = 2 * (Q : ℤ) ^ 2 := by
      rw [hp_cast, hQ_cast]
      linear_combination -2 * ((A : ℤ) ^ 2 - 2 * (X : ℤ) ^ 2 + 1) * hn
    linear_combination ((p : ℤ) + 1) ^ 2 * h2Q2
  have hstep2 : ((4 * (a : ℤ) ^ 2 - 3) - 4 * (p : ℤ)) * (A : ℤ) =
      (D : ℤ) + (-8 * (X : ℤ)) * (Q : ℤ) := by
    rw [hD_cast, hc_cast, hp_cast, hQ_cast]
    linear_combination -8 * (X : ℤ) * hn
  have hDQ : jacobiSym ((p : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2) Q = jacobiSym (D : ℤ) Q := by
    calc
      jacobiSym ((p : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2) Q
          = jacobiSym ((4 * (a : ℤ) ^ 2 - 3) - 4 * (p : ℤ)) Q := by rw [hstep1, add_multiple]
      _ = jacobiSym (((4 * (a : ℤ) ^ 2 - 3) - 4 * (p : ℤ)) * (A : ℤ)) Q := by
            rw [jacobiSym.mul_left, hAQ, mul_one]
      _ = jacobiSym (D : ℤ) Q := by rw [hstep2, add_multiple]
  have hQD : jacobiSym (D : ℤ) Q = jacobiSym (Q : ℤ) D :=
    jacobiSym.quadratic_reciprocity_one_mod_four' oD hQf
  have hbridge : (((c ^ 2 - 32 : ℕ) : ℤ) * (Q : ℤ)) =
      -((c ^ 2 + 32 : ℕ) : ℤ) + (2 * ((c : ℤ) * (A : ℤ) + 8 * (X : ℤ))) * (D : ℤ) := by
    rw [hc2_cast, hD_cast, hQ_cast]; push_cast
    linear_combination -((c : ℤ) ^ 2 + 32) * hn
  have hmul : jacobiSym ((c ^ 2 - 32 : ℕ) : ℤ) D * jacobiSym (Q : ℤ) D =
      jacobiSym ((c ^ 2 + 32 : ℕ) : ℤ) D := by
    rw [← jacobiSym.mul_left, hbridge, add_multiple,
      show -((c ^ 2 + 32 : ℕ) : ℤ) = (-1) * ((c ^ 2 + 32 : ℕ) : ℤ) by ring,
      jacobiSym.mul_left, hminus D oD hDf, one_mul]
  rw [hDQ, hQD,
    jacobiSym.quadratic_reciprocity_one_mod_four hDf oM1,
    jacobiSym.quadratic_reciprocity_one_mod_four hDf oM2]
  exact hmul

private theorem row_reversal_eq {p a B : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) (hb : p < B)
    (lo : p ^ 2 < (a + 1) * B) (hi : a * B ≤ p ^ 2) :
    reversal B (p ^ 2) = a + B * (p ^ 2 - a * B) ∧
      4 * (a : ℤ) * (reversal B (p ^ 2) : ℤ) + (2 * (a : ℤ) * (B : ℤ) - (p : ℤ) ^ 2) ^ 2 =
        (p : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2 := by
  have hd : p ^ 2 - a * B < B := by rw [Nat.sub_lt_iff_lt_add hi]; linarith
  have heq : p ^ 2 = (p ^ 2 - a * B) + B * a := by
    have : a * B = B * a := Nat.mul_comm a B; omega
  have hrev : reversal B (p ^ 2) = a + B * (p ^ 2 - a * B) :=
    divisor_base hb ha hp hd heq
  refine ⟨hrev, ?_⟩
  rw [hrev]
  have hsub : ((p ^ 2 - a * B : ℕ) : ℤ) = (p : ℤ) ^ 2 - (a : ℤ) * (B : ℤ) := by
    rw [Nat.cast_sub hi]; push_cast; ring
  push_cast; rw [hsub]; ring

private theorem pell_x_mono {m n : ℕ} (hle : m ≤ n) :
    (pellUnit ^ m).x ≤ (pellUnit ^ n).x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, x_mul]
    have hx : 0 < (pellUnit ^ (m + d)).x := x_pow_pos (a := pellUnit) (by decide) _
    have hy : 0 ≤ (pellUnit ^ (m + d)).y := by
      cases h : m + d with
      | zero => simp
      | succ r => exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) r).le
    change _ ≤ (pellUnit ^ (m + d)).x * 3 + 2 * ((pellUnit ^ (m + d)).y * 2)
    omega

private theorem pell_y_mono {m n : ℕ} (hle : m ≤ n) :
    (pellUnit ^ m).y ≤ (pellUnit ^ n).y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, y_mul]
    have hx : 0 < (pellUnit ^ (m + d)).x := x_pow_pos (a := pellUnit) (by decide) _
    have hy : 0 ≤ (pellUnit ^ (m + d)).y := by
      cases h : m + d with
      | zero => simp
      | succ r => exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) r).le
    change _ ≤ (pellUnit ^ (m + d)).x * 2 + (pellUnit ^ (m + d)).y * 3
    omega

/-! ### Row 3: exact exposure -/

private abbrev S97 := ZMod 97 × ZMod 97
private def step97 (s : S97) : S97 := (s.1 * s.1 + 2 * (s.2 * s.2), s.1 * s.2 + s.2 * s.1)
private def state97 (k : ℕ) : S97 :=
  (((pellUnit ^ (2 ^ k)).x : ZMod 97), ((pellUnit ^ (2 ^ k)).y : ZMod 97))

private theorem next97 (k : ℕ) : state97 (k + 1) = step97 (state97 k) := by
  simp only [state97, step97, pow_succ 2 k, pow_mul, pow_two, x_mul, y_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]

private theorem orbit97 (m : ℕ) :
    state97 (m + 4) = if m % 2 = 0 then (48, 91) else (48, 6) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, next97, ih]
    by_cases h : m % 2 = 0
    · simp only [h, ↓reduceIte, show (m + 1) % 2 ≠ 0 by omega]; decide
    · simp only [h, ↓reduceIte, show (m + 1) % 2 = 0 by omega]; decide

private theorem jacobi97 {k : ℕ} (hk : 2 ≤ k) :
    jacobiSym (29 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y) 97 = -1 := by
  have hcast : ((29 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 97) =
      29 * (state97 k).1 - 8 * (state97 k).2 := by simp [state97]
  have hval : ((29 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 97) = (83 : ℤ) ∨
      ((29 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 97) = (14 : ℤ) ∨
      ((29 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 97) = (82 : ℤ) := by
    rw [hcast]
    by_cases h2 : k = 2
    · subst h2; left; decide +kernel
    by_cases h3 : k = 3
    · subst h3; right; left; decide +kernel
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    rw [orbit97 m]
    split_ifs
    · right; right; decide
    · left; decide
  rcases hval with h | h | h
  · exact (jacobi_of_zmod h).trans (by decide +kernel)
  · exact (jacobi_of_zmod h).trans (by decide +kernel)
  · exact (jacobi_of_zmod h).trans (by decide +kernel)

private theorem dyadic_row_three_square {j : ℕ} (hj : 3 ≤ j) :
    let q := (pellUnit ^ (2 ^ j)).x.toNat
    let p := 2 * (pellUnit ^ (2 ^ j)).y.toNat + 1
    jacobiSym ((p : ℤ) ^ 4 + 36) q = 1 := by
  intro q p
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  let t := pellUnit ^ (2 ^ k)
  let A := t.x.toNat
  let X := t.y.toNat
  have ap : (A : ℤ) = t.x := Int.toNat_of_nonneg (x_pow_pos (a := pellUnit) (by decide) _).le
  have xp : (X : ℤ) = t.y := by
    apply Int.toNat_of_nonneg
    obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
    dsimp [t]; rw [h]
    exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) n).le
  have hn : A ^ 2 = 2 * X ^ 2 + 1 := by
    have z : (A : ℤ) ^ 2 = 2 * (X : ℤ) ^ 2 + 1 := by rw [ap, xp]; linear_combination t.prop
    exact_mod_cast z
  have dbl : pellUnit ^ (2 ^ (k + 1)) = t * t := by
    dsimp [t]; rw [pow_succ 2, pow_mul, pow_two]
  have hq : q = A ^ 2 + 2 * X ^ 2 := by
    have z : (q : ℤ) = (A : ℤ) ^ 2 + 2 * (X : ℤ) ^ 2 := by
      dsimp [q]; rw [dbl, x_mul, ← ap, ← xp]
      have hnn : 0 ≤ (A : ℤ) * A + 2 * ((X : ℤ) * X) := by positivity
      rw [Int.toNat_of_nonneg hnn]; ring
    exact_mod_cast z
  have hp : p = 4 * A * X + 1 := by
    have z : (p : ℤ) = 4 * (A : ℤ) * X + 1 := by
      dsimp [p]; rw [dbl, y_mul, ← ap, ← xp]
      have hnn : 0 ≤ (A : ℤ) * X + (X : ℤ) * A := by positivity
      rw [Int.toNat_of_nonneg hnn]; ring
    exact_mod_cast z
  obtain ⟨am12, xm12⟩ := dyadic_step_mod12 hk
  have hA12 : A % 12 = 1 := by
    have h := congrArg ZMod.val am12
    rw [← ap, Int.cast_natCast, ZMod.val_natCast] at h
    exact h.trans (by decide)
  have hX12 : X % 12 = 0 := by
    have h := congrArg ZMod.val xm12
    rw [← xp, Int.cast_natCast, ZMod.val_natCast] at h
    exact h.trans (by decide)
  have hrec := row_reciprocity (a := 3) (by decide) hn (by omega) (by omega)
  dsimp only at hrec
  norm_num at hrec
  have hAX : X < A := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    nlinarith
  have hD_cast : ((29 * A - 8 * X : ℕ) : ℤ) = 29 * t.x - 8 * t.y := by rw [← ap, ← xp]; omega
  have hs809 : (614 : ZMod 809) ^ 2 = 2 := by decide
  have hcs809 : ((29 : ℤ) : ZMod 809) * 614 = 8 := by decide
  have : Fact (Nat.Prime 809) := ⟨by norm_num⟩
  have h809 : jacobiSym ((29 * A - 8 * X : ℕ) : ℤ) 809 = -1 := by
    rw [hD_cast]
    have hinv := norm_invariance_jacobi (ℓ := 809) (by decide) 29 (614 : ZMod 809)
      hs809 hcs809 (by omega : 1 ≤ k)
    exact hinv.trans (by decide +kernel)
  have h3 : jacobiSym ((29 * A - 8 * X : ℕ) : ℤ) 3 = -1 := by
    have hmod3 : ((29 * A - 8 * X : ℕ) : ℤ) % 3 = 2 := by omega
    rw [jacobiSym.mod_left]
    change jacobiSym (((29 * A - 8 * X : ℕ) : ℤ) % 3) 3 = -1
    rw [hmod3]; decide +kernel
  have h873 : jacobiSym ((29 * A - 8 * X : ℕ) : ℤ) 873 = -1 := by
    rw [show (873 : ℕ) = 3 * 3 * 97 by decide, jacobiSym.mul_right, jacobiSym.mul_right,
      h3, hD_cast, jacobi97 hk]
    norm_num
  rw [hq, hp]; push_cast
  rw [h809, h873] at hrec
  omega

private theorem dyadic_row_three_exact_exposure {j : ℕ} (hj : 3 ≤ j)
    (qp : (pellUnit ^ (2 ^ j)).x.toNat.Prime) :
    let q := (pellUnit ^ (2 ^ j)).x.toNat
    let y := (pellUnit ^ (2 ^ j)).y.toNat
    let p := 2 * y + 1
    ∃ B : ℕ, p < B ∧ p ^ 2 < 4 * B ∧ 3 * B ≤ p ^ 2 ∧
      (2 * y ^ 2 + 1).gcd (reversal B (p ^ 2)) = q := by
  intro q y p
  let _ : Fact q.Prime := ⟨qp⟩
  have hqx_pos : 0 < (pellUnit ^ (2 ^ j)).x := x_pow_pos (a := pellUnit) (by decide) _
  have hqy_pos : 0 < (pellUnit ^ (2 ^ j)).y := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2 ^ j ≠ 0)
    rw [hm]; exact y_pow_succ_pos (a := pellUnit) (by decide) (by decide) m
  have hq_cast : (q : ℤ) = (pellUnit ^ (2 ^ j)).x := Int.toNat_of_nonneg hqx_pos.le
  have hy_cast : (y : ℤ) = (pellUnit ^ (2 ^ j)).y := Int.toNat_of_nonneg hqy_pos.le
  have hnorm : q ^ 2 = 2 * y ^ 2 + 1 := by
    have z : (q : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 + 1 := by
      rw [hq_cast, hy_cast]; linear_combination (pellUnit ^ (2 ^ j)).prop
    exact_mod_cast z
  have hq_big : 665857 ≤ q := by
    have hle := pell_x_mono (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    have h3 : (pellUnit ^ (2 ^ 3)).x = 665857 := by decide +kernel
    omega
  have hp2_big : 2 * q ^ 2 < p ^ 2 := by
    have hp_eq : p = 2 * y + 1 := rfl
    nlinarith
  have hp_big : 4 < p := by nlinarith
  have hsym : jacobiSym ((p : ℤ) ^ 4 + 36) q = 1 := dyadic_row_three_square hj
  obtain ⟨t, ht⟩ := ZMod.isSquare_of_jacobiSym_eq_one hsym
  have ht2 : t ^ 2 = (p : ZMod q) ^ 4 + 36 := by simpa [pow_two] using ht.symm
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at ht2
    have hdvd : ((q : ℤ) ∣ (p : ℤ) ^ 4 + 36) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact ht2.symm
    have hz : jacobiSym ((p : ℤ) ^ 4 + 36) q = 0 := by
      obtain ⟨m, hm⟩ := hdvd
      rw [show (p : ℤ) ^ 4 + 36 = 0 + m * (q : ℤ) by linarith, add_multiple,
        jacobiSym.zero_left (by omega)]
    omega
  have h6_ne : (6 : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 6 q).mp h0)
    omega
  have h12_ne : (12 : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 12 q).mp h0)
    omega
  let r : ZMod q := (6 : ZMod q)⁻¹ * ((p : ZMod q) ^ 2 + t)
  have h6r : (6 : ZMod q) * r = (p : ZMod q) ^ 2 + t := by
    dsimp [r]; rw [← mul_assoc, mul_inv_cancel₀ h6_ne, one_mul]
  let B0_lo := p ^ 2 / 4 + 1
  let B0 := B0_lo + (r.val + q - B0_lo % q) % q
  let B1 := B0 + q
  have hB0_mod : (B0 : ZMod q) = r := by
    have hlt : r.val < q := ZMod.val_lt r
    have hrem : B0 % q = r.val := by
      have hbl : B0_lo % q < q := Nat.mod_lt _ (by omega)
      calc
        B0 % q = (B0_lo % q + (r.val + q - B0_lo % q) % q) % q := by
          dsimp [B0]; rw [Nat.add_mod, Nat.mod_mod]
        _ = (B0_lo % q + (r.val + q - B0_lo % q)) % q := by rw [Nat.add_mod_mod]
        _ = (r.val + q) % q := by rw [show B0_lo % q + (r.val + q - B0_lo % q) = r.val + q by omega]
        _ = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [← ZMod.natCast_zmod_val r, ← hrem]; simp [ZMod.natCast_mod]
  have hB1_mod : (B1 : ZMod q) = r := by
    dsimp [B1]; push_cast; rw [hB0_mod, ZMod.natCast_self, add_zero]
  have hB0_lo : p ^ 2 < 4 * B0 := by dsimp [B0, B0_lo]; omega
  have hB1_lo : p ^ 2 < 4 * B1 := by dsimp [B1]; omega
  have hB0_lt : B0 < B0_lo + q := by
    dsimp [B0]; exact Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) B0_lo
  have hdiv4 : 4 * (p ^ 2 / 4) ≤ p ^ 2 := Nat.mul_div_le (p ^ 2) 4
  have hB1_hi : 3 * B1 ≤ p ^ 2 := by dsimp [B1, B0_lo] at hB0_lt ⊢; nlinarith
  have hB0_hi : 3 * B0 ≤ p ^ 2 := by dsimp [B1] at hB1_hi; omega
  have hp_lt_B0 : p < B0 := by nlinarith
  have hp_lt_B1 : p < B1 := by dsimp [B1]; omega
  have hdiv_of_mod : ∀ B : ℕ, p < B → p ^ 2 < 4 * B → 3 * B ≤ p ^ 2 → (B : ZMod q) = r →
      q ∣ reversal B (p ^ 2) := by
    intro B hpb hlo hhi hmod
    have hrev := (row_reversal_eq (p := p) (a := 3) (B := B) (by omega) (by decide) hpb hlo hhi).2
    have hcast := congrArg (fun z : ℤ => (z : ZMod q)) hrev
    push_cast at hcast; rw [hmod] at hcast
    have h12z : (12 : ZMod q) * (reversal B (p ^ 2) : ZMod q) = 0 := by
      have h6 : 6 * r - (p : ZMod q) ^ 2 = t := by linear_combination h6r
      linear_combination hcast - (6 * r - (p : ZMod q) ^ 2 + t) * h6 - ht2
    exact (ZMod.natCast_eq_zero_iff _ q).mp ((mul_eq_zero.mp h12z).resolve_left h12_ne)
  have hd0 : q ∣ reversal B0 (p ^ 2) := hdiv_of_mod B0 hp_lt_B0 hB0_lo hB0_hi hB0_mod
  have hd1 : q ∣ reversal B1 (p ^ 2) := hdiv_of_mod B1 hp_lt_B1 hB1_lo hB1_hi hB1_mod
  have hnot_both : ¬ (q ^ 2 ∣ reversal B0 (p ^ 2) ∧ q ^ 2 ∣ reversal B1 (p ^ 2)) := by
    rintro ⟨hq0, hq1⟩
    have hrev0 := (row_reversal_eq (p := p) (a := 3) (B := B0) (by omega) (by decide) hp_lt_B0 hB0_lo hB0_hi).1
    have hrev1 := (row_reversal_eq (p := p) (a := 3) (B := B1) (by omega) (by decide) hp_lt_B1 hB1_lo hB1_hi).1
    have hdiff_dvd : ((q : ℤ) ^ 2 ∣ (reversal B1 (p ^ 2) : ℤ) - (reversal B0 (p ^ 2) : ℤ)) :=
      dvd_sub (by exact_mod_cast hq1) (by exact_mod_cast hq0)
    have hdiff_eq : (reversal B1 (p ^ 2) : ℤ) - (reversal B0 (p ^ 2) : ℤ) =
        (q : ℤ) * ((p : ℤ) ^ 2 - 6 * (B0 : ℤ) - 3 * (q : ℤ)) := by
      rw [hrev0, hrev1]
      have hs0 : ((p ^ 2 - 3 * B0 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 3 * (B0 : ℤ) := by
        rw [Nat.cast_sub hB0_hi]; push_cast; ring
      have hs1 : ((p ^ 2 - 3 * B1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 3 * (B1 : ℤ) := by
        rw [Nat.cast_sub hB1_hi]; push_cast; ring
      push_cast; rw [hs0, hs1]
      have hB1_cast : (B1 : ℤ) = (B0 : ℤ) + (q : ℤ) := by simp [B1]
      rw [hB1_cast]; ring
    rw [hdiff_eq, pow_two] at hdiff_dvd
    have hq_dvd : (q : ℤ) ∣ (p : ℤ) ^ 2 - 6 * (B0 : ℤ) - 3 * (q : ℤ) :=
      (mul_dvd_mul_iff_left (by omega : (q : ℤ) ≠ 0)).mp hdiff_dvd
    have hz : (((p : ℤ) ^ 2 - 6 * (B0 : ℤ) - 3 * (q : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd
    push_cast at hz
    rw [hB0_mod, ZMod.natCast_self, mul_zero, sub_zero] at hz
    exact ht_ne (by linear_combination -hz - h6r)
  have hgcd_of : ∀ B : ℕ, q ∣ reversal B (p ^ 2) → ¬ (q ^ 2 ∣ reversal B (p ^ 2)) →
      Nat.gcd (2 * y ^ 2 + 1) (reversal B (p ^ 2)) = q := by
    intro B hqB hnq2
    rw [← hnorm]
    have hd_gcd : q ∣ Nat.gcd (q ^ 2) (reversal B (p ^ 2)) :=
      Nat.dvd_gcd (dvd_pow_self q (by decide)) hqB
    obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow qp).mp (Nat.gcd_dvd_left (q ^ 2) (reversal B (p ^ 2)))
    interval_cases i
    · simp only [pow_zero] at heq; rw [heq] at hd_gcd
      exact absurd (Nat.dvd_one.mp hd_gcd) qp.ne_one
    · simpa using heq
    · rw [← heq] at hnq2; exact (hnq2 (Nat.gcd_dvd_right _ _)).elim
  by_cases h0 : q ^ 2 ∣ reversal B0 (p ^ 2)
  · exact ⟨B1, hp_lt_B1, hB1_lo, hB1_hi, hgcd_of B1 hd1 (fun h1 => hnot_both ⟨h0, h1⟩)⟩
  · exact ⟨B0, hp_lt_B0, hB0_lo, hB0_hi, hgcd_of B0 hd0 h0⟩

/-! ### Row 4: universal inertness -/

private abbrev S17 := ZMod 17 × ZMod 17
private def step17 (s : S17) : S17 := (s.1 * s.1 + 2 * (s.2 * s.2), s.1 * s.2 + s.2 * s.1)
private def state17 (k : ℕ) : S17 :=
  (((pellUnit ^ (2 ^ k)).x : ZMod 17), ((pellUnit ^ (2 ^ k)).y : ZMod 17))

private theorem next17 (k : ℕ) : state17 (k + 1) = step17 (state17 k) := by
  simp only [state17, step17, pow_succ 2 k, pow_mul, pow_two, x_mul, y_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]

private theorem orbit17 (k : ℕ) (hk : 3 ≤ k) : state17 k = (1, 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  clear hk
  induction m with
  | zero => decide +kernel
  | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, next17, ih]; decide

private theorem jacobi17 {k : ℕ} (hk : 2 ≤ k) :
    jacobiSym (57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y) 17 = -1 := by
  have hcast : ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 17) =
      57 * (state17 k).1 - 8 * (state17 k).2 := by simp [state17]
  have hval : ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 17) = (11 : ℤ) ∨
      ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 17) = (6 : ℤ) := by
    rw [hcast]
    by_cases h2 : k = 2
    · subst h2; left; decide +kernel
    · right; rw [orbit17 k (by omega)]; decide
  rcases hval with h | h
  · exact (jacobi_of_zmod h).trans (by decide +kernel)
  · exact (jacobi_of_zmod h).trans (by decide +kernel)

private abbrev S193 := ZMod 193 × ZMod 193
private def step193 (s : S193) : S193 := (s.1 * s.1 + 2 * (s.2 * s.2), s.1 * s.2 + s.2 * s.1)
private def state193 (k : ℕ) : S193 :=
  (((pellUnit ^ (2 ^ k)).x : ZMod 193), ((pellUnit ^ (2 ^ k)).y : ZMod 193))

private theorem next193 (k : ℕ) : state193 (k + 1) = step193 (state193 k) := by
  simp only [state193, step193, pow_succ 2 k, pow_mul, pow_two, x_mul, y_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]

private theorem orbit193 (m : ℕ) :
    state193 (m + 5) = if m % 2 = 0 then (96, 119) else (96, 74) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show m + 1 + 5 = (m + 5) + 1 by omega, next193, ih]
    by_cases h : m % 2 = 0
    · simp only [h, ↓reduceIte, show (m + 1) % 2 ≠ 0 by omega]; decide
    · simp only [h, ↓reduceIte, show (m + 1) % 2 = 0 by omega]; decide

private theorem jacobi193 {k : ℕ} (hk : 2 ≤ k) :
    jacobiSym (57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y) 193 = 1 := by
  have hcast : ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 193) =
      57 * (state193 k).1 - 8 * (state193 k).2 := by simp [state193]
  have hval : ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 193) = (96 : ℤ) ∨
      ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 193) = (138 : ℤ) ∨
      ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 193) = (81 : ℤ) ∨
      ((57 * (pellUnit ^ (2 ^ k)).x - 8 * (pellUnit ^ (2 ^ k)).y : ℤ) : ZMod 193) = (55 : ℤ) := by
    rw [hcast]
    by_cases h2 : k = 2
    · subst h2; left; decide +kernel
    by_cases h3 : k = 3
    · subst h3; right; left; decide +kernel
    by_cases h4 : k = 4
    · subst h4; right; left; decide +kernel
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    rw [orbit193 m]
    split_ifs
    · right; right; left; decide
    · right; right; right; decide
  rcases hval with h | h | h | h
  · exact (jacobi_of_zmod h).trans (by decide +kernel)
  · exact (jacobi_of_zmod h).trans (by decide +kernel)
  · exact (jacobi_of_zmod h).trans (by decide +kernel)
  · exact (jacobi_of_zmod h).trans (by decide +kernel)

private theorem dyadic_row_four_nonsquare {j : ℕ} (hj : 3 ≤ j) :
    let q := (pellUnit ^ (2 ^ j)).x.toNat
    let p := 2 * (pellUnit ^ (2 ^ j)).y.toNat + 1
    jacobiSym ((p : ℤ) ^ 4 + 64) q = -1 := by
  intro q p
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  let t := pellUnit ^ (2 ^ k)
  let A := t.x.toNat
  let X := t.y.toNat
  have ap : (A : ℤ) = t.x := Int.toNat_of_nonneg (x_pow_pos (a := pellUnit) (by decide) _).le
  have xp : (X : ℤ) = t.y := by
    apply Int.toNat_of_nonneg
    obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
    dsimp [t]; rw [h]
    exact (y_pow_succ_pos (a := pellUnit) (by decide) (by decide) n).le
  have hn : A ^ 2 = 2 * X ^ 2 + 1 := by
    have z : (A : ℤ) ^ 2 = 2 * (X : ℤ) ^ 2 + 1 := by rw [ap, xp]; linear_combination t.prop
    exact_mod_cast z
  have dbl : pellUnit ^ (2 ^ (k + 1)) = t * t := by
    dsimp [t]; rw [pow_succ 2, pow_mul, pow_two]
  have hq : q = A ^ 2 + 2 * X ^ 2 := by
    have z : (q : ℤ) = (A : ℤ) ^ 2 + 2 * (X : ℤ) ^ 2 := by
      dsimp [q]; rw [dbl, x_mul, ← ap, ← xp]
      have hnn : 0 ≤ (A : ℤ) * A + 2 * ((X : ℤ) * X) := by positivity
      rw [Int.toNat_of_nonneg hnn]; ring
    exact_mod_cast z
  have hp : p = 4 * A * X + 1 := by
    have z : (p : ℤ) = 4 * (A : ℤ) * X + 1 := by
      dsimp [p]; rw [dbl, y_mul, ← ap, ← xp]
      have hnn : 0 ≤ (A : ℤ) * X + (X : ℤ) * A := by positivity
      rw [Int.toNat_of_nonneg hnn]; ring
    exact_mod_cast z
  obtain ⟨am12, xm12⟩ := dyadic_step_mod12 hk
  have am4 : A % 4 = 1 := by
    have h12 : A % 12 = 1 := by
      have h := congrArg ZMod.val am12
      rw [← ap, Int.cast_natCast, ZMod.val_natCast] at h; exact h.trans (by decide)
    omega
  have xm4 : X % 4 = 0 := by
    have h12 : X % 12 = 0 := by
      have h := congrArg ZMod.val xm12
      rw [← xp, Int.cast_natCast, ZMod.val_natCast] at h; exact h.trans (by decide)
    omega
  have hrec := row_reciprocity (a := 4) (by decide) hn am4 xm4
  dsimp only at hrec; norm_num at hrec
  have hAX : X < A := by
    by_contra! h; have := Nat.pow_le_pow_left h 2; nlinarith
  have hD_cast : ((57 * A - 8 * X : ℕ) : ℤ) = 57 * t.x - 8 * t.y := by rw [← ap, ← xp]; omega
  have hs3217 : (2427 : ZMod 3217) ^ 2 = 2 := by decide
  have hcs3217 : ((57 : ℤ) : ZMod 3217) * 2427 = 8 := by decide
  have : Fact (Nat.Prime 3217) := ⟨by norm_num⟩
  have h3217 : jacobiSym ((57 * A - 8 * X : ℕ) : ℤ) 3217 = 1 := by
    rw [hD_cast]
    have hinv := norm_invariance_jacobi (ℓ := 3217) (by decide) 57 (2427 : ZMod 3217)
      hs3217 hcs3217 (by omega : 1 ≤ k)
    exact hinv.trans (by decide +kernel)
  have h3281 : jacobiSym ((57 * A - 8 * X : ℕ) : ℤ) 3281 = -1 := by
    rw [hD_cast, show (3281 : ℕ) = 17 * 193 by decide, jacobiSym.mul_right,
      jacobi17 hk, jacobi193 hk]
    norm_num
  rw [hq, hp]
  rw [h3217, one_mul, h3281] at hrec
  exact hrec

private theorem row_four_absent {j C : ℕ} (hj : 3 ≤ j)
    (qp : (pellUnit ^ (2 ^ j)).x.toNat.Prime)
    (lo : (2 * (pellUnit ^ (2 ^ j)).y.toNat + 1) ^ 2 < 5 * C)
    (hi : 4 * C ≤ (2 * (pellUnit ^ (2 ^ j)).y.toNat + 1) ^ 2) :
    ¬ ((pellUnit ^ (2 ^ j)).x.toNat ∣
        reversal C ((2 * (pellUnit ^ (2 ^ j)).y.toNat + 1) ^ 2)) := by
  let q := (pellUnit ^ (2 ^ j)).x.toNat
  let p := 2 * (pellUnit ^ (2 ^ j)).y.toNat + 1
  change p ^ 2 < 5 * C at lo
  change 4 * C ≤ p ^ 2 at hi
  change ¬ (q ∣ reversal C (p ^ 2))
  let _ : Fact q.Prime := ⟨qp⟩
  have hns : ¬ IsSquare (((p : ℤ) ^ 4 + 64 : ℤ) : ZMod q) :=
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp (dyadic_row_four_nonsquare hj)
  have hp_gt : 5 < p := by
    have hy := pell_y_mono (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    have hy3 : (pellUnit ^ (2 ^ 3)).y = 470832 := by decide +kernel
    dsimp [p]; omega
  have hpb : p < C := by nlinarith
  have hrev := (row_reversal_eq (p := p) (a := 4) (B := C) (by omega) (by decide) hpb lo hi).2
  intro hdiv
  apply hns
  have hd : (reversal C (p ^ 2) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
  have hmod := congrArg (fun z : ℤ => (z : ZMod q)) hrev
  push_cast at hmod
  rw [hd] at hmod
  refine ⟨8 * (C : ZMod q) - (p : ZMod q) ^ 2, ?_⟩
  push_cast
  linear_combination -hmod

end A227864.DyadicPellRow

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1_H2_R1.H2 := by
  intro j hj
  dsimp only
  intro hqp
  refine ⟨A227864.DyadicPellRow.dyadic_row_three_exact_exposure (by omega) hqp, ?_⟩
  intro C hlo hhi
  exact A227864.DyadicPellRow.row_four_absent (by omega) hqp hlo hhi
-- Post-merge submission for merged reduction PR 152881.
