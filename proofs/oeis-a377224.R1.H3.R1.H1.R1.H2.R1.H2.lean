import OMAReductions.R_oeis_a377224_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a377224.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a377224.R1.H3.R1.H1.R1.H2.R1
-- Credit: @lettucrisp

namespace OMA_A377224_Nonsquarefree

private lemma exists_three_sq_of_mod_four (k : ℕ) (hk : k % 4 = 1 ∨ k % 4 = 2) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (k : ℤ) := by
  have allowed : ¬ ∃ a b : ℕ, k = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, e⟩
    cases a with
    | zero => simp at e; omega
    | succ a =>
      have h : 4 ∣ k := ⟨4 ^ a * (8 * b + 7), by rw [e, pow_succ]; ring⟩
      omega
  obtain ⟨x, y, z, h⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven k allowed
  exact ⟨x, y, z, by exact_mod_cast h⟩

private def qRow (a b c d : ℤ) : Fin 3 → ℤ × ℤ × ℤ
  | 0 => (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c))
  | 1 => (2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b))
  | 2 => (2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2)

private def qRot (a b c d x y z : ℤ) : ℤ × ℤ × ℤ :=
  let r0 := qRow a b c d 0
  let r1 := qRow a b c d 1
  let r2 := qRow a b c d 2
  (r0.1 * x + r0.2.1 * y + r0.2.2 * z,
   r1.1 * x + r1.2.1 * y + r1.2.2 * z,
   r2.1 * x + r2.2.1 * y + r2.2.2 * z)

private lemma qRot_sq_sum (a b c d x y z : ℤ) :
    let R := qRot a b c d x y z
    R.1 ^ 2 + R.2.1 ^ 2 + R.2.2 ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  dsimp [qRot, qRow]
  ring

private lemma qRot_coord_dvd_five (a b c d x y z : ℤ) (i : Fin 3)
    (hdiv : let r := qRow a b c d i; (5 : ℤ) ∣ r.1 * x + r.2.1 * y + r.2.2 * z) :
    ∃ k u v : ℤ, 25 * k ^ 2 + u ^ 2 + v ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hsq := qRot_sq_sum a b c d x y z
  rcases hdiv with ⟨k, hk⟩
  fin_cases i
  · refine ⟨k, (qRot a b c d x y z).2.1, (qRot a b c d x y z).2.2, ?_⟩
    have hk' : (qRot a b c d x y z).1 = 5 * k := hk
    rw [← hsq, hk']
    ring
  · refine ⟨k, (qRot a b c d x y z).1, (qRot a b c d x y z).2.2, ?_⟩
    have hk' : (qRot a b c d x y z).2.1 = 5 * k := hk
    rw [← hsq, hk']
    ring
  · refine ⟨k, (qRot a b c d x y z).1, (qRot a b c d x y z).2.1, ?_⟩
    have hk' : (qRot a b c d x y z).2.2 = 5 * k := hk
    rw [← hsq, hk']
    ring

private def Good5 (a b c d : ℤ) : Prop :=
  ∃ (i : Fin 3) (e₁ e₂ e₃ : ℤ),
    (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧
    let r := qRow a b c d i
    (e₁ * r.1 + e₂ * r.2.1 + e₃ * r.2.2) % 5 = 0

private def sgnInt (t : Bool) : ℤ := if t then 1 else -1

private def good5Row (a b c d : Fin 5) (i : Fin 3) (e₁ e₂ e₃ : Bool) : Bool :=
  let r := qRow a.val b.val c.val d.val i
  decide ((sgnInt e₁ * r.1 + sgnInt e₂ * r.2.1 + sgnInt e₃ * r.2.2) % 5 = 0)

private def good5Bool (a b c d : Fin 5) : Bool :=
  List.any [0, 1, 2] fun i =>
    List.any [true, false] fun e₁ =>
      List.any [true, false] fun e₂ =>
        List.any [true, false] fun e₃ =>
          good5Row a b c d i e₁ e₂ e₃

private lemma good5Bool_spec : ∀ a b c d : Fin 5,
    let s := (a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2) % 5
    ((s = 2 ∧ (d.val = 2 ∨ d.val = 3)) ∨
     (s = 3 ∧ (d.val = 1 ∨ d.val = 4)) ∨
     (s = 1 ∧ (d.val = 1 ∨ d.val = 4) ∧ ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0)) ∨
     (s = 4 ∧ (d.val = 2 ∨ d.val = 3) ∧ ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0))) →
    good5Bool a b c d = true := by
  decide +kernel

private lemma good5_of_bool (A B C D : ℤ)
    (hb : good5Bool
      ⟨(A % 5).toNat, by omega⟩
      ⟨(B % 5).toNat, by omega⟩
      ⟨(C % 5).toNat, by omega⟩
      ⟨(D % 5).toNat, by omega⟩ = true) :
    Good5 A B C D := by
  set a : Fin 5 := ⟨(A % 5).toNat, by omega⟩
  set b : Fin 5 := ⟨(B % 5).toNat, by omega⟩
  set c : Fin 5 := ⟨(C % 5).toNat, by omega⟩
  set d : Fin 5 := ⟨(D % 5).toNat, by omega⟩
  have haM : (a.val : ℤ) = A % 5 := by dsimp [a]; omega
  have hbM : (b.val : ℤ) = B % 5 := by dsimp [b]; omega
  have hcM : (c.val : ℤ) = C % 5 := by dsimp [c]; omega
  have hdM : (d.val : ℤ) = D % 5 := by dsimp [d]; omega
  have haZ : ((a.val : ℤ) : ZMod 5) = (A : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  have hbZ : ((b.val : ℤ) : ZMod 5) = (B : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  have hcZ : ((c.val : ℤ) : ZMod 5) = (C : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  have hdZ : ((d.val : ℤ) : ZMod 5) = (D : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  simp only [good5Bool, List.any_eq_true, good5Row, decide_eq_true_eq] at hb
  rcases hb with ⟨i, -, e₁, -, e₂, -, e₃, -, hzero⟩
  have hs1 : sgnInt e₁ = 1 ∨ sgnInt e₁ = -1 := by cases e₁ <;> simp [sgnInt]
  have hs2 : sgnInt e₂ = 1 ∨ sgnInt e₂ = -1 := by cases e₂ <;> simp [sgnInt]
  have hs3 : sgnInt e₃ = 1 ∨ sgnInt e₃ = -1 := by cases e₃ <;> simp [sgnInt]
  refine ⟨i, sgnInt e₁, sgnInt e₂, sgnInt e₃, hs1, hs2, hs3, ?_⟩
  rw [← Int.dvd_iff_emod_eq_zero]
  change ((5 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzeroZ : (((sgnInt e₁ * (qRow a.val b.val c.val d.val i).1 +
      sgnInt e₂ * (qRow a.val b.val c.val d.val i).2.1 +
      sgnInt e₃ * (qRow a.val b.val c.val d.val i).2.2 : ℤ)) : ZMod 5) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (5 : ℤ) ∣ _
    rw [Int.dvd_iff_emod_eq_zero]
    exact hzero
  rw [← hzeroZ]
  push_cast at haZ hbZ hcZ hdZ
  fin_cases i <;>
  · simp only [qRow]
    push_cast
    simp only [haZ, hbZ, hcZ, hdZ]

private lemma good5_of_cond (A B C D : ℤ) (p : ℕ) (hsum : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (p : ℤ))
    (hcond :
      (p % 5 = 2 ∧ (D % 5 = 2 ∨ D % 5 = 3)) ∨
      (p % 5 = 3 ∧ (D % 5 = 1 ∨ D % 5 = 4)) ∨
      (p % 5 = 1 ∧ (D % 5 = 1 ∨ D % 5 = 4) ∧ ¬(A % 5 = 0 ∧ B % 5 = 0 ∧ C % 5 = 0)) ∨
      (p % 5 = 4 ∧ (D % 5 = 2 ∨ D % 5 = 3) ∧ ¬(A % 5 = 0 ∧ B % 5 = 0 ∧ C % 5 = 0))) :
    Good5 A B C D := by
  apply good5_of_bool
  apply good5Bool_spec
  set a : Fin 5 := ⟨(A % 5).toNat, by omega⟩
  set b : Fin 5 := ⟨(B % 5).toNat, by omega⟩
  set c : Fin 5 := ⟨(C % 5).toNat, by omega⟩
  set d : Fin 5 := ⟨(D % 5).toNat, by omega⟩
  have ha : (a.val : ℤ) = A % 5 := by dsimp [a]; omega
  have hb : (b.val : ℤ) = B % 5 := by dsimp [b]; omega
  have hc : (c.val : ℤ) = C % 5 := by dsimp [c]; omega
  have hd : (d.val : ℤ) = D % 5 := by dsimp [d]; omega
  have hs : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2) % 5 = p % 5 := by
    have hZ : (((a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2 : ℕ) : ℤ) % 5) =
        ((A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) % 5) := by
      push_cast
      rw [ha, hb, hc, hd]
      simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hsum] at hZ
    omega
  rw [hs]
  rcases hcond with ⟨hp, hd'⟩ | ⟨hp, hd'⟩ | ⟨hp, hd', hnz⟩ | ⟨hp, hd', hnz⟩
  · left; omega
  · right; left; omega
  · right; right; left
    refine ⟨by omega, by omega, fun ⟨h1, h2, h3⟩ => hnz ⟨by omega, by omega, by omega⟩⟩
  · right; right; right
    refine ⟨by omega, by omega, fun ⟨h1, h2, h3⟩ => hnz ⟨by omega, by omega, by omega⟩⟩

private lemma good5_of_four_sq_sum (p d : ℕ) (hd_lt : d ^ 2 < p)
    (h4 : (p - d ^ 2) % 4 = 1 ∨ (p - d ^ 2) % 4 = 2)
    (hcond :
      (p % 5 = 2 ∧ (d % 5 = 2 ∨ d % 5 = 3)) ∨
      (p % 5 = 3 ∧ (d % 5 = 1 ∨ d % 5 = 4)) ∨
      (p % 5 = 1 ∧ (d % 5 = 1 ∨ d % 5 = 4) ∧ (p - d ^ 2) % 25 ≠ 0) ∨
      (p % 5 = 4 ∧ (d % 5 = 2 ∨ d % 5 = 3) ∧ (p - d ^ 2) % 25 ≠ 0)) :
    ∃ a b c d' : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d' ^ 2 = (p : ℤ) ∧ Good5 a b c d' := by
  obtain ⟨a, b, c, habc⟩ := exists_three_sq_of_mod_four (p - d ^ 2) h4
  have hcast : ((p - d ^ 2 : ℕ) : ℤ) = (p : ℤ) - (d : ℤ) ^ 2 := by
    rw [Nat.cast_sub hd_lt.le]
    push_cast
    ring
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) := by
    rw [habc, hcast]
    ring
  have hnz : (p - d ^ 2) % 25 ≠ 0 → ¬(a % 5 = 0 ∧ b % 5 = 0 ∧ c % 5 = 0) := by
    intro h25 ⟨ha0, hb0, hc0⟩
    have hq : ∃ a' b' c' : ℤ, a = 5 * a' ∧ b = 5 * b' ∧ c = 5 * c' :=
      ⟨a / 5, b / 5, c / 5, by omega, by omega, by omega⟩
    rcases hq with ⟨a', b', c', rfl, rfl, rfl⟩
    have hdvd : (5 * a') ^ 2 + (5 * b') ^ 2 + (5 * c') ^ 2 =
        25 * (a' ^ 2 + b' ^ 2 + c' ^ 2) := by ring
    rw [habc] at hdvd
    omega
  refine ⟨a, b, c, (d : ℤ), hsum, good5_of_cond a b c (d : ℤ) p hsum ?_⟩
  rcases hcond with ⟨hp, hd'⟩ | ⟨hp, hd'⟩ | ⟨hp, hd', h25⟩ | ⟨hp, hd', h25⟩
  · left; exact ⟨hp, by omega⟩
  · right; left; exact ⟨hp, by omega⟩
  · right; right; left; exact ⟨hp, by omega, hnz h25⟩
  · right; right; right; exact ⟨hp, by omega, hnz h25⟩

private lemma prime_mod_five {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
  have hnd : ¬ 5 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | h1
    · omega
    · exact hp5 h1.symm
  have hmod : p % 5 ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  omega

private lemma exists_good_four_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧ Good5 a b c d := by
  by_cases h3 : p = 3
  · subst h3
    refine ⟨1, 1, 1, 0, by norm_num, 0, 1, 1, 1, ?_⟩
    norm_num [qRow]
  by_cases h7 : p = 7
  · subst h7
    refine ⟨2, 1, 1, 1, by norm_num, 0, 1, 1, -1, ?_⟩
    norm_num [qRow]
  by_cases h13 : p = 13
  · subst h13
    refine ⟨2, 2, 2, 1, by norm_num, 0, 1, 1, -1, ?_⟩
    norm_num [qRow]
  by_cases h29 : p = 29
  · subst h29
    refine ⟨4, 3, 2, 0, by norm_num, 0, 1, -1, 1, ?_⟩
    norm_num [qRow]
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hp5m : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := prime_mod_five hp hp5
  rcases hp5m with h5 | h5 | h5 | h5 <;> rcases hp4 with h4 | h4
  · -- p % 5 = 1, p % 4 = 1
    have h21 : ¬ Nat.Prime 21 := by norm_num
    have hp_ne1 : p ≠ 1 := hp.ne_one
    have hp_ne21 : p ≠ 21 := fun h => h21 (h ▸ hp)
    have hge : 41 ≤ p := by omega
    by_cases h25 : (p - 16) % 25 ≠ 0
    · exact good5_of_four_sq_sum p 4 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, h25⟩)))
    · exact good5_of_four_sq_sum p 6 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, by omega⟩)))
  · -- p % 5 = 1, p % 4 = 3
    by_cases h25 : (p - 1) % 25 ≠ 0
    · have hge : 11 ≤ p := by omega
      exact good5_of_four_sq_sum p 1 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, h25⟩)))
    · have h51 : ¬ Nat.Prime 51 := by norm_num
      have hp_ne51 : p ≠ 51 := fun h => h51 (h ▸ hp)
      have hge : 151 ≤ p := by omega
      exact good5_of_four_sq_sum p 9 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, by omega⟩)))
  · -- p % 5 = 2, p % 4 = 1
    have hge : 17 ≤ p := by omega
    exact good5_of_four_sq_sum p 2 (by omega) (by omega) (Or.inl ⟨h5, by decide⟩)
  · -- p % 5 = 2, p % 4 = 3
    have hge : 27 ≤ p := by omega
    exact good5_of_four_sq_sum p 3 (by omega) (by omega) (Or.inl ⟨h5, by decide⟩)
  · -- p % 5 = 3, p % 4 = 1
    have hge : 33 ≤ p := by omega
    exact good5_of_four_sq_sum p 4 (by omega) (by omega) (Or.inr (Or.inl ⟨h5, by decide⟩))
  · -- p % 5 = 3, p % 4 = 3
    have hge : 23 ≤ p := by omega
    exact good5_of_four_sq_sum p 1 (by omega) (by omega) (Or.inr (Or.inl ⟨h5, by decide⟩))
  · -- p % 5 = 4, p % 4 = 1
    have h9 : ¬ Nat.Prime 9 := by norm_num
    have hp_ne9 : p ≠ 9 := fun h => h9 (h ▸ hp)
    by_cases h25 : (p - 4) % 25 ≠ 0
    · have hge : 29 ≤ p := by omega
      exact good5_of_four_sq_sum p 2 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, h25⟩)))
    · have hge : 129 ≤ p := by omega
      exact good5_of_four_sq_sum p 8 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, by omega⟩)))
  · -- p % 5 = 4, p % 4 = 3
    by_cases h25 : (p - 9) % 25 ≠ 0
    · have hge : 19 ≤ p := by omega
      exact good5_of_four_sq_sum p 3 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, h25⟩)))
    · have hge : 59 ≤ p := by omega
      exact good5_of_four_sq_sum p 7 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, by omega⟩)))

private lemma sq_mod_five_cases {x y z : ℤ}
    (hx : x % 5 ≠ 0) (hy : y % 5 ≠ 0) (hz : z % 5 ≠ 0) :
    ((x ^ 2 + y ^ 2 + z ^ 2) % 5 = 2 →
      (x % 5 = 2 ∨ (-x) % 5 = 2) ∧ (y % 5 = 2 ∨ (-y) % 5 = 2) ∧ (z % 5 = 2 ∨ (-z) % 5 = 2)) ∧
    ((x ^ 2 + y ^ 2 + z ^ 2) % 5 = 3 →
      (x % 5 = 1 ∨ (-x) % 5 = 1) ∧ (y % 5 = 1 ∨ (-y) % 5 = 1) ∧ (z % 5 = 1 ∨ (-z) % 5 = 1)) := by
  have sq_mod (t : ℤ) : t ^ 2 % 5 = (t % 5) ^ 2 % 5 := by
    rw [sq, sq, Int.mul_emod]
  have sq14 (t : ℤ) (ht : t % 5 ≠ 0) : t ^ 2 % 5 = 1 ∨ t ^ 2 % 5 = 4 := by
    have hm : t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hm with h | h | h | h <;> rw [sq_mod t, h] <;> norm_num
  have hsum : (x ^ 2 + y ^ 2 + z ^ 2) % 5 = (x ^ 2 % 5 + y ^ 2 % 5 + z ^ 2 % 5) % 5 := by
    simp only [Int.add_emod, Int.emod_emod]
  have f4 (t : ℤ) (h : t ^ 2 % 5 = 4) : t % 5 = 2 ∨ (-t) % 5 = 2 := by
    have hm : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hm with h' | h' | h' | h' | h'
    · rw [sq_mod t, h'] at h; norm_num at h
    · rw [sq_mod t, h'] at h; norm_num at h
    · left; exact h'
    · right; omega
    · rw [sq_mod t, h'] at h; norm_num at h
  have f1 (t : ℤ) (h : t ^ 2 % 5 = 1) : t % 5 = 1 ∨ (-t) % 5 = 1 := by
    have hm : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hm with h' | h' | h' | h' | h'
    · rw [sq_mod t, h'] at h; norm_num at h
    · left; exact h'
    · rw [sq_mod t, h'] at h; norm_num at h
    · rw [sq_mod t, h'] at h; norm_num at h
    · right; omega
  have hx14 := sq14 x hx
  have hy14 := sq14 y hy
  have hz14 := sq14 z hz
  constructor
  · intro h2
    exact ⟨f4 x (by omega), f4 y (by omega), f4 z (by omega)⟩
  · intro h3
    exact ⟨f1 x (by omega), f1 y (by omega), f1 z (by omega)⟩

private lemma pick_signed_mod5 (t r e : ℤ) (htr : t % 5 = r ∨ (-t) % 5 = r)
    (_hr : r = 1 ∨ r = 2) (he : e = 1 ∨ e = -1) :
    ∃ t' : ℤ, t' ^ 2 = t ^ 2 ∧ (t' : ZMod 5) = (e : ZMod 5) * (r : ZMod 5) := by
  rcases he with rfl | rfl
  · rcases htr with h | h
    · refine ⟨t, rfl, ?_⟩
      have heq : ((1 : ℤ) : ZMod 5) * (r : ZMod 5) = (r : ZMod 5) := by simp
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega
    · refine ⟨-t, by ring, ?_⟩
      have heq : ((1 : ℤ) : ZMod 5) * (r : ZMod 5) = (r : ZMod 5) := by simp
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega
  · rcases htr with h | h
    · refine ⟨-t, by ring, ?_⟩
      have heq : ((-1 : ℤ) : ZMod 5) * (r : ZMod 5) = ((-r : ℤ) : ZMod 5) := by
        push_cast; ring
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega
    · refine ⟨t, rfl, ?_⟩
      have heq : ((-1 : ℤ) : ZMod 5) * (r : ZMod 5) = ((-r : ℤ) : ZMod 5) := by
        push_cast; ring
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega

theorem nonsquarefree_rep (n : ℕ) (hnsf : ¬ Squarefree (20 * n + 2)) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  rw [Squarefree] at hnsf
  push Not at hnsf
  obtain ⟨x, hxsq, hxnu⟩ := hnsf
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp at hxsq
  have hx1 : x ≠ 1 := by
    rwa [Nat.isUnit_iff] at hxnu
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hp2dvd : p ^ 2 ∣ 20 * n + 2 := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul hpx hpx) hxsq
  rcases hp2dvd with ⟨m₀, hm0_eq⟩
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hm0_eq
    omega
  have hp5 : p ≠ 5 := by
    intro h5
    rw [h5] at hm0_eq
    omega
  have hm0_4 : m₀ % 4 = 1 ∨ m₀ % 4 = 2 := by
    have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hp2_mod4 : p ^ 2 % 4 = 1 := by
      have hq : ∃ q : ℕ, p = 2 * q + 1 := ⟨p / 2, by omega⟩
      rcases hq with ⟨q, hq⟩
      have hcalc : p ^ 2 = 4 * (q ^ 2 + q) + 1 := by
        rw [hq]
        ring
      omega
    have hm0_eq4 : (20 * n + 2) % 4 = (p ^ 2 % 4 * (m₀ % 4)) % 4 := by
      rw [hm0_eq, Nat.mul_mod]
    rw [hp2_mod4] at hm0_eq4
    omega
  obtain ⟨x₀, y₀, z₀, hxyz⟩ := exists_three_sq_of_mod_four m₀ hm0_4
  have hprod : (p : ℤ) ^ 2 * (m₀ : ℤ) = 20 * (n : ℤ) + 2 := by
    exact_mod_cast hm0_eq.symm
  by_cases hx5 : x₀ % 5 = 0
  · have hq : ∃ k : ℤ, x₀ = 5 * k := ⟨x₀ / 5, by omega⟩
    rcases hq with ⟨k, rfl⟩
    refine ⟨(p : ℤ) * k, (p : ℤ) * y₀, (p : ℤ) * z₀, ?_⟩
    rw [← hprod, ← hxyz]
    ring
  by_cases hy5 : y₀ % 5 = 0
  · have hq : ∃ k : ℤ, y₀ = 5 * k := ⟨y₀ / 5, by omega⟩
    rcases hq with ⟨k, rfl⟩
    refine ⟨(p : ℤ) * k, (p : ℤ) * x₀, (p : ℤ) * z₀, ?_⟩
    rw [← hprod, ← hxyz]
    ring
  by_cases hz5 : z₀ % 5 = 0
  · have hq : ∃ k : ℤ, z₀ = 5 * k := ⟨z₀ / 5, by omega⟩
    rcases hq with ⟨k, rfl⟩
    refine ⟨(p : ℤ) * k, (p : ℤ) * x₀, (p : ℤ) * y₀, ?_⟩
    rw [← hprod, ← hxyz]
    ring
  have hm0_mod5 : m₀ % 5 = 2 ∨ m₀ % 5 = 3 := by
    have hp5m : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := prime_mod_five hp hp5
    have hsq : p ^ 2 % 5 = (p % 5 * (p % 5)) % 5 := by rw [sq, Nat.mul_mod]
    have hp2_mod5 : p ^ 2 % 5 = 1 ∨ p ^ 2 % 5 = 4 := by
      rcases hp5m with h5 | h5 | h5 | h5 <;> rw [hsq, h5] <;> norm_num
    have hmul5 : (20 * n + 2) % 5 = (p ^ 2 % 5 * (m₀ % 5)) % 5 := by
      rw [hm0_eq, Nat.mul_mod]
    rcases hp2_mod5 with hp2m | hp2m <;> rw [hp2m] at hmul5 <;> omega
  have hsq5 := sq_mod_five_cases hx5 hy5 hz5
  have hr_exists : ∃ r : ℤ, (r = 1 ∨ r = 2) ∧
      (x₀ % 5 = r ∨ (-x₀) % 5 = r) ∧ (y₀ % 5 = r ∨ (-y₀) % 5 = r) ∧ (z₀ % 5 = r ∨ (-z₀) % 5 = r) := by
    rcases hm0_mod5 with hm2 | hm3
    · refine ⟨2, Or.inr rfl, hsq5.1 ?_⟩
      omega
    · refine ⟨1, Or.inl rfl, hsq5.2 ?_⟩
      omega
  obtain ⟨r, hr, hxr, hyr, hzr⟩ := hr_exists
  obtain ⟨a, b, c, d, habcd, i, e₁, e₂, e₃, he₁, he₂, he₃, hgood⟩ :=
    exists_good_four_sq p hp hp2 hp5
  obtain ⟨x₁, hx₁sq, hx₁mod⟩ := pick_signed_mod5 x₀ r e₁ hxr hr he₁
  obtain ⟨y₁, hy₁sq, hy₁mod⟩ := pick_signed_mod5 y₀ r e₂ hyr hr he₂
  obtain ⟨z₁, hz₁sq, hz₁mod⟩ := pick_signed_mod5 z₀ r e₃ hzr hr he₃
  have hgoodZ : (((e₁ * (qRow a b c d i).1 + e₂ * (qRow a b c d i).2.1 +
      e₃ * (qRow a b c d i).2.2 : ℤ)) : ZMod 5) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (5 : ℤ) ∣ _
    rw [Int.dvd_iff_emod_eq_zero]
    exact hgood
  have hdvd5 : (5 : ℤ) ∣
      (qRow a b c d i).1 * x₁ + (qRow a b c d i).2.1 * y₁ + (qRow a b c d i).2.2 * z₁ := by
    change ((5 : ℕ) : ℤ) ∣
      (qRow a b c d i).1 * x₁ + (qRow a b c d i).2.1 * y₁ + (qRow a b c d i).2.2 * z₁
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx₁mod, hy₁mod, hz₁mod]
    have hfac : ((qRow a b c d i).1 : ZMod 5) * ((e₁ : ZMod 5) * (r : ZMod 5)) +
        ((qRow a b c d i).2.1 : ZMod 5) * ((e₂ : ZMod 5) * (r : ZMod 5)) +
        ((qRow a b c d i).2.2 : ZMod 5) * ((e₃ : ZMod 5) * (r : ZMod 5)) =
        (r : ZMod 5) * (((e₁ * (qRow a b c d i).1 + e₂ * (qRow a b c d i).2.1 +
          e₃ * (qRow a b c d i).2.2 : ℤ)) : ZMod 5) := by
      push_cast
      ring
    rw [hfac, hgoodZ, mul_zero]
  obtain ⟨k, u, v, hkuv⟩ := qRot_coord_dvd_five a b c d x₁ y₁ z₁ i hdvd5
  refine ⟨k, u, v, ?_⟩
  rw [hkuv, habcd, hx₁sq, hy₁sq, hz₁sq, hxyz, hprod]

end OMA_A377224_Nonsquarefree

theorem OMA.solution : OMA.R_oeis_a377224_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n _ _ _ _ _ hnsf
  exact OMA_A377224_Nonsquarefree.nonsquarefree_rep n hnsf
