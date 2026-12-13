import OMAReductions.R_oeis_a094739_R1

-- Step oeis-a094739.R1.H2: hypothesis H2 of reduction oeis-a094739.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- If k > 0 is a sum of three squares and p is an odd prime, then p ^ 2 k is a sum of three
-- squares not all divisible by p.
-- Proof. Write p = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 (Lagrange). The Euler-Rodrigues matrix M of
-- the quaternion a + b i + c j + d k has integer entries and maps a vector of squared length k
-- to one of squared length p ^ 2 k (an identity checked by ring).
-- * Suppose some coordinate t of (x, y, z) is prime to p, and that M sends every signed
--   permutation of (x, y, z) to a vector divisible by p. Adding the images of two vectors that
--   differ by the sign of the other two coordinates isolates 2 t times a column of M, so the three
--   diagonal entries of M vanish modulo p. Together with a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0
--   modulo p this forces p to divide a, b, c, d, and then p ^ 2 divides p.
-- * If p divides x, y and z, then k = p ^ 2 k' with k' smaller; by strong induction p ^ 2 k'
--   has a solution with a coordinate prime to p, and the first case applied to it gives one for
--   p ^ 2 (p ^ 2 k') = p ^ 2 k.

namespace OMA.ThreeSqLift

/-- First row of the Euler-Rodrigues matrix of `a + b i + c j + d k`, applied to `(x, y, z)`. -/
def r1 (a b c d x y z : ℤ) : ℤ :=
  (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z

/-- Second row. -/
def r2 (a b c d x y z : ℤ) : ℤ :=
  2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z

/-- Third row. -/
def r3 (a b c d x y z : ℤ) : ℤ :=
  2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z

lemma rot_norm (a b c d x y z : ℤ) :
    r1 a b c d x y z ^ 2 + r2 a b c d x y z ^ 2 + r3 a b c d x y z ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold r1 r2 r3
  ring

/-- The three diagonal entries and the norm cannot all vanish modulo an odd prime `p`
when the norm is `p` itself. -/
lemma diag {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b c d : ℤ}
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p)
    (h1 : (p : ℤ) ∣ a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) (h2 : (p : ℤ) ∣ a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2)
    (h3 : (p : ℤ) ∣ a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have z1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h1
  have z2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h2
  have z3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h3
  have zn : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ZMod p) = 0 := by
    rw [hn]
    exact_mod_cast ZMod.natCast_self p
  push_cast at z1 z2 z3 zn
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  have sq0 : ∀ e : ZMod p, 2 * e = 0 → e = 0 := fun e he =>
    (mul_eq_zero.mp he).resolve_left h2ne
  have ha : (a : ZMod p) = 0 := by
    have : (a : ZMod p) ^ 2 = 0 := by
      apply sq0; apply sq0
      linear_combination z1 + z2 + z3 + zn
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hb : (b : ZMod p) = 0 := by
    have : (b : ZMod p) ^ 2 = 0 := by
      apply sq0
      rw [ha] at z1 zn
      linear_combination z1 + zn
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hc : (c : ZMod p) = 0 := by
    have : (c : ZMod p) ^ 2 = 0 := by
      apply sq0
      rw [ha] at z2 zn
      linear_combination z2 + zn
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hd : (d : ZMod p) = 0 := by
    have : (d : ZMod p) ^ 2 = 0 := by
      apply sq0
      rw [ha] at z3 zn
      linear_combination z3 + zn
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ha
  obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hb
  obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hc
  obtain ⟨d', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have e : (p : ℤ) * (p * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2)) = p * 1 := by
    linear_combination hn
  have e2 := mul_left_cancel₀ hp0.ne' e
  have : (p : ℤ) ∣ 1 := ⟨_, e2.symm⟩
  have : p ∣ 1 := by exact_mod_cast this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- The core rotation step: a solution with some coordinate prime to `p` gives a solution of
`p ^ 2` times the same number with some coordinate prime to `p`. -/
lemma core {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x y z : ℤ)
    (h : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = (p : ℤ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ∧
      ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w) := by
  obtain ⟨a, b, c, d, hn⟩ := Nat.sum_four_squares p
  have hn' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = p := by exact_mod_cast hn
  by_contra H
  push Not at H
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  -- every signed permutation of the solution is mapped to a multiple of `p`
  have all : ∀ e f g : ℤ, e ^ 2 + f ^ 2 + g ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 →
      (p : ℤ) ∣ r1 a b c d e f g ∧ (p : ℤ) ∣ r2 a b c d e f g ∧ (p : ℤ) ∣ r3 a b c d e f g := by
    intro e f g he
    apply H
    rw [rot_norm, hn', he]
  have three : ∀ t s1 s2 : ℤ, t ^ 2 + s1 ^ 2 + s2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 →
      (p : ℤ) ∣ ((a : ℤ) ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * t ∧
      (p : ℤ) ∣ ((a : ℤ) ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * t ∧
      (p : ℤ) ∣ ((a : ℤ) ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * t := by
    intro t s1 s2 hs
    have q1 := (all t s1 s2 (by linear_combination hs)).1
    have q2 := (all t (-s1) (-s2) (by linear_combination hs)).1
    have q3 := (all s1 t s2 (by linear_combination hs)).2.1
    have q4 := (all (-s1) t (-s2) (by linear_combination hs)).2.1
    have q5 := (all s1 s2 t (by linear_combination hs)).2.2
    have q6 := (all (-s1) (-s2) t (by linear_combination hs)).2.2
    have k1 : (p : ℤ) ∣ 2 * (((a : ℤ) ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * t) := by
      have e : r1 a b c d t s1 s2 + r1 a b c d t (-s1) (-s2) =
          2 * (((a : ℤ) ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * t) := by unfold r1; ring
      rw [← e]
      exact dvd_add q1 q2
    have k2 : (p : ℤ) ∣ 2 * (((a : ℤ) ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * t) := by
      have e : r2 a b c d s1 t s2 + r2 a b c d (-s1) t (-s2) =
          2 * (((a : ℤ) ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * t) := by unfold r2; ring
      rw [← e]
      exact dvd_add q3 q4
    have k3 : (p : ℤ) ∣ 2 * (((a : ℤ) ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * t) := by
      have e : r3 a b c d s1 s2 t + r3 a b c d (-s1) (-s2) t =
          2 * (((a : ℤ) ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * t) := by unfold r3; ring
      rw [← e]
      exact dvd_add q5 q6

    exact ⟨(hpZ.dvd_or_dvd k1).resolve_left h2, (hpZ.dvd_or_dvd k2).resolve_left h2,
      (hpZ.dvd_or_dvd k3).resolve_left h2⟩
  have fin : ∀ t s1 s2 : ℤ, t ^ 2 + s1 ^ 2 + s2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 → (p : ℤ) ∣ t := by
    intro t s1 s2 hs
    by_contra ht
    obtain ⟨k1, k2, k3⟩ := three t s1 s2 hs
    exact diag hp hp2 hn' ((hpZ.dvd_or_dvd k1).resolve_right ht)
      ((hpZ.dvd_or_dvd k2).resolve_right ht) ((hpZ.dvd_or_dvd k3).resolve_right ht)
  exact h ⟨fin x y z rfl, fin y x z (by ring), fin z x y (by ring)⟩

end OMA.ThreeSqLift

namespace OMA.ThreeSqLift

theorem lift : ∀ p k x y z : ℕ, p.Prime → p ≠ 2 → 0 < k → x ^ 2 + y ^ 2 + z ^ 2 = k →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * k ∧ ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w) := by
  intro p k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x y z hp hp2 hk hxyz
  -- from an integer solution to a natural one
  have toNat : ∀ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = (p : ℤ) ^ 2 * k →
      ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w) →
      ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * k ∧ ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w) := by
    intro u v w he hnd
    refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_, ?_⟩
    · have : ((u.natAbs ^ 2 + v.natAbs ^ 2 + w.natAbs ^ 2 : ℕ) : ℤ) = ((p ^ 2 * k : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs, sq_abs]
        exact he
      exact_mod_cast this
    · rintro ⟨h1, h2, h3⟩
      exact hnd ⟨Int.ofNat_dvd_left.mpr h1, Int.ofNat_dvd_left.mpr h2, Int.ofNat_dvd_left.mpr h3⟩
  by_cases hdiv : p ∣ x ∧ p ∣ y ∧ p ∣ z
  · obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := hdiv
    set k' := x' ^ 2 + y' ^ 2 + z' ^ 2 with hk'
    have hkk : k = p ^ 2 * k' := by rw [← hxyz, hk']; ring
    have hk'0 : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with h | h
      · rw [h, mul_zero] at hkk; omega
      · exact h
    have hp2' : 2 ≤ p ^ 2 := le_trans hp.two_le (Nat.le_self_pow (by norm_num) p)
    have hlt : k' < k := by rw [hkk]; nlinarith
    obtain ⟨u, v, w, huvw, hnd⟩ := ih k' hlt x' y' z' hp hp2 hk'0 rfl
    obtain ⟨U, V, W, he, hnd'⟩ := core hp hp2 (u : ℤ) v w (by
      rintro ⟨h1, h2, h3⟩
      exact hnd ⟨Int.ofNat_dvd.mp h1, Int.ofNat_dvd.mp h2, Int.ofNat_dvd.mp h3⟩)
    refine toNat U V W ?_ hnd'
    rw [he, hkk]
    have : ((u ^ 2 + v ^ 2 + w ^ 2 : ℕ) : ℤ) = ((p ^ 2 * k' : ℕ) : ℤ) := by rw [huvw]
    push_cast at this ⊢
    rw [this]
  · obtain ⟨U, V, W, he, hnd'⟩ := core hp hp2 (x : ℤ) y z (by
      rintro ⟨h1, h2, h3⟩
      exact hdiv ⟨Int.ofNat_dvd.mp h1, Int.ofNat_dvd.mp h2, Int.ofNat_dvd.mp h3⟩)
    refine toNat U V W ?_ hnd'
    rw [he, ← hxyz]
    push_cast
    ring

end OMA.ThreeSqLift

theorem OMA.solution : OMA.R_oeis_a094739_R1.H2 := by
  unfold OMA.R_oeis_a094739_R1.H2
  exact OMA.ThreeSqLift.lift
