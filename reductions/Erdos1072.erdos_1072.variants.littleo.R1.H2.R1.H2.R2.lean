import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1
import Mathlib

-- Reduction Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H2.R1 of step Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H2
-- Credit: @TheBeems

/-!
For a prime `p ≡ 3 (mod 4)`, put `a = (p - 1) / 2` and let `U(t)` be the
product of the first `t` positive odd integers. Wilson's theorem gives
`(a!)² = 1` modulo `p`. The two excluded factorial residues force `a! = 1`.
Reflecting about `a` now characterizes the exceptional primes by a divisor of
`U(a) + 2^a`, with no earlier such divisor and no earlier odd index with
`U(t) ≡ 2^t (mod p)`. The density hypotheses concern the two classes modulo
eight, which separate the quadratic characters of the base two.
-/

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1_H2_R2

open scoped Nat Classical

private def oddProd (t : ℕ) : ℕ :=
  ∏ j ∈ Finset.range t, (2 * j + 1)

private def firstDivisibility (p : ℕ) : Prop :=
  let a := (p - 1) / 2
  p ∣ oddProd a + 2 ^ a ∧
    (∀ t : ℕ, t < a → ¬ p ∣ oddProd t + 2 ^ t) ∧
    (∀ t : ℕ, t < a → Odd t → ¬ (oddProd t ≡ 2 ^ t [MOD p]))

private theorem cast_factorial_step (p a b : ℕ) (h : a = b + 1) :
    (a ! : ZMod p) = (a : ZMod p) * (b ! : ZMod p) := by
  rw [h, Nat.factorial_succ, Nat.cast_mul]

private theorem factorial_reflect (p a : ℕ) (hpa : p = 2 * a + 1)
    (t : ℕ) (ht : t ≤ a) :
    ((a + t)! : ZMod p) * ((a - t)! : ZMod p) =
      (-1) ^ t * (a ! : ZMod p) ^ 2 := by
  induction t with
  | zero => simp [pow_two]
  | succ t ih =>
      have hup := cast_factorial_step p (a + (t + 1)) (a + t) (by omega)
      have hdown := cast_factorial_step p (a - t) (a - (t + 1)) (by omega)
      have hsum : ((a + (t + 1) : ℕ) : ZMod p) + (↑(a - t) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show a + (t + 1) + (a - t) = p by omega, ZMod.natCast_self]
      have hneg : ((a + (t + 1) : ℕ) : ZMod p) = -(↑(a - t) : ZMod p) := by
        linear_combination hsum
      calc
        _ = -(((a + t)! : ZMod p) * ((a - t)! : ZMod p)) := by
          rw [hup, hdown, hneg]
          ring
        _ = _ := by rw [ih (by omega), pow_succ (-1 : ZMod p) t]; ring

private theorem scaled_factorial_reflect (p a : ℕ) (hpa : p = 2 * a + 1)
    (t : ℕ) (ht : t ≤ a) :
    2 ^ t * (a ! : ZMod p) =
      (-1) ^ t * (oddProd t : ZMod p) * ((a - t)! : ZMod p) := by
  induction t with
  | zero => simp [oddProd]
  | succ t ih =>
      have hdown := cast_factorial_step p (a - t) (a - (t + 1)) (by omega)
      have hsum : (2 : ZMod p) * (↑(a - t) : ZMod p) +
          ((2 * t + 1 : ℕ) : ZMod p) = 0 := by
        calc
          _ = ((2 * (a - t) + (2 * t + 1) : ℕ) : ZMod p) := by push_cast; ring
          _ = 0 := by rw [show 2 * (a - t) + (2 * t + 1) = p by omega, ZMod.natCast_self]
      have hneg : (2 : ZMod p) * (↑(a - t) : ZMod p) = -((2 * t + 1 : ℕ) : ZMod p) := by
        linear_combination hsum
      have hprod : (oddProd (t + 1) : ZMod p) =
          (oddProd t : ZMod p) * ((2 * t + 1 : ℕ) : ZMod p) := by
        simp only [oddProd, Finset.prod_range_succ, Nat.cast_mul]
      calc
        _ = 2 * (2 ^ t * (a ! : ZMod p)) := by rw [pow_succ (2 : ZMod p) t]; ring
        _ = (-1 : ZMod p) ^ t * (oddProd t : ZMod p) *
            ((2 : ZMod p) * (↑(a - t) : ZMod p)) * ((a - (t + 1))! : ZMod p) := by
          rw [ih (by omega), hdown]
          ring
        _ = _ := by rw [hneg, hprod, pow_succ (-1 : ZMod p) t]; ring

private theorem avoidance_iff_firstDivisibility {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    (∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
      (k ! : ZMod p) ≠ (-1) ^ k) ↔ firstDivisibility p := by
  letI : Fact p.Prime := ⟨hp⟩
  let a := (p - 1) / 2
  have hpa : p = 2 * a + 1 := by dsimp [a]; omega
  have ha : 0 < a := by omega
  have haodd : Odd a := ⟨p / 4, by dsimp [a]; omega⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hlast := scaled_factorial_reflect p a hpa a le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, haodd.neg_one_pow] at hlast
  constructor
  · intro hav
    have hsquare : (a ! : ZMod p) ^ 2 = 1 := by
      have h := factorial_reflect p a hpa a le_rfl
      rw [show a + a = p - 1 by omega, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, mul_one, ZMod.wilsons_lemma p, haodd.neg_one_pow] at h
      linear_combination h
    have hroot : ((a ! : ZMod p) - 1) * ((a ! : ZMod p) + 1) = 0 := by
      linear_combination hsquare
    have hone : (a ! : ZMod p) = 1 := by
      rcases mul_eq_zero.mp hroot with h | h
      · exact sub_eq_zero.mp h
      · exfalso
        apply (hav a ha (by omega)).1
        linear_combination h
    change p ∣ oddProd a + 2 ^ a ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hone, mul_one] at hlast
      linear_combination hlast
    · intro t ht hdvd
      let k := a - t
      have hk : 0 < k := by dsimp [k]; omega
      have hkp : 2 * k ≤ p - 1 := by dsimp [k]; omega
      have hsign : (-1 : ZMod p) ^ t * (-1) ^ k = -1 := by
        rw [← pow_add, show t + k = a by dsimp [k]; omega, haodd.neg_one_pow]
      have hr := scaled_factorial_reflect p a hpa t (le_of_lt ht)
      rw [hone, mul_one] at hr
      have hcoeff : (-1 : ZMod p) ^ t * (oddProd t : ZMod p) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hr
        exact (pow_ne_zero t htwo) hr
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hz
      apply (hav k hk hkp).2
      apply mul_left_cancel₀ hcoeff
      calc
        _ = (2 : ZMod p) ^ t := hr.symm
        _ = -(oddProd t : ZMod p) := by linear_combination hz
        _ = ((-1 : ZMod p) ^ t * (-1) ^ k) * (oddProd t : ZMod p) := by
          rw [hsign]
          ring
        _ = _ := by ring
    · intro t ht htodd hmod
      let k := a - t
      have hk : 0 < k := by dsimp [k]; omega
      have hkp : 2 * k ≤ p - 1 := by dsimp [k]; omega
      have hr := scaled_factorial_reflect p a hpa t (le_of_lt ht)
      rw [hone, mul_one] at hr
      have hcoeff : (-1 : ZMod p) ^ t * (oddProd t : ZMod p) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hr
        exact (pow_ne_zero t htwo) hr
      have hval := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      push_cast at hval
      apply (hav k hk hkp).1
      apply mul_left_cancel₀ hcoeff
      calc
        _ = (2 : ZMod p) ^ t := hr.symm
        _ = _ := by rw [← hval, htodd.neg_one_pow]; ring
  · intro hdiv
    change p ∣ oddProd a + 2 ^ a ∧
      (∀ t : ℕ, t < a → ¬ p ∣ oddProd t + 2 ^ t) ∧
      (∀ t : ℕ, t < a → Odd t → ¬ (oddProd t ≡ 2 ^ t [MOD p])) at hdiv
    rcases hdiv with ⟨hfinal, hplus, hminus⟩
    have hone : (a ! : ZMod p) = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hfinal
      push_cast at hz
      apply mul_left_cancel₀ (pow_ne_zero a htwo)
      rw [mul_one]
      linear_combination hlast - hz
    intro k hk hkp
    let t := a - k
    have ht : t < a := by dsimp [t]; omega
    have hsub : a - t = k := by dsimp [t]; omega
    have hr := scaled_factorial_reflect p a hpa t (le_of_lt ht)
    rw [hsub, hone, mul_one] at hr
    have hsign : (-1 : ZMod p) ^ t * (-1) ^ k = -1 := by
      rw [← pow_add, show t + k = a by dsimp [t]; omega, haodd.neg_one_pow]
    constructor
    · intro hneg
      rcases Nat.even_or_odd t with hte | hto
      · apply hplus t ht
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        rw [hneg, hte.neg_one_pow] at hr
        linear_combination hr
      · apply hminus t ht hto
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        push_cast
        rw [hneg, hto.neg_one_pow] at hr
        linear_combination -hr
    · intro hs
      apply hplus t ht
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      have hneg : (2 : ZMod p) ^ t = -(oddProd t : ZMod p) := calc
        _ = (-1 : ZMod p) ^ t * (oddProd t : ZMod p) * (-1) ^ k := by
          rw [← hs]
          exact hr
        _ = ((-1 : ZMod p) ^ t * (-1) ^ k) * (oddProd t : ZMod p) := by ring
        _ = _ := by rw [hsign]; ring
      linear_combination hneg

private noncomputable def exceptional (r x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p ↦ p.Prime ∧ p % 8 = r ∧ firstDivisibility p)

/-- The first-divisibility count in the class where two is a nonsquare. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ x : ℕ, N ≤ x →
    (m : ℝ) * ((exceptional 3 x).card : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ)

/-- The first-divisibility count in the class where two is a square. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ x : ℕ, N ≤ x →
    (m : ℝ) * ((exceptional 7 x).card : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H2 := by
  classical
  intro h3 h7
  unfold OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H2
  intro m hm
  obtain ⟨N3, hN3, hbound3⟩ := h3 (2 * m) (by omega)
  obtain ⟨N7, hN7, hbound7⟩ := h7 (2 * m) (by omega)
  refine ⟨max N3 N7, hN3.trans (le_max_left _ _), ?_⟩
  intro x hx
  let bad := (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
    ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
      (k ! : ZMod p) ≠ (-1) ^ k)
  change (m : ℝ) * (bad.card : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ)
  have hsub : bad ⊆ exceptional 3 x ∪ exceptional 7 x := by
    intro p hp
    obtain ⟨hrange, hprime, hp4, hav⟩ := Finset.mem_filter.mp hp
    have hdiv := (avoidance_iff_firstDivisibility hprime hp4).mp hav
    have hres : p % 8 = 3 ∨ p % 8 = 7 := by omega
    apply Finset.mem_union.mpr
    rcases hres with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hrange, hprime, h, hdiv⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hrange, hprime, h, hdiv⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcast : (bad.card : ℝ) ≤ ((exceptional 3 x).card : ℝ) + ((exceptional 7 x).card : ℝ) := by
    exact_mod_cast hcard
  have hx2 := hN3.trans ((le_max_left N3 N7).trans hx)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlog := Real.log_nonneg hx1
  have hB3 := hbound3 x ((le_max_left N3 N7).trans hx)
  have hB7 := hbound7 x ((le_max_right N3 N7).trans hx)
  calc
    _ ≤ (m : ℝ) * (((exceptional 3 x).card : ℝ) + ((exceptional 7 x).card : ℝ)) *
        Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg m)) hlog
    _ = ((((2 * m : ℕ) : ℝ) * ((exceptional 3 x).card : ℝ) * Real.log (x : ℝ)) +
        (((2 * m : ℕ) : ℝ) * ((exceptional 7 x).card : ℝ) * Real.log (x : ℝ))) / 2 := by
      push_cast
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc
        _ ≤ (x : ℝ) + (x : ℝ) := add_le_add hB3 hB7
        _ = _ := by ring

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1_H2_R2
