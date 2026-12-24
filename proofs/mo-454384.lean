import OMAStatements.S_mo_454384
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_454384

namespace OMA.P_mo_454384

theorem val_of_difference {p M d : ℕ} {x y : ℤ}
    (hx : hasPadicVal p x d) (hM : d + 1 ≤ M) (h : (p : ℤ) ^ M ∣ y - x) :
    hasPadicVal p y d := by
  have hd : (p : ℤ) ^ (d + 1) ∣ y - x := (pow_dvd_pow _ hM).trans h
  have hd' : (p : ℤ) ^ d ∣ y - x := (pow_dvd_pow _ (Nat.le_succ d)).trans hd
  exact ⟨(dvd_iff_dvd_of_dvd_sub hd').2 hx.1, fun hy =>
    hx.2 ((dvd_iff_dvd_of_dvd_sub hd).1 hy)⟩

theorem disc_difference (a b q u v : ℤ) :
    q ∣ weierstrassDisc (a + q * u) (b + q * v) - weierstrassDisc a b := by
  refine ⟨4 * u * (3 * a ^ 2 + 3 * a * q * u + (q * u) ^ 2) +
    27 * v * (2 * b + q * v), ?_⟩
  unfold weierstrassDisc
  ring

theorem num_difference (a q u : ℤ) : q ∣ jNum (a + q * u) - jNum a := by
  refine ⟨6912 * u * (3 * a ^ 2 + 3 * a * q * u + (q * u) ^ 2), ?_⟩
  unfold jNum
  ring

theorem family (p : ℕ) (hp : isPrime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) ∧
    weierstrassDisc (-3) (2 + (p : ℤ) ^ m) ≠ 0 ∧
    hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m ∧
    hasPadicVal p (jNum (-3)) 0 ∧ multCompOrder 0 m = (m : ℤ) := by
  have hpos : 0 < (p : ℤ) := by omega
  have hp' : Prime (p : ℤ) := by
    apply Nat.prime_iff_prime_int.mp
    apply Nat.prime_iff.mpr
    exact ⟨by omega, by simpa [Nat.isUnit_iff] using (show p ≠ 1 by omega), hp.2⟩
  have hsmall (k : ℕ) (hk : 0 < k) (hkp : k < p) : ¬ (p : ℤ) ∣ (k : ℤ) :=
    fun h => (Nat.not_le_of_gt hkp) (Nat.le_of_dvd hk (Int.natCast_dvd_natCast.mp h))
  have h2 : ¬ (p : ℤ) ∣ 2 := hsmall 2 (by decide) (by omega)
  have h3 : ¬ (p : ℤ) ∣ 3 := hsmall 3 (by decide) (by omega)
  have h4 : ¬ (p : ℤ) ∣ 4 := hsmall 4 (by decide) (by omega)
  have h27 : ¬ (p : ℤ) ∣ 27 := fun h =>
    h3 (hp'.dvd_of_dvd_pow (show (p : ℤ) ∣ (3 : ℤ) ^ 3 from h))
  have hsum : ¬ (p : ℤ) ∣ 4 + (p : ℤ) ^ m :=
    fun h => h4 ((dvd_add_left (dvd_pow_self _ (by omega))).1 h)
  have hdisc : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) =
      27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by unfold weierstrassDisc; ring
  refine ⟨hdisc, ?_, ?_, ?_, ?_⟩
  · rw [hdisc]
    positivity
  · rw [hasPadicVal, hdisc]
    refine ⟨⟨27 * (4 + (p : ℤ) ^ m), by ring⟩, ?_⟩
    intro h
    have hfactor : 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) =
        (p : ℤ) ^ m * (27 * (4 + (p : ℤ) ^ m)) := by ring
    rw [pow_succ, hfactor] at h
    exact (hp'.dvd_or_dvd (Int.dvd_of_mul_dvd_mul_left (pow_ne_zero m hpos.ne') h)).elim h27 hsum
  · simp only [hasPadicVal, pow_zero, zero_add, pow_one, one_dvd, true_and]
    have he : jNum (-3) = -((2 : ℤ) ^ 8 * 3 ^ 6) := by decide
    rw [he, dvd_neg]
    exact fun h => (hp'.dvd_or_dvd h).elim
      (fun ha => h2 (hp'.dvd_of_dvd_pow ha)) (fun hb => h3 (hp'.dvd_of_dvd_pow hb))
  · unfold multCompOrder
    simp only [Nat.cast_zero, sub_zero]
    exact max_eq_left (by omega)

end OMA.P_mo_454384

open OMA.P_mo_454384

theorem OMA.solution : type_of% @OMA.S_mo_454384.main := by
  refine ⟨?_, family, ?_, ?_, ?_, ?_, ?_⟩
  · intro i vN vD h
    unfold multCompOrder neronCompactBound
    exact ⟨max_le (le_trans (by omega) (le_max_left _ _))
      (le_trans (by decide : (1 : ℤ) ≤ 4) (le_max_right _ _)),
      fun c hc => le_trans hc (le_max_right _ _)⟩
  · intro p a b u v d r M
    constructor
    · intro hd hr hdM hrM
      exact ⟨val_of_difference hd hdM (disc_difference a b _ u v),
        val_of_difference hr hrM (num_difference a _ u)⟩
    · intro hd hdM
      refine ⟨?_, ?_, by omega⟩
      · simpa only [zero_add] using val_of_difference hd hdM (disc_difference 0 b _ u v)
      · refine ⟨6912 * u ^ 3, ?_⟩
        rw [mul_comm 3 M, pow_mul]
        unfold jNum
        ring
  · intro a b c ha hd
    unfold monodromyDet2 at *
    have hc : 0 < c := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos ha.le h
      nlinarith [sq_nonneg b]
    have hb := sq_nonneg b
    refine ⟨hc, by omega, by omega, ?_, ?_⟩
    · constructor
      · intro h
        by_contra hb'
        nlinarith [sq_pos_of_ne_zero hb']
      · rintro rfl
        simp
    · intro B haB hcB
      calc
        a * c - b ^ 2 ≤ a * c := by omega
        _ ≤ B * B := mul_le_mul haB hcB hc.le (ha.le.trans haB)
        _ = B ^ 2 := by ring
  · intro a b c x y z w hu
    unfold monodromyDet2 cong11 cong12 cong22
    calc
      _ = (a * c - b ^ 2) * (x * w - y * z) ^ 2 := by ring
      _ = _ := by rcases hu with h | h <;> rw [h] <;> ring
  · intro m hm
    have hs : monodromyDet2 m 0 m = m ^ 2 := by unfold monodromyDet2; ring
    have hc : monodromyDet2 m (m - 1) m = 2 * m - 1 := by unfold monodromyDet2; ring
    rw [hs, hc]
    refine ⟨rfl, rfl, by positivity, by omega, ?_⟩
    intro hm'
    nlinarith [mul_pos (show 0 < m - 1 by omega) (show 0 < m - 1 by omega)]
  · intro g B f hB hf
    induction g with
    | zero => simp [prodNat]
    | succ g ih =>
      obtain ⟨hlo, hhi, he⟩ := ih (fun k hk => hf k (by omega))
      obtain ⟨hklo, hkhi⟩ := hf g (by omega)
      simp only [prodNat, pow_succ, he]
      exact ⟨Nat.mul_le_mul hlo hklo, Nat.mul_le_mul hhi hkhi, trivial⟩
