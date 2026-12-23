import OMAReductions.R_OeisA212844_conjecture_R2

/-! OeisA212844.conjecture.R2.H1: strong induction on r = 2^e m (m odd). With L = φ(m) < r and
g = gcd(L, r) < r, the induction hypothesis at g gives n0 ≥ e with n0 ≡ A·2^n0 + c (mod g); Bezout
solves n0 + L t ≡ A·2^n0 + c (mod r), and 2^n has period L modulo r for n ≥ e (CRT with Euler). -/

namespace OMA.P_OeisA212844_conjecture_R2_H1

/-- For `r = 2^e m` with `m` odd and `n ≥ e`, `2^n` modulo `r` has period `φ(m)`. -/
theorem period {r e m : ℕ} (hr : r = 2 ^ e * m) (hm : Odd m) {n : ℕ} (hn : e ≤ n) (k : ℕ) :
    2 ^ (n + m.totient * k) ≡ 2 ^ n [MOD r] := by
  have hcop : Nat.Coprime (2 ^ e) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  subst hr
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · have h1 : 2 ^ e ∣ 2 ^ (n + m.totient * k) := pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ e ∣ 2 ^ n := pow_dvd_pow 2 hn
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  · have hphi : 2 ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)
    calc 2 ^ (n + m.totient * k) = 2 ^ n * (2 ^ m.totient) ^ k := by rw [pow_add, pow_mul]
      _ ≡ 2 ^ n * 1 ^ k [MOD m] := (hphi.pow k).mul_left _
      _ = 2 ^ n := by simp

theorem main_strong : ∀ r : ℕ, 0 < r → ∀ A c : ℕ, ∃ v P : ℕ, 0 < P ∧
    ∀ j : ℕ, v + P * j ≡ A * 2 ^ (v + P * j) + c [MOD r] := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr A c
  rcases Nat.lt_or_ge 1 r with hr1 | hr1
  swap
  · have : r = 1 := by omega
    subst this
    exact ⟨0, 1, one_pos, fun j => Nat.modEq_one⟩
  obtain ⟨e, m, hm, hrm⟩ := Nat.exists_eq_two_pow_mul_odd (n := r) (by omega)
  have hm0 : 0 < m := hm.pos
  have hLpos : 0 < m.totient := Nat.totient_pos.mpr hm0
  have hmr : m ≤ r := by rw [hrm]; exact Nat.le_mul_of_pos_left m (by positivity)
  have hLr : m.totient < r := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact lt_of_lt_of_le (Nat.totient_lt m h) hmr
    · have : m = 1 := by omega
      rw [this, Nat.totient_one]; exact hr1
  have hgpos : 0 < Nat.gcd m.totient r := Nat.gcd_pos_of_pos_left _ hLpos
  have hgr : Nat.gcd m.totient r < r := lt_of_le_of_lt (Nat.gcd_le_left _ hLpos) hLr
  obtain ⟨v0, P0, hP0, h0⟩ := ih _ hgr hgpos A c
  have hen0 : e ≤ v0 + P0 * e := by
    have := Nat.le_mul_of_pos_left e hP0
    omega
  have hdvd : ((Nat.gcd m.totient r : ℕ) : ℤ) ∣
      ((A * 2 ^ (v0 + P0 * e) + c : ℕ) : ℤ) - ((v0 + P0 * e : ℕ) : ℤ) :=
    Nat.modEq_iff_dvd.mp (h0 e)
  obtain ⟨s, hs⟩ := hdvd
  have hbez : ((Nat.gcd m.totient r : ℕ) : ℤ) =
      m.totient * Nat.gcdA m.totient r + r * Nat.gcdB m.totient r := Nat.gcd_eq_gcd_ab _ _
  have hrz : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have htz : (((Nat.gcdA m.totient r * s) % (r : ℤ)).toNat : ℤ) =
      (Nat.gcdA m.totient r * s) % (r : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hrz)
  set t : ℕ := ((Nat.gcdA m.totient r * s) % (r : ℤ)).toNat with ht
  have hn1B : v0 + P0 * e + m.totient * t ≡ A * 2 ^ (v0 + P0 * e) + c [MOD r] := by
    rw [Nat.modEq_iff_dvd]
    have hdiv := Int.emod_add_mul_ediv (Nat.gcdA m.totient r * s) r
    refine ⟨Nat.gcdB m.totient r * s + m.totient * ((Nat.gcdA m.totient r * s) / r), ?_⟩
    have hBs : ((A * 2 ^ (v0 + P0 * e) + c : ℕ) : ℤ) - ((v0 + P0 * e : ℕ) : ℤ) =
        (m.totient * Nat.gcdA m.totient r + r * Nat.gcdB m.totient r) * s := by
      rw [← hbez, hs]
    have hcast : ((v0 + P0 * e + m.totient * t : ℕ) : ℤ) =
        ((v0 + P0 * e : ℕ) : ℤ) + (m.totient : ℤ) * (t : ℤ) := by push_cast; ring
    rw [hcast, htz]
    linear_combination hBs - (m.totient : ℤ) * hdiv
  refine ⟨v0 + P0 * e + m.totient * t, r * m.totient, Nat.mul_pos hr hLpos, fun j => ?_⟩
  have hp1 : 2 ^ (v0 + P0 * e + m.totient * t + r * m.totient * j) ≡
      2 ^ (v0 + P0 * e + m.totient * t) [MOD r] := by
    have := period hrm hm (n := v0 + P0 * e + m.totient * t) (by omega) (r * j)
    rwa [show m.totient * (r * j) = r * m.totient * j by ring] at this
  have hp0 : 2 ^ (v0 + P0 * e + m.totient * t) ≡ 2 ^ (v0 + P0 * e) [MOD r] :=
    period hrm hm hen0 t
  have hpow : A * 2 ^ (v0 + P0 * e + m.totient * t + r * m.totient * j) + c ≡
      A * 2 ^ (v0 + P0 * e) + c [MOD r] :=
    ((hp1.trans hp0).mul_left A).add_right c
  have hlin : v0 + P0 * e + m.totient * t + r * m.totient * j ≡
      v0 + P0 * e + m.totient * t [MOD r] := by
    have : r * m.totient * j ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr ⟨m.totient * j, by ring⟩
    simpa using this.add_left (v0 + P0 * e + m.totient * t)
  exact hlin.trans (hn1B.trans hpow.symm)

end OMA.P_OeisA212844_conjecture_R2_H1

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R2.H1 :=
  fun r A c hr _ => OMA.P_OeisA212844_conjecture_R2_H1.main_strong r hr A c
