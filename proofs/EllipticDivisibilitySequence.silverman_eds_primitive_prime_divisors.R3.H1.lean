import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3

/-!
# Old primes in reduced Ward quotients

For primes outside a finite set, Ward's valuation law charges the denominator
at index `n` to a proper divisor of `n` and twice the valuation in `n` itself.
At each exceptional prime, the parameter at infinity on a scaled model gives
a linear bound. Summing the two estimates gives the claimed inequality.

The valuation law below follows the repository proof of
`EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1`.
It uses elementary arithmetic on the Ward recurrence modulo `p ^ (2 * e)`.

For any prime `p` not dividing `2 * 3 * W 2 * W 3`:
1. `ward_rank_local` gives the rank of apparition `r ≥ 2` with `p ∣ |W n| ↔ r ∣ n`.
2. `eds_sum_identity` proves the exact Ward invariant identity
   `W 2 * W 3 * (W (n+2) * W (n-1)^2 + W (n-2) * W (n+1)^2 + W 2^2 * W n^3)`
   `= (W 4 + W 2^5) * W (n-1) * W n * W (n+1)` for all `n ≥ 2`.
3. Whenever `p ∣ |W n|` with valuation `e ≥ 1`, setting `u k = W (k * n) / W n` and
   `q = - W (n + 1) * W (n - 1)`, the invariant identity yields `u 2 ^ 2 ≡ 4 * q ^ 3 [MOD p ^ (2 * e)]`,
   providing a unit `c` in `ZMod (p ^ (2 * e))` with `c ^ 2 = q` and `u 2 = 2 * c ^ 3`.
4. The neighbor recurrences give `W (k * n + 1) * W (k * n - 1) ≡ - q ^ (k ^ 2) [MOD p ^ (2 * e)]`.
5. Strong induction on `k ≥ 1`, using the step-1 Ward recurrence when `p ∤ (k - 2)` and the
   step-2 Ward recurrence when `p ∣ (k - 2)` (hence `p ∤ (k - 4)` as `p ≥ 5`), proves
   `u k ≡ c ^ (k ^ 2 - 1) * k [MOD p ^ (2 * e)]` for all `k ≥ 1`.
6. Since `2 * e ≥ 2`, this immediately gives `v_p(W (n * k)) = v_p(W n)` for `p.Coprime k`
   and `v_p(W (n * p)) = v_p(W n) + 1`, from which `v_p(W (r * k)) = v_p(W r) + v_p(k)` follows.
-/

namespace OMA.EDSR1H1

open EllipticDivisibilitySequence

private def tri (k : ℕ) : ℕ := k * (k - 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k - 1) := by
  dsimp [tri]
  have hev : Even (k * (k - 1)) := Nat.even_mul_pred_self k
  rcases hev with ⟨m, hm⟩
  omega

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_one : tri 1 = 0 := rfl

private lemma tri_step {k : ℕ} (hk : 1 ≤ k) : tri (k + 1) + tri (k - 1) = 2 * tri k + 1 := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri (k - 1)
  have h3 := two_mul_tri k
  have hz : (k + 1) * k + (k - 1) * (k - 2) = 2 * (k * (k - 1)) + 2 := by
    rcases k with _ | _ | t
    · omega
    · decide
    · have hsub1 : t + 1 + 1 - 1 = t + 1 := by omega
      have hsub2 : t + 1 + 1 - 2 = t := by omega
      rw [hsub1, hsub2]
      ring
  have h1' : 2 * tri (k + 1) = (k + 1) * k := by simpa using h1
  have h2' : 2 * tri (k - 1) = (k - 1) * (k - 2) := by
    simpa [Nat.sub_sub] using h2
  omega

private lemma add_two_mul_tri (k : ℕ) : k + 2 * tri k = k ^ 2 := by
  rw [two_mul_tri]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma nat_dvd_sub_of_dvd {a b c : ℕ} (hab : a ∣ b) (hac : a ∣ c) : a ∣ b - c := by
  rcases hab with ⟨x, rfl⟩
  rcases hac with ⟨y, rfl⟩
  exact ⟨x - y, by rw [Nat.mul_sub_left_distrib]⟩

private lemma exp_step2_A {k : ℕ} (hk : 5 ≤ k) :
    ((k - 1) ^ 2 - 1) + ((k - 3) ^ 2 - 1) + 2 * (2 ^ 2 - 1) =
      (k ^ 2 - 1) + ((k - 4) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h3 : 5 + t - 3 = t + 2 := by omega
  have h4 : 5 + t - 4 = t + 1 := by omega
  rw [h1, h3, h4]
  have hs1 : (t + 4) ^ 2 = (t ^ 2 + 8 * t + 15) + 1 := by ring
  have hs3 : (t + 2) ^ 2 = (t ^ 2 + 4 * t + 3) + 1 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs4 : (t + 1) ^ 2 = (t ^ 2 + 2 * t) + 1 := by ring
  rw [hs1, hs3, hs0, hs4]
  omega

private lemma exp_step2_B {k : ℕ} (hk : 5 ≤ k) :
    (3 ^ 2 - 1) + 2 * ((k - 2) ^ 2 - 1) = (k ^ 2 - 1) + ((k - 4) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h2 : 5 + t - 2 = t + 3 := by omega
  have h4 : 5 + t - 4 = t + 1 := by omega
  rw [h2, h4]
  have hs2 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs4 : (t + 1) ^ 2 = (t ^ 2 + 2 * t) + 1 := by ring
  rw [hs2, hs0, hs4]
  omega

private lemma exp_step1_A {k : ℕ} (hk : 5 ≤ k) :
    2 * (k - 1) ^ 2 = (k ^ 2 - 1) + ((k - 2) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h2 : 5 + t - 2 = t + 3 := by omega
  rw [h1, h2]
  have hs1 : 2 * (t + 4) ^ 2 = 2 * t ^ 2 + 16 * t + 32 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs2 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  rw [hs1, hs0, hs2]
  omega

private lemma exp_step1_B {k : ℕ} (hk : 5 ≤ k) :
    2 + 2 * ((k - 1) ^ 2 - 1) = (k ^ 2 - 1) + ((k - 2) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h2 : 5 + t - 2 = t + 3 := by omega
  rw [h1, h2]
  have hs1 : (t + 4) ^ 2 = (t ^ 2 + 8 * t + 15) + 1 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs2 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  rw [hs1, hs0, hs2]
  omega

private lemma isUnit_intCast_zmod_pow {p m : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsUnit (x : ZMod (p ^ m)) := by
  have hnd : ¬ p ∣ x.natAbs := fun h => hx (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hcop : Nat.Coprime x.natAbs p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hcopm : Nat.Coprime x.natAbs (p ^ m) := hcop.pow_right m
  have hic : IsCoprime x ((p ^ m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcopm
  rcases hic with ⟨a, b, hab⟩
  have hcast := congrArg (fun t : ℤ => (t : ZMod (p ^ m))) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod (p ^ m)), by rw [mul_comm]; exact hcast⟩

private lemma isUnit_natCast_zmod_pow {p m : ℕ} (a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) :
    IsUnit (a : ZMod (p ^ m)) := by
  have h : ¬ (p : ℤ) ∣ (a : ℤ) := fun hd => ha (Int.natCast_dvd_natCast.mp hd)
  simpa using isUnit_intCast_zmod_pow (m := m) hp h

private lemma w_zero_and_neg {W : ℤ → ℤ} (hW : IsNonsingularEDS W) :
    W 0 = 0 ∧ ∀ m : ℤ, W (-m) = -W m := by
  rcases hW with ⟨_, _, E, x, y, _, _, heval⟩
  constructor
  · have h0 : (W 0 : ℚ) = 0 := by
      rw [heval 0, WeierstrassCurve.ψ_zero, Polynomial.evalEval_zero]
    exact_mod_cast h0
  · intro m
    have hm : (W (-m) : ℚ) = -(W m : ℚ) := by
      rw [heval (-m), WeierstrassCurve.ψ_neg, Polynomial.evalEval_neg, ← heval m]
    exact_mod_cast hm

private lemma ward_rel3 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (a b c : ℤ) :
    W (a + b) * W (a - b) * W c ^ 2 =
      W (a + c) * W (a - c) * W b ^ 2 - W (b + c) * W (b - c) * W a ^ 2 := by
  have h := hw.1 a b c
  simp only [IsEllipticNet.rel, add_zero] at h
  linear_combination h

private lemma ward_rel1 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have h := ward_rel3 hw a b 1
  rw [h1, one_pow, mul_one] at h
  exact h

/-- Exact Ward invariant identity for all `n ≥ 2`. -/
private lemma eds_sum_identity {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h0 : W 0 = 0) (h1 : W 1 = 1) (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∀ n : ℕ, 2 ≤ n →
      W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
        W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) =
      (W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [h0, h1]
    ring
  | succ n hn ih =>
    let N : ℤ → ℤ := fun m =>
      W (m + 2) * W (m - 1) ^ 2 + W (m - 2) * W (m + 1) ^ 2 + W 2 ^ 2 * W m ^ 3
    have hrel_hi : W ((n : ℤ) + 3) * W ((n : ℤ) - 1) =
        W ((n : ℤ) + 2) * W (n : ℤ) * W 2 ^ 2 - W 3 * W ((n : ℤ) + 1) ^ 2 := by
      have h := ward_rel1 hw h1 ((n : ℤ) + 1) 2
      have h_a1 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have h_a2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have h_a3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have h_a4 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [h_a1, h_a2, h_a3, h_a4] at h
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hrel_lo : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := ward_rel1 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hstep : W ((n : ℤ) - 1) * N ((n : ℤ) + 1) = W ((n : ℤ) + 2) * N (n : ℤ) := by
      dsimp only [N]
      have h1' : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have h2' : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have h3' : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have h4' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      rw [h1', h2', h3', h4']
      linear_combination W (n : ℤ) ^ 2 * hrel_hi - W ((n : ℤ) + 1) ^ 2 * hrel_lo
    have hwn1 : W ((n : ℤ) - 1) ≠ 0 := hnz ((n : ℤ) - 1) (by omega)
    have hmul : W ((n : ℤ) - 1) * (W 2 * W 3 * N ((n : ℤ) + 1)) =
        W ((n : ℤ) - 1) * ((W 4 + W 2 ^ 5) * W (n : ℤ) * W ((n : ℤ) + 1) * W ((n : ℤ) + 2)) := by
      calc W ((n : ℤ) - 1) * (W 2 * W 3 * N ((n : ℤ) + 1))
          = W 2 * W 3 * (W ((n : ℤ) - 1) * N ((n : ℤ) + 1)) := by ring
        _ = W ((n : ℤ) + 2) * (W 2 * W 3 * N (n : ℤ)) := by rw [hstep]; ring
        _ = W ((n : ℤ) + 2) * ((W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1)) := by
            rw [ih]
        _ = W ((n : ℤ) - 1) * ((W 4 + W 2 ^ 5) * W (n : ℤ) * W ((n : ℤ) + 1) * W ((n : ℤ) + 2)) := by
            ring
    have hres := mul_left_cancel₀ hwn1 hmul
    have hcast : ((↑(n + 1) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have h1' : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
    have h2' : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have h3' : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
    have h4' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    simpa only [N, h1', h2', h3', h4'] using hres

/-- Rank of apparition modulo a prime `p ∤ W 3`. -/
private lemma ward_rank_local {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    {p : ℕ} (hp : p.Prime) (h3 : ¬ p ∣ (W 3).natAbs)
    (ex : ∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let z : ℤ → ZMod p := fun i => (W i : ZMod p)
  have hzero (i : ℤ) : z i = 0 ↔ p ∣ (W i).natAbs := by
    change ((W i : ℤ) : ZMod p) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have hz1 : z 1 = 1 := by simp [z, h1]
  have hz3 : z 3 ≠ 0 := fun e => h3 ((hzero 3).mp e)
  have hward (a b : ℤ) : z (a + b) * z (a - b) =
      z (a + 1) * z (a - 1) * z b ^ 2 - z (b + 1) * z (b - 1) * z a ^ 2 := by
    have h := ward_rel1 hw h1 a b
    simpa only [z, Int.cast_mul, Int.cast_sub, Int.cast_pow] using
      congrArg (fun t : ℤ => (t : ZMod p)) h
  let r := Nat.find ex
  have hfound : 0 < r ∧ p ∣ (W r).natAbs := Nat.find_spec ex
  have hzr : z (r : ℤ) = 0 := (hzero _).mpr hfound.2
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1] at hzr
    exact one_ne_zero (hz1.symm.trans hzr)
  have hlt_nz (j : ℕ) (hj : 0 < j) (hjr : j < r) : z (j : ℤ) ≠ 0 := fun e =>
    Nat.find_min ex hjr ⟨hj, (hzero _).mp e⟩
  have hzm : z ((r : ℤ) - 1) ≠ 0 := by
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [← hcast]
    exact hlt_nz (r - 1) (by omega) (by omega)
  have hzp : z ((r : ℤ) + 1) ≠ 0 := by
    intro h0
    have h := hward ((r : ℤ) - 1) 2
    have h1' : (r : ℤ) - 1 + 2 = (r : ℤ) + 1 := by ring
    have h2' : (r : ℤ) - 1 + 1 = (r : ℤ) := by ring
    rw [h1', h2', h0, hzr] at h
    norm_num [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, hz1] at h
    rcases h with h3' | hm'
    · exact hz3 h3'
    · exact hzm hm'
  have hadv (a : ℤ) (ha : z a ≠ 0) : z (a + (r : ℤ)) ≠ 0 := by
    intro h0
    have h := hward a (r : ℤ)
    rw [h0, hzr, zero_mul, zero_pow two_ne_zero, mul_zero, zero_sub] at h
    have hprod : z ((r : ℤ) + 1) * z ((r : ℤ) - 1) * z a ^ 2 = 0 := neg_eq_zero.mp h.symm
    exact mul_ne_zero (mul_ne_zero hzp hzm) (pow_ne_zero 2 ha) hprod
  have hprog (j : ℕ) (hj : 0 < j) (hjr : j < r) (k : ℕ) : z ((k * r + j : ℕ) : ℤ) ≠ 0 := by
    induction k with
    | zero => simpa using hlt_nz j hj hjr
    | succ k ih =>
      have hidx : ((k + 1) * r + j : ℕ) = (k * r + j) + r := by ring
      rw [hidx, Nat.cast_add]
      exact hadv _ ih
  refine ⟨r, hr2, fun n hn => ⟨fun hpn => ?_, fun hrn => ?_⟩⟩
  · by_contra hnd
    have hrem_pos : 0 < n % r := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : n % r < r := Nat.mod_lt n (by omega)
    have hbad := hprog (n % r) hrem_pos hrem_lt (n / r)
    have hdiv : n / r * r + n % r = n := by rw [mul_comm, Nat.div_add_mod]
    rw [hdiv] at hbad
    exact hbad ((hzero _).mpr hpn)
  · have hZ : (r : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hrn
    have hW := hw.2 _ _ hZ
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at hfound ⊢
    exact dvd_trans hfound.2 hW

/-- Neighbor product formula `W (k * n + 1) * W (k * n - 1) = - qZ ^ (k ^ 2)` in `ZMod M`. -/
private lemma neighbor_product_mod {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h1 : W 1 = 1) (hneg : ∀ m : ℤ, W (-m) = -W m)
    {n M : ℕ} (hM_dvd_wn2 : (M : ℤ) ∣ W (n : ℤ) ^ 2)
    (hα_unit : IsUnit (W ((n : ℤ) + 1) : ZMod M))
    (hβ_unit : IsUnit (W ((n : ℤ) - 1) : ZMod M)) :
    ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) *
      (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) =
      - (-(W ((n : ℤ) + 1) : ZMod M) * (W ((n : ℤ) - 1) : ZMod M)) ^ (k ^ 2) := by
  let αZ : ZMod M := (W ((n : ℤ) + 1) : ZMod M)
  let βZ : ZMod M := (W ((n : ℤ) - 1) : ZMod M)
  let qZ : ZMod M := -(αZ * βZ)
  have hq_unit : IsUnit qZ := (hα_unit.mul hβ_unit).neg
  have hM_dvd_wn3 : ∀ k : ℕ, (M : ℤ) ∣ W ((k * n : ℕ) : ℤ) * W (n : ℤ) ^ 2 := fun k =>
    dvd_mul_of_dvd_right hM_dvd_wn2 _
  have hA : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) = αZ ^ k * qZ ^ (tri k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [tri_zero, h1]
      | 1 => simp [tri_one, αZ]
      | m + 2 =>
        have hrel := ward_rel1 hw h1 ((((m + 1) * n : ℕ) : ℤ) + 1) (n : ℤ)
        have ha1 : (((m + 1) * n : ℕ) : ℤ) + 1 + (n : ℤ) = (((m + 2) * n : ℕ) : ℤ) + 1 := by
          push_cast; ring
        have ha2 : (((m + 1) * n : ℕ) : ℤ) + 1 - (n : ℤ) = (((m * n : ℕ) : ℤ)) + 1 := by
          push_cast; ring
        have ha3 : (((m + 1) * n : ℕ) : ℤ) + 1 - 1 = (((m + 1) * n : ℕ) : ℤ) := by ring
        rw [ha1, ha2, ha3] at hrel
        have hzero_term : ((W ((((m + 1) * n : ℕ) : ℤ) + 1 + 1) *
            W (((m + 1) * n : ℕ) : ℤ) * W (n : ℤ) ^ 2 : ℤ) : ZMod M) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_assoc]
          exact dvd_mul_of_dvd_right (hM_dvd_wn3 (m + 1)) _
        have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hrel
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
        have hzero' : (W ((((m + 1) * n : ℕ) : ℤ) + 1 + 1) : ZMod M) *
            (W (((m + 1) * n : ℕ) : ℤ) : ZMod M) * (W (n : ℤ) : ZMod M) ^ 2 = 0 := by
          simpa only [Int.cast_mul, Int.cast_pow] using hzero_term
        rw [hzero', zero_sub] at hcast
        have hih1 := ih (m + 1) (by omega)
        have hih0 := ih m (by omega)
        rw [hih1, hih0] at hcast
        have hunit : IsUnit (αZ ^ m * qZ ^ (tri m)) := (hα_unit.pow m).mul (hq_unit.pow (tri m))
        have hts := tri_step (k := m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hts
        apply hunit.mul_right_cancel
        calc (W ((((m + 2) * n : ℕ) : ℤ) + 1) : ZMod M) * (αZ ^ m * qZ ^ (tri m))
            = - (αZ * βZ * (αZ ^ (m + 1) * qZ ^ (tri (m + 1))) ^ 2) := hcast
          _ = qZ * (αZ ^ (m + 1) * qZ ^ (tri (m + 1))) ^ 2 := by dsimp [qZ]; ring
          _ = αZ ^ (m + 2) * αZ ^ m * qZ ^ (2 * tri (m + 1) + 1) := by ring
          _ = αZ ^ (m + 2) * αZ ^ m * qZ ^ (tri (m + 2) + tri m) := by rw [← hts]
          _ = (αZ ^ (m + 2) * qZ ^ (tri (m + 2))) * (αZ ^ m * qZ ^ (tri m)) := by
              rw [pow_add]; ring
  have hB : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) = - ((-βZ) ^ k * qZ ^ (tri k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 =>
        have hwm1 : W (-1) = -1 := by rw [hneg 1, h1]
        simp [tri_zero, hwm1]
      | 1 => simp [tri_one, βZ]
      | m + 2 =>
        have hrel := ward_rel1 hw h1 ((((m + 1) * n : ℕ) : ℤ) - 1) (n : ℤ)
        have ha1 : (((m + 1) * n : ℕ) : ℤ) - 1 + (n : ℤ) = (((m + 2) * n : ℕ) : ℤ) - 1 := by
          push_cast; ring
        have ha2 : (((m + 1) * n : ℕ) : ℤ) - 1 - (n : ℤ) = (((m * n : ℕ) : ℤ)) - 1 := by
          push_cast; ring
        have ha3 : (((m + 1) * n : ℕ) : ℤ) - 1 + 1 = (((m + 1) * n : ℕ) : ℤ) := by ring
        rw [ha1, ha2, ha3] at hrel
        have hzero_term : ((W (((m + 1) * n : ℕ) : ℤ) *
            W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * W (n : ℤ) ^ 2 : ℤ) : ZMod M) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : W (((m + 1) * n : ℕ) : ℤ) * W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * W (n : ℤ) ^ 2 =
              W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * (W (((m + 1) * n : ℕ) : ℤ) * W (n : ℤ) ^ 2) := by
            ring
          rw [this]
          exact dvd_mul_of_dvd_right (hM_dvd_wn3 (m + 1)) _
        have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hrel
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
        have hzero' : (W (((m + 1) * n : ℕ) : ℤ) : ZMod M) *
            (W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) : ZMod M) * (W (n : ℤ) : ZMod M) ^ 2 = 0 := by
          simpa only [Int.cast_mul, Int.cast_pow] using hzero_term
        rw [hzero', zero_sub] at hcast
        have hih1 := ih (m + 1) (by omega)
        have hih0 := ih m (by omega)
        rw [hih1, hih0] at hcast
        have hunit : IsUnit (- ((-βZ) ^ m * qZ ^ (tri m))) :=
          ((hβ_unit.neg.pow m).mul (hq_unit.pow (tri m))).neg
        have hts := tri_step (k := m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hts
        apply hunit.mul_right_cancel
        calc (W ((((m + 2) * n : ℕ) : ℤ) - 1) : ZMod M) * (- ((-βZ) ^ m * qZ ^ (tri m)))
            = - (αZ * βZ * (- ((-βZ) ^ (m + 1) * qZ ^ (tri (m + 1)))) ^ 2) := hcast
          _ = qZ * ((-βZ) ^ (m + 1) * qZ ^ (tri (m + 1))) ^ 2 := by dsimp [qZ]; ring
          _ = (-βZ) ^ (m + 2) * (-βZ) ^ m * qZ ^ (2 * tri (m + 1) + 1) := by ring
          _ = (-βZ) ^ (m + 2) * (-βZ) ^ m * qZ ^ (tri (m + 2) + tri m) := by rw [← hts]
          _ = (- ((-βZ) ^ (m + 2) * qZ ^ (tri (m + 2)))) * (- ((-βZ) ^ m * qZ ^ (tri m))) := by
              rw [pow_add]; ring
  intro k
  rw [hA k, hB k]
  have hq_exp : k + 2 * tri k = k ^ 2 := add_two_mul_tri k
  have hneg_q : -αZ * βZ = qZ := by dsimp [qZ]; ring
  rw [hneg_q]
  calc (αZ ^ k * qZ ^ (tri k)) * (- ((-βZ) ^ k * qZ ^ (tri k)))
      = - ((αZ * (-βZ)) ^ k * qZ ^ (2 * tri k)) := by rw [mul_pow]; ring
    _ = - (qZ ^ k * qZ ^ (2 * tri k)) := by
        have : αZ * (-βZ) = qZ := by dsimp [qZ]; ring
        rw [this]
    _ = - qZ ^ (k + 2 * tri k) := by rw [← pow_add]
    _ = - qZ ^ (k ^ 2) := by rw [hq_exp]

/-- Master congruence `(u k : ZMod (p ^ m)) = cZ ^ (k^2 - 1) * k` for all `k ≥ 1`. -/
private lemma u_zmod_formula {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (u : ℕ → ℤ) (cZ : ZMod (p ^ m))
    (hc_unit : IsUnit cZ) (h2_unit : IsUnit (2 : ZMod (p ^ m)))
    (hu1 : u 1 = 1) (hu2_val : ((u 2 : ℤ) : ZMod (p ^ m)) = cZ ^ 3 * 2)
    (hstep1 : ∀ j : ℕ, 1 ≤ j →
      ((u (j + 1) : ℤ) : ZMod (p ^ m)) * ((u (j - 1) : ℤ) : ZMod (p ^ m)) =
        - (cZ ^ 2) ^ (j ^ 2) + cZ ^ 2 * ((u j : ℤ) : ZMod (p ^ m)) ^ 2)
    (hstep2 : ∀ j : ℕ, 2 ≤ j →
      ((u (j + 2) : ℤ) : ZMod (p ^ m)) * ((u (j - 2) : ℤ) : ZMod (p ^ m)) =
        ((u (j + 1) : ℤ) : ZMod (p ^ m)) * ((u (j - 1) : ℤ) : ZMod (p ^ m)) *
          ((u 2 : ℤ) : ZMod (p ^ m)) ^ 2 -
        ((u 3 : ℤ) : ZMod (p ^ m)) * ((u j : ℤ) : ZMod (p ^ m)) ^ 2) :
    ∀ k : ℕ, 1 ≤ k → ((u k : ℤ) : ZMod (p ^ m)) = cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1; simp [hu1]
    by_cases hk2 : k = 2
    · subst hk2; simpa using hu2_val
    by_cases hk3 : k = 3
    · subst hk3
      have hs := hstep1 2 (by decide)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
        hu1, Int.cast_one, mul_one, hu2_val] at hs
      rw [hs]
      norm_num
      ring
    by_cases hk4 : k = 4
    · subst hk4
      have hs := hstep1 3 (by decide)
      rw [show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) - 1 = 2 by rfl] at hs
      have h3v := ih 3 (by omega) (by omega)
      rw [h3v, hu2_val] at hs
      have hu2_u : IsUnit (cZ ^ 3 * (2 : ZMod (p ^ m))) := (hc_unit.pow 3).mul h2_unit
      apply hu2_u.mul_right_cancel
      rw [hs]
      norm_num
      ring
    have hk5 : 5 ≤ k := by omega
    by_cases hdiv : p ∣ (k - 2)
    · -- Step-2 recurrence: `p ∤ (k - 4)` since `p ≥ 5`
      have hnd4 : ¬ p ∣ (k - 4) := by
        intro hd4
        have hsub : p ∣ (k - 2) - (k - 4) := nat_dvd_sub_of_dvd hdiv hd4
        have heq : (k - 2) - (k - 4) = 2 := by omega
        rw [heq] at hsub
        have := Nat.le_of_dvd (by decide : 0 < 2) hsub
        omega
      have hs := hstep2 (k - 2) (by omega)
      have he1' : k - 2 + 2 = k := by omega
      have he2' : k - 2 - 2 = k - 4 := by omega
      have he3' : k - 2 + 1 = k - 1 := by omega
      have he4' : k - 2 - 1 = k - 3 := by omega
      rw [he1', he2', he3', he4'] at hs
      rw [ih (k - 4) (by omega) (by omega), ih (k - 1) (by omega) (by omega),
          ih (k - 3) (by omega) (by omega), ih (k - 2) (by omega) (by omega),
          ih 2 (by omega) (by omega), ih 3 (by omega) (by omega)] at hs
      have hunit4 : IsUnit (cZ ^ ((k - 4) ^ 2 - 1) * ((k - 4 : ℕ) : ZMod (p ^ m))) :=
        (hc_unit.pow _).mul (isUnit_natCast_zmod_pow (m := m) (k - 4) hp hnd4)
      have hcast_k1 : ((k - 1 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k2 : ((k - 2 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k3 : ((k - 3 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 3 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k4 : ((k - 4 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 4 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hexpA := exp_step2_A hk5
      have hexpB := exp_step2_B hk5
      apply hunit4.mul_right_cancel
      rw [hs, hcast_k1, hcast_k2, hcast_k3, hcast_k4]
      calc (cZ ^ ((k - 1) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 1)) *
            (cZ ^ ((k - 3) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 3)) *
            (cZ ^ (2 ^ 2 - 1) * (2 : ZMod (p ^ m))) ^ 2 -
            (cZ ^ (3 ^ 2 - 1) * (3 : ZMod (p ^ m))) *
            (cZ ^ ((k - 2) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 2)) ^ 2
          = cZ ^ (((k - 1) ^ 2 - 1) + ((k - 3) ^ 2 - 1) + 2 * (2 ^ 2 - 1)) *
              (4 * ((k : ZMod (p ^ m)) - 1) * ((k : ZMod (p ^ m)) - 3)) -
            cZ ^ ((3 ^ 2 - 1) + 2 * ((k - 2) ^ 2 - 1)) *
              (3 * ((k : ZMod (p ^ m)) - 2) ^ 2) := by
              simp only [mul_pow, ← pow_mul]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 4) ^ 2 - 1)) *
              (4 * ((k : ZMod (p ^ m)) - 1) * ((k : ZMod (p ^ m)) - 3) -
                3 * ((k : ZMod (p ^ m)) - 2) ^ 2) := by
              rw [hexpA, hexpB]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 4) ^ 2 - 1)) *
              ((k : ZMod (p ^ m)) * ((k : ZMod (p ^ m)) - 4)) := by
              ring
        _ = (cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m))) *
              (cZ ^ ((k - 4) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 4)) := by
              rw [pow_add]; ring
    · -- Step-1 recurrence: `p ∤ (k - 2)`
      have hs := hstep1 (k - 1) (by omega)
      have he1' : k - 1 + 1 = k := by omega
      have he2' : k - 1 - 1 = k - 2 := by omega
      rw [he1', he2'] at hs
      rw [ih (k - 2) (by omega) (by omega), ih (k - 1) (by omega) (by omega)] at hs
      have hunit2 : IsUnit (cZ ^ ((k - 2) ^ 2 - 1) * ((k - 2 : ℕ) : ZMod (p ^ m))) :=
        (hc_unit.pow _).mul (isUnit_natCast_zmod_pow (m := m) (k - 2) hp hdiv)
      have hcast_k1 : ((k - 1 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k2 : ((k - 2 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hexp := exp_step1_A hk5
      have hexp2 := exp_step1_B hk5
      apply hunit2.mul_right_cancel
      rw [hs, hcast_k1, hcast_k2]
      calc - (cZ ^ 2) ^ ((k - 1) ^ 2) +
            cZ ^ 2 * (cZ ^ ((k - 1) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 1)) ^ 2
          = - cZ ^ (2 * (k - 1) ^ 2) +
              cZ ^ (2 + 2 * ((k - 1) ^ 2 - 1)) * ((k : ZMod (p ^ m)) - 1) ^ 2 := by
              rw [← pow_mul, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
              ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 2) ^ 2 - 1)) * (((k : ZMod (p ^ m)) - 1) ^ 2 - 1) := by
              rw [hexp, hexp2]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 2) ^ 2 - 1)) *
              ((k : ZMod (p ^ m)) * ((k : ZMod (p ^ m)) - 2)) := by
              ring
        _ = (cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m))) *
              (cZ ^ ((k - 2) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 2)) := by
              rw [pow_add]; ring

/-- Core local valuation law: for `p ∤ 2 * 3 * W 2 * W 3` and `p ∣ |W n|`,
we have `v_p(W (n * k)) = v_p(W n)` for `p.Coprime k` and `v_p(W (n * p)) = v_p(W n) + 1`. -/
private lemma valuation_lift_core {W : ℤ → ℤ} (hW : IsNonsingularEDS W)
    (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h2 : ¬ p ∣ (W 2).natAbs) (h3 : ¬ p ∣ (W 3).natAbs)
    {n : ℕ} (hn : 0 < n) (hpn : p ∣ (W n).natAbs) :
    (∀ k : ℕ, 0 < k → p.Coprime k →
      (W ((n * k : ℕ) : ℤ)).natAbs.factorization p = (W (n : ℤ)).natAbs.factorization p) ∧
    (W ((n * p : ℕ) : ℤ)).natAbs.factorization p = (W (n : ℤ)).natAbs.factorization p + 1 := by
  have hw : IsEllipticDvdSequence W := hW.1
  have h1 : W 1 = 1 := hW.2.1
  obtain ⟨h0, hneg⟩ := w_zero_and_neg hW
  obtain ⟨r, hr2, hrank⟩ := ward_rank_local hw h1 hp h3 ⟨n, hn, hpn⟩
  have hrn : r ∣ n := (hrank n hn).mp hpn
  have hn2 : 2 ≤ n := le_trans hr2 (Nat.le_of_dvd hn hrn)
  have hwn_ne : W (n : ℤ) ≠ 0 := hnz (n : ℤ) (by omega)
  have hwn_abs_ne : (W (n : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hwn_ne
  set e : ℕ := (W (n : ℤ)).natAbs.factorization p
  have he1 : 1 ≤ e := by
    have hpos : 0 < (W (n : ℤ)).natAbs.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hwn_abs_ne hpn
    omega
  set M : ℕ := p ^ (2 * e)
  have hpe_dvd_nat : p ^ e ∣ (W (n : ℤ)).natAbs := Nat.ordProj_dvd _ p
  have hpe_dvd : ((p : ℤ) ^ e) ∣ W (n : ℤ) := by
    have h : ((p ^ e : ℕ) : ℤ) ∣ W (n : ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpe_dvd_nat)
    simpa using h
  have hM_dvd_wn2 : (M : ℤ) ∣ W (n : ℤ) ^ 2 := by
    rcases hpe_dvd with ⟨t, ht⟩
    refine ⟨t ^ 2, ?_⟩
    rw [ht]
    simp only [M, Nat.cast_pow]
    rw [pow_mul]
    ring
  -- `W (n + 1)` and `W (n - 1)` are not divisible by `p`
  have hnd_np1 : ¬ (p : ℤ) ∣ W ((n : ℤ) + 1) := by
    intro hd
    have hpn1 : p ∣ (W ((n + 1 : ℕ) : ℤ)).natAbs := by
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [this]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hr1 : r ∣ n + 1 := (hrank (n + 1) (by omega)).mp hpn1
    have h1r : r ∣ 1 := by
      have := nat_dvd_sub_of_dvd hr1 hrn
      simpa using this
    have := Nat.le_of_dvd one_pos h1r
    omega
  have hnd_nm1 : ¬ (p : ℤ) ∣ W ((n : ℤ) - 1) := by
    intro hd
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hpn1 : p ∣ (W ((n - 1 : ℕ) : ℤ)).natAbs := by
      rw [hcast]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hr1 : r ∣ n - 1 := (hrank (n - 1) (by omega)).mp hpn1
    have h1r : r ∣ 1 := by
      have := nat_dvd_sub_of_dvd hrn hr1
      have heq : n - (n - 1) = 1 := by omega
      rwa [heq] at this
    have := Nat.le_of_dvd one_pos h1r
    omega
  have hnd_w2 : ¬ (p : ℤ) ∣ W 2 := fun hd => h2 (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  have hnd_w3 : ¬ (p : ℤ) ∣ W 3 := fun hd => h3 (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  -- Define integer quotients `u k = W (k * n) / W n`
  let u : ℕ → ℤ := fun k => W ((k * n : ℕ) : ℤ) / W (n : ℤ)
  have hu_mul : ∀ k : ℕ, W ((k * n : ℕ) : ℤ) = W (n : ℤ) * u k := by
    intro k
    have hdvd : W (n : ℤ) ∣ W ((k * n : ℕ) : ℤ) :=
      hw.2 (n : ℤ) ((k * n : ℕ) : ℤ) ⟨(k : ℤ), by push_cast; ring⟩
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hu1 : u 1 = 1 := by
    dsimp [u]
    rw [one_mul, Int.ediv_self hwn_ne]
  -- Unit elements in `ZMod M`
  let αZ : ZMod M := (W ((n : ℤ) + 1) : ZMod M)
  let βZ : ZMod M := (W ((n : ℤ) - 1) : ZMod M)
  let qZ : ZMod M := -(αZ * βZ)
  have hα_unit : IsUnit αZ := isUnit_intCast_zmod_pow (m := 2 * e) hp hnd_np1
  have hβ_unit : IsUnit βZ := isUnit_intCast_zmod_pow (m := 2 * e) hp hnd_nm1
  have hq_unit : IsUnit qZ := (hα_unit.mul hβ_unit).neg
  have h2_ndvd : ¬ p ∣ 2 := fun hd => by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h2_unit : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_zmod_pow (m := 2 * e) 2 hp h2_ndvd
  have hw2_unit : IsUnit (W 2 : ZMod M) := isUnit_intCast_zmod_pow (m := 2 * e) hp hnd_w2
  -- Prove `W 2 * u 2 = W (n + 2) * W (n - 1)^2 - W (n - 2) * W (n + 1)^2`
  have hw2_u2 : W 2 * u 2 =
      W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 - W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 := by
    have h := ward_rel1 hw h1 ((n : ℤ) + 1) ((n : ℤ) - 1)
    have hadd : (n : ℤ) + 1 + ((n : ℤ) - 1) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
    have hsub : (n : ℤ) + 1 - ((n : ℤ) - 1) = 2 := by ring
    have h_a1 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    have h_a2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have h_b1 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
    have h_b2 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
    rw [hadd, hsub, h_a1, h_a2, h_b1, h_b2, hu_mul 2] at h
    apply mul_left_cancel₀ hwn_ne
    linear_combination h
  -- Prove `(u 2 : ZMod M) ^ 2 = 4 * qZ ^ 3`
  have hu2_sq : ((u 2 : ℤ) : ZMod M) ^ 2 = 4 * qZ ^ 3 := by
    have hsum_id := eds_sum_identity hw h0 h1 hnz n hn2
    have hpe_sum : ((p : ℤ) ^ e) ∣
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) := by
      have hdvd_rhs : ((p : ℤ) ^ e) ∣
          W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
            W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) := by
        rw [hsum_id]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpe_dvd _) _
      have hcop23 : IsCoprime (W 2 * W 3) ((p : ℤ) ^ e) := by
        have hnd23 : ¬ (p : ℤ) ∣ W 2 * W 3 := fun hd => by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd hd with h | h
          · exact hnd_w2 h
          · exact hnd_w3 h
        have hcop_p : Nat.Coprime (W 2 * W 3).natAbs p :=
          (hp.coprime_iff_not_dvd.mpr (fun hd =>
            hnd23 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))).symm
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using hcop_p.pow_right e
      have hdvd_tot : ((p : ℤ) ^ e) ∣
          (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
            W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) :=
        hcop23.symm.dvd_of_dvd_mul_left hdvd_rhs
      have hdvd_cube : ((p : ℤ) ^ e) ∣ W 2 ^ 2 * W (n : ℤ) ^ 3 :=
        dvd_mul_of_dvd_right (dvd_pow hpe_dvd (by decide : 3 ≠ 0)) _
      exact (dvd_add_left hdvd_cube).mp hdvd_tot
    have hM_sum_sq : (M : ℤ) ∣
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) ^ 2 := by
      rcases hpe_sum with ⟨t, ht⟩
      refine ⟨t ^ 2, ?_⟩
      rw [ht]
      simp only [M, Nat.cast_pow]
      rw [pow_mul]
      ring
    have hrel_n2 : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := ward_rel1 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hdiff_id : W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) =
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) ^ 2 +
        4 * W 3 * (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) ^ 2 * W (n : ℤ) ^ 2 := by
      linear_combination
        (W 2 * u 2 + (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 - W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2)) * hw2_u2 -
        4 * W ((n : ℤ) + 1) ^ 2 * W ((n : ℤ) - 1) ^ 2 * hrel_n2
    have hM_dvd_lhs : (M : ℤ) ∣
        W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) := by
      rw [hdiff_id]
      exact dvd_add hM_sum_sq (dvd_mul_of_dvd_right hM_dvd_wn2 _)
    have hcast0 : ((W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hM_dvd_lhs
    push_cast at hcast0
    change (W 2 : ZMod M) ^ 2 * (((u 2 : ℤ) : ZMod M) ^ 2 - 4 * qZ ^ 3) = 0 at hcast0
    have hsub0 : ((u 2 : ℤ) : ZMod M) ^ 2 - 4 * qZ ^ 3 = 0 :=
      (hw2_unit.pow 2).mul_left_cancel (by rw [mul_zero]; exact hcast0)
    exact sub_eq_zero.mp hsub0
  -- Construct the unit `cZ` in `ZMod M` with `cZ^2 = qZ` and `(u 2 : ZMod M) = cZ^3 * 2`
  obtain ⟨u2q, hu2q⟩ := (h2_unit.mul hq_unit).exists_right_inv
  let cZ : ZMod M := ((u 2 : ℤ) : ZMod M) * u2q
  have hc_mul : 2 * qZ * cZ = ((u 2 : ℤ) : ZMod M) := by
    calc 2 * qZ * cZ = ((u 2 : ℤ) : ZMod M) * (2 * qZ * u2q) := by dsimp [cZ]; ring
      _ = ((u 2 : ℤ) : ZMod M) := by rw [hu2q, mul_one]
  have hc_sq : cZ ^ 2 = qZ := by
    have h4q : (2 * qZ) ^ 2 * cZ ^ 2 = (2 * qZ) ^ 2 * qZ := by
      calc (2 * qZ) ^ 2 * cZ ^ 2 = (2 * qZ * cZ) ^ 2 := by ring
        _ = ((u 2 : ℤ) : ZMod M) ^ 2 := by rw [hc_mul]
        _ = 4 * qZ ^ 3 := hu2_sq
        _ = (2 * qZ) ^ 2 * qZ := by ring
    exact ((h2_unit.mul hq_unit).pow 2).mul_left_cancel h4q
  have hc_unit : IsUnit cZ := by
    rcases hq_unit with ⟨qu, hqu⟩
    refine isUnit_iff_exists_inv.mpr ⟨cZ * (qu⁻¹ : (ZMod M)ˣ), ?_⟩
    calc cZ * (cZ * (qu⁻¹ : (ZMod M)ˣ)) = cZ ^ 2 * (qu⁻¹ : (ZMod M)ˣ) := by ring
      _ = (qu : ZMod M) * (qu⁻¹ : (ZMod M)ˣ) := by rw [hc_sq, hqu]
      _ = 1 := Units.mul_inv qu
  have hu2_val : ((u 2 : ℤ) : ZMod M) = cZ ^ 3 * 2 := by
    calc ((u 2 : ℤ) : ZMod M) = 2 * qZ * cZ := hc_mul.symm
      _ = 2 * cZ ^ 2 * cZ := by rw [hc_sq]
      _ = cZ ^ 3 * 2 := by ring
  -- Neighbor product mod `M`
  have hAB : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) *
      (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) = - qZ ^ (k ^ 2) := by
    intro k
    have h := neighbor_product_mod hw h1 hneg hM_dvd_wn2 hα_unit hβ_unit k
    have hneg_q : -αZ * βZ = qZ := by dsimp [qZ]; ring
    simpa only [αZ, βZ, hneg_q] using h
  -- Exact recurrences for `u` mod `M`
  have hu_step1 : ∀ m : ℕ, 1 ≤ m →
      ((u (m + 1) : ℤ) : ZMod M) * ((u (m - 1) : ℤ) : ZMod M) =
        - (cZ ^ 2) ^ (m ^ 2) + cZ ^ 2 * ((u m : ℤ) : ZMod M) ^ 2 := by
    intro m hm
    have h := ward_rel1 hw h1 ((m * n : ℕ) : ℤ) (n : ℤ)
    have h1' : ((m * n : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n : ℕ) : ℤ) := by push_cast; ring
    have h2' : ((m * n : ℕ) : ℤ) - (n : ℤ) = (((m - 1) * n : ℕ) : ℤ) := by
      have : (m - 1) * n + n = m * n := by
        cases m with
        | zero => omega
        | succ t => simp [Nat.add_mul]
      omega
    rw [h1', h2', hu_mul (m + 1), hu_mul (m - 1), hu_mul m] at h
    have hint : u (m + 1) * u (m - 1) =
        W (((m * n : ℕ) : ℤ) + 1) * W (((m * n : ℕ) : ℤ) - 1) -
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * u m ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hwn_ne)
      linear_combination h
    have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hint
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
    rw [hcast, hAB m, hc_sq]
    change - qZ ^ (m ^ 2) - αZ * βZ * ((u m : ℤ) : ZMod M) ^ 2 = _
    dsimp [qZ]
    ring
  have hu_step2 : ∀ m : ℕ, 2 ≤ m →
      ((u (m + 2) : ℤ) : ZMod M) * ((u (m - 2) : ℤ) : ZMod M) =
        ((u (m + 1) : ℤ) : ZMod M) * ((u (m - 1) : ℤ) : ZMod M) * ((u 2 : ℤ) : ZMod M) ^ 2 -
        ((u 3 : ℤ) : ZMod M) * ((u m : ℤ) : ZMod M) ^ 2 := by
    intro m hm
    have h := ward_rel3 hw ((m * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ) (n : ℤ)
    have h1' : ((m * n : ℕ) : ℤ) + ((2 * n : ℕ) : ℤ) = (((m + 2) * n : ℕ) : ℤ) := by
      push_cast; ring
    have h2' : ((m * n : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) = (((m - 2) * n : ℕ) : ℤ) := by
      have : (m - 2) * n + 2 * n = m * n := by
        have := Nat.sub_add_cancel hm
        calc (m - 2) * n + 2 * n = (m - 2 + 2) * n := by rw [Nat.add_mul]
          _ = m * n := by rw [this]
      omega
    have h3' : ((m * n : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n : ℕ) : ℤ) := by push_cast; ring
    have h4' : ((m * n : ℕ) : ℤ) - (n : ℤ) = (((m - 1) * n : ℕ) : ℤ) := by
      have : (m - 1) * n + n = m * n := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ m)
        calc (m - 1) * n + n = (m - 1 + 1) * n := by rw [Nat.add_mul, one_mul]
          _ = m * n := by rw [this]
      omega
    have h5' : ((2 * n : ℕ) : ℤ) + (n : ℤ) = (((3 * n : ℕ) : ℤ)) := by push_cast; ring
    have h6' : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by push_cast; ring
    rw [h1', h2', h3', h4', h5', h6', hu_mul (m + 2), hu_mul (m - 2), hu_mul (m + 1),
      hu_mul (m - 1), hu_mul 2, hu_mul 3, hu_mul m] at h
    have hint : u (m + 2) * u (m - 2) =
        u (m + 1) * u (m - 1) * u 2 ^ 2 - u 3 * u m ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hwn_ne)
      linear_combination h
    have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hint
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow] using hcast
  -- Master formula: `(u k : ZMod M) = cZ ^ (k^2 - 1) * k` for all `k ≥ 1`
  have hu_formula : ∀ k : ℕ, 1 ≤ k → ((u k : ℤ) : ZMod M) = cZ ^ (k ^ 2 - 1) * (k : ZMod M) :=
    u_zmod_formula (m := 2 * e) hp hp5 u cZ hc_unit h2_unit hu1 hu2_val hu_step1 hu_step2
  -- Helper: factorization of `|W (n * k)| = factorization |W n| + factorization |u k|`
  have hfac_split : ∀ k : ℕ, 0 < k →
      (W ((n * k : ℕ) : ℤ)).natAbs.factorization p =
        (W (n : ℤ)).natAbs.factorization p + (u k).natAbs.factorization p := by
    intro k hk
    have hmul_eq : W ((n * k : ℕ) : ℤ) = W (n : ℤ) * u k := by
      rw [Nat.mul_comm]; exact hu_mul k
    have hwnk_ne : W ((n * k : ℕ) : ℤ) ≠ 0 := hnz _ (by exact_mod_cast (Nat.mul_pos hn hk).ne')
    have huk_ne : (u k).natAbs ≠ 0 := by
      intro h0
      apply hwnk_ne
      rw [hmul_eq, Int.natAbs_eq_zero.mp h0, mul_zero]
    rw [hmul_eq, Int.natAbs_mul, Nat.factorization_mul hwn_abs_ne huk_ne, Finsupp.add_apply]
  -- Deduce both parts
  constructor
  · intro k hk hcop
    rw [hfac_split k hk]
    have hnd_k : ¬ p ∣ k := fun hd => by
      have := Nat.dvd_gcd dvd_rfl hd
      rw [hcop.gcd_eq_one] at this
      exact hp.ne_one (Nat.eq_one_of_dvd_one this)
    have hu_unit : IsUnit ((u k : ℤ) : ZMod M) := by
      rw [hu_formula k hk]
      exact (hc_unit.pow _).mul (isUnit_natCast_zmod_pow (m := 2 * e) k hp hnd_k)
    have hnd_uk : ¬ p ∣ (u k).natAbs := by
      intro hd
      have hdZ : (p : ℤ) ∣ u k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have hM_div : p ∣ M := dvd_pow_self p (by omega : 2 * e ≠ 0)
      have hf : ZMod.castHom hM_div (ZMod p) ((u k : ℤ) : ZMod M) = 0 := by
        rw [map_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdZ
      have hu_p : IsUnit (ZMod.castHom hM_div (ZMod p) ((u k : ℤ) : ZMod M)) :=
        hu_unit.map (ZMod.castHom hM_div (ZMod p))
      rw [hf] at hu_p
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      exact not_isUnit_zero hu_p
    rw [Nat.factorization_eq_zero_of_not_dvd hnd_uk, add_zero]
  · rw [hfac_split p hp.pos]
    have hup : ((u p : ℤ) : ZMod M) = cZ ^ (p ^ 2 - 1) * (p : ZMod M) := hu_formula p hp.pos
    have hp2_dvd_M : p ^ 2 ∣ M := Nat.pow_dvd_pow p (by omega : 2 ≤ 2 * e)
    have hup_p2 : ((u p : ℤ) : ZMod (p ^ 2)) =
        (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2)) (cZ ^ (p ^ 2 - 1))) * (p : ZMod (p ^ 2)) := by
      have h := congrArg (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2))) hup
      simpa [map_mul, map_intCast, map_natCast] using h
    have hp_dvd_up : p ∣ (u p).natAbs := by
      have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : 2 * e ≠ 0)
      have h := congrArg (ZMod.castHom hp_dvd_M (ZMod p)) hup
      simp only [map_mul, map_intCast, map_natCast, ZMod.natCast_self, mul_zero] at h
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    have hp2_ndvd_up : ¬ p ^ 2 ∣ (u p).natAbs := by
      intro hd
      have hdZ : ((p ^ 2 : ℕ) : ℤ) ∣ u p := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have h0 : ((u p : ℤ) : ZMod (p ^ 2)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdZ
      rw [h0] at hup_p2
      have hcu : IsUnit (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2)) (cZ ^ (p ^ 2 - 1))) :=
        (hc_unit.pow _).map (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2)))
      have hp0 : (p : ZMod (p ^ 2)) = 0 :=
        hcu.mul_left_cancel (by rw [mul_zero]; exact hup_p2.symm)
      have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
      nlinarith [hp.two_le]
    have hup_ne : (u p).natAbs ≠ 0 := by
      intro h0
      apply hp2_ndvd_up
      rw [h0]; exact dvd_zero _
    have hge1 : 1 ≤ (u p).natAbs.factorization p := by
      have := Nat.Prime.factorization_pos_of_dvd hp hup_ne hp_dvd_up
      omega
    have hlt2 : (u p).natAbs.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hp2_ndvd_up (dvd_trans (Nat.pow_dvd_pow p hge2) (Nat.ordProj_dvd _ p))
    have hfac1 : (u p).natAbs.factorization p = 1 := by omega
    rw [hfac1]

end OMA.EDSR1H1

open EllipticDivisibilitySequence in
private theorem goodPrimeRanks
    (W : ℤ → ℤ) (hW : IsNonsingularEDS W) (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∃ S : Finset ℕ, ∀ p ∉ S, p.Prime → (∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) →
    ∃ r : ℕ, 0 < r ∧ (∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n)) ∧
      ∀ k : ℕ, 0 < k → (W (↑(r*k):ℤ)).natAbs.factorization p =
        (W (r:ℤ)).natAbs.factorization p + k.factorization p := by
  classical
  refine ⟨({2, 3} : Finset ℕ) ∪ (W 2).natAbs.primeFactors ∪ (W 3).natAbs.primeFactors, ?_⟩
  intro p hp hprime hex
  have hnot2 : p ≠ 2 := fun h => hp (by simp [h])
  have hnot3 : p ≠ 3 := fun h => hp (by simp [h])
  have hp5 : 5 ≤ p := by
    have h2 := hprime.two_le
    by_contra hlt
    interval_cases p
    · exact hnot2 rfl
    · exact hnot3 rfl
    · exact absurd hprime (by decide)
  have hw2_ne : (W 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 2 (by decide))
  have hw3_ne : (W 3).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 3 (by decide))
  have hnd2 : ¬ p ∣ (W 2).natAbs := fun hd =>
    hp (Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hd, hw2_ne⟩)))
  have hnd3 : ¬ p ∣ (W 3).natAbs := fun hd =>
    hp (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hd, hw3_ne⟩))
  obtain ⟨r, hr2, hrank⟩ := OMA.EDSR1H1.ward_rank_local hW.1 hW.2.1 hprime hnd3 hex
  have hr_pos : 0 < r := by omega
  refine ⟨r, hr_pos, hrank, ?_⟩
  have hpowLift : ∀ t : ℕ,
      (W ((r * p ^ t : ℕ) : ℤ)).natAbs.factorization p =
        (W (r : ℤ)).natAbs.factorization p + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 0 < r * p ^ t := Nat.mul_pos hr_pos (pow_pos hprime.pos t)
      have hdiv : p ∣ (W ((r * p ^ t : ℕ) : ℤ)).natAbs := (hrank _ hpos).mpr (dvd_mul_right r _)
      have hstep := (OMA.EDSR1H1.valuation_lift_core hW hnz hprime hp5 hnd2 hnd3 hpos hdiv).2
      rw [pow_succ, ← Nat.mul_assoc, hstep, ih, Nat.add_assoc]
  intro k hk
  let t := k.factorization p
  let c := ordCompl[p] k
  have hdecomp : p ^ t * c = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hpos : 0 < r * p ^ t := Nat.mul_pos hr_pos (pow_pos hprime.pos t)
  have hdiv : p ∣ (W ((r * p ^ t : ℕ) : ℤ)).natAbs := (hrank _ hpos).mpr (dvd_mul_right r _)
  have hcop : p.Coprime c := Nat.coprime_ordCompl hprime hk.ne'
  have hc_pos : 0 < c := Nat.ordCompl_pos p hk.ne'
  have hunit := (OMA.EDSR1H1.valuation_lift_core hW hnz hprime hp5 hnd2 hnd3 hpos hdiv).1 c hc_pos hcop
  have hidx : r * p ^ t * c = r * k := by rw [Nat.mul_assoc, hdecomp]
  rw [hidx] at hunit
  exact hunit.trans (hpowLift t)

-- The fixed-prime estimate is adapted from @KevinBigham's proof of
-- EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2.

namespace SilvermanEDSR1H2R1H2

open EllipticDivisibilitySequence Filter Real

/- ### Part 1: Coordinates of `n • P` in terms of `W` -/

private lemma W_zero_and_neg {W : ℤ → ℤ} (hw : IsNonsingularEDS W) :
    W 0 = 0 ∧ ∀ m : ℤ, W (-m) = -W m := by
  obtain ⟨_, _, E, x, y, _, _, hψ⟩ := hw
  constructor
  · have h0 : (W 0 : ℚ) = 0 := by
      rw [hψ 0, WeierstrassCurve.ψ_zero]
      simp [Polynomial.evalEval]
    exact_mod_cast h0
  · intro m
    have hm : (W (-m) : ℚ) = -(W m : ℚ) := by
      rw [hψ (-m), hψ m, WeierstrassCurve.ψ_neg]
      simp [Polynomial.evalEval]
    exact_mod_cast hm

private lemma ward_rel {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have rel := hw.1 a b 1
  simp only [IsEllipticNet.rel, add_zero, h1, mul_one] at rel
  linear_combination rel

private lemma evalEval_ψ_two (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 2).evalEval x y = 2 * y + E.a₁ * x + E.a₃ := by
  rw [WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂]
  simp [Polynomial.evalEval, WeierstrassCurve.Affine.polynomialY]
  ring

private lemma evalEval_ψ_three (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 3).evalEval x y =
      3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
  rw [WeierstrassCurve.ψ_three, Polynomial.evalEval_C, WeierstrassCurve.Ψ₃]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat]

private lemma evalEval_ψ_four (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 4).evalEval x y =
      (2 * y + E.a₁ * x + E.a₃) *
        (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
          10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) := by
  rw [WeierstrassCurve.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂]
  simp [Polynomial.evalEval, WeierstrassCurve.Affine.polynomialY,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

private lemma nsmul_coords {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (h0 : W 0 = 0) (hneg : ∀ m : ℤ, W (-m) = -W m)
    (hW : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hΔ : E.Δ ≠ 0) (hEq : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) :
    let hns : E.toAffine.Nonsingular x y :=
      (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    let P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y hns
    ∀ n : ℕ, 1 ≤ n →
      ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
        n • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
        xn = x - ((W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ)) / (W (n : ℤ) : ℚ) ^ 2 ∧
        2 * yn + E.a₁ * xn + E.a₃ =
          ((W ((n : ℤ) + 2) : ℚ) * (W ((n : ℤ) - 1) : ℚ) ^ 2 -
            (W ((n : ℤ) - 2) : ℚ) * (W ((n : ℤ) + 1) : ℚ) ^ 2) /
          ((W 2 : ℚ) * (W (n : ℤ) : ℚ) ^ 3) := by
  intro hns P
  have hWq : ∀ i : ℤ, i ≠ 0 → (W i : ℚ) ≠ 0 := fun i hi => Int.cast_ne_zero.mpr (hW i hi)
  have hW2 : (W 2 : ℚ) = 2 * y + E.a₁ * x + E.a₃ := by
    rw [hψ 2, evalEval_ψ_two]
  have hW3 : (W 3 : ℚ) = 3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
    rw [hψ 3, evalEval_ψ_three]
  have hW4 : (W 4 : ℚ) = (2 * y + E.a₁ * x + E.a₃) *
      (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
        10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) := by
    rw [hψ 4, evalEval_ψ_four]
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  have hW2_ne : (W 2 : ℚ) ≠ 0 := hWq 2 (by decide)
  have hy_ne_neg : y ≠ E.toAffine.negY x y := by
    intro h
    rw [WeierstrassCurve.Affine.negY] at h
    apply hW2_ne
    rw [hW2]
    linarith
  have hbase1 : ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
      (1 : ℕ) • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
      xn = x - ((W ((1 : ℤ) + 1) : ℚ) * (W ((1 : ℤ) - 1) : ℚ)) / (W (1 : ℤ) : ℚ) ^ 2 ∧
      2 * yn + E.a₁ * xn + E.a₃ =
        ((W ((1 : ℤ) + 2) : ℚ) * (W ((1 : ℤ) - 1) : ℚ) ^ 2 -
          (W ((1 : ℤ) - 2) : ℚ) * (W ((1 : ℤ) + 1) : ℚ) ^ 2) /
        ((W 2 : ℚ) * (W (1 : ℤ) : ℚ) ^ 3) := by
    refine ⟨x, y, hns, one_smul ℕ P, ?_, ?_⟩
    · norm_num [h0, h1]
    · have hm1 : W (-1) = -1 := by rw [hneg 1, h1]
      norm_num [h0, h1, hm1]
      field_simp [hW2_ne]
      linarith [hW2]
  have hbase2 : ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
      (2 : ℕ) • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
      xn = x - ((W ((2 : ℤ) + 1) : ℚ) * (W ((2 : ℤ) - 1) : ℚ)) / (W (2 : ℤ) : ℚ) ^ 2 ∧
      2 * yn + E.a₁ * xn + E.a₃ =
        ((W ((2 : ℤ) + 2) : ℚ) * (W ((2 : ℤ) - 1) : ℚ) ^ 2 -
          (W ((2 : ℤ) - 2) : ℚ) * (W ((2 : ℤ) + 1) : ℚ) ^ 2) /
        ((W 2 : ℚ) * (W (2 : ℤ) : ℚ) ^ 3) := by
    have h2P : (2 : ℕ) • P = P + P := two_nsmul P
    rw [h2P, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · have hL : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (W 2 : ℚ) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hW2]
        congr 1; ring
      simp only [WeierstrassCurve.Affine.addX, hL]
      norm_num [h1]
      field_simp [hW2_ne]
      rw [hW3, hW2]
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination
        -(E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * hEq'
    · have hL : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (W 2 : ℚ) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hW2]
        congr 1; ring
      have hx2 : E.toAffine.addX x x (E.toAffine.slope x x y y) - x = -(W 3 : ℚ) / (W 2 : ℚ) ^ 2 := by
        simp only [WeierstrassCurve.Affine.addX, hL]
        field_simp [hW2_ne]
        rw [hW3, hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * hEq'
      have hline2 :
          2 * E.toAffine.addY x x y (E.toAffine.slope x x y y) +
            E.a₁ * E.toAffine.addX x x (E.toAffine.slope x x y y) + E.a₃ =
          -(2 * E.toAffine.slope x x y y + E.a₁) *
            (E.toAffine.addX x x (E.toAffine.slope x x y y) - x) - (W 2 : ℚ) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hW2]
        ring
      rw [hline2, hx2, hL]
      norm_num [h0, h1]
      field_simp [hW2_ne]
      have h2A : 2 * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) + E.a₁ * (W 2 : ℚ) =
          6 * x ^ 2 + E.b₂ * x + E.b₄ := by
        rw [hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        ring
      have hW2sq : (W 2 : ℚ) ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
        rw [hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        linear_combination 4 * hEq'
      have hb_rel : E.b₂ * E.b₆ - E.b₄ ^ 2 = 4 * E.b₈ := by
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      have hpre4 : (6 * x ^ 2 + E.b₂ * x + E.b₄) * (W 3 : ℚ) - (W 2 : ℚ) ^ 4 =
          2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
            10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2) := by
        rw [hW3, show (W 2 : ℚ) ^ 4 = ((W 2 : ℚ) ^ 2) ^ 2 by ring, hW2sq]
        linear_combination x ^ 2 * hb_rel
      rw [hW4, ← hW2, ← hpre4]
      linear_combination (W 2 : ℚ) * (W 3 : ℚ) * h2A
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact hbase1
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · exact hbase2
    -- Now n ≥ 3, write n = k + 1 with k ≥ 2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk2 : 2 ≤ k := by omega
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ := ih k (by omega) (by omega)
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ := ih (k - 1) (by omega) (by omega)
    have hWk_ne : (W (k : ℤ) : ℚ) ≠ 0 := hWq k (by omega)
    have hWkp1_ne : (W ((k : ℤ) + 1) : ℚ) ≠ 0 := hWq ((k : ℤ) + 1) (by omega)
    have hWkm1_ne : (W ((k : ℤ) - 1) : ℚ) ≠ 0 := hWq ((k : ℤ) - 1) (by omega)
    have hxk_ne : xk ≠ x := by
      rw [hxk]
      intro h
      have hzero : ((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 = 0 := by
        linarith
      have := div_eq_zero_iff.mp hzero
      rcases this with hnum | hden
      · rcases mul_eq_zero.mp hnum with h1' | h2'
        · exact hWkp1_ne h1'
        · exact hWkm1_ne h2'
      · exact pow_ne_zero 2 hWk_ne hden
    have hPkp1 : (k + 1) • P = k • P + P := add_nsmul P k 1
    rw [hPkp1, hPk, WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · -- Compute x_{k+1} via x(Q + P) - x(Q - P) = -W(2)*(2y_k + a1 x_k + a3)/(x_k - x)^2
      clear hbase1 hbase2 ih
      have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
        have hksub : (k - 1) + 1 = k := by omega
        calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
          _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
          _ = (k - 1) • P := by abel
      rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
      have hxkm1_add : E.toAffine.addX xk x (E.toAffine.slope xk x yk (E.toAffine.negY x y)) = xkm1 := by
        exact (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
      let Lp := E.toAffine.slope xk x yk y
      let Lm := E.toAffine.slope xk x yk (E.toAffine.negY x y)
      have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hLm : Lm = (yk - E.toAffine.negY x y) / (xk - x) :=
        WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hdiff : E.toAffine.addX xk x Lp - xkm1 =
          -(W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add]
        change E.toAffine.addX xk x Lp - E.toAffine.addX xk x Lm = _
        simp only [WeierstrassCurve.Affine.addX, hLp, hLm, WeierstrassCurve.Affine.negY, hW2]
        have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
        field_simp [hsub_ne]
        ring
      have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hxkm1' : xkm1 = x - ((W (k : ℤ) : ℚ) * (W ((k : ℤ) - 2) : ℚ)) / (W ((k : ℤ) - 1) : ℚ) ^ 2 := by
        rw [hxkm1, hcast_km1]
        have h1' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have h2' : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        rw [h1', h2']
      have hcast_kp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast_kp1]
      have h1' : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have h2' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [h1', h2']
      have hsub_eq : xk - x = -((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 := by
        rw [hxk]; ring
      have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
      have hgoal : E.toAffine.addX xk x Lp = xkm1 - (W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
        rw [neg_mul, neg_div] at hdiff
        linarith [hdiff]
      change E.toAffine.addX xk x Lp = _
      rw [hgoal, hxkm1', hyk, hsub_eq]
      field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
      ring
    · -- Compute 2 y_{k+1} + a1 x_{k+1} + a3 using the chord line and two Ward relations
      clear hbase1 hbase2 ih
      let Lp := E.toAffine.slope xk x yk y
      let xkp1 := E.toAffine.addX xk x Lp
      have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
        have hksub : (k - 1) + 1 = k := by omega
        calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
          _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
          _ = (k - 1) • P := by abel
      rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
      have hxkm1_add : E.toAffine.addX xk x (E.toAffine.slope xk x yk (E.toAffine.negY x y)) = xkm1 :=
        (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
      have hLm : E.toAffine.slope xk x yk (E.toAffine.negY x y) =
          (yk - E.toAffine.negY x y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
      have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hxkm1' : xkm1 = x - ((W (k : ℤ) : ℚ) * (W ((k : ℤ) - 2) : ℚ)) / (W ((k : ℤ) - 1) : ℚ) ^ 2 := by
        rw [hxkm1, hcast_km1]
        have h1' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have h2' : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        rw [h1', h2']
      have hxkp1 : xkp1 = x - ((W ((k : ℤ) + 2) : ℚ) * (W (k : ℤ) : ℚ)) / (W ((k : ℤ) + 1) : ℚ) ^ 2 := by
        have hdiff : xkp1 - xkm1 = -(W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
          dsimp only [xkp1]
          rw [← hxkm1_add, hLm, hLp]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hW2]
          field_simp [hsub_ne]
          ring
        have hsub_eq : xk - x = -((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 := by
          rw [hxk]; ring
        have hgoal : xkp1 = xkm1 - (W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
          rw [neg_mul, neg_div] at hdiff
          linarith [hdiff]
        rw [hgoal, hxkm1', hyk, hsub_eq]
        field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
        ring
      have hcast_kp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast_kp1]
      have h3' : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
      have h4' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have h5' : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
      have h6' : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [h3', h4', h5', h6']
      have hline : 2 * E.toAffine.addY xk x yk Lp + E.a₁ * xkp1 + E.a₃ =
          -((2 * yk + E.a₁ * xk + E.a₃ - (W 2 : ℚ)) / (xk - x) * (xkp1 - x) + (W 2 : ℚ)) := by
        dsimp only [xkp1]
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hLp, hW2]
        field_simp [hsub_ne]
        ring
      rw [hline, hyk]
      have hsubk : xk - x = -((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 := by
        rw [hxk]; ring
      have hsubkp1 : xkp1 - x = -((W ((k : ℤ) + 2) : ℚ) * (W (k : ℤ) : ℚ)) / (W ((k : ℤ) + 1) : ℚ) ^ 2 := by
        rw [hxkp1]; ring
      rw [hsubk, hsubkp1]
      have hR1 : (W ((k : ℤ) + 2) : ℚ) * (W ((k : ℤ) - 2) : ℚ) =
          (W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ) * (W 2 : ℚ) ^ 2 -
            (W 3 : ℚ) * (W (k : ℤ) : ℚ) ^ 2 := by
        have r := ward_rel hw h1 (k : ℤ) 2
        norm_num [h1] at r
        exact_mod_cast r
      have hR2 : (W ((k : ℤ) + 3) : ℚ) * (W ((k : ℤ) - 1) : ℚ) =
          (W ((k : ℤ) + 2) : ℚ) * (W (k : ℤ) : ℚ) * (W 2 : ℚ) ^ 2 -
            (W 3 : ℚ) * (W ((k : ℤ) + 1) : ℚ) ^ 2 := by
        have r := ward_rel hw h1 ((k : ℤ) + 1) 2
        have ha1 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
        have ha2 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        have ha3 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have ha4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [ha1, ha2, ha3, ha4] at r
        norm_num [h1] at r
        exact_mod_cast r
      field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
      linear_combination
        (W ((k : ℤ) + 1) : ℚ) ^ 2 * hR1 - (W (k : ℤ) : ℚ) ^ 2 * hR2

/- ### Part 2: `p`-adic valuation helper predicate `ValGe` -/

private def ValGe (p : ℕ) (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat p q

private lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 := Or.inl rfl

private lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (h : k₁ ≤ k₂) (hq : ValGe p k₂ q) :
    ValGe p k₁ q :=
  hq.imp_right (le_trans h)

private lemma valGe_neg {p : ℕ} {k : ℤ} {q : ℚ} (hq : ValGe p k q) : ValGe p k (-q) := by
  rcases hq with rfl | hq
  · exact Or.inl neg_zero
  · right; rwa [padicValRat.neg]

private lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr : ValGe p k r) : ValGe p k (q + r) := by
  by_cases hqr : q + r = 0
  · exact Or.inl hqr
  rcases hq with rfl | hq
  · simpa using hr
  rcases hr with rfl | hr
  · rw [add_zero]; exact Or.inr hq
  right
  exact (le_min hq hr).trans (padicValRat.min_le_padicValRat_add hqr)

private lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr : ValGe p k r) : ValGe p k (q - r) := by
  rw [sub_eq_add_neg]
  exact valGe_add hq (valGe_neg hr)

private lemma valGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {q r : ℚ}
    (hq : ValGe p k₁ q) (hr : ValGe p k₂ r) : ValGe p (k₁ + k₂) (q * r) := by
  rcases hq with rfl | hq
  · simp [ValGe]
  rcases hr with rfl | hr
  · simp [ValGe]
  by_cases hq0 : q = 0
  · simp [ValGe, hq0]
  by_cases hr0 : r = 0
  · simp [ValGe, hr0]
  right
  rw [padicValRat.mul hq0 hr0]
  omega

private lemma valGe_pow {p : ℕ} [Fact p.Prime] {k : ℤ} {q : ℚ} (m : ℕ) (hq : ValGe p k q) :
    ValGe p ((m : ℤ) * k) (q ^ m) := by
  induction m with
  | zero =>
    right; simp [padicValRat.one]
  | succ m ih =>
    rw [pow_succ]
    have hm : ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k := by push_cast; ring
    rw [hm]
    exact valGe_mul ih hq

private lemma valGe_of_nat (p : ℕ) [Fact p.Prime] (n : ℕ) : ValGe p 0 (n : ℚ) := by
  right; rw [padicValRat.of_nat]; exact Nat.cast_nonneg _

private lemma val_add_eq_of_valGe_gt {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : q ≠ 0) (hr : ValGe p (padicValRat p q + 1) r) :
    q + r ≠ 0 ∧ padicValRat p (q + r) = padicValRat p q := by
  rcases hr with rfl | hr
  · simp [hq]
  by_cases hr0 : r = 0
  · simp [hr0, hq]
  have hqr : q + r ≠ 0 := by
    intro h
    have hqeq : q = -r := eq_neg_of_add_eq_zero_left h
    have hv : padicValRat p q = padicValRat p r := by rw [hqeq, padicValRat.neg]
    omega
  refine ⟨hqr, le_antisymm ?_ ?_⟩
  · have hq_eq : q = (q + r) + (-r) := by ring
    have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := q + r) (r := -r)
      (by rwa [← hq_eq])
    rw [← hq_eq, padicValRat.neg] at hmin
    omega
  · have hmin := padicValRat.min_le_padicValRat_add (p := p) hqr
    omega

private lemma val_one_sub_of_valGe_pos {p : ℕ} [Fact p.Prime] {r : ℚ} (hr : ValGe p 1 r) :
    1 - r ≠ 0 ∧ padicValRat p (1 - r) = 0 := by
  rw [sub_eq_add_neg]
  have h := val_add_eq_of_valGe_gt (p := p) (q := (1 : ℚ)) (r := -r) one_ne_zero
    (by rw [padicValRat.one]; simpa using valGe_neg hr)
  simpa [padicValRat.one] using h

private lemma val_one_add_of_valGe_pos {p : ℕ} [Fact p.Prime] {r : ℚ} (hr : ValGe p 1 r) :
    1 + r ≠ 0 ∧ padicValRat p (1 + r) = 0 := by
  have h := val_add_eq_of_valGe_gt (p := p) (q := (1 : ℚ)) (r := r) one_ne_zero
    (by rw [padicValRat.one]; simpa using hr)
  simpa [padicValRat.one] using h

private lemma valGe_div_of_val_zero {p : ℕ} [Fact p.Prime] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr0 : r ≠ 0) (hr : padicValRat p r = 0) :
    ValGe p k (q / r) := by
  rcases hq with rfl | hq
  · simp [ValGe]
  by_cases hq0 : q = 0
  · simp [ValGe, hq0]
  right
  rw [padicValRat.div hq0 hr0, hr, sub_zero]
  exact hq

/- ### Part 3: Scaling `E` to a `p`-integral model `E'` with `v_p(a'_i) ≥ 1` -/

private def scaleCurve (E : WeierstrassCurve ℚ) (u : ℚ) : WeierstrassCurve ℚ :=
  ⟨u * E.a₁, u ^ 2 * E.a₂, u ^ 3 * E.a₃, u ^ 4 * E.a₄, u ^ 6 * E.a₆⟩

private lemma scaleCurve_equation (E : WeierstrassCurve ℚ) (u : ℚ) (hu : u ≠ 0) (x y : ℚ) :
    (scaleCurve E u).toAffine.Equation (u ^ 2 * x) (u ^ 3 * y) ↔ E.toAffine.Equation x y := by
  simp only [WeierstrassCurve.Affine.equation_iff, scaleCurve]
  constructor
  · intro h
    have h6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    apply mul_left_cancel₀ h6
    linear_combination h
  · intro h
    linear_combination u ^ 6 * h

private lemma scaleCurve_Δ (E : WeierstrassCurve ℚ) (u : ℚ) :
    (scaleCurve E u).Δ = u ^ 12 * E.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, scaleCurve]
  ring

private noncomputable def scalePointHom (E : WeierstrassCurve ℚ) (u : ℚ) (hu : u ≠ 0)
    (hΔ : E.Δ ≠ 0) : E.toAffine.Point →+ (scaleCurve E u).toAffine.Point := by
  have hΔ' : (scaleCurve E u).Δ ≠ 0 := by
    rw [scaleCurve_Δ]; exact mul_ne_zero (pow_ne_zero 12 hu) hΔ
  have hns_map : ∀ {x y : ℚ}, E.toAffine.Nonsingular x y →
      (scaleCurve E u).toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
    intro x y h
    exact ((scaleCurve E u).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
      ((scaleCurve_equation E u hu x y).mpr h.1)
  refine
    { toFun := fun P => match P with
        | 0 => 0
        | WeierstrassCurve.Affine.Point.some x y h =>
            WeierstrassCurve.Affine.Point.some (u ^ 2 * x) (u ^ 3 * y) (hns_map h)
      map_zero' := rfl
      map_add' := ?_ }
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
  · rfl
  · rfl
  · rfl
  · have hnegY : (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) =
        u ^ 3 * E.toAffine.negY x₂ y₂ := by
      simp only [WeierstrassCurve.Affine.negY, scaleCurve]; ring
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · have h1' : u ^ 2 * x₁ = u ^ 2 * x₂ := by rw [hxy.1]
      have h2' : u ^ 3 * y₁ = (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        rw [hnegY, hxy.2]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        WeierstrassCurve.Affine.Point.add_of_Y_eq h1' h2']
    · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
          u ^ 3 * y₁ = (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        rintro ⟨hx', hy'⟩
        rw [hnegY] at hy'
        exact hxy ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) hx',
          mul_left_cancel₀ (pow_ne_zero 3 hu) hy'⟩
      rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hxy']
      have hslope : (scaleCurve E u).toAffine.slope (u ^ 2 * x₁) (u ^ 2 * x₂)
          (u ^ 3 * y₁) (u ^ 3 * y₂) = u * E.toAffine.slope x₁ x₂ y₁ y₂ := by
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
          have hx' : u ^ 2 * x₁ = u ^ 2 * x₂ := by rw [hx]
          have hy' : u ^ 3 * y₁ ≠ (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
            rw [hnegY]; exact fun h => hy (mul_left_cancel₀ (pow_ne_zero 3 hu) h)
          rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy,
            WeierstrassCurve.Affine.slope_of_Y_ne hx' hy']
          simp only [WeierstrassCurve.Affine.negY, scaleCurve]
          field_simp [hu]
        · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ :=
            fun h => hx (mul_left_cancel₀ (pow_ne_zero 2 hu) h)
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx']
          field_simp [hu]
      dsimp only
      congr 1
      · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hslope]
        simp only [scaleCurve]; ring
      · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hslope]
        simp only [scaleCurve]; ring

/- ### Part 4: Formal-group filtration on a `p`-integral curve with `v_p(a_i) ≥ 1` -/

private structure PIntegralCurve (E : WeierstrassCurve ℚ) (p : ℕ) : Prop where
  a1 : ValGe p 1 E.a₁
  a2 : ValGe p 1 E.a₂
  a3 : ValGe p 1 E.a₃
  a4 : ValGe p 1 E.a₄
  a6 : ValGe p 1 E.a₆

private lemma val_x_y_of_neg {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {x y : ℚ} (hEq : E.toAffine.Equation x y)
    (hx0 : x ≠ 0) (hxneg : padicValRat p x < 0) :
    y ≠ 0 ∧ ∃ r : ℕ, 1 ≤ r ∧
      padicValRat p x = -2 * (r : ℤ) ∧ padicValRat p y = -3 * (r : ℤ) := by
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  set u := padicValRat p x
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hvx3 : padicValRat p (x ^ 3) = 3 * u := by rw [padicValRat.pow x]; ring
  have hrhs_tail : ValGe p (3 * u + 1) (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) := by
    have h1 : ValGe p (3 * u + 1) (E.a₂ * x ^ 2) := by
      have := valGe_mul hE.a2 (valGe_pow 2 (Or.inr (le_refl u) : ValGe p u x))
      exact valGe_mono (by omega) this
    have h2 : ValGe p (3 * u + 1) (E.a₄ * x) := by
      have := valGe_mul hE.a4 (Or.inr (le_refl u) : ValGe p u x)
      exact valGe_mono (by omega) this
    have h3 : ValGe p (3 * u + 1) E.a₆ := valGe_mono (by omega) hE.a6
    exact valGe_add (valGe_add h1 h2) h3
  have hrhs_val : x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) ≠ 0 ∧
      padicValRat p (x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) = 3 * u := by
    have := val_add_eq_of_valGe_gt hx3 (by rwa [hvx3])
    rwa [hvx3] at this
  have hlhs_eq : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) := by
    linarith [hEq']
  have hy0 : y ≠ 0 := by
    intro hy
    rw [hy] at hlhs_eq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hlhs_eq
    exact hrhs_val.1 hlhs_eq.symm
  set v := padicValRat p y
  have h2v_eq : 2 * v = 3 * u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- 2v < 3u implies v < u < 0, so LHS has valuation 2v ≠ 3u
      have hvy2 : padicValRat p (y ^ 2) = 2 * v := by rw [padicValRat.pow y]; ring
      have htail : ValGe p (2 * v + 1) (E.a₁ * x * y + E.a₃ * y) := by
        have h1 : ValGe p (2 * v + 1) (E.a₁ * x * y) := by
          have := valGe_mul (valGe_mul hE.a1 (Or.inr (le_refl u) : ValGe p u x))
            (Or.inr (le_refl v) : ValGe p v y)
          exact valGe_mono (by omega) this
        have h2 : ValGe p (2 * v + 1) (E.a₃ * y) := by
          have := valGe_mul hE.a3 (Or.inr (le_refl v) : ValGe p v y)
          exact valGe_mono (by omega) this
        exact valGe_add h1 h2
      have hlhs_val := val_add_eq_of_valGe_gt (pow_ne_zero 2 hy0) (by rwa [hvy2])
      have heq_add : y ^ 2 + (E.a₁ * x * y + E.a₃ * y) = x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) := by
        linarith [hlhs_eq]
      rw [heq_add, hrhs_val.2, hvy2] at hlhs_val
      omega
    · -- 2v > 3u implies every term of LHS has valuation ≥ 3u + 1
      have h1 : ValGe p (3 * u + 1) (y ^ 2) := by
        right; rw [padicValRat.pow y]; omega
      have h2 : ValGe p (3 * u + 1) (E.a₁ * x * y) := by
        have := valGe_mul (valGe_mul hE.a1 (Or.inr (le_refl u) : ValGe p u x))
          (Or.inr (le_refl v) : ValGe p v y)
        exact valGe_mono (by omega) this
      have h3 : ValGe p (3 * u + 1) (E.a₃ * y) := by
        have := valGe_mul hE.a3 (Or.inr (le_refl v) : ValGe p v y)
        exact valGe_mono (by omega) this
      have hlhs_ge := valGe_add (valGe_add h1 h2) h3
      rw [hlhs_eq] at hlhs_ge
      rcases hlhs_ge with hzero | hge
      · exact hrhs_val.1 hzero
      · rw [hrhs_val.2] at hge; omega
  have hr_pos : 0 < (-u) / 2 := by omega
  refine ⟨hy0, ((-u) / 2).toNat, by omega, by omega, by omega⟩

private def InFilt (E : WeierstrassCurve ℚ) (p r : ℕ) (Q : E.toAffine.Point) : Prop :=
  Q = 0 ∨ ∃ x y h, Q = WeierstrassCurve.Affine.Point.some x y h ∧
    x ≠ 0 ∧ padicValRat p x ≤ -2 * (r : ℤ)

private def param {E : WeierstrassCurve ℚ} : E.toAffine.Point → ℚ
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some x y _ => -x / y

private lemma inFilt_mono {E : WeierstrassCurve ℚ} {p r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {Q : E.toAffine.Point} (hQ : InFilt E p r₂ Q) : InFilt E p r₁ Q := by
  rcases hQ with rfl | ⟨x, y, hns, rfl, hx0, hval⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, y, hns, rfl, hx0, by omega⟩

private lemma param_val_of_inFilt {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r)
    {x y : ℚ} (hns : E.toAffine.Nonsingular x y)
    (hx0 : x ≠ 0) (hxval : padicValRat p x ≤ -2 * (r : ℤ)) :
    y ≠ 0 ∧ (-x / y) ≠ 0 ∧ (-1 / y) ≠ 0 ∧
      (r : ℤ) ≤ padicValRat p (-x / y) ∧
      padicValRat p x = -2 * padicValRat p (-x / y) ∧
      padicValRat p y = -3 * padicValRat p (-x / y) ∧
      padicValRat p (-1 / y) = 3 * padicValRat p (-x / y) := by
  obtain ⟨hy0, s, hs1, hxs, hys⟩ := val_x_y_of_neg hE hns.1 hx0 (by omega)
  have ht0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hw0 : -1 / y ≠ 0 := div_ne_zero (by norm_num) hy0
  have hvt : padicValRat p (-x / y) = (s : ℤ) := by
    rw [padicValRat.div (neg_ne_zero.mpr hx0) hy0, padicValRat.neg, hxs, hys]; ring
  have hvw : padicValRat p (-1 / y) = 3 * (s : ℤ) := by
    rw [padicValRat.div (by norm_num) hy0, padicValRat.neg, padicValRat.one, hys]; ring
  refine ⟨hy0, ht0, hw0, by omega, by omega, by omega, by omega⟩

private lemma tw_curve_eq {E : WeierstrassCurve ℚ} {x y : ℚ}
    (hEq : E.toAffine.Equation x y) (hy0 : y ≠ 0) :
    let t := -x / y
    let w := -1 / y
    w = t ^ 3 + E.a₁ * t * w + E.a₂ * t ^ 2 * w + E.a₃ * w ^ 2 +
      E.a₄ * t * w ^ 2 + E.a₆ * w ^ 3 := by
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  dsimp only
  field_simp [hy0]
  linear_combination -hEq'

private lemma neg_inFilt_and_param {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r) {Q : E.toAffine.Point}
    (hQ : InFilt E p r Q) :
    InFilt E p r (-Q) ∧ ValGe p (2 * (r : ℤ) + 1) (param (-Q) + param Q) := by
  rcases hQ with rfl | ⟨x, y, hns, rfl, hx0, hxval⟩
  · exact ⟨Or.inl WeierstrassCurve.Affine.Point.neg_zero, by simp [param, ValGe]⟩
  obtain ⟨hy0, ht0, hw0, hvt_ge, _, _, hvw⟩ := param_val_of_inFilt hE hr hns hx0 hxval
  set t := -x / y
  set w := -1 / y
  have hvt : ValGe p (r : ℤ) t := Or.inr hvt_ge
  have hvw' : ValGe p (3 * (r : ℤ)) w := Or.inr (by omega)
  set U := 1 - E.a₁ * t - E.a₃ * w
  have hU_tail : ValGe p (1 + (r : ℤ)) (E.a₁ * t + E.a₃ * w) :=
    valGe_add (valGe_mul hE.a1 hvt) (valGe_mono (by omega) (valGe_mul hE.a3 hvw'))
  have hU_val : U ≠ 0 ∧ padicValRat p U = 0 := by
    have hUeq : U = 1 - (E.a₁ * t + E.a₃ * w) := by dsimp only [U]; ring
    rw [hUeq]
    exact val_one_sub_of_valGe_pos (valGe_mono (by omega) hU_tail)
  have hnegY : E.toAffine.negY x y = U / w := by
    dsimp only [U, t, w]
    rw [WeierstrassCurve.Affine.negY]
    field_simp [hy0]
    ring
  have hsum : param (-WeierstrassCurve.Affine.Point.some x y hns) +
      param (WeierstrassCurve.Affine.Point.some x y hns) =
      t * (-(E.a₁ * t + E.a₃ * w)) / U := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    change -x / E.toAffine.negY x y + (-x / y) = _
    have hx_eq : x = t / w := by dsimp only [t, w]; field_simp [hy0]
    have hsecond : -x / y = t := rfl
    rw [hsecond, hnegY, hx_eq]
    field_simp [hw0, hU_val.1]
    dsimp only [U]
    ring
  refine ⟨Or.inr ⟨x, E.toAffine.negY x y, _, WeierstrassCurve.Affine.Point.neg_some hns, hx0, hxval⟩, ?_⟩
  rw [hsum]
  exact valGe_div_of_val_zero
    (valGe_mono (by omega) (valGe_mul hvt (valGe_neg hU_tail))) hU_val.1 hU_val.2

private lemma cubic_vieta_identities {a₁ a₂ a₃ a₄ a₆ t₁ t₂ w₁ w₂ lam nu : ℚ}
    (h1 : w₁ = t₁ ^ 3 + a₁ * t₁ * w₁ + a₂ * t₁ ^ 2 * w₁ + a₃ * w₁ ^ 2 + a₄ * t₁ * w₁ ^ 2 + a₆ * w₁ ^ 3)
    (h2 : w₂ = t₂ ^ 3 + a₁ * t₂ * w₂ + a₂ * t₂ ^ 2 * w₂ + a₃ * w₂ ^ 2 + a₄ * t₂ * w₂ ^ 2 + a₆ * w₂ ^ 3)
    (hl1 : w₁ = lam * t₁ + nu) (hl2 : w₂ = lam * t₂ + nu)
    (htan : t₁ = t₂ →
      lam * (1 - a₁ * t₁ - a₂ * t₁ ^ 2 - 2 * a₃ * w₁ - 2 * a₄ * t₁ * w₁ - 3 * a₆ * w₁ ^ 2) =
        3 * t₁ ^ 2 + a₁ * w₁ + 2 * a₂ * t₁ * w₁ + a₄ * w₁ ^ 2)
    (hc3 : 1 + a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3 ≠ 0) :
    let c3 := 1 + a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3
    let c2 := a₁ * lam + a₂ * nu + a₃ * lam ^ 2 + 2 * a₄ * lam * nu + 3 * a₆ * lam ^ 2 * nu
    let c1 := a₁ * nu + 2 * a₃ * lam * nu + a₄ * nu ^ 2 + 3 * a₆ * lam * nu ^ 2 - lam
    let c0 := a₃ * nu ^ 2 + a₆ * nu ^ 3 - nu
    let t₃ := -t₁ - t₂ - c2 / c3
    let w₃ := lam * t₃ + nu
    c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) ∧
    c0 = -c3 * (t₁ * t₂ * t₃) ∧
    w₃ = t₃ ^ 3 + a₁ * t₃ * w₃ + a₂ * t₃ ^ 2 * w₃ + a₃ * w₃ ^ 2 + a₄ * t₃ * w₃ ^ 2 + a₆ * w₃ ^ 3 ∧
    nu ^ 3 = c3 * w₁ * w₂ * w₃ ∧
    -(nu * lam ^ 2 + a₁ * nu ^ 2 * lam - a₂ * nu ^ 3) =
      -c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃) := by
  intro c3 c2 c1 c0 t₃ w₃
  have hc3' : c3 ≠ 0 := hc3
  have hc2 : c2 = -c3 * (t₁ + t₂ + t₃) := by
    dsimp only [t₃]; field_simp [hc3']; ring
  -- Evaluate the cubic P(t) = c3 t^3 + c2 t^2 + c1 t + c0 at t₁ and t₂
  have hP1 : c3 * t₁ ^ 3 + c2 * t₁ ^ 2 + c1 * t₁ + c0 = 0 := by
    dsimp only [c3, c2, c1, c0]
    have hnu1 : nu = w₁ - lam * t₁ := by linarith [hl1]
    rw [hnu1]
    linear_combination -h1
  have hP2 : c3 * t₂ ^ 3 + c2 * t₂ ^ 2 + c1 * t₂ + c0 = 0 := by
    dsimp only [c3, c2, c1, c0]
    have hnu2 : nu = w₂ - lam * t₂ := by linarith [hl2]
    rw [hnu2]
    linear_combination -h2
  have hc1_c0 : c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) ∧ c0 = -c3 * (t₁ * t₂ * t₃) := by
    by_cases hteq : t₁ = t₂
    · have htan' := htan hteq
      have hP'1 : 3 * c3 * t₁ ^ 2 + 2 * c2 * t₁ + c1 = 0 := by
        dsimp only [c3, c2, c1]
        have hnu1 : nu = w₁ - lam * t₁ := by linarith [hl1]
        rw [hnu1]
        linear_combination -htan'
      have hc1 : c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by
        subst hteq
        linear_combination hP'1 - 2 * t₁ * hc2
      have hc0 : c0 = -c3 * (t₁ * t₂ * t₃) := by
        subst hteq
        linear_combination hP1 - t₁ ^ 2 * hc2 - t₁ * hc1
      exact ⟨hc1, hc0⟩
    · have hsub : (t₁ - t₂) * (c1 - c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁)) = 0 := by
        linear_combination (hP1 - hP2) - (t₁ ^ 2 - t₂ ^ 2) * hc2
      have hc1 : c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hteq))
      have hc0 : c0 = -c3 * (t₁ * t₂ * t₃) := by
        linear_combination hP1 - t₁ ^ 2 * hc2 - t₁ * hc1
      exact ⟨hc1, hc0⟩
  rcases hc1_c0 with ⟨hc1, hc0⟩
  refine ⟨hc1, hc0, ?_, ?_, ?_⟩
  · have hP3 : c3 * t₃ ^ 3 + c2 * t₃ ^ 2 + c1 * t₃ + c0 = 0 := by
      linear_combination t₃ ^ 2 * hc2 + t₃ * hc1 + hc0
    dsimp only [c3, c2, c1, c0, w₃] at hP3 ⊢
    linear_combination -hP3
  · have hlhs : c3 * nu ^ 3 - c2 * nu ^ 2 * lam + c1 * nu * lam ^ 2 - c0 * lam ^ 3 = nu ^ 3 := by
      dsimp only [c3, c2, c1, c0]; ring
    have hrhs : c3 * nu ^ 3 - c2 * nu ^ 2 * lam + c1 * nu * lam ^ 2 - c0 * lam ^ 3 =
        c3 * w₁ * w₂ * w₃ := by
      rw [hl1, hl2]
      dsimp only [w₃]
      linear_combination -nu ^ 2 * lam * hc2 + nu * lam ^ 2 * hc1 - lam ^ 3 * hc0
    exact hlhs.symm.trans hrhs
  · have hlhs : c2 * nu ^ 2 - 2 * c1 * nu * lam + 3 * c0 * lam ^ 2 =
        -(nu * lam ^ 2 + a₁ * nu ^ 2 * lam - a₂ * nu ^ 3) := by
      dsimp only [c2, c1, c0]; ring
    have hrhs : c2 * nu ^ 2 - 2 * c1 * nu * lam + 3 * c0 * lam ^ 2 =
        -c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃) := by
      rw [hl1, hl2]
      dsimp only [w₃]
      linear_combination nu ^ 2 * hc2 - 2 * nu * lam * hc1 + 3 * lam ^ 2 * hc0
    exact hlhs.symm.trans hrhs

private lemma add_inFilt_finish {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r)
    {x₁ y₁ x₂ y₂ t₁ w₁ t₂ w₂ lam nu c3 c2 t₃ w₃ : ℚ}
    (hns₁ : E.toAffine.Nonsingular x₁ y₁) (hns₂ : E.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂))
    (ht₁_def : t₁ = -x₁ / y₁) (hw₁_def : w₁ = -1 / y₁)
    (ht₂_def : t₂ = -x₂ / y₂) (hw₂_def : w₂ = -1 / y₂)
    (hy₁0 : y₁ ≠ 0) (hy₂0 : y₂ ≠ 0) (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0)
    (hvt₁ : ValGe p (r : ℤ) t₁) (hvt₂ : ValGe p (r : ℤ) t₂)
    (hlam_ge : ValGe p (2 * (r : ℤ)) lam) (hnu_ge : ValGe p (3 * (r : ℤ)) nu)
    (hnu_ne : nu ≠ 0) (hslope : E.toAffine.slope x₁ x₂ y₁ y₂ = lam / nu)
    (hc3_val : c3 ≠ 0 ∧ padicValRat p c3 = 0)
    (hc2_ge : ValGe p (2 * (r : ℤ) + 1) c2)
    (ht₃_def : t₃ = -t₁ - t₂ - c2 / c3) (hw₃_def : w₃ = lam * t₃ + nu)
    (hl1 : w₁ = lam * t₁ + nu)
    (heq3 : w₃ = t₃ ^ 3 + E.a₁ * t₃ * w₃ + E.a₂ * t₃ ^ 2 * w₃ +
      E.a₃ * w₃ ^ 2 + E.a₄ * t₃ * w₃ ^ 2 + E.a₆ * w₃ ^ 3)
    (hnu3 : nu ^ 3 = c3 * w₁ * w₂ * w₃)
    (hsumx : -(nu * lam ^ 2 + E.a₁ * nu ^ 2 * lam - E.a₂ * nu ^ 3) =
      -c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃)) :
    InFilt E p r (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) ∧
      ValGe p (2 * (r : ℤ) + 1)
        (param (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) -
          (param (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) +
            param (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂))) := by
  have hw₃_ne : w₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnu3
    exact pow_ne_zero 3 hnu_ne hnu3
  have hvt₃_ge : ValGe p (r : ℤ) t₃ := by
    rw [ht₃_def]
    have hdiv : ValGe p (2 * (r : ℤ) + 1) (c2 / c3) :=
      valGe_div_of_val_zero hc2_ge hc3_val.1 hc3_val.2
    exact valGe_sub (valGe_sub (valGe_neg hvt₁) hvt₂) (valGe_mono (by omega) hdiv)
  have hvw₃_ge : ValGe p (3 * (r : ℤ)) w₃ := by
    rw [hw₃_def]
    exact valGe_add (valGe_mono (by omega) (valGe_mul hlam_ge hvt₃_ge)) hnu_ge
  let D3 := 1 - E.a₁ * t₃ - E.a₂ * t₃ ^ 2 - E.a₃ * w₃ - E.a₄ * t₃ * w₃ - E.a₆ * w₃ ^ 2
  have hD3_val : D3 ≠ 0 ∧ padicValRat p D3 = 0 := by
    have hD3_eq : D3 = 1 - (E.a₁ * t₃ + E.a₂ * t₃ ^ 2 + E.a₃ * w₃ + E.a₄ * t₃ * w₃ + E.a₆ * w₃ ^ 2) := by
      dsimp only [D3]; ring
    rw [hD3_eq]
    apply val_one_sub_of_valGe_pos
    have g1 : ValGe p 1 (E.a₁ * t₃) := valGe_mono (by omega) (valGe_mul hE.a1 hvt₃_ge)
    have g2 : ValGe p 1 (E.a₂ * t₃ ^ 2) := valGe_mono (by omega) (valGe_mul hE.a2 (valGe_pow 2 hvt₃_ge))
    have g3 : ValGe p 1 (E.a₃ * w₃) := valGe_mono (by omega) (valGe_mul hE.a3 hvw₃_ge)
    have g4 : ValGe p 1 (E.a₄ * t₃ * w₃) :=
      valGe_mono (by omega) (valGe_mul (valGe_mul hE.a4 hvt₃_ge) hvw₃_ge)
    have g5 : ValGe p 1 (E.a₆ * w₃ ^ 2) :=
      valGe_mono (by omega) (valGe_mul hE.a6 (valGe_pow 2 hvw₃_ge))
    exact valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5
  have hw₃D3 : w₃ * D3 = t₃ ^ 3 := by dsimp only [D3]; linear_combination heq3
  have ht₃_ne : t₃ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hw₃D3
    exact mul_ne_zero hw₃_ne hD3_val.1 hw₃D3
  have hvw₃_eq : padicValRat p w₃ = 3 * padicValRat p t₃ := by
    have h1 := congrArg (padicValRat p) hw₃D3
    rw [padicValRat.mul hw₃_ne hD3_val.1, hD3_val.2, add_zero, padicValRat.pow t₃] at h1
    norm_num at h1
    exact h1
  have hvt₃_int : (r : ℤ) ≤ padicValRat p t₃ := hvt₃_ge.resolve_left ht₃_ne
  let L := E.toAffine.slope x₁ x₂ y₁ y₂
  have hx1 : x₁ = t₁ / w₁ := by rw [ht₁_def, hw₁_def]; field_simp [hy₁0]
  have hx2 : x₂ = t₂ / w₂ := by rw [ht₂_def, hw₂_def]; field_simp [hy₂0]
  have hy1 : y₁ = -1 / w₁ := by rw [hw₁_def]; field_simp [hy₁0]
  have haddX : E.toAffine.addX x₁ x₂ L = t₃ / w₃ := by
    simp only [WeierstrassCurve.Affine.addX, L, hslope]
    rw [hx1, hx2]
    have hc3w_ne : c3 * w₁ * w₂ * w₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc3_val.1 hw₁0) hw₂0) hw₃_ne
    have h1 : (lam / nu) ^ 2 + E.a₁ * (lam / nu) - E.a₂ = t₁ / w₁ + t₂ / w₂ + t₃ / w₃ := by
      have h2 : nu ^ 3 * ((lam / nu) ^ 2 + E.a₁ * (lam / nu) - E.a₂) =
          c3 * w₁ * w₂ * w₃ * (t₁ / w₁ + t₂ / w₂ + t₃ / w₃) := by
        have hl : nu ^ 3 * ((lam / nu) ^ 2 + E.a₁ * (lam / nu) - E.a₂) =
            nu * lam ^ 2 + E.a₁ * nu ^ 2 * lam - E.a₂ * nu ^ 3 := by
          field_simp [hnu_ne]
        have hr' : c3 * w₁ * w₂ * w₃ * (t₁ / w₁ + t₂ / w₂ + t₃ / w₃) =
            c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃) := by
          field_simp [hw₁0, hw₂0, hw₃_ne]
        rw [hl, hr']
        linear_combination -hsumx
      rw [hnu3] at h2
      exact mul_left_cancel₀ hc3w_ne h2
    linarith
  have hnegAddY : E.toAffine.negAddY x₁ x₂ y₁ L = -1 / w₃ := by
    rw [WeierstrassCurve.Affine.negAddY, haddX, hx1, hy1]
    dsimp only [L]
    rw [hslope]
    field_simp [hnu_ne, hw₁0, hw₃_ne]
    rw [hl1, hw₃_def]
    ring
  let U3 := 1 - E.a₁ * t₃ - E.a₃ * w₃
  have hU3_tail : ValGe p (1 + (r : ℤ)) (E.a₁ * t₃ + E.a₃ * w₃) :=
    valGe_add (valGe_mul hE.a1 hvt₃_ge) (valGe_mono (by omega) (valGe_mul hE.a3 hvw₃_ge))
  have hU3_val : U3 ≠ 0 ∧ padicValRat p U3 = 0 := by
    have hU3_eq : U3 = 1 - (E.a₁ * t₃ + E.a₃ * w₃) := by dsimp only [U3]; ring
    rw [hU3_eq]
    exact val_one_sub_of_valGe_pos (valGe_mono (by omega) hU3_tail)
  have haddY : E.toAffine.addY x₁ x₂ y₁ L = U3 / w₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, haddX, hnegAddY]
    dsimp only [U3]
    field_simp [hw₃_ne]
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  have hx3_ne : E.toAffine.addX x₁ x₂ L ≠ 0 := by
    rw [haddX]; exact div_ne_zero ht₃_ne hw₃_ne
  have hx3_val : padicValRat p (E.toAffine.addX x₁ x₂ L) ≤ -2 * (r : ℤ) := by
    rw [haddX, padicValRat.div ht₃_ne hw₃_ne, hvw₃_eq]; omega
  refine ⟨Or.inr ⟨_, _, _, rfl, hx3_ne, hx3_val⟩, ?_⟩
  have hparam_diff : param (WeierstrassCurve.Affine.Point.some _ _
      (WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy)) -
      (param (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) +
        param (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂)) =
      (c2 / c3 + (t₁ + t₂) * (E.a₁ * t₃ + E.a₃ * w₃)) / U3 := by
    change -(E.toAffine.addX x₁ x₂ L) / (E.toAffine.addY x₁ x₂ y₁ L) - (-x₁ / y₁ + -x₂ / y₂) = _
    rw [← ht₁_def, ← ht₂_def, haddX, haddY]
    field_simp [hw₃_ne, hU3_val.1]
    dsimp only [U3]
    have ht3' : t₃ + t₁ + t₂ = -(c2 / c3) := by linarith [ht₃_def]
    field_simp [hc3_val.1] at ht3' ⊢
    linear_combination -ht3'
  rw [hparam_diff]
  exact valGe_div_of_val_zero
    (valGe_add (valGe_div_of_val_zero hc2_ge hc3_val.1 hc3_val.2)
      (valGe_mono (by omega) (valGe_mul (valGe_add hvt₁ hvt₂) hU3_tail)))
    hU3_val.1 hU3_val.2

private lemma add_inFilt_and_param {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r) {Q₁ Q₂ : E.toAffine.Point}
    (hQ₁ : InFilt E p r Q₁) (hQ₂ : InFilt E p r Q₂) :
    InFilt E p r (Q₁ + Q₂) ∧
      ValGe p (2 * (r : ℤ) + 1) (param (Q₁ + Q₂) - (param Q₁ + param Q₂)) := by
  rcases hQ₁ with rfl | ⟨x₁, y₁, hns₁, rfl, hx₁0, hx₁val⟩
  · refine ⟨by simpa using hQ₂, ?_⟩
    simp [param, ValGe]
  rcases hQ₂ with rfl | ⟨x₂, y₂, hns₂, rfl, hx₂0, hx₂val⟩
  · refine ⟨by rw [add_zero]; exact Or.inr ⟨x₁, y₁, hns₁, rfl, hx₁0, hx₁val⟩, ?_⟩
    simp [param, ValGe]
  by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨Or.inl rfl, ?_⟩
    have hP1 : WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ =
        -WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂ := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      exact hxy.1
      exact hxy.2
    rw [hP1]
    have hneg := (neg_inFilt_and_param hE hr (Or.inr ⟨x₂, y₂, hns₂, rfl, hx₂0, hx₂val⟩)).2
    have h0 : param (0 : E.toAffine.Point) = 0 := rfl
    rw [h0, zero_sub]
    exact valGe_neg hneg
  · -- Non-cancelling addition of two points in E'_r
    obtain ⟨hy₁0, ht₁0, hw₁0, hvt₁_ge, _, _, hvw₁⟩ := param_val_of_inFilt hE hr hns₁ hx₁0 hx₁val
    obtain ⟨hy₂0, ht₂0, hw₂0, hvt₂_ge, _, _, hvw₂⟩ := param_val_of_inFilt hE hr hns₂ hx₂0 hx₂val
    set t₁ := -x₁ / y₁
    set w₁ := -1 / y₁
    set t₂ := -x₂ / y₂
    set w₂ := -1 / y₂
    have hvt₁ : ValGe p (r : ℤ) t₁ := Or.inr hvt₁_ge
    have hvt₂ : ValGe p (r : ℤ) t₂ := Or.inr hvt₂_ge
    have hvw₁' : ValGe p (3 * (r : ℤ)) w₁ := Or.inr (by omega)
    have hvw₂' : ValGe p (3 * (r : ℤ)) w₂ := Or.inr (by omega)
    have heq1 : w₁ = t₁ ^ 3 + E.a₁ * t₁ * w₁ + E.a₂ * t₁ ^ 2 * w₁ + E.a₃ * w₁ ^ 2 +
        E.a₄ * t₁ * w₁ ^ 2 + E.a₆ * w₁ ^ 3 := tw_curve_eq hns₁.1 hy₁0
    have heq2 : w₂ = t₂ ^ 3 + E.a₁ * t₂ * w₂ + E.a₂ * t₂ ^ 2 * w₂ + E.a₃ * w₂ ^ 2 +
        E.a₄ * t₂ * w₂ ^ 2 + E.a₆ * w₂ ^ 3 := tw_curve_eq hns₂.1 hy₂0
    set A := 1 - E.a₁ * t₂ - E.a₂ * t₂ ^ 2 - E.a₃ * (w₁ + w₂) -
      E.a₄ * t₂ * (w₁ + w₂) - E.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
    set B := t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + E.a₁ * w₁ + E.a₂ * (t₁ + t₂) * w₁ + E.a₄ * w₁ ^ 2
    have hAB : (w₂ - w₁) * A = (t₂ - t₁) * B := by
      dsimp only [A, B]
      linear_combination heq2 - heq1
    have hA_val : A ≠ 0 ∧ padicValRat p A = 0 := by
      have hA_eq : A = 1 - (E.a₁ * t₂ + E.a₂ * t₂ ^ 2 + E.a₃ * (w₁ + w₂) +
          E.a₄ * t₂ * (w₁ + w₂) + E.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
        dsimp only [A]; ring
      rw [hA_eq]
      apply val_one_sub_of_valGe_pos
      have g1 : ValGe p 1 (E.a₁ * t₂) := valGe_mono (by omega) (valGe_mul hE.a1 hvt₂)
      have g2 : ValGe p 1 (E.a₂ * t₂ ^ 2) := valGe_mono (by omega) (valGe_mul hE.a2 (valGe_pow 2 hvt₂))
      have hw12 : ValGe p (3 * (r : ℤ)) (w₁ + w₂) := valGe_add hvw₁' hvw₂'
      have g3 : ValGe p 1 (E.a₃ * (w₁ + w₂)) := valGe_mono (by omega) (valGe_mul hE.a3 hw12)
      have g4 : ValGe p 1 (E.a₄ * t₂ * (w₁ + w₂)) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul hE.a4 hvt₂) hw12)
      have hwsq : ValGe p (6 * (r : ℤ)) (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) :=
        valGe_add (valGe_add (valGe_mono (by omega) (valGe_pow 2 hvw₁'))
          (valGe_mono (by omega) (valGe_mul hvw₁' hvw₂')))
          (valGe_mono (by omega) (valGe_pow 2 hvw₂'))
      have g5 : ValGe p 1 (E.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) :=
        valGe_mono (by omega) (valGe_mul hE.a6 hwsq)
      exact valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5
    have hB_ge : ValGe p (2 * (r : ℤ)) B := by
      have g1 : ValGe p (2 * (r : ℤ)) (t₁ ^ 2) := valGe_mono (by omega) (valGe_pow 2 hvt₁)
      have g2 : ValGe p (2 * (r : ℤ)) (t₁ * t₂) := valGe_mono (by omega) (valGe_mul hvt₁ hvt₂)
      have g3 : ValGe p (2 * (r : ℤ)) (t₂ ^ 2) := valGe_mono (by omega) (valGe_pow 2 hvt₂)
      have g4 : ValGe p (2 * (r : ℤ)) (E.a₁ * w₁) := valGe_mono (by omega) (valGe_mul hE.a1 hvw₁')
      have g5 : ValGe p (2 * (r : ℤ)) (E.a₂ * (t₁ + t₂) * w₁) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul hE.a2 (valGe_add hvt₁ hvt₂)) hvw₁')
      have g6 : ValGe p (2 * (r : ℤ)) (E.a₄ * w₁ ^ 2) :=
        valGe_mono (by omega) (valGe_mul hE.a4 (valGe_pow 2 hvw₁'))
      exact valGe_add (valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5) g6
    set lam := B / A
    set nu := w₁ - lam * t₁
    have hlam_ge : ValGe p (2 * (r : ℤ)) lam := valGe_div_of_val_zero hB_ge hA_val.1 hA_val.2
    have hnu_ge : ValGe p (3 * (r : ℤ)) nu :=
      valGe_sub hvw₁' (valGe_mono (by omega) (valGe_mul hlam_ge hvt₁))
    have hl1 : w₁ = lam * t₁ + nu := by dsimp only [nu]; ring
    have hl2 : w₂ = lam * t₂ + nu := by
      have hdiff : w₂ - w₁ = lam * (t₂ - t₁) := by
        dsimp only [lam]; field_simp [hA_val.1]; linear_combination hAB
      linarith [hl1, hdiff]
    have htan : t₁ = t₂ →
        lam * (1 - E.a₁ * t₁ - E.a₂ * t₁ ^ 2 - 2 * E.a₃ * w₁ - 2 * E.a₄ * t₁ * w₁ - 3 * E.a₆ * w₁ ^ 2) =
          3 * t₁ ^ 2 + E.a₁ * w₁ + 2 * E.a₂ * t₁ * w₁ + E.a₄ * w₁ ^ 2 := by
      intro hteq
      have hweq : w₁ = w₂ := by
        have h0 : (w₂ - w₁) * A = 0 := by rw [hAB, hteq, sub_self, zero_mul]
        linarith [(mul_eq_zero.mp h0).resolve_right hA_val.1]
      dsimp only [lam]
      have hA_eq : A = 1 - E.a₁ * t₁ - E.a₂ * t₁ ^ 2 - 2 * E.a₃ * w₁ -
          2 * E.a₄ * t₁ * w₁ - 3 * E.a₆ * w₁ ^ 2 := by
        dsimp only [A]; rw [← hteq, ← hweq]; ring
      have hB_eq : B = 3 * t₁ ^ 2 + E.a₁ * w₁ + 2 * E.a₂ * t₁ * w₁ + E.a₄ * w₁ ^ 2 := by
        dsimp only [B]; rw [← hteq]; ring
      rw [← hA_eq, ← hB_eq, div_mul_cancel₀ _ hA_val.1]
    -- Show nu ≠ 0 and slope = lam / nu
    have hnu_ne_and_slope : nu ≠ 0 ∧ E.toAffine.slope x₁ x₂ y₁ y₂ = lam / nu := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 hx hy
        have hteq : t₁ = t₂ := by dsimp only [t₁, t₂]; rw [hx, hy12]
        have hweq : w₁ = w₂ := by dsimp only [w₁, w₂]; rw [hy12]
        have hA_eq : A = 1 - E.a₁ * t₁ - E.a₂ * t₁ ^ 2 - 2 * E.a₃ * w₁ -
            2 * E.a₄ * t₁ * w₁ - 3 * E.a₆ * w₁ ^ 2 := by
          dsimp only [A]; rw [← hteq, ← hweq]; ring
        have hB_eq : B = 3 * t₁ ^ 2 + E.a₁ * w₁ + 2 * E.a₂ * t₁ * w₁ + E.a₄ * w₁ ^ 2 := by
          dsimp only [B]; rw [← hteq]; ring
        have hnu_id : nu * A = w₁ ^ 2 * (y₁ - E.toAffine.negY x₁ y₁) := by
          have hnuA : nu * A = w₁ * A - t₁ * B := by
            dsimp only [nu, lam]; field_simp [hA_val.1]
          rw [hnuA, hA_eq, hB_eq, WeierstrassCurve.Affine.negY]
          dsimp only [t₁, w₁]
          have hEq1' : y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ =
              x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ := by
            simpa [WeierstrassCurve.Affine.equation_iff] using hns₁.1
          field_simp [hy₁0]
          linear_combination -3 * hEq1'
        have hyneneg1 : y₁ - E.toAffine.negY x₁ y₁ ≠ 0 := by
          rw [← hx, ← hy12] at hy
          exact sub_ne_zero.mpr hy
        have hnu_ne : nu ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hnu_id
          exact mul_ne_zero (pow_ne_zero 2 hw₁0) hyneneg1 hnu_id.symm
        refine ⟨hnu_ne, ?_⟩
        rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
        have hB_xy : B = w₁ ^ 2 * (3 * x₁ ^ 2 + 2 * E.a₂ * x₁ + E.a₄ - E.a₁ * y₁) := by
          rw [hB_eq]; dsimp only [t₁, w₁]; field_simp [hy₁0]; ring
        dsimp only [lam]
        have : B / A / nu = B / (nu * A) := by ring
        rw [this, hnu_id, hB_xy]
        field_simp [hw₁0, hyneneg1]
      · have hx1 : x₁ = t₁ / w₁ := by dsimp only [t₁, w₁]; field_simp [hy₁0]
        have hx2 : x₂ = t₂ / w₂ := by dsimp only [t₂, w₂]; field_simp [hy₂0]
        have hy1 : y₁ = -1 / w₁ := by dsimp only [w₁]; field_simp [hy₁0]
        have hy2 : y₂ = -1 / w₂ := by dsimp only [w₂]; field_simp [hy₂0]
        have hdx : x₁ - x₂ = nu * (t₁ - t₂) / (w₁ * w₂) := by
          rw [hx1, hx2]
          field_simp [hw₁0, hw₂0]
          rw [hl1, hl2]
          ring
        have hdy : y₁ - y₂ = lam * (t₁ - t₂) / (w₁ * w₂) := by
          rw [hy1, hy2]
          field_simp [hw₁0, hw₂0]
          rw [hl1, hl2]
          ring
        have hnu_ne : nu ≠ 0 := by
          intro h0
          rw [h0, zero_mul, zero_div] at hdx
          exact sub_ne_zero.mpr hx hdx
        have ht_ne : t₁ - t₂ ≠ 0 := by
          intro h0
          rw [h0, mul_zero, zero_div] at hdx
          exact sub_ne_zero.mpr hx hdx
        refine ⟨hnu_ne, ?_⟩
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx, hdx, hdy]
        field_simp [hw₁0, hw₂0, hnu_ne, ht_ne]
    rcases hnu_ne_and_slope with ⟨hnu_ne, hslope⟩
    set c3 := 1 + E.a₂ * lam + E.a₄ * lam ^ 2 + E.a₆ * lam ^ 3
    set c2 := E.a₁ * lam + E.a₂ * nu + E.a₃ * lam ^ 2 + 2 * E.a₄ * lam * nu + 3 * E.a₆ * lam ^ 2 * nu
    have hc3_val : c3 ≠ 0 ∧ padicValRat p c3 = 0 := by
      have hc3_eq : c3 = 1 + (E.a₂ * lam + E.a₄ * lam ^ 2 + E.a₆ * lam ^ 3) := by
        dsimp only [c3]; ring
      rw [hc3_eq]
      apply val_one_add_of_valGe_pos
      have g1 : ValGe p 1 (E.a₂ * lam) := valGe_mono (by omega) (valGe_mul hE.a2 hlam_ge)
      have g2 : ValGe p 1 (E.a₄ * lam ^ 2) := valGe_mono (by omega) (valGe_mul hE.a4 (valGe_pow 2 hlam_ge))
      have g3 : ValGe p 1 (E.a₆ * lam ^ 3) := valGe_mono (by omega) (valGe_mul hE.a6 (valGe_pow 3 hlam_ge))
      exact valGe_add (valGe_add g1 g2) g3
    have hc2_ge : ValGe p (2 * (r : ℤ) + 1) c2 := by
      have g1 : ValGe p (2 * (r : ℤ) + 1) (E.a₁ * lam) :=
        valGe_mono (by omega) (valGe_mul hE.a1 hlam_ge)
      have g2 : ValGe p (2 * (r : ℤ) + 1) (E.a₂ * nu) :=
        valGe_mono (by omega) (valGe_mul hE.a2 hnu_ge)
      have g3 : ValGe p (2 * (r : ℤ) + 1) (E.a₃ * lam ^ 2) :=
        valGe_mono (by omega) (valGe_mul hE.a3 (valGe_pow 2 hlam_ge))
      have g4 : ValGe p (2 * (r : ℤ) + 1) (2 * E.a₄ * lam * nu) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul (valGe_mul (valGe_of_nat p 2) hE.a4) hlam_ge) hnu_ge)
      have g5 : ValGe p (2 * (r : ℤ) + 1) (3 * E.a₆ * lam ^ 2 * nu) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul (valGe_mul (valGe_of_nat p 3) hE.a6) (valGe_pow 2 hlam_ge)) hnu_ge)
      exact valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5
    set t₃ := -t₁ - t₂ - c2 / c3
    set w₃ := lam * t₃ + nu
    obtain ⟨_, _, heq3, hnu3, hsumx⟩ :=
      cubic_vieta_identities heq1 heq2 hl1 hl2 htan hc3_val.1
    exact add_inFilt_finish hE hr hns₁ hns₂ hxy rfl rfl rfl rfl hy₁0 hy₂0 hw₁0 hw₂0
      hvt₁ hvt₂ hlam_ge hnu_ge hnu_ne hslope hc3_val hc2_ge rfl rfl hl1 heq3 hnu3 hsumx

private lemma nsmul_inFilt_and_param {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r) {Q : E.toAffine.Point}
    (hQ : InFilt E p r Q) (a : ℕ) :
    InFilt E p r (a • Q) ∧ ValGe p (2 * (r : ℤ) + 1) (param (a • Q) - (a : ℚ) * param Q) := by
  induction a with
  | zero =>
    refine ⟨Or.inl rfl, ?_⟩
    simp [param, ValGe]
  | succ a ih =>
    rw [add_nsmul, one_smul]
    obtain ⟨h1, h2⟩ := add_inFilt_and_param hE hr ih.1 hQ
    refine ⟨h1, ?_⟩
    have hsplit : param (a • Q + Q) - ((a + 1 : ℕ) : ℚ) * param Q =
        (param (a • Q + Q) - (param (a • Q) + param Q)) +
        (param (a • Q) - (a : ℚ) * param Q) := by push_cast; ring
    rw [hsplit]
    exact valGe_add h2 ih.2

private lemma param_val_nsmul {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {Q : E.toAffine.Point}
    (hQ : InFilt E p 1 Q) (hQ0 : Q ≠ 0) :
    ∀ k : ℕ, 0 < k →
      InFilt E p 1 (k • Q) ∧
      (k • Q ≠ 0 → padicValRat p (param (k • Q)) =
        padicValRat p (param Q) + (k.factorization p : ℤ)) := by
  have hbase : ∀ (R : E.toAffine.Point), InFilt E p 1 R → R ≠ 0 →
      ∀ (a : ℕ), 0 < a → Nat.Coprime p a →
        InFilt E p 1 (a • R) ∧
        (a • R ≠ 0 → padicValRat p (param (a • R)) = padicValRat p (param R)) := by
    intro R hR hR0 a ha hcop
    rcases hR with rfl | ⟨x, y, hns, rfl, hx0, hxval⟩
    · exact (hR0 rfl).elim
    obtain ⟨_, ht0, _, hvt1, hx_eq, _, _⟩ := param_val_of_inFilt hE le_rfl hns hx0 hxval
    have hp_eq : param (WeierstrassCurve.Affine.Point.some x y hns) = -x / y := rfl
    set r := (padicValRat p (-x / y)).toNat
    have hr1 : 1 ≤ r := by omega
    have hvr : padicValRat p (-x / y) = (r : ℤ) := by omega
    have hRr : InFilt E p r (WeierstrassCurve.Affine.Point.some x y hns) :=
      Or.inr ⟨x, y, hns, rfl, hx0, by omega⟩
    obtain ⟨hinf, herr⟩ := nsmul_inFilt_and_param hE hr1 hRr a
    refine ⟨inFilt_mono hr1 hinf, fun _ => ?_⟩
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hva : padicValRat p (a : ℚ) = 0 := by
      rw [padicValRat.of_nat]
      have hndvd : ¬ p ∣ a := (Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop
      simp [padicValNat.eq_zero_of_not_dvd hndvd]
    rw [hp_eq] at herr ⊢
    have hq0 : (a : ℚ) * (-x / y) ≠ 0 := mul_ne_zero ha0 ht0
    have hvq : padicValRat p ((a : ℚ) * (-x / y)) = (r : ℤ) := by
      rw [padicValRat.mul ha0 ht0, hva, zero_add, hvr]
    have hsplit : param (a • WeierstrassCurve.Affine.Point.some x y hns) =
        (a : ℚ) * (-x / y) +
        (param (a • WeierstrassCurve.Affine.Point.some x y hns) - (a : ℚ) * (-x / y)) := by ring
    rw [hsplit]
    have hres := val_add_eq_of_valGe_gt hq0 (valGe_mono (by omega) herr)
    rw [hres.2, hvq, hvr]
  have hstep_p : ∀ (R : E.toAffine.Point), InFilt E p 1 R → R ≠ 0 →
      InFilt E p 1 (p • R) ∧ p • R ≠ 0 ∧
      padicValRat p (param (p • R)) = padicValRat p (param R) + 1 := by
    intro R hR hR0
    rcases hR with rfl | ⟨x, y, hns, rfl, hx0, hxval⟩
    · exact (hR0 rfl).elim
    obtain ⟨_, ht0, _, hvt1, hx_eq, _, _⟩ := param_val_of_inFilt hE le_rfl hns hx0 hxval
    have hp_eq : param (WeierstrassCurve.Affine.Point.some x y hns) = -x / y := rfl
    set r := (padicValRat p (-x / y)).toNat
    have hr1 : 1 ≤ r := by omega
    have hvr : padicValRat p (-x / y) = (r : ℤ) := by omega
    have hRr : InFilt E p r (WeierstrassCurve.Affine.Point.some x y hns) :=
      Or.inr ⟨x, y, hns, rfl, hx0, by omega⟩
    obtain ⟨hinf, herr⟩ := nsmul_inFilt_and_param hE hr1 hRr p
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hvp : padicValRat p (p : ℚ) = 1 := padicValRat.self (Fact.out : p.Prime).one_lt
    rw [hp_eq] at herr ⊢
    have hq0 : (p : ℚ) * (-x / y) ≠ 0 := mul_ne_zero hp0 ht0
    have hvq : padicValRat p ((p : ℚ) * (-x / y)) = (r : ℤ) + 1 := by
      rw [padicValRat.mul hp0 ht0, hvp, hvr]; ring
    have hsplit : param (p • WeierstrassCurve.Affine.Point.some x y hns) =
        (p : ℚ) * (-x / y) +
        (param (p • WeierstrassCurve.Affine.Point.some x y hns) - (p : ℚ) * (-x / y)) := by ring
    have hres := val_add_eq_of_valGe_gt hq0 (valGe_mono (by omega) herr)
    rw [← hsplit] at hres
    refine ⟨inFilt_mono hr1 hinf, ?_, ?_⟩
    · intro hzero
      rw [hzero] at hres
      exact hres.1 rfl
    · rw [hres.2, hvq, hvr]
  have hpow : ∀ e : ℕ, InFilt E p 1 ((p ^ e) • Q) ∧ (p ^ e) • Q ≠ 0 ∧
      padicValRat p (param ((p ^ e) • Q)) = padicValRat p (param Q) + (e : ℤ) := by
    intro e
    induction e with
    | zero =>
      simp [hQ, hQ0]
    | succ e ih =>
      rw [pow_succ', mul_smul]
      obtain ⟨h1, h2, h3⟩ := hstep_p _ ih.1 ih.2.1
      refine ⟨h1, h2, ?_⟩
      rw [h3, ih.2.2]
      push_cast; ring
  intro k hk
  set e := k.factorization p
  set c := ordCompl[p] k
  have hdecomp : p ^ e * c = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hc_pos : 0 < c := Nat.ordCompl_pos p hk.ne'
  have hcop : Nat.Coprime p c := Nat.coprime_ordCompl (Fact.out : p.Prime) hk.ne'
  obtain ⟨h1, h2, h3⟩ := hpow e
  obtain ⟨h4, h5⟩ := hbase ((p ^ e) • Q) h1 h2 c hc_pos hcop
  have hsmul : k • Q = c • ((p ^ e) • Q) := by
    rw [← mul_smul, mul_comm, hdecomp]
  rw [hsmul]
  refine ⟨h4, fun hne => ?_⟩
  rw [h5 hne, h3]

/- ### Part 5: Denominator valuation bound and final limit -/

private lemma rat_den_factorization_le {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    (q.den.factorization p : ℤ) ≤ max 0 (-padicValRat p q) := by
  have hdef : padicValRat p q = (padicValInt p q.num : ℤ) - (padicValNat p q.den : ℤ) := by
    rw [padicValRat_def]
  have hden_pos : q.den ≠ 0 := q.den_nz
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hfac_den : q.den.factorization p = padicValNat p q.den :=
    Nat.factorization_def q.den Fact.out
  have hfac_num : q.num.natAbs.factorization p = padicValNat p q.num.natAbs :=
    Nat.factorization_def q.num.natAbs Fact.out
  have hpadic_int : padicValInt p q.num = padicValNat p q.num.natAbs := rfl
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  by_cases hdvd : p ∣ q.den
  · have hndvd : ¬ p ∣ q.num.natAbs := by
      intro h
      exact (Fact.out : p.Prime).not_dvd_one (hcop ▸ Nat.dvd_gcd h hdvd)
    have hz : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hfac_den]
    have hval : padicValRat p q = -(padicValNat p q.den : ℤ) := by
      rw [hdef, hpadic_int, hz]; simp
    rw [hval]
    omega
  · rw [hfac_den, padicValNat.eq_zero_of_not_dvd hdvd]
    simp

private theorem localDenBound
    (W : ℤ → ℤ) (hw : IsNonsingularEDS W) (hW : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    (p : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      (Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ)^2)).den.factorization p
        ≤ C + 2 * n := by
  classical
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h0, hneg⟩ := W_zero_and_neg hw
    obtain ⟨hdvd, h1, E, x, y, hΔ, hEq, hψ⟩ := hw
    have hns : E.toAffine.Nonsingular x y :=
      (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    set P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y hns
    -- Choose scaling exponent M so E' = scaleCurve E (p^M) has v_p(a'_i) ≥ 1
    set m0 : ℤ := min (min (min (min (padicValRat p E.a₁) (padicValRat p E.a₂))
      (padicValRat p E.a₃)) (padicValRat p E.a₄)) (padicValRat p E.a₆)
    set M : ℕ := (1 - min 0 m0).toNat
    have hM1 : 1 ≤ (M : ℤ) + padicValRat p E.a₁ := by omega
    have hM2 : 1 ≤ (M : ℤ) + padicValRat p E.a₂ := by omega
    have hM3 : 1 ≤ (M : ℤ) + padicValRat p E.a₃ := by omega
    have hM4 : 1 ≤ (M : ℤ) + padicValRat p E.a₄ := by omega
    have hM6 : 1 ≤ (M : ℤ) + padicValRat p E.a₆ := by omega
    set u : ℚ := (p : ℚ) ^ M
    have hu_ne : u ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hvu : padicValRat p u = (M : ℤ) := by
      dsimp only [u]
      rw [padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one]
    set E' := scaleCurve E u
    have hE' : PIntegralCurve E' p := by
      have mk_ge : ∀ (k : ℕ) (hk : 1 ≤ k) (c : ℚ), 1 ≤ (M : ℤ) + padicValRat p c →
          ValGe p 1 (u ^ k * c) := by
        intro k hk c hc
        by_cases hc0 : c = 0
        · simp [ValGe, hc0]
        right
        rw [padicValRat.mul (pow_ne_zero k hu_ne) hc0, padicValRat.pow u, hvu]
        have hM_nonneg : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        nlinarith
      exact ⟨by simpa only [E', scaleCurve, pow_one] using mk_ge 1 (by decide) E.a₁ hM1,
        mk_ge 2 (by decide) E.a₂ hM2,
        mk_ge 3 (by decide) E.a₃ hM3, mk_ge 4 (by decide) E.a₄ hM4,
        mk_ge 6 (by decide) E.a₆ hM6⟩
    set φ := scalePointHom E u hu_ne hΔ
    set P' : E'.toAffine.Point := φ P
    -- Every n ≥ 1 has n • P' = some (u^2 * x_n) (u^3 * y_n) with x_n - x = -W(n+1)W(n-1)/W(n)^2
    have hcoords := nsmul_coords hdvd h1 h0 hneg hW E x y hΔ hEq hψ
    -- Bound -v_p(x'_n) ≤ C₁ + 2*n for all n ≥ 1
    have hbound_x' : ∃ C₁ : ℕ, ∀ n : ℕ, 1 ≤ n →
        ∀ (xn yn : ℚ) (hnsn : E'.toAffine.Nonsingular xn yn),
          n • P' = WeierstrassCurve.Affine.Point.some xn yn hnsn →
          xn ≠ 0 → -padicValRat p xn ≤ (C₁ : ℤ) + 2 * (n : ℤ) := by
      -- Subgroup H = {n : ℤ | InFilt E' p 1 (n • P')}
      have hH_add : ∀ a b : ℤ, InFilt E' p 1 (a • P') → InFilt E' p 1 (b • P') →
          InFilt E' p 1 ((a + b) • P') := by
        intro a b ha hb
        rw [add_zsmul]
        exact (add_inFilt_and_param hE' le_rfl ha hb).1
      have hH_neg : ∀ a : ℤ, InFilt E' p 1 (a • P') → InFilt E' p 1 ((-a) • P') := by
        intro a ha
        rw [neg_zsmul]
        exact (neg_inFilt_and_param hE' le_rfl ha).1
      by_cases hex : ∃ m : ℕ, 0 < m ∧ InFilt E' p 1 (m • P')
      · set m := Nat.find hex
        have hm_spec : 0 < m ∧ InFilt E' p 1 (m • P') := Nat.find_spec hex
        have hm_min : ∀ j : ℕ, j < m → ¬ (0 < j ∧ InFilt E' p 1 (j • P')) :=
          fun j hj => Nat.find_min hex hj
        -- m • P' ≠ 0 because m • P = some ...
        have hmP'_ne : m • P' ≠ 0 := by
          obtain ⟨xm, ym, hnsm, hPm, _, _⟩ := hcoords m hm_spec.1
          have h1' : m • P' = φ (m • P) := (map_nsmul φ m P).symm
          rw [h1', hPm]
          exact WeierstrassCurve.Affine.Point.some_ne_zero _
        -- Extract base valuation r₀
        have hr0_def : 0 ≤ padicValRat p (param (m • P')) := by
          rcases hm_spec.2 with hzero | ⟨xm, ym, hnsm, hEqm, hxm0, hxmval⟩
          · exact (hmP'_ne hzero).elim
          rw [hEqm]
          obtain ⟨_, _, _, hvt1, _, _, _⟩ := param_val_of_inFilt hE' le_rfl hnsm hxm0 hxmval
          change 0 ≤ padicValRat p (-xm / ym)
          omega
        set r₀ : ℕ := (padicValRat p (param (m • P'))).toNat
        have hr0_eq : padicValRat p (param (m • P')) = (r₀ : ℤ) := by omega
        refine ⟨2 * r₀, fun n hn xn yn hnsn hPn hxn0 => ?_⟩
        by_cases hneg_val : padicValRat p xn < 0
        · -- Then n • P' ∈ E'_1, so m ∣ n!
          have hn_in : InFilt E' p 1 (n • P') := by
            obtain ⟨_, s, hs1, hxs, _⟩ := val_x_y_of_neg hE' hnsn.1 hxn0 hneg_val
            exact Or.inr ⟨xn, yn, hnsn, hPn, hxn0, by omega⟩
          have hm_dvd : m ∣ n := by
            by_contra hndvd
            set q := n / m
            set rem := n % m
            have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
            have hrem_lt : rem < m := Nat.mod_lt n hm_spec.1
            have hrem_eq : (rem : ℤ) = (n : ℤ) + (-(q : ℤ) * (m : ℤ)) := by
              have hdm : (m : ℤ) * (q : ℤ) + (rem : ℤ) = (n : ℤ) := by
                exact_mod_cast Nat.div_add_mod n m
              linarith
            have hqm_in : InFilt E' p 1 (((q : ℤ) * (m : ℤ)) • P') := by
              have h1' : ((q : ℤ) * (m : ℤ)) • P' = q • (m • P') := by
                rw [mul_zsmul, natCast_zsmul, natCast_zsmul]
              rw [h1']
              exact (nsmul_inFilt_and_param hE' le_rfl hm_spec.2 q).1
            have hrem_in : InFilt E' p 1 (rem • P') := by
              have hrem_cast : rem • P' = (rem : ℤ) • P' := (natCast_zsmul P' rem).symm
              rw [hrem_cast, hrem_eq]
              have : -(q : ℤ) * (m : ℤ) = -((q : ℤ) * (m : ℤ)) := by ring
              rw [this]
              exact hH_add (n : ℤ) (-((q : ℤ) * (m : ℤ)))
                (by rwa [natCast_zsmul]) (hH_neg _ hqm_in)
            exact hm_min rem hrem_lt ⟨hrem_pos, hrem_in⟩
          obtain ⟨k, rfl⟩ := hm_dvd
          have hk_pos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · simp at hn
            · exact hk
          have hk_smul : (m * k) • P' = k • (m • P') := by rw [mul_comm, mul_smul]
          have hP'_ne : k • (m • P') ≠ 0 := by
            rw [← hk_smul, hPn]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
          have hval_param := (param_val_nsmul hE' hm_spec.2 hmP'_ne k hk_pos).2 hP'_ne
          rw [← hk_smul, hPn] at hval_param
          have hpeq : param (WeierstrassCurve.Affine.Point.some xn yn hnsn) = -xn / yn := rfl
          rw [hpeq] at hval_param
          obtain ⟨_, _, _, _, hxeq, _, _⟩ :=
            param_val_of_inFilt hE' le_rfl hnsn hxn0 (by
              obtain ⟨_, s, hs1, hxs, _⟩ := val_x_y_of_neg hE' hnsn.1 hxn0 hneg_val
              omega)
          have hfac_le : k.factorization p ≤ m * k := by
            have h1' : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
            have h2' : p ^ k.factorization p ≤ k := Nat.le_of_dvd hk_pos h1'
            have h3' : k.factorization p < 2 ^ k.factorization p := Nat.lt_two_pow_self
            have h4' : 2 ^ k.factorization p ≤ p ^ k.factorization p :=
              Nat.pow_le_pow_left hp.two_le _
            have h5' : k ≤ m * k := Nat.le_mul_of_pos_left k hm_spec.1
            omega
          omega
        · omega
      · refine ⟨0, fun n hn xn yn hnsn hPn hxn0 => ?_⟩
        by_contra hlt
        have hneg_val : padicValRat p xn < 0 := by omega
        obtain ⟨_, s, hs1, hxs, _⟩ := val_x_y_of_neg hE' hnsn.1 hxn0 hneg_val
        exact hex ⟨n, by omega, Or.inr ⟨xn, yn, hnsn, hPn, hxn0, by omega⟩⟩
    obtain ⟨C₁, hC₁⟩ := hbound_x'
    -- Translate bound on -v_p(x'_n) to bound on (d n).factorization p
    set C₂ : ℕ := (max 0 (-padicValRat p x)).toNat
    set C : ℕ := max C₂ (2 * M + C₁)
    refine ⟨C, ?_⟩
    intro n hn2
    obtain ⟨xn, yn, hnsn, hPn, hxn, _⟩ := hcoords n (by omega)
    set q : ℚ := xn - x
    have hq_eq : q = -((W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ)) / (W (n : ℤ) : ℚ) ^ 2 := by
      dsimp only [q]; rw [hxn]; ring
    have hWn_ne : W (n : ℤ) ≠ 0 := hW n (by omega)
    have hWnp1_ne : W ((n : ℤ) + 1) ≠ 0 := hW ((n : ℤ) + 1) (by omega)
    have hWnm1_ne : W ((n : ℤ) - 1) ≠ 0 := hW ((n : ℤ) - 1) (by omega)
    have hq_ne : q ≠ 0 := by
      rw [hq_eq]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hWnp1_ne)
        (Int.cast_ne_zero.mpr hWnm1_ne))) (pow_ne_zero 2 (Int.cast_ne_zero.mpr hWn_ne))
    have hqeq' : q = -(Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ)^2)) := by
      simpa only [Rat.divInt_eq_div, Int.cast_mul, Int.cast_pow, neg_div] using hq_eq
    rw [← Rat.den_neg_eq_den, ← hqeq']
    have hfac_le := rat_den_factorization_le (p := p) hq_ne
    -- Bound -padicValRat p (xn - x)
    have hval_xn : xn ≠ 0 → -padicValRat p xn ≤ 2 * (M : ℤ) + (C₁ : ℤ) + 2 * (n : ℤ) := by
      intro hxn0
      have hPn' : n • P' = φ (n • P) := (map_nsmul φ n P).symm
      rw [hPn] at hPn'
      have hxn'_ne : u ^ 2 * xn ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu_ne) hxn0
      have hbound' := hC₁ n (by omega) (u ^ 2 * xn) (u ^ 3 * yn) _ hPn' hxn'_ne
      rw [padicValRat.mul (pow_ne_zero 2 hu_ne) hxn0, padicValRat.pow u, hvu] at hbound'
      omega
    have hval_q : -padicValRat p q ≤ (C : ℤ) + 2 * (n : ℤ) := by
      dsimp only [q]
      by_cases hxn0 : xn = 0
      · rw [hxn0, zero_sub, padicValRat.neg]; omega
      by_cases hx0 : x = 0
      · rw [hx0, sub_zero]; have := hval_xn hxn0; omega
      have hq_ne' : xn + -x ≠ 0 := by
        dsimp only [q] at hq_ne
        rwa [← sub_eq_add_neg]
      have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := xn) (r := -x) hq_ne'
      rw [← sub_eq_add_neg, padicValRat.neg] at hmin
      have := hval_xn hxn0
      omega
    omega
  · exact ⟨0, fun n _ => by rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _⟩

end SilvermanEDSR1H2R1H2

namespace SilvermanOldDenominators

open EllipticDivisibilitySequence Finset Real

private theorem noAdjacent {W : ℤ → ℤ} (hw : IsEllipticSequence W) (h1 : W 1=1)
    {p : ℕ} (hp : p.Prime) (h3 : ¬p ∣ (W 3).natAbs) (n : ℕ) (hn : 0<n) :
    ¬ (p ∣ (W (n:ℤ)).natAbs ∧ p ∣ (W (↑(n+1):ℤ)).natAbs) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let z (a : ℤ) : ZMod p := W a
  have zero (a : ℤ) : z a=0 ↔ p ∣ (W a).natAbs := by
    change ((W a : ℤ) : ZMod p)=0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have one : z 1=1 := by simp [z,h1]
  have three : z 3≠0 := fun e ↦ h3 ((zero 3).mp e)
  have advance (a : ℤ) (h : z a≠0) (e : z (a+1)=0) : z (a+2)≠0 := by
    intro f
    have rel := hw a 2 1
    norm_num only [IsEllipticNet.rel,add_zero,h1,mul_one,
      show (2:ℤ)+1=3 by decide,show (2:ℤ)-1=1 by decide] at rel
    have v := congrArg (fun b : ℤ ↦ (b : ZMod p)) rel
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_zero] at v
    change z (a+2)*z (a-2) - z (a+1)*z (a-1)*z 2*z 2 + z 3*z a*z a = 0 at v
    simp [f,e,three,h] at v
  have step (k : ℕ) : ¬ (z ((k:ℤ)+1)=0 ∧ z ((k:ℤ)+2)=0) := by
    induction k with
    | zero => simp [one]
    | succ k ih =>
      intro h
      have e : z ((k:ℤ)+2)=0 := by simpa [Nat.cast_succ,add_assoc] using h.1
      have a : z ((k:ℤ)+1)≠0 := fun eq ↦ ih ⟨eq,e⟩
      have f := advance ((k:ℤ)+1) a (by simpa [add_assoc] using e)
      exact f (by simpa only [Nat.cast_succ] using h.2)
  cases n with
  | zero => omega
  | succ k =>
    intro ⟨a,b⟩
    exact step k ⟨by simpa using (zero _).mpr a,by simpa [Nat.cast_succ,add_assoc] using (zero _).mpr b⟩

/-- An old prime can be charged to an immediate proper divisor, apart
from its valuation in the index itself. -/
private theorem oldCharge {w : ℕ → ℕ} {p r n k : ℕ}
    (_hr : 0 < r) (hk : 0 < k) (hkn : k < n) (hpk : p ∣ w k) (hpn : p ∣ w n)
    (rank : ∀ m, 0 < m → (p ∣ w m ↔ r ∣ m))
    (lift : ∀ a : ℕ, 0 < a → (w (r*a)).factorization p =
        (w r).factorization p + a.factorization p) :
    ∃ q ∈ Finset.Icc 2 n, (w n).factorization p ≤
      n.factorization p + (w (n/q)).factorization p := by
  have hn : 0 < n := hk.trans hkn
  have rk : r ≤ k := Nat.le_of_dvd hk ((rank k hk).mp hpk)
  obtain ⟨a,ha⟩ := (rank n hn).mp hpn
  have a1 : 1 < a := by
    by_contra! h
    interval_cases a <;> simp_all
    omega
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨b,hb⟩ := dq
  have bp : 0 < b := by by_contra! h; simp_all
  have qn : q ≤ n := (Nat.le_of_dvd (by omega : 0 < a) ⟨b,hb⟩).trans
    (Nat.le_of_dvd hn ⟨r,by simpa [Nat.mul_comm] using ha⟩)
  have quo : n/q = r*b := by
    rw [ha,hb,show r*(q*b)=(r*b)*q by ring,Nat.mul_div_cancel _ pq.pos]
  have v := lift a (by omega)
  have small := lift b bp
  have va := (Nat.factorization_le_iff_dvd (by omega : a ≠ 0) hn.ne').mpr
    (show a ∣ n from ⟨r,by simpa [Nat.mul_comm] using ha⟩) p
  refine ⟨q,Finset.mem_Icc.mpr ⟨pq.two_le,qn⟩,?_⟩
  rw [quo,small]
  rw [←ha] at v
  omega

private theorem weight_le_log (z : ℕ) (U : Finset ℕ) :
    ∑ p ∈ U, (z.factorization p : ℝ) * log p ≤ log z := by
  classical
  rw [Real.log_nat_eq_sum_factorization z, Finsupp.sum, Nat.support_factorization]
  let f (p : ℕ) : ℝ := (z.factorization p : ℝ) * log p
  have hs : ∑ p ∈ U ∩ z.primeFactors, f p = ∑ p ∈ U, f p := by
    apply sum_subset inter_subset_left
    intro p hp hn
    have hnot : p ∉ z.primeFactors := fun hz => hn (mem_inter.mpr ⟨hp, hz⟩)
    have hz : z.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rwa [Nat.support_factorization]
    simp [f, hz]
  change ∑ p ∈ U, f p ≤ ∑ p ∈ z.primeFactors, f p
  rw [← hs]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg p))

private def wardQuotient (W : ℤ → ℤ) (n : ℕ) : ℚ :=
  Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2)

private theorem den_formula {W : ℤ → ℤ} {n : ℕ} (hn : W (n : ℤ) ≠ 0) :
    (wardQuotient W n).den =
      (W (n : ℤ)).natAbs ^ 2 /
        Nat.gcd ((W (n : ℤ)).natAbs ^ 2)
          ((W ((n : ℤ) + 1)).natAbs * (W ((n : ℤ) - 1)).natAbs) := by
  simp only [wardQuotient, Rat.den_divInt, pow_ne_zero 2 hn, if_false, Int.gcd_def,
    Int.natAbs_mul, Int.natAbs_pow]

private theorem den_factor_good {W : ℤ → ℤ} (hw : IsNonsingularEDS W)
    (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    {p : ℕ} (hp : p.Prime) (h3 : ¬ p ∣ (W 3).natAbs) {n : ℕ} (hn : 0 < n) :
    (wardQuotient W n).den.factorization p = 2 * (W (n : ℤ)).natAbs.factorization p := by
  by_cases he : n = 1
  · subst n
    have hW1 : W ((1 : ℕ) : ℤ) = 1 := hw.2.1
    rw [den_formula (by rw [hW1]; decide), hW1]
    simp
  have ht : W (n : ℤ) ≠ 0 := hnz _ (by omega)
  let g := Nat.gcd ((W (n : ℤ)).natAbs ^ 2)
      ((W ((n : ℤ) + 1)).natAbs * (W ((n : ℤ) - 1)).natAbs)
  have hg : ¬ p ∣ g := by
    intro hpg
    have a : p ∣ (W (n : ℤ)).natAbs := hp.dvd_of_dvd_pow (hpg.trans (Nat.gcd_dvd_left _ _))
    rcases hp.dvd_mul.mp (hpg.trans (Nat.gcd_dvd_right _ _)) with plus | minus
    · exact noAdjacent hw.1.1 hw.2.1 hp h3 n hn ⟨a, by simpa using plus⟩
    · have hm := noAdjacent hw.1.1 hw.2.1 hp h3 (n - 1) (by omega)
      have cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have add : n - 1 + 1 = n := by omega
      exact hm ⟨by rwa [cast], by rwa [add]⟩
  rw [den_formula ht]
  change (((W (n : ℤ)).natAbs ^ 2) / g).factorization p = _
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_not_dvd hg, Nat.sub_zero, Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul]
  norm_num

private theorem old_den_bound (W : ℤ → ℤ) (hw : IsNonsingularEDS W)
    (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ p ∈ (wardQuotient W n).den.primeFactors.filter
        (fun p => p ∣ ∏ k ∈ Ico 1 n, (W (k : ℤ)).natAbs),
        ((wardQuotient W n).den.factorization p : ℝ) * log p) ≤
      B * n + ∑ j ∈ Icc 2 n, log (wardQuotient W (n / j)).den := by
  classical
  let w (n : ℕ) := (W (n : ℤ)).natAbs
  let d (n : ℕ) := (wardQuotient W n).den
  let weight (z p : ℕ) : ℝ := (z.factorization p : ℝ) * log p
  have weight_nonneg (z p : ℕ) : 0 ≤ weight z p :=
    mul_nonneg (by positivity) (log_natCast_nonneg p)
  obtain ⟨S₀, ranks⟩ := goodPrimeRanks W hw hnz
  let S := S₀ ∪ (W 3).natAbs.primeFactors
  choose C hC using SilvermanEDSR1H2R1H2.localDenBound W hw hnz
  let b (p : ℕ) : ℝ := ((C p : ℝ) + 2) * log p
  have b_nonneg (p : ℕ) : 0 ≤ b p :=
    mul_nonneg (by positivity) (log_natCast_nonneg p)
  let B : ℝ := 2 + ∑ p ∈ S, b p
  refine ⟨B, add_nonneg (by norm_num) (sum_nonneg fun p _ => b_nonneg p), ?_⟩
  intro n hn
  let U := (d n).primeFactors.filter (fun p => p ∣ ∏ k ∈ Ico 1 n, w k)
  let G := U \ S
  let T := U ∩ S
  let J := Icc 2 n
  change ∑ p ∈ U, weight (d n) p ≤ B * (n : ℝ) + ∑ j ∈ J, log (d (n / j))
  have npos : 0 < n := by omega
  have nreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have w3ne : (W 3).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 3 (by decide))
  have single (p : ℕ) (hpG : p ∈ G) :
      weight (d n) p ≤ 2 * weight n p + ∑ j ∈ J, weight (d (n / j)) p := by
    obtain ⟨hpU, hpS⟩ := mem_sdiff.mp hpG
    obtain ⟨hpf, hpOld⟩ := mem_filter.mp hpU
    have pp := Nat.prime_of_mem_primeFactors hpf
    have pd := Nat.dvd_of_mem_primeFactors hpf
    have hwn : W (n : ℤ) ≠ 0 := hnz _ (by omega)
    have dd : d n ∣ w n ^ 2 := by
      change (wardQuotient W n).den ∣ _
      rw [den_formula hwn]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have pn : p ∣ w n := pp.dvd_of_dvd_pow (pd.trans dd)
    obtain ⟨k, hk, pk⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff w).mp hpOld
    obtain ⟨hk1, hkn⟩ := mem_Ico.mp hk
    have out₀ : p ∉ S₀ := fun hp => hpS (mem_union_left _ hp)
    have h3 : ¬ p ∣ (W 3).natAbs := fun hp =>
      hpS (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pp, hp, w3ne⟩))
    obtain ⟨r, hr, rank, lift⟩ := ranks p out₀ pp ⟨n, npos, pn⟩
    obtain ⟨j, hj, charge⟩ := oldCharge hr (by omega) hkn pk pn rank lift
    have jm : 0 < n / j := Nat.div_pos (mem_Icc.mp hj).2 (by have := (mem_Icc.mp hj).1; omega)
    have v : (d n).factorization p ≤ 2 * n.factorization p + (d (n / j)).factorization p := by
      change (wardQuotient W n).den.factorization p ≤
        2 * n.factorization p + (wardQuotient W (n / j)).den.factorization p
      rw [den_factor_good hw hnz pp h3 npos, den_factor_good hw hnz pp h3 jm]
      change 2 * (w n).factorization p ≤
        2 * n.factorization p + 2 * (w (n / j)).factorization p
      omega
    have vr : ((d n).factorization p : ℝ) ≤
        2 * (n.factorization p : ℝ) + ((d (n / j)).factorization p : ℝ) := by
      exact_mod_cast v
    calc
      _ ≤ 2 * weight n p + weight (d (n / j)) p := by
        simpa only [weight, add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right vr (log_natCast_nonneg p)
      _ ≤ _ := add_le_add le_rfl (single_le_sum (fun i _ => weight_nonneg (d (n / i)) p) hj)
  have goodSum : ∑ p ∈ G, weight (d n) p ≤ 2 * log n + ∑ j ∈ J, log (d (n / j)) := by
    calc
      _ ≤ ∑ p ∈ G, (2 * weight n p + ∑ j ∈ J, weight (d (n / j)) p) :=
        sum_le_sum single
      _ = 2 * (∑ p ∈ G, weight n p) + ∑ j ∈ J, ∑ p ∈ G, weight (d (n / j)) p := by
        rw [sum_add_distrib, ← mul_sum, sum_comm (s := G) (t := J)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (weight_le_log n G) (by norm_num))
        (sum_le_sum fun j _ => weight_le_log (d (n / j)) G)
  have badSum : ∑ p ∈ T, weight (d n) p ≤ (∑ p ∈ S, b p) * (n : ℝ) := by
    calc
      _ ≤ ∑ p ∈ T, b p * (n : ℝ) := by
        apply sum_le_sum
        intro p _
        have v : ((d n).factorization p : ℝ) ≤ (C p : ℝ) + 2 * (n : ℝ) := by
          exact_mod_cast hC p n hn
        have v' : ((d n).factorization p : ℝ) ≤ ((C p : ℝ) + 2) * (n : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left nreal (show 0 ≤ (C p : ℝ) by positivity)]
        dsimp only [weight, b]
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right v' (log_natCast_nonneg p)
      _ ≤ ∑ p ∈ S, b p * (n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ =>
          mul_nonneg (b_nonneg p) (by positivity)
      _ = _ := (sum_mul ..).symm
  have hdis : Disjoint G T := by
    refine disjoint_left.mpr fun p hpG hpT => ?_
    exact (mem_sdiff.mp hpG).2 (mem_inter.mp hpT).2
  have hcover : G ∪ T = U := by
    ext p
    by_cases hp : p ∈ S <;> simp [G, T, hp]
  have parts : (∑ p ∈ G, weight (d n) p) + ∑ p ∈ T, weight (d n) p =
      ∑ p ∈ U, weight (d n) p := by rw [← sum_union hdis, hcover]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by positivity)
  rw [← parts]
  dsimp only [B]
  linarith only [goodSum, badSum, hlog]

end SilvermanOldDenominators

theorem OMA.solution : OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3.H1 :=
  SilvermanOldDenominators.old_den_bound
