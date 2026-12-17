import OMAReductions.R_oeis_a231631_R1
import Mathlib

/-!
# Step H1 of `oeis-a231631.R1`: finite range `3 ≤ n ≤ 1000`

For every `3 ≤ n ≤ 1000`, we exhibit a witness `0 < k < n` such that:
1. `(k : ℝ) < Real.sqrt n * Real.log n` (deduced from `exp 1 < 3` and `k^2 < 4n` / small cases), and
2. `Nat.factorial k * (n - k) + 1` is prime, certified via Pocklington's theorem using
   a factored divisor `F ∣ N - 1` with `N ≤ F ^ 2` and explicit modular inverses verified
   across pure-kernel `rfl` chunks.
-/

namespace OMA.Sol_a231631_H1

private def fastModPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | fuel + 1, a, e, m =>
    match e with
    | 0 => 1 % m
    | _ =>
      let h := fastModPow fuel a (e / 65536) m
      let h256 := (h ^ 256) % m
      let h65536 := (h256 ^ 256) % m
      let r := e % 65536
      let d1 := (a ^ (r / 4096)) % m
      let d2 := (d1 ^ 16 * a ^ ((r / 256) % 16)) % m
      let d3 := (d2 ^ 16 * a ^ ((r / 16) % 16)) % m
      let d4 := (d3 ^ 16 * a ^ (r % 16)) % m
      (h65536 * d4) % m

private lemma mod_pow_mod (x k m : ℕ) : (x % m) ^ k % m = x ^ k % m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private lemma shift16_add (a c1 c2 m : ℕ) :
    ((a ^ c1 % m) ^ 16 * a ^ c2) % m = a ^ (c1 * 16 + c2) % m := by
  rw [Nat.mul_mod, mod_pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]

private lemma fastModPow_eq (fuel a e m : ℕ) : fastModPow fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    cases e with
    | zero => simp [fastModPow]
    | succ e' =>
      set e := e' + 1
      change (let h := fastModPow fuel a (e / 65536) m
        let h256 := (h ^ 256) % m
        let h65536 := (h256 ^ 256) % m
        let r := e % 65536
        let d1 := (a ^ (r / 4096)) % m
        let d2 := (d1 ^ 16 * a ^ ((r / 256) % 16)) % m
        let d3 := (d2 ^ 16 * a ^ ((r / 16) % 16)) % m
        let d4 := (d3 ^ 16 * a ^ (r % 16)) % m
        (h65536 * d4) % m) = a ^ e % m
      dsimp only
      rw [ih (e / 65536)]
      set r := e % 65536
      have hh256 : ((a ^ (e / 65536) % m) ^ 256) % m = a ^ (256 * (e / 65536)) % m := by
        rw [mod_pow_mod, ← pow_mul, mul_comm]
      have hh65536 : ((a ^ (256 * (e / 65536)) % m) ^ 256) % m = a ^ (65536 * (e / 65536)) % m := by
        rw [mod_pow_mod, ← pow_mul]
        congr 2; omega
      have hd2 : ((a ^ (r / 4096) % m) ^ 16 * a ^ ((r / 256) % 16)) % m =
          a ^ ((r / 4096) * 16 + (r / 256) % 16) % m := shift16_add _ _ _ _
      have hd3 : ((a ^ ((r / 4096) * 16 + (r / 256) % 16) % m) ^ 16 * a ^ ((r / 16) % 16)) % m =
          a ^ (((r / 4096) * 16 + (r / 256) % 16) * 16 + (r / 16) % 16) % m := shift16_add _ _ _ _
      have hd4 : ((a ^ (((r / 4096) * 16 + (r / 256) % 16) * 16 + (r / 16) % 16) % m) ^ 16 * a ^ (r % 16)) % m =
          a ^ r % m := by
        rw [shift16_add]; congr 2; omega
      rw [hh256, hh65536, hd2, hd3, hd4, ← Nat.mul_mod, ← pow_add]
      congr 2; omega

private def noFactorAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, d, q =>
    match Nat.ble (d * d) q with
    | false => true
    | true => (!(q % d == 0)) && noFactorAux count (d + 1) q

private lemma noFactorAux_sound : ∀ count d q p : ℕ,
    noFactorAux count d q = true →
    p.Prime → p ∣ q → p * p ≤ q → d ≤ p → p < d + count → False := by
  intro count
  induction count with
  | zero => intro d q p _ _ _ _ hdp hpd; omega
  | succ count ih =>
    intro d q p hnf hp hpdvd hpsq hdp hpd
    have hble : Nat.ble (d * d) q = true := Nat.ble_eq.mpr (le_trans (Nat.mul_le_mul hdp hdp) hpsq)
    simp only [noFactorAux, hble, Bool.and_eq_true, Bool.not_eq_true'] at hnf
    by_cases heq : d = p
    · subst heq
      have h0 : (q % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpdvd)
      rw [h0] at hnf
      exact Bool.false_ne_true hnf.1.symm
    · exact ih (d + 1) q p hnf.2 hp hpdvd hpsq (by omega) (by omega)

private lemma prime_of_noFactor {q : ℕ} (hq1 : 1 < q) (hq2 : q < 1024)
    (hnf : noFactorAux 32 2 q = true) : q.Prime := by
  by_contra hnp
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ q := Nat.minFac_dvd q
  have hpsq : p * p ≤ q := by
    have h := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at h
  have hlt : p < 34 := by nlinarith
  exact noFactorAux_sound 32 2 q p hnf hp hpdvd hpsq hp.two_le (by omega)

private structure QFactor where
  q : ℕ
  e : ℕ
  inv : ℕ

private def prodPow : List QFactor → ℕ
  | [] => 1
  | x :: rest => x.q ^ x.e * prodPow rest

private def checkSorted : List QFactor → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Nat.blt x.q y.q && checkSorted (y :: rest)

private lemma mem_dvd_prodPow : ∀ {qs : List QFactor} {x : QFactor},
    x ∈ qs → x.q ^ x.e ∣ prodPow qs := by
  intro qs x hx
  induction qs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hy) _

private lemma coprime_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ (ys : List QFactor),
      (∀ z ∈ ys, z.q.Prime ∧ q < z.q) →
      ∀ e : ℕ, Nat.Coprime (q ^ e) (prodPow ys) := by
  intro ys hys e
  induction ys with
  | nil => simp [prodPow]
  | cons y ys ih =>
    have hy := hys y (by simp)
    have hcop_y : Nat.Coprime (q ^ e) (y.q ^ y.e) :=
      ((Nat.coprime_primes hq hy.1).mpr (by omega)).pow _ _
    exact Nat.Coprime.mul_right hcop_y (ih fun z hz => hys z (by simp [hz]))

private lemma checkSorted_tail_lt : ∀ {x : QFactor} {ys : List QFactor},
    checkSorted (x :: ys) = true → ∀ z ∈ ys, x.q < z.q := by
  intro x ys h z hz
  induction ys generalizing x with
  | nil => simp at hz
  | cons y ys ih =>
    simp only [checkSorted, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hzy
    · exact h.1
    · exact lt_trans h.1 (ih h.2 hzy)

private lemma dvd_prod_of_sorted : ∀ (qs : List QFactor) (M : ℕ),
    checkSorted qs = true →
    (∀ x ∈ qs, x.q.Prime ∧ x.q ^ x.e ∣ M) →
    prodPow qs ∣ M := by
  intro qs
  induction qs with
  | nil => intro _ _ _; simp [prodPow]
  | cons x rest ih =>
    intro M hs hx
    have hrest : checkSorted rest = true := by
      cases rest with
      | nil => rfl
      | cons y ys =>
        simp only [checkSorted, Bool.and_eq_true] at hs
        exact hs.2
    have ih' := ih M hrest fun z hz => hx z (List.mem_cons_of_mem x hz)
    have hx1 := hx x (by simp)
    have hlt := checkSorted_tail_lt hs
    have hcop : Nat.Coprime (x.q ^ x.e) (prodPow rest) :=
      coprime_prodPow hx1.1 rest (fun z hz => ⟨(hx z (List.mem_cons_of_mem x hz)).1, hlt z hz⟩) x.e
    exact hcop.mul_dvd_of_dvd_of_dvd hx1.2 ih'

private lemma pocklington_prime {N a : ℕ} {qs : List QFactor}
    (hN2 : 2 < N)
    (hs : checkSorted qs = true)
    (hqs : ∀ x ∈ qs, 1 < x.q ∧ x.q < 1024 ∧ noFactorAux 32 2 x.q = true ∧ 0 < x.e ∧
      1 ≤ fastModPow 9 a ((N - 1) / x.q) N ∧
      ((fastModPow 9 a ((N - 1) / x.q) N - 1) * x.inv) % N = 1)
    (hF_dvd : prodPow qs ∣ N - 1)
    (hF_sq : N ≤ prodPow qs * prodPow qs)
    (hfermat : fastModPow 9 a (N - 1) N = 1) : N.Prime := by
  by_contra hnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := Nat.minFac_dvd N
  have hp_sq : p * p ≤ N := by
    have h := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at h
  have : Fact p.Prime := ⟨hp⟩
  have hmod_fermat : a ^ (N - 1) % N = 1 := by
    rwa [← fastModPow_eq 9]
  have hz_fermat : (a : ZMod p) ^ (N - 1) = 1 := by
    have hdiv : a ^ (N - 1) = N * (a ^ (N - 1) / N) + 1 := by
      have h := Nat.div_add_mod (a ^ (N - 1)) N
      rw [hmod_fermat] at h
      exact h.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((N * (a ^ (N - 1) / N) + 1 : ℕ) : ZMod p) :=
      congrArg Nat.cast hdiv
    push_cast at hcast
    have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpdvd
    rw [hNp, zero_mul, zero_add] at hcast
    exact hcast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N - 1 ≠ 0)] at hz_fermat
    exact one_ne_zero hz_fermat.symm
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  let M := orderOf (a : ZMod p)
  have hM_dvd_p : M ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hM_dvd_N : M ∣ N - 1 := orderOf_dvd_of_pow_eq_one hz_fermat
  have hF_dvd_p : prodPow qs ∣ p - 1 := by
    refine dvd_prod_of_sorted qs (p - 1) hs ?_
    intro x hx
    obtain ⟨hx1, hx1024, hnf, _, hy_pos, hxinv⟩ := hqs x hx
    have hxp : x.q.Prime := prime_of_noFactor hx1 hx1024 hnf
    have hx_dvd : x.q ^ x.e ∣ N - 1 := (mem_dvd_prodPow hx).trans hF_dvd
    set y := fastModPow 9 a ((N - 1) / x.q) N
    have hy_eq : a ^ ((N - 1) / x.q) % N = y := (fastModPow_eq 9 _ _ _).symm
    have hnot_p : ¬ p ∣ y - 1 := by
      intro hp_y
      have hp_mul : p ∣ (y - 1) * x.inv := dvd_mul_of_dvd_left hp_y x.inv
      have hp_mod : p ∣ ((y - 1) * x.inv) % N :=
        Nat.dvd_mod_iff hpdvd |>.mpr hp_mul
      rw [hxinv] at hp_mod
      exact hp.not_dvd_one hp_mod
    have hzy_ne : ((y : ℕ) : ZMod p) ≠ 1 := by
      intro h1
      have hsub : (((y - 1 : ℕ) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hy_pos, Nat.cast_one, h1, sub_self]
      exact hnot_p ((ZMod.natCast_eq_zero_iff (y - 1) p).mp hsub)
    have hza_ne : (a : ZMod p) ^ ((N - 1) / x.q) ≠ 1 := by
      have hdiv : a ^ ((N - 1) / x.q) = N * (a ^ ((N - 1) / x.q) / N) + y := by
        have h := Nat.div_add_mod (a ^ ((N - 1) / x.q)) N
        rw [hy_eq] at h
        exact h.symm
      have hcast : ((a ^ ((N - 1) / x.q) : ℕ) : ZMod p) =
          ((N * (a ^ ((N - 1) / x.q) / N) + y : ℕ) : ZMod p) :=
        congrArg Nat.cast hdiv
      push_cast at hcast
      have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpdvd
      rw [hNp, zero_mul, zero_add] at hcast
      rw [hcast]
      exact hzy_ne
    have hnot_M : ¬ M ∣ (N - 1) / x.q := by
      intro hd
      exact hza_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
    obtain ⟨k, hk⟩ := hM_dvd_N
    have hnq : ¬ x.q ∣ k := by
      intro hqk
      obtain ⟨k', rfl⟩ := hqk
      have hdv : (N - 1) / x.q = M * k' := by
        rw [hk, mul_left_comm, Nat.mul_div_cancel_left _ hxp.pos]
      exact hnot_M ⟨k', hdv⟩
    have hcop : Nat.Coprime (x.q ^ x.e) k :=
      (hxp.coprime_iff_not_dvd.mpr hnq).pow_left x.e
    have hxqM : x.q ^ x.e ∣ M := hcop.dvd_of_dvd_mul_right (hk ▸ hx_dvd)
    exact ⟨hxp, hxqM.trans hM_dvd_p⟩
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hF_lt_p : prodPow qs < p := lt_of_le_of_lt (Nat.le_of_dvd hp1_pos hF_dvd_p) (by omega)
  have hF2_lt : prodPow qs * prodPow qs < p * p := Nat.mul_lt_mul'' hF_lt_p hF_lt_p
  omega

private structure Witness where
  n : ℕ
  k : ℕ
  a : ℕ
  qs : List QFactor

private def checkWitness (w : Witness) : Bool :=
  let N := Nat.factorial w.k * (w.n - w.k) + 1
  let F := prodPow w.qs
  Nat.blt 0 w.k && Nat.blt w.k w.n &&
  (match Nat.blt w.n 9 with
   | true =>
     match w.n with
     | 4 => w.k == 2
     | 6 => w.k == 3
     | _ => Nat.blt (w.k * w.k) w.n
   | false => Nat.blt (w.k * w.k) (4 * w.n)) &&
  Nat.blt 2 N &&
  checkSorted w.qs &&
  Nat.blt 0 F &&
  ((N - 1) % F == 0) &&
  Nat.ble N (F * F) &&
  (fastModPow 9 w.a (N - 1) N == 1) &&
  w.qs.all (fun x => Nat.blt 1 x.q && Nat.blt x.q 1024 && noFactorAux 32 2 x.q &&
    Nat.blt 0 x.e &&
    Nat.ble 1 (fastModPow 9 w.a ((N - 1) / x.q) N) &&
    (((fastModPow 9 w.a ((N - 1) / x.q) N - 1) * x.inv) % N == 1))

private lemma real_log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h

private lemma real_log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact h1
  have h3 : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h3

private lemma real_log_six_gt_three_halves : (3 / 2 : ℝ) < Real.log 6 := by
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  linarith [real_log_two_gt_half, real_log_three_gt_one]

private lemma real_log_nine_gt_two : (2 : ℝ) < Real.log 9 := by
  have h9 : (9 : ℝ) = 3 * 3 := by norm_num
  rw [h9, Real.log_mul (by norm_num) (by norm_num)]
  linarith [real_log_three_gt_one]

private lemma checkWitness_sound (w : Witness) (hw : checkWitness w = true) (h3 : 3 ≤ w.n) :
    0 < w.k ∧ w.k < w.n ∧ (w.k : ℝ) < Real.sqrt w.n * Real.log w.n ∧
      (Nat.factorial w.k * (w.n - w.k) + 1).Prime := by
  simp only [checkWitness, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq,
    List.all_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkpos, hklt⟩, hbound⟩, hN2⟩, hsort⟩, _⟩, hFdvd⟩, hFsq⟩, hferm⟩, hqs⟩
  refine ⟨hkpos, hklt, ?_, ?_⟩
  · by_cases h9 : w.n < 9
    · have hb9 : Nat.blt w.n 9 = true := Nat.blt_eq.mpr h9
      rw [hb9] at hbound
      by_cases h4 : w.n = 4
      · have h4' : w.k = 2 := by simpa [h4] using hbound
        rw [h4, h4']
        have hsq : Real.sqrt (4 : ℝ) = 2 := by norm_num
        rw [Nat.cast_ofNat, Nat.cast_ofNat, hsq]
        have hl4 : (1 : ℝ) < Real.log 4 := by
          have : (4 : ℝ) = 2 * 2 := by norm_num
          rw [this, Real.log_mul (by norm_num) (by norm_num)]
          linarith [real_log_two_gt_half]
        linarith
      · by_cases h6 : w.n = 6
        · have h6' : w.k = 3 := by simpa [h6] using hbound
          rw [h6, h6']
          have hsq : (2 : ℝ) < Real.sqrt (6 : ℝ) := by
            rw [Real.lt_sqrt (by norm_num)]; norm_num
          have h1 : (3 / 2 : ℝ) < Real.log 6 := real_log_six_gt_three_halves
          push_cast
          nlinarith
        · have hlt : w.k * w.k < w.n := by
            cases hn : w.n with
            | zero => omega
            | succ m =>
              rcases (by omega : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 7) with rfl | rfl | rfl | rfl <;>
                simp only [hn, Nat.blt_eq] at hbound <;> exact hbound
          have hkR : (w.k : ℝ) < Real.sqrt (w.n : ℝ) := by
            rw [Real.lt_sqrt (Nat.cast_nonneg _)]
            have : w.k ^ 2 < w.n := by rw [sq]; exact hlt
            exact_mod_cast this
          have hlog : (1 : ℝ) < Real.log (w.n : ℝ) :=
            lt_of_lt_of_le real_log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast h3))
          nlinarith [Real.sqrt_nonneg (w.n : ℝ)]
    · have hb9 : Nat.blt w.n 9 = false := Bool.eq_false_iff.mpr (fun h => h9 (Nat.blt_eq.mp h))
      rw [hb9] at hbound
      dsimp only at hbound
      rw [Nat.blt_eq] at hbound
      have hkR : (w.k : ℝ) < 2 * Real.sqrt (w.n : ℝ) := by
        have hsq : (w.k : ℝ) ^ 2 < (2 * Real.sqrt (w.n : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have : w.k ^ 2 < 4 * w.n := by rw [sq]; exact hbound
          exact_mod_cast this
        nlinarith [Real.sqrt_nonneg (w.n : ℝ), (Nat.cast_nonneg w.k : (0 : ℝ) ≤ w.k)]
      have hlog : (2 : ℝ) < Real.log (w.n : ℝ) :=
        lt_of_lt_of_le real_log_nine_gt_two (Real.log_le_log (by norm_num) (by exact_mod_cast (show 9 ≤ w.n by omega)))
      nlinarith [Real.sqrt_nonneg (w.n : ℝ)]
  · exact pocklington_prime hN2 hsort
      (fun x hx => by
        have h := hqs x hx
        exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩)
      (Nat.dvd_of_mod_eq_zero hFdvd) hFsq hferm

private def checkBatch : ℕ → List Witness → Bool
  | _, [] => true
  | i, w :: rest => (w.n == i) && checkWitness w && checkBatch (i + 1) rest

private lemma checkBatch_sound : ∀ (ws : List Witness) (base : ℕ),
    checkBatch base ws = true →
    ∀ n, base ≤ n → n < base + ws.length → 3 ≤ n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (k : ℝ) < Real.sqrt n * Real.log n ∧
      (Nat.factorial k * (n - k) + 1).Prime := by
  intro ws
  induction ws with
  | nil => intro base _ n hlo hhi _; simp at hhi; omega
  | cons w rest ih =>
    intro base hb n hlo hhi h3
    simp only [checkBatch, Bool.and_eq_true, beq_iff_eq] at hb
    by_cases hn : n = base
    · subst hn
      obtain ⟨h1, h2, h3', h4⟩ := checkWitness_sound w hb.1.2 (hb.1.1 ▸ h3)
      rw [hb.1.1] at h2 h3' h4
      exact ⟨w.k, h1, h2, h3', h4⟩
    · rw [List.length_cons] at hhi
      exact ih (base + 1) hb.2 n (by omega) (by omega) h3

private def batch0 : List Witness := [
  ⟨3, 1, 2, [⟨2, 1, 1⟩]⟩,
  ⟨4, 2, 2, [⟨2, 2, 2⟩]⟩,
  ⟨5, 1, 2, [⟨2, 2, 2⟩]⟩,
  ⟨6, 3, 2, [⟨2, 1, 9⟩, ⟨3, 2, 16⟩]⟩,
  ⟨7, 1, 3, [⟨2, 1, 3⟩, ⟨3, 1, 1⟩]⟩,
  ⟨8, 2, 2, [⟨2, 2, 6⟩]⟩,
  ⟨9, 3, 2, [⟨2, 2, 18⟩, ⟨3, 2, 3⟩]⟩,
  ⟨10, 2, 3, [⟨2, 4, 8⟩]⟩,
  ⟨11, 1, 2, [⟨2, 1, 5⟩, ⟨5, 1, 4⟩]⟩,
  ⟨12, 4, 5, [⟨2, 6, 96⟩]⟩
]

private lemma ok0 : checkBatch 3 batch0 = true := by rfl

private def batch1 : List Witness := [
  ⟨13, 1, 2, [⟨2, 2, 6⟩]⟩,
  ⟨14, 3, 2, [⟨2, 1, 33⟩, ⟨3, 1, 54⟩, ⟨11, 1, 50⟩]⟩,
  ⟨15, 3, 5, [⟨2, 3, 36⟩, ⟨3, 2, 21⟩]⟩,
  ⟨16, 2, 2, [⟨2, 2, 14⟩, ⟨7, 1, 2⟩]⟩,
  ⟨17, 1, 3, [⟨2, 4, 8⟩]⟩,
  ⟨18, 4, 10, [⟨2, 4, 168⟩, ⟨3, 1, 69⟩]⟩,
  ⟨19, 1, 2, [⟨2, 1, 9⟩, ⟨3, 2, 16⟩]⟩,
  ⟨20, 2, 2, [⟨2, 2, 18⟩, ⟨3, 2, 3⟩]⟩,
  ⟨21, 3, 6, [⟨2, 2, 54⟩, ⟨3, 3, 51⟩]⟩,
  ⟨22, 2, 3, [⟨2, 3, 20⟩]⟩
]

private lemma ok1 : checkBatch 13 batch1 = true := by rfl

private def batch2 : List Witness := [
  ⟨23, 1, 5, [⟨2, 1, 11⟩, ⟨11, 1, 1⟩]⟩,
  ⟨24, 3, 3, [⟨2, 1, 63⟩, ⟨3, 2, 6⟩]⟩,
  ⟨25, 2, 5, [⟨2, 1, 23⟩, ⟨23, 1, 2⟩]⟩,
  ⟨26, 3, 2, [⟨2, 1, 69⟩, ⟨3, 1, 60⟩, ⟨23, 1, 64⟩]⟩,
  ⟨27, 6, 11, [⟨2, 4, 7560⟩, ⟨3, 3, 2609⟩]⟩,
  ⟨28, 2, 2, [⟨2, 2, 26⟩, ⟨13, 1, 46⟩]⟩,
  ⟨29, 1, 2, [⟨2, 2, 14⟩, ⟨7, 1, 2⟩]⟩,
  ⟨30, 3, 2, [⟨2, 1, 81⟩, ⟨3, 4, 19⟩]⟩,
  ⟨31, 1, 3, [⟨2, 1, 15⟩, ⟨3, 1, 22⟩]⟩,
  ⟨32, 2, 2, [⟨2, 2, 30⟩, ⟨3, 1, 4⟩]⟩
]

private lemma ok2 : checkBatch 23 batch2 = true := by rfl

private def batch3 : List Witness := [
  ⟨33, 3, 2, [⟨2, 2, 90⟩, ⟨3, 2, 104⟩]⟩,
  ⟨34, 6, 13, [⟨2, 6, 10080⟩, ⟨3, 2, 8778⟩]⟩,
  ⟨35, 2, 2, [⟨2, 1, 33⟩, ⟨3, 1, 54⟩, ⟨11, 1, 50⟩]⟩,
  ⟨36, 3, 3, [⟨2, 1, 99⟩, ⟨3, 2, 163⟩]⟩,
  ⟨37, 1, 2, [⟨2, 2, 18⟩, ⟨3, 2, 3⟩]⟩,
  ⟨38, 2, 5, [⟨2, 3, 36⟩, ⟨3, 2, 21⟩]⟩,
  ⟨39, 6, 7, [⟨2, 4, 11880⟩, ⟨3, 3, 10845⟩]⟩,
  ⟨40, 3, 3, [⟨2, 1, 111⟩, ⟨3, 1, 87⟩, ⟨37, 1, 189⟩]⟩,
  ⟨41, 1, 3, [⟨2, 3, 20⟩]⟩,
  ⟨42, 5, 13, [⟨2, 3, 2220⟩, ⟨3, 1, 4140⟩, ⟨5, 1, 3489⟩]⟩
]

private lemma ok3 : checkBatch 33 batch3 = true := by rfl

private def batch4 : List Witness := [
  ⟨43, 1, 3, [⟨2, 1, 21⟩, ⟨3, 1, 16⟩, ⟨7, 1, 14⟩]⟩,
  ⟨44, 6, 7, [⟨2, 5, 13680⟩, ⟨3, 2, 27265⟩]⟩,
  ⟨45, 5, 7, [⟨2, 6, 2400⟩, ⟨3, 1, 2420⟩]⟩,
  ⟨46, 2, 3, [⟨2, 3, 44⟩, ⟨11, 1, 65⟩]⟩,
  ⟨47, 1, 5, [⟨2, 1, 23⟩, ⟨23, 1, 2⟩]⟩,
  ⟨48, 3, 6, [⟨2, 1, 135⟩, ⟨3, 3, 9⟩]⟩,
  ⟨49, 3, 5, [⟨2, 2, 138⟩, ⟨3, 1, 53⟩, ⟨23, 1, 32⟩]⟩,
  ⟨50, 2, 5, [⟨2, 5, 48⟩]⟩,
  ⟨51, 4, 11, [⟨2, 3, 564⟩, ⟨3, 1, 623⟩, ⟨47, 1, 1062⟩]⟩,
  ⟨52, 2, 2, [⟨2, 2, 50⟩, ⟨5, 2, 72⟩]⟩
]

private lemma ok4 : checkBatch 43 batch4 = true := by rfl

private def batch5 : List Witness := [
  ⟨53, 1, 2, [⟨2, 2, 26⟩, ⟨13, 1, 46⟩]⟩,
  ⟨54, 3, 5, [⟨2, 1, 153⟩, ⟨3, 2, 210⟩]⟩,
  ⟨55, 2, 2, [⟨2, 1, 53⟩, ⟨53, 1, 36⟩]⟩,
  ⟨56, 2, 6, [⟨2, 2, 54⟩, ⟨3, 3, 51⟩]⟩,
  ⟨57, 6, 21, [⟨2, 4, 18360⟩, ⟨3, 3, 34782⟩]⟩,
  ⟨58, 2, 3, [⟨2, 4, 56⟩]⟩,
  ⟨59, 1, 2, [⟨2, 1, 29⟩, ⟨29, 1, 20⟩]⟩,
  ⟨60, 11, 29, [⟨2, 8, 977961600⟩, ⟨3, 4, 317517769⟩, ⟨5, 2, 101510281⟩]⟩,
  ⟨61, 1, 2, [⟨2, 2, 30⟩, ⟨3, 1, 4⟩]⟩,
  ⟨62, 5, 22, [⟨2, 3, 3420⟩, ⟨3, 2, 3624⟩, ⟨5, 1, 3423⟩]⟩
]

private lemma ok5 : checkBatch 53 batch5 = true := by rfl

private def batch6 : List Witness := [
  ⟨63, 5, 13, [⟨2, 4, 3480⟩, ⟨3, 1, 4471⟩, ⟨5, 1, 640⟩]⟩,
  ⟨64, 3, 6, [⟨2, 1, 183⟩, ⟨3, 1, 272⟩, ⟨61, 1, 8⟩]⟩,
  ⟨65, 2, 3, [⟨2, 1, 63⟩, ⟨3, 2, 6⟩]⟩,
  ⟨66, 3, 2, [⟨2, 1, 189⟩, ⟨3, 3, 143⟩]⟩,
  ⟨67, 1, 2, [⟨2, 1, 33⟩, ⟨3, 1, 54⟩, ⟨11, 1, 50⟩]⟩,
  ⟨68, 5, 13, [⟨2, 3, 3780⟩, ⟨3, 3, 2087⟩]⟩,
  ⟨69, 3, 5, [⟨2, 2, 198⟩, ⟨3, 2, 11⟩]⟩,
  ⟨70, 2, 3, [⟨2, 3, 68⟩, ⟨17, 1, 77⟩]⟩,
  ⟨71, 1, 7, [⟨2, 1, 35⟩, ⟨5, 1, 67⟩]⟩,
  ⟨72, 6, 17, [⟨2, 5, 23760⟩, ⟨3, 3, 23103⟩]⟩
]

private lemma ok6 : checkBatch 63 batch6 = true := by rfl

private def batch7 : List Witness := [
  ⟨73, 1, 5, [⟨2, 3, 36⟩, ⟨3, 2, 21⟩]⟩,
  ⟨74, 7, 17, [⟨2, 4, 168840⟩, ⟨3, 2, 335⟩, ⟨5, 1, 166138⟩]⟩,
  ⟨75, 3, 5, [⟨2, 4, 216⟩, ⟨3, 3, 222⟩]⟩,
  ⟨76, 2, 2, [⟨2, 2, 74⟩, ⟨37, 1, 10⟩]⟩,
  ⟨77, 2, 6, [⟨2, 1, 75⟩, ⟨3, 1, 39⟩, ⟨5, 2, 138⟩]⟩,
  ⟨78, 4, 5, [⟨2, 4, 888⟩, ⟨3, 1, 382⟩]⟩,
  ⟨79, 1, 3, [⟨2, 1, 39⟩, ⟨3, 1, 18⟩, ⟨13, 1, 14⟩]⟩,
  ⟨80, 2, 5, [⟨2, 2, 78⟩, ⟨3, 1, 100⟩, ⟨13, 1, 28⟩]⟩,
  ⟨81, 6, 11, [⟨2, 4, 27000⟩, ⟨3, 3, 40687⟩]⟩,
  ⟨82, 4, 10, [⟨2, 4, 936⟩, ⟨3, 2, 1210⟩]⟩
]

private lemma ok7 : checkBatch 73 batch7 = true := by rfl

private def batch8 : List Witness := [
  ⟨83, 1, 2, [⟨2, 1, 41⟩, ⟨41, 1, 28⟩]⟩,
  ⟨84, 3, 3, [⟨2, 1, 243⟩, ⟨3, 5, 409⟩]⟩,
  ⟨85, 2, 5, [⟨2, 1, 83⟩, ⟨83, 1, 7⟩]⟩,
  ⟨86, 3, 7, [⟨2, 1, 249⟩, ⟨3, 1, 452⟩, ⟨83, 1, 271⟩]⟩,
  ⟨87, 4, 5, [⟨2, 3, 996⟩, ⟨3, 1, 768⟩, ⟨83, 1, 1210⟩]⟩,
  ⟨88, 2, 2, [⟨2, 2, 86⟩, ⟨43, 1, 150⟩]⟩,
  ⟨89, 1, 3, [⟨2, 3, 44⟩, ⟨11, 1, 65⟩]⟩,
  ⟨90, 3, 2, [⟨2, 1, 261⟩, ⟨3, 2, 194⟩, ⟨29, 1, 231⟩]⟩,
  ⟨91, 2, 2, [⟨2, 1, 89⟩, ⟨89, 1, 60⟩]⟩,
  ⟨92, 2, 2, [⟨2, 2, 90⟩, ⟨3, 2, 104⟩]⟩
]

private lemma ok8 : checkBatch 83 batch8 = true := by rfl

private def batch9 : List Witness := [
  ⟨93, 3, 2, [⟨2, 2, 270⟩, ⟨3, 3, 317⟩]⟩,
  ⟨94, 3, 2, [⟨2, 1, 273⟩, ⟨3, 1, 533⟩, ⟨7, 1, 253⟩]⟩,
  ⟨95, 6, 11, [⟨2, 4, 32040⟩, ⟨3, 2, 34375⟩, ⟨5, 1, 6993⟩]⟩,
  ⟨96, 7, 29, [⟨2, 4, 224280⟩, ⟨3, 2, 391611⟩, ⟨5, 1, 61543⟩]⟩,
  ⟨97, 1, 5, [⟨2, 5, 48⟩]⟩,
  ⟨98, 2, 5, [⟨2, 6, 96⟩]⟩,
  ⟨99, 3, 5, [⟨2, 6, 288⟩]⟩,
  ⟨100, 2, 2, [⟨2, 2, 98⟩, ⟨7, 2, 44⟩]⟩,
  ⟨101, 1, 2, [⟨2, 2, 50⟩, ⟨5, 2, 72⟩]⟩,
  ⟨102, 7, 23, [⟨2, 4, 239400⟩, ⟨3, 2, 399⟩, ⟨5, 2, 147010⟩]⟩
]

private lemma ok9 : checkBatch 93 batch9 = true := by rfl

private def batch10 : List Witness := [
  ⟨103, 1, 5, [⟨2, 1, 51⟩, ⟨3, 1, 15⟩, ⟨17, 1, 74⟩]⟩,
  ⟨104, 3, 3, [⟨2, 1, 303⟩, ⟨3, 1, 334⟩, ⟨101, 1, 301⟩]⟩,
  ⟨105, 3, 2, [⟨2, 2, 306⟩, ⟨3, 2, 182⟩]⟩,
  ⟨106, 3, 2, [⟨2, 1, 309⟩, ⟨3, 1, 290⟩, ⟨103, 1, 226⟩]⟩,
  ⟨107, 1, 2, [⟨2, 1, 53⟩, ⟨53, 1, 36⟩]⟩,
  ⟨108, 3, 3, [⟨2, 1, 315⟩, ⟨3, 2, 14⟩, ⟨5, 1, 487⟩]⟩,
  ⟨109, 1, 6, [⟨2, 2, 54⟩, ⟨3, 3, 51⟩]⟩,
  ⟨110, 3, 11, [⟨2, 1, 321⟩, ⟨3, 1, 273⟩, ⟨107, 1, 88⟩]⟩,
  ⟨111, 5, 13, [⟨2, 4, 6360⟩, ⟨3, 1, 11077⟩, ⟨5, 1, 409⟩]⟩,
  ⟨112, 4, 7, [⟨2, 5, 1296⟩, ⟨3, 4, 1349⟩]⟩
]

private lemma ok10 : checkBatch 103 batch10 = true := by rfl

private def batch11 : List Witness := [
  ⟨113, 1, 3, [⟨2, 4, 56⟩]⟩,
  ⟨114, 6, 11, [⟨2, 6, 38880⟩, ⟨3, 5, 41391⟩]⟩,
  ⟨115, 2, 2, [⟨2, 1, 113⟩, ⟨113, 1, 76⟩]⟩,
  ⟨116, 2, 6, [⟨2, 2, 114⟩, ⟨3, 1, 31⟩, ⟨19, 1, 155⟩]⟩,
  ⟨117, 4, 5, [⟨2, 3, 1356⟩, ⟨3, 1, 2212⟩, ⟨113, 1, 249⟩]⟩,
  ⟨118, 2, 3, [⟨2, 3, 116⟩, ⟨29, 1, 123⟩]⟩,
  ⟨119, 5, 14, [⟨2, 4, 6840⟩, ⟨3, 2, 3918⟩]⟩,
  ⟨120, 12, 17, [⟨2, 12, 25866086400⟩, ⟨3, 8, 25945920351⟩]⟩,
  ⟨121, 2, 7, [⟨2, 1, 119⟩, ⟨7, 1, 52⟩, ⟨17, 1, 206⟩]⟩,
  ⟨122, 2, 7, [⟨2, 4, 120⟩]⟩
]

private lemma ok11 : checkBatch 113 batch11 = true := by rfl

private def batch12 : List Witness := [
  ⟨123, 4, 11, [⟨2, 3, 1428⟩, ⟨3, 1, 2021⟩, ⟨7, 1, 770⟩]⟩,
  ⟨124, 3, 5, [⟨2, 1, 363⟩, ⟨3, 1, 578⟩, ⟨11, 2, 11⟩]⟩,
  ⟨125, 3, 6, [⟨2, 2, 366⟩, ⟨3, 1, 102⟩, ⟨61, 1, 214⟩]⟩,
  ⟨126, 3, 3, [⟨2, 1, 369⟩, ⟨3, 2, 139⟩, ⟨41, 1, 110⟩]⟩,
  ⟨127, 1, 3, [⟨2, 1, 63⟩, ⟨3, 2, 6⟩]⟩,
  ⟨128, 3, 3, [⟨2, 1, 375⟩, ⟨3, 1, 274⟩, ⟨5, 3, 732⟩]⟩,
  ⟨129, 3, 2, [⟨2, 2, 378⟩, ⟨3, 3, 495⟩]⟩,
  ⟨130, 2, 3, [⟨2, 8, 128⟩]⟩,
  ⟨131, 1, 2, [⟨2, 1, 65⟩, ⟨5, 1, 63⟩, ⟨13, 1, 110⟩]⟩,
  ⟨132, 5, 11, [⟨2, 3, 7620⟩, ⟨3, 1, 8031⟩, ⟨5, 1, 11917⟩, ⟨127, 1, 14000⟩]⟩
]

private lemma ok12 : checkBatch 123 batch12 = true := by rfl

private def batch13 : List Witness := [
  ⟨133, 2, 5, [⟨2, 1, 131⟩, ⟨131, 1, 11⟩]⟩,
  ⟨134, 3, 2, [⟨2, 1, 393⟩, ⟨3, 1, 660⟩, ⟨131, 1, 25⟩]⟩,
  ⟨135, 5, 23, [⟨2, 4, 7800⟩, ⟨3, 1, 14481⟩, ⟨5, 2, 15462⟩]⟩,
  ⟨136, 2, 2, [⟨2, 2, 134⟩, ⟨67, 1, 18⟩]⟩,
  ⟨137, 1, 3, [⟨2, 3, 68⟩, ⟨17, 1, 77⟩]⟩,
  ⟨138, 3, 3, [⟨2, 1, 405⟩, ⟨3, 4, 43⟩]⟩,
  ⟨139, 1, 2, [⟨2, 1, 69⟩, ⟨3, 1, 60⟩, ⟨23, 1, 64⟩]⟩,
  ⟨140, 2, 5, [⟨2, 2, 138⟩, ⟨3, 1, 53⟩, ⟨23, 1, 32⟩]⟩,
  ⟨141, 3, 2, [⟨2, 2, 414⟩, ⟨3, 2, 234⟩]⟩,
  ⟨142, 2, 3, [⟨2, 3, 140⟩, ⟨5, 1, 162⟩]⟩
]

private lemma ok13 : checkBatch 133 batch13 = true := by rfl

private def batch14 : List Witness := [
  ⟨143, 2, 3, [⟨2, 1, 141⟩, ⟨3, 1, 203⟩, ⟨47, 1, 145⟩]⟩,
  ⟨144, 4, 11, [⟨2, 5, 1680⟩, ⟨3, 1, 3063⟩]⟩,
  ⟨145, 3, 2, [⟨2, 2, 426⟩, ⟨3, 1, 73⟩, ⟨71, 1, 286⟩]⟩,
  ⟨146, 3, 2, [⟨2, 1, 429⟩, ⟨3, 1, 199⟩, ⟨11, 1, 500⟩]⟩,
  ⟨147, 4, 5, [⟨2, 3, 1716⟩, ⟨3, 1, 3343⟩, ⟨11, 1, 2907⟩]⟩,
  ⟨148, 2, 2, [⟨2, 2, 146⟩, ⟨73, 1, 254⟩]⟩,
  ⟨149, 1, 2, [⟨2, 2, 74⟩, ⟨37, 1, 10⟩]⟩,
  ⟨150, 3, 2, [⟨2, 1, 441⟩, ⟨3, 2, 112⟩, ⟨7, 2, 439⟩]⟩,
  ⟨151, 1, 6, [⟨2, 1, 75⟩, ⟨3, 1, 39⟩, ⟨5, 2, 138⟩]⟩,
  ⟨152, 8, 11, [⟨2, 11, 2903040⟩, ⟨3, 4, 5037880⟩]⟩
]

private lemma ok14 : checkBatch 143 batch14 = true := by rfl

private def batch15 : List Witness := [
  ⟨153, 5, 19, [⟨2, 5, 8880⟩, ⟨3, 1, 945⟩, ⟨5, 1, 10963⟩]⟩,
  ⟨154, 3, 2, [⟨2, 1, 453⟩, ⟨3, 1, 476⟩, ⟨151, 1, 72⟩]⟩,
  ⟨155, 2, 5, [⟨2, 1, 153⟩, ⟨3, 2, 210⟩]⟩,
  ⟨156, 3, 7, [⟨2, 1, 459⟩, ⟨3, 3, 17⟩]⟩,
  ⟨157, 1, 5, [⟨2, 2, 78⟩, ⟨3, 1, 100⟩, ⟨13, 1, 28⟩]⟩,
  ⟨158, 2, 10, [⟨2, 3, 156⟩, ⟨3, 1, 241⟩]⟩,
  ⟨159, 3, 5, [⟨2, 3, 468⟩, ⟨3, 2, 107⟩]⟩,
  ⟨160, 2, 2, [⟨2, 2, 158⟩, ⟨79, 1, 148⟩]⟩,
  ⟨161, 4, 7, [⟨2, 3, 1884⟩, ⟨3, 1, 154⟩, ⟨157, 1, 3425⟩]⟩,
  ⟨162, 4, 5, [⟨2, 4, 1896⟩, ⟨3, 1, 2172⟩, ⟨79, 1, 1569⟩]⟩
]

private lemma ok15 : checkBatch 153 batch15 = true := by rfl

private def batch16 : List Witness := [
  ⟨163, 1, 2, [⟨2, 1, 81⟩, ⟨3, 4, 19⟩]⟩,
  ⟨164, 3, 5, [⟨2, 1, 483⟩, ⟨3, 1, 47⟩, ⟨7, 1, 553⟩]⟩,
  ⟨165, 11, 41, [⟨2, 9, 3073593600⟩, ⟨3, 4, 604145033⟩, ⟨5, 2, 3167207334⟩]⟩,
  ⟨166, 4, 11, [⟨2, 4, 1944⟩, ⟨3, 5, 1962⟩]⟩,
  ⟨167, 1, 5, [⟨2, 1, 83⟩, ⟨83, 1, 7⟩]⟩,
  ⟨168, 3, 6, [⟨2, 1, 495⟩, ⟨3, 2, 292⟩, ⟨5, 1, 540⟩]⟩,
  ⟨169, 3, 7, [⟨2, 2, 498⟩, ⟨3, 1, 895⟩, ⟨83, 1, 374⟩]⟩,
  ⟨170, 2, 10, [⟨2, 4, 168⟩, ⟨3, 1, 69⟩]⟩,
  ⟨171, 3, 11, [⟨2, 4, 504⟩, ⟨3, 2, 211⟩]⟩,
  ⟨172, 8, 11, [⟨2, 9, 3306240⟩, ⟨3, 2, 3725320⟩]⟩
]

private lemma ok16 : checkBatch 163 batch16 = true := by rfl

private def batch17 : List Witness := [
  ⟨173, 1, 2, [⟨2, 2, 86⟩, ⟨43, 1, 150⟩]⟩,
  ⟨174, 9, 17, [⟨2, 7, 29937600⟩, ⟨3, 5, 45718167⟩]⟩,
  ⟨175, 2, 2, [⟨2, 1, 173⟩, ⟨173, 1, 116⟩]⟩,
  ⟨176, 2, 2, [⟨2, 2, 174⟩, ⟨3, 1, 273⟩, ⟨29, 1, 15⟩]⟩,
  ⟨177, 4, 5, [⟨2, 3, 2076⟩, ⟨3, 1, 2825⟩, ⟨173, 1, 3154⟩]⟩,
  ⟨178, 2, 3, [⟨2, 5, 176⟩]⟩,
  ⟨179, 1, 2, [⟨2, 1, 89⟩, ⟨89, 1, 60⟩]⟩,
  ⟨180, 3, 3, [⟨2, 1, 531⟩, ⟨3, 2, 948⟩, ⟨59, 1, 767⟩]⟩,
  ⟨181, 1, 2, [⟨2, 2, 90⟩, ⟨3, 2, 104⟩]⟩,
  ⟨182, 4, 5, [⟨2, 4, 2136⟩, ⟨3, 1, 3385⟩, ⟨89, 1, 184⟩]⟩
]

private lemma ok17 : checkBatch 173 batch17 = true := by rfl

private def batch18 : List Witness := [
  ⟨183, 4, 5, [⟨2, 3, 2148⟩, ⟨3, 1, 2394⟩, ⟨179, 1, 3818⟩]⟩,
  ⟨184, 3, 3, [⟨2, 1, 543⟩, ⟨3, 1, 810⟩, ⟨181, 1, 109⟩]⟩,
  ⟨185, 2, 6, [⟨2, 1, 183⟩, ⟨3, 1, 272⟩, ⟨61, 1, 8⟩]⟩,
  ⟨186, 9, 13, [⟨2, 7, 32114880⟩, ⟨3, 5, 3607901⟩]⟩,
  ⟨187, 5, 11, [⟨2, 4, 10920⟩, ⟨3, 1, 11717⟩, ⟨5, 1, 7116⟩]⟩,
  ⟨188, 2, 2, [⟨2, 2, 186⟩, ⟨3, 1, 29⟩, ⟨31, 1, 233⟩]⟩,
  ⟨189, 3, 2, [⟨2, 2, 558⟩, ⟨3, 2, 412⟩]⟩,
  ⟨190, 3, 2, [⟨2, 1, 561⟩, ⟨3, 1, 737⟩, ⟨11, 1, 1005⟩]⟩,
  ⟨191, 1, 19, [⟨2, 1, 95⟩, ⟨5, 1, 186⟩, ⟨19, 1, 15⟩]⟩,
  ⟨192, 4, 7, [⟨2, 5, 2256⟩, ⟨3, 1, 271⟩]⟩
]

private lemma ok18 : checkBatch 183 batch18 = true := by rfl

private def batch19 : List Witness := [
  ⟨193, 1, 5, [⟨2, 6, 96⟩]⟩,
  ⟨194, 4, 11, [⟨2, 4, 2280⟩, ⟨3, 1, 1601⟩, ⟨5, 1, 3213⟩]⟩,
  ⟨195, 3, 5, [⟨2, 7, 576⟩]⟩,
  ⟨196, 2, 2, [⟨2, 2, 194⟩, ⟨97, 1, 26⟩]⟩,
  ⟨197, 1, 2, [⟨2, 2, 98⟩, ⟨7, 2, 44⟩]⟩,
  ⟨198, 3, 2, [⟨2, 1, 585⟩, ⟨3, 2, 640⟩, ⟨5, 1, 594⟩]⟩,
  ⟨199, 1, 3, [⟨2, 1, 99⟩, ⟨3, 2, 163⟩]⟩,
  ⟨200, 2, 5, [⟨2, 2, 198⟩, ⟨3, 2, 11⟩]⟩,
  ⟨201, 4, 17, [⟨2, 3, 2364⟩, ⟨3, 1, 897⟩, ⟨197, 1, 3298⟩]⟩,
  ⟨202, 2, 3, [⟨2, 4, 200⟩, ⟨5, 2, 305⟩]⟩
]

private lemma ok19 : checkBatch 193 batch19 = true := by rfl

private def batch20 : List Witness := [
  ⟨203, 3, 11, [⟨2, 4, 600⟩, ⟨3, 1, 610⟩]⟩,
  ⟨204, 4, 7, [⟨2, 6, 2400⟩, ⟨3, 1, 2420⟩]⟩,
  ⟨205, 3, 2, [⟨2, 2, 606⟩, ⟨3, 1, 1140⟩, ⟨101, 1, 540⟩]⟩,
  ⟨206, 2, 7, [⟨2, 3, 204⟩, ⟨3, 1, 118⟩]⟩,
  ⟨207, 7, 13, [⟨2, 7, 504000⟩, ⟨3, 2, 203927⟩]⟩,
  ⟨208, 3, 3, [⟨2, 1, 615⟩, ⟨3, 1, 778⟩, ⟨5, 1, 397⟩, ⟨41, 1, 971⟩]⟩,
  ⟨209, 3, 2, [⟨2, 2, 618⟩, ⟨3, 1, 724⟩, ⟨103, 1, 422⟩]⟩,
  ⟨210, 8, 13, [⟨2, 8, 4072320⟩, ⟨3, 2, 6620453⟩, ⟨5, 1, 7313842⟩]⟩,
  ⟨211, 1, 2, [⟨2, 1, 105⟩, ⟨3, 1, 145⟩, ⟨5, 1, 2⟩]⟩,
  ⟨212, 2, 2, [⟨2, 2, 210⟩, ⟨3, 1, 287⟩, ⟨5, 1, 368⟩]⟩
]

private lemma ok20 : checkBatch 203 batch20 = true := by rfl

private def batch21 : List Witness := [
  ⟨213, 11, 13, [⟨2, 9, 4031596800⟩, ⟨3, 4, 2475636871⟩, ⟨5, 2, 589161624⟩]⟩,
  ⟨214, 9, 13, [⟨2, 7, 37195200⟩, ⟨3, 4, 26560199⟩]⟩,
  ⟨215, 8, 13, [⟨2, 7, 4173120⟩, ⟨3, 4, 2484209⟩]⟩,
  ⟨216, 3, 3, [⟨2, 1, 639⟩, ⟨3, 2, 594⟩, ⟨71, 1, 1227⟩]⟩,
  ⟨217, 2, 7, [⟨2, 1, 215⟩, ⟨5, 1, 188⟩, ⟨43, 1, 144⟩]⟩,
  ⟨218, 2, 5, [⟨2, 4, 216⟩, ⟨3, 3, 222⟩]⟩,
  ⟨219, 3, 10, [⟨2, 4, 648⟩, ⟨3, 4, 310⟩]⟩,
  ⟨220, 3, 6, [⟨2, 1, 651⟩, ⟨3, 1, 900⟩, ⟨7, 1, 791⟩]⟩,
  ⟨221, 2, 15, [⟨2, 1, 219⟩, ⟨3, 1, 203⟩, ⟨73, 1, 294⟩]⟩,
  ⟨222, 4, 10, [⟨2, 4, 2616⟩, ⟨3, 1, 110⟩, ⟨109, 1, 1956⟩]⟩
]

private lemma ok21 : checkBatch 213 batch21 = true := by rfl

private def batch22 : List Witness := [
  ⟨223, 1, 3, [⟨2, 1, 111⟩, ⟨3, 1, 87⟩, ⟨37, 1, 189⟩]⟩,
  ⟨224, 3, 3, [⟨2, 1, 663⟩, ⟨3, 1, 326⟩, ⟨13, 1, 869⟩]⟩,
  ⟨225, 9, 11, [⟨2, 10, 39191040⟩, ⟨3, 7, 25603330⟩]⟩,
  ⟨226, 2, 3, [⟨2, 6, 224⟩]⟩,
  ⟨227, 1, 2, [⟨2, 1, 113⟩, ⟨113, 1, 76⟩]⟩,
  ⟨228, 8, 13, [⟨2, 9, 4435200⟩, ⟨3, 2, 356433⟩]⟩,
  ⟨229, 1, 6, [⟨2, 2, 114⟩, ⟨3, 1, 31⟩, ⟨19, 1, 155⟩]⟩,
  ⟨230, 2, 13, [⟨2, 3, 228⟩, ⟨3, 1, 44⟩]⟩,
  ⟨231, 4, 7, [⟨2, 3, 2724⟩, ⟨3, 1, 491⟩, ⟨227, 1, 3591⟩]⟩,
  ⟨232, 2, 2, [⟨2, 2, 230⟩, ⟨5, 1, 53⟩, ⟨23, 1, 325⟩]⟩
]

private lemma ok22 : checkBatch 223 batch22 = true := by rfl

private def batch23 : List Witness := [
  ⟨233, 1, 3, [⟨2, 3, 116⟩, ⟨29, 1, 123⟩]⟩,
  ⟨234, 4, 11, [⟨2, 4, 2760⟩, ⟨3, 1, 113⟩, ⟨5, 1, 571⟩]⟩,
  ⟨235, 2, 2, [⟨2, 1, 233⟩, ⟨233, 1, 156⟩]⟩,
  ⟨236, 3, 13, [⟨2, 1, 699⟩, ⟨3, 1, 596⟩, ⟨233, 1, 385⟩]⟩,
  ⟨237, 7, 11, [⟨2, 5, 579600⟩, ⟨3, 2, 291181⟩, ⟨5, 2, 286705⟩]⟩,
  ⟨238, 5, 13, [⟨2, 3, 13980⟩, ⟨3, 1, 14834⟩, ⟨5, 1, 618⟩, ⟨233, 1, 3834⟩]⟩,
  ⟨239, 1, 7, [⟨2, 1, 119⟩, ⟨7, 1, 52⟩, ⟨17, 1, 206⟩]⟩,
  ⟨240, 3, 3, [⟨2, 1, 711⟩, ⟨3, 2, 214⟩, ⟨79, 1, 804⟩]⟩,
  ⟨241, 1, 7, [⟨2, 4, 120⟩]⟩,
  ⟨242, 16, 38, [⟨2, 16, 2364275257344000⟩, ⟨3, 6, 2857230448522473⟩, ⟨5, 3, 2528221799058592⟩]⟩
]

private lemma ok23 : checkBatch 233 batch23 = true := by rfl

private def batch24 : List Witness := [
  ⟨243, 4, 5, [⟨2, 3, 2868⟩, ⟨3, 1, 2735⟩, ⟨239, 1, 3722⟩]⟩,
  ⟨244, 3, 3, [⟨2, 1, 723⟩, ⟨3, 1, 247⟩, ⟨241, 1, 161⟩]⟩,
  ⟨245, 2, 3, [⟨2, 1, 243⟩, ⟨3, 5, 409⟩]⟩,
  ⟨246, 3, 3, [⟨2, 1, 729⟩, ⟨3, 6, 859⟩]⟩,
  ⟨247, 2, 2, [⟨2, 1, 245⟩, ⟨5, 1, 115⟩, ⟨7, 2, 448⟩]⟩,
  ⟨248, 3, 6, [⟨2, 1, 735⟩, ⟨3, 1, 1064⟩, ⟨5, 1, 132⟩, ⟨7, 2, 698⟩]⟩,
  ⟨249, 4, 22, [⟨2, 3, 2940⟩, ⟨3, 1, 2052⟩, ⟨5, 1, 973⟩]⟩,
  ⟨250, 3, 2, [⟨2, 1, 741⟩, ⟨3, 1, 1001⟩, ⟨13, 1, 882⟩]⟩,
  ⟨251, 1, 6, [⟨2, 1, 125⟩, ⟨5, 3, 38⟩]⟩,
  ⟨252, 4, 7, [⟨2, 6, 2976⟩, ⟨3, 1, 4258⟩]⟩
]

private lemma ok24 : checkBatch 243 batch24 = true := by rfl

private def batch25 : List Witness := [
  ⟨253, 2, 5, [⟨2, 1, 251⟩, ⟨251, 1, 21⟩]⟩,
  ⟨254, 5, 7, [⟨2, 3, 14940⟩, ⟨3, 2, 24305⟩, ⟨5, 1, 26481⟩]⟩,
  ⟨255, 6, 13, [⟨2, 4, 89640⟩, ⟨3, 3, 16757⟩]⟩,
  ⟨256, 2, 2, [⟨2, 2, 254⟩, ⟨127, 1, 34⟩]⟩,
  ⟨257, 1, 3, [⟨2, 8, 128⟩]⟩,
  ⟨258, 3, 2, [⟨2, 1, 765⟩, ⟨3, 2, 215⟩, ⟨5, 1, 745⟩]⟩,
  ⟨259, 4, 7, [⟨2, 3, 3060⟩, ⟨3, 2, 2424⟩, ⟨5, 1, 4649⟩]⟩,
  ⟨260, 3, 5, [⟨2, 1, 771⟩, ⟨3, 1, 741⟩, ⟨257, 1, 1201⟩]⟩,
  ⟨261, 3, 2, [⟨2, 2, 774⟩, ⟨3, 2, 1124⟩, ⟨43, 1, 1158⟩]⟩,
  ⟨262, 2, 3, [⟨2, 3, 260⟩, ⟨5, 1, 152⟩]⟩
]

private lemma ok25 : checkBatch 253 batch25 = true := by rfl

private def batch26 : List Witness := [
  ⟨263, 1, 5, [⟨2, 1, 131⟩, ⟨131, 1, 11⟩]⟩,
  ⟨264, 3, 3, [⟨2, 1, 783⟩, ⟨3, 3, 1388⟩]⟩,
  ⟨265, 6, 19, [⟨2, 4, 93240⟩, ⟨3, 2, 158896⟩, ⟨5, 1, 167591⟩]⟩,
  ⟨266, 3, 3, [⟨2, 1, 789⟩, ⟨3, 1, 839⟩, ⟨263, 1, 1104⟩]⟩,
  ⟨267, 6, 7, [⟨2, 4, 93960⟩, ⟨3, 4, 96564⟩]⟩,
  ⟨268, 4, 10, [⟨2, 6, 3168⟩, ⟨3, 2, 2616⟩]⟩,
  ⟨269, 1, 2, [⟨2, 2, 134⟩, ⟨67, 1, 18⟩]⟩,
  ⟨270, 7, 13, [⟨2, 4, 662760⟩, ⟨3, 2, 969632⟩, ⟨5, 1, 1262118⟩, ⟨7, 1, 932249⟩]⟩,
  ⟨271, 1, 6, [⟨2, 1, 135⟩, ⟨3, 3, 9⟩]⟩,
  ⟨272, 2, 2, [⟨2, 2, 270⟩, ⟨3, 3, 317⟩]⟩
]

private lemma ok26 : checkBatch 263 batch26 = true := by rfl

private def batch27 : List Witness := [
  ⟨273, 3, 2, [⟨2, 2, 810⟩, ⟨3, 4, 61⟩]⟩,
  ⟨274, 3, 3, [⟨2, 1, 813⟩, ⟨3, 1, 630⟩, ⟨271, 1, 333⟩]⟩,
  ⟨275, 2, 2, [⟨2, 1, 273⟩, ⟨3, 1, 533⟩, ⟨7, 1, 253⟩]⟩,
  ⟨276, 4, 7, [⟨2, 7, 3264⟩]⟩,
  ⟨277, 1, 5, [⟨2, 2, 138⟩, ⟨3, 1, 53⟩, ⟨23, 1, 32⟩]⟩,
  ⟨278, 4, 5, [⟨2, 4, 3288⟩, ⟨3, 1, 4502⟩, ⟨137, 1, 2000⟩]⟩,
  ⟨279, 3, 11, [⟨2, 3, 828⟩, ⟨3, 2, 1633⟩]⟩,
  ⟨280, 2, 2, [⟨2, 2, 278⟩, ⟨139, 1, 260⟩]⟩,
  ⟨281, 1, 3, [⟨2, 3, 140⟩, ⟨5, 1, 162⟩]⟩,
  ⟨282, 4, 5, [⟨2, 4, 3336⟩, ⟨3, 1, 464⟩, ⟨139, 1, 6387⟩]⟩
]

private lemma ok27 : checkBatch 273 batch27 = true := by rfl

private def batch28 : List Witness := [
  ⟨283, 1, 3, [⟨2, 1, 141⟩, ⟨3, 1, 203⟩, ⟨47, 1, 145⟩]⟩,
  ⟨284, 10, 11, [⟨2, 9, 497145600⟩, ⟨3, 4, 15363434⟩]⟩,
  ⟨285, 3, 2, [⟨2, 2, 846⟩, ⟨3, 2, 144⟩, ⟨47, 1, 1244⟩]⟩,
  ⟨286, 2, 3, [⟨2, 3, 284⟩, ⟨71, 1, 138⟩]⟩,
  ⟨287, 2, 3, [⟨2, 1, 285⟩, ⟨3, 1, 534⟩, ⟨5, 1, 320⟩]⟩,
  ⟨288, 5, 13, [⟨2, 3, 16980⟩, ⟨3, 1, 281⟩, ⟨5, 1, 3354⟩, ⟨283, 1, 6341⟩]⟩,
  ⟨289, 4, 22, [⟨2, 3, 3420⟩, ⟨3, 2, 3624⟩, ⟨5, 1, 3423⟩]⟩,
  ⟨290, 2, 5, [⟨2, 6, 288⟩]⟩,
  ⟨291, 6, 14, [⟨2, 4, 102600⟩, ⟨3, 3, 127724⟩, ⟨5, 2, 139755⟩]⟩,
  ⟨292, 10, 17, [⟨2, 9, 511660800⟩, ⟨3, 5, 397642825⟩]⟩
]

private lemma ok28 : checkBatch 283 batch28 = true := by rfl

private def batch29 : List Witness := [
  ⟨293, 1, 2, [⟨2, 2, 146⟩, ⟨73, 1, 254⟩]⟩,
  ⟨294, 3, 2, [⟨2, 1, 873⟩, ⟨3, 2, 458⟩, ⟨97, 1, 263⟩]⟩,
  ⟨295, 2, 2, [⟨2, 1, 293⟩, ⟨293, 1, 196⟩]⟩,
  ⟨296, 3, 6, [⟨2, 1, 879⟩, ⟨3, 1, 169⟩, ⟨293, 1, 657⟩]⟩,
  ⟨297, 7, 13, [⟨2, 5, 730800⟩, ⟨3, 2, 1458558⟩, ⟨5, 2, 1128832⟩]⟩,
  ⟨298, 2, 3, [⟨2, 4, 296⟩, ⟨37, 1, 30⟩]⟩,
  ⟨299, 3, 5, [⟨2, 4, 888⟩, ⟨3, 1, 382⟩]⟩,
  ⟨300, 3, 5, [⟨2, 1, 891⟩, ⟨3, 4, 1718⟩]⟩,
  ⟨301, 2, 7, [⟨2, 1, 299⟩, ⟨13, 1, 511⟩]⟩,
  ⟨302, 2, 7, [⟨2, 3, 300⟩, ⟨3, 1, 208⟩, ⟨5, 2, 47⟩]⟩
]

private lemma ok29 : checkBatch 293 batch29 = true := by rfl

private def batch30 : List Witness := [
  ⟨303, 3, 11, [⟨2, 3, 900⟩, ⟨3, 2, 24⟩]⟩,
  ⟨304, 6, 19, [⟨2, 5, 107280⟩, ⟨3, 2, 31280⟩, ⟨5, 1, 160287⟩]⟩,
  ⟨305, 2, 3, [⟨2, 1, 303⟩, ⟨3, 1, 334⟩, ⟨101, 1, 301⟩]⟩,
  ⟨306, 9, 13, [⟨2, 7, 53887680⟩, ⟨3, 7, 9294666⟩]⟩,
  ⟨307, 1, 5, [⟨2, 1, 153⟩, ⟨3, 2, 210⟩]⟩,
  ⟨308, 2, 2, [⟨2, 2, 306⟩, ⟨3, 2, 182⟩]⟩,
  ⟨309, 4, 7, [⟨2, 3, 3660⟩, ⟨3, 1, 2337⟩, ⟨5, 1, 3995⟩]⟩,
  ⟨310, 2, 3, [⟨2, 3, 308⟩, ⟨7, 1, 483⟩]⟩,
  ⟨311, 1, 17, [⟨2, 1, 155⟩, ⟨5, 1, 80⟩, ⟨31, 1, 305⟩]⟩,
  ⟨312, 4, 5, [⟨2, 5, 3696⟩, ⟨3, 1, 6820⟩]⟩
]

private lemma ok30 : checkBatch 303 batch30 = true := by rfl

private def batch31 : List Witness := [
  ⟨313, 1, 10, [⟨2, 3, 156⟩, ⟨3, 1, 241⟩]⟩,
  ⟨314, 3, 2, [⟨2, 1, 933⟩, ⟨3, 1, 966⟩, ⟨311, 1, 326⟩]⟩,
  ⟨315, 3, 10, [⟨2, 4, 936⟩, ⟨3, 2, 1210⟩]⟩,
  ⟨316, 3, 6, [⟨2, 1, 939⟩, ⟨3, 1, 1415⟩, ⟨313, 1, 229⟩]⟩,
  ⟨317, 1, 2, [⟨2, 2, 158⟩, ⟨79, 1, 148⟩]⟩,
  ⟨318, 4, 7, [⟨2, 4, 3768⟩, ⟨3, 1, 4370⟩, ⟨157, 1, 4862⟩]⟩,
  ⟨319, 4, 13, [⟨2, 3, 3780⟩, ⟨3, 3, 2087⟩]⟩,
  ⟨320, 8, 11, [⟨2, 10, 6289920⟩, ⟨3, 3, 4665482⟩]⟩,
  ⟨321, 9, 17, [⟨2, 10, 56609280⟩, ⟨3, 5, 32555693⟩]⟩,
  ⟨322, 2, 3, [⟨2, 7, 320⟩]⟩
]

private lemma ok31 : checkBatch 313 batch31 = true := by rfl

private def batch32 : List Witness := [
  ⟨323, 2, 11, [⟨2, 1, 321⟩, ⟨3, 1, 273⟩, ⟨107, 1, 88⟩]⟩,
  ⟨324, 4, 13, [⟨2, 9, 3840⟩]⟩,
  ⟨325, 2, 5, [⟨2, 1, 323⟩, ⟨17, 1, 132⟩]⟩,
  ⟨326, 8, 11, [⟨2, 8, 6410880⟩, ⟨3, 3, 3217123⟩]⟩,
  ⟨327, 4, 10, [⟨2, 3, 3876⟩, ⟨3, 1, 134⟩, ⟨17, 1, 6588⟩]⟩,
  ⟨328, 2, 2, [⟨2, 2, 326⟩, ⟨163, 1, 566⟩]⟩,
  ⟨329, 10, 19, [⟨2, 8, 578793600⟩, ⟨3, 4, 553047465⟩, ⟨5, 2, 36458264⟩]⟩,
  ⟨330, 9, 17, [⟨2, 7, 58242240⟩, ⟨3, 5, 101883575⟩]⟩,
  ⟨331, 1, 2, [⟨2, 1, 165⟩, ⟨3, 1, 10⟩, ⟨5, 1, 310⟩]⟩,
  ⟨332, 2, 2, [⟨2, 2, 330⟩, ⟨3, 1, 121⟩, ⟨5, 1, 352⟩]⟩
]

private lemma ok32 : checkBatch 323 batch32 = true := by rfl

private def batch33 : List Witness := [
  ⟨333, 6, 11, [⟨2, 4, 117720⟩, ⟨3, 3, 95590⟩, ⟨5, 1, 145888⟩]⟩,
  ⟨334, 3, 2, [⟨2, 1, 993⟩, ⟨3, 1, 446⟩, ⟨331, 1, 1577⟩]⟩,
  ⟨335, 3, 5, [⟨2, 3, 996⟩, ⟨3, 1, 768⟩, ⟨83, 1, 1210⟩]⟩,
  ⟨336, 3, 3, [⟨2, 1, 999⟩, ⟨3, 3, 1729⟩]⟩,
  ⟨337, 1, 10, [⟨2, 4, 168⟩, ⟨3, 1, 69⟩]⟩,
  ⟨338, 2, 5, [⟨2, 5, 336⟩]⟩,
  ⟨339, 3, 5, [⟨2, 5, 1008⟩, ⟨3, 2, 1246⟩]⟩,
  ⟨340, 2, 2, [⟨2, 2, 338⟩, ⟨13, 2, 662⟩]⟩,
  ⟨341, 3, 2, [⟨2, 2, 1014⟩, ⟨3, 1, 1027⟩, ⟨13, 2, 1847⟩]⟩,
  ⟨342, 6, 17, [⟨2, 8, 120960⟩, ⟨3, 3, 85955⟩]⟩
]

private lemma ok33 : checkBatch 333 batch33 = true := by rfl

private def batch34 : List Witness := [
  ⟨343, 2, 5, [⟨2, 1, 341⟩, ⟨11, 1, 476⟩, ⟨31, 1, 255⟩]⟩,
  ⟨344, 4, 7, [⟨2, 5, 4080⟩, ⟨3, 1, 6408⟩]⟩,
  ⟨345, 3, 2, [⟨2, 2, 1026⟩, ⟨3, 3, 1434⟩]⟩,
  ⟨346, 4, 7, [⟨2, 4, 4104⟩, ⟨3, 3, 7120⟩]⟩,
  ⟨347, 1, 2, [⟨2, 1, 173⟩, ⟨173, 1, 116⟩]⟩,
  ⟨348, 5, 22, [⟨2, 3, 20580⟩, ⟨3, 1, 27684⟩, ⟨5, 1, 2265⟩, ⟨7, 3, 37332⟩]⟩,
  ⟨349, 1, 2, [⟨2, 2, 174⟩, ⟨3, 1, 273⟩, ⟨29, 1, 15⟩]⟩,
  ⟨350, 3, 2, [⟨2, 1, 1041⟩, ⟨3, 1, 544⟩, ⟨347, 1, 1554⟩]⟩,
  ⟨351, 3, 7, [⟨2, 3, 1044⟩, ⟨3, 2, 275⟩]⟩,
  ⟨352, 2, 2, [⟨2, 2, 350⟩, ⟨5, 2, 161⟩]⟩
]

private lemma ok34 : checkBatch 343 batch34 = true := by rfl

private def batch35 : List Witness := [
  ⟨353, 1, 3, [⟨2, 5, 176⟩]⟩,
  ⟨354, 7, 11, [⟨2, 4, 874440⟩, ⟨3, 2, 1329410⟩, ⟨5, 1, 1150304⟩, ⟨7, 1, 452477⟩]⟩,
  ⟨355, 3, 5, [⟨2, 6, 1056⟩]⟩,
  ⟨356, 2, 2, [⟨2, 2, 354⟩, ⟨3, 1, 160⟩, ⟨59, 1, 272⟩]⟩,
  ⟨357, 7, 11, [⟨2, 5, 882000⟩, ⟨3, 2, 156194⟩, ⟨5, 3, 803357⟩]⟩,
  ⟨358, 3, 2, [⟨2, 1, 1065⟩, ⟨3, 1, 1264⟩, ⟨5, 1, 1194⟩, ⟨71, 1, 183⟩]⟩,
  ⟨359, 1, 7, [⟨2, 1, 179⟩, ⟨179, 1, 187⟩]⟩,
  ⟨360, 3, 3, [⟨2, 1, 1071⟩, ⟨3, 2, 116⟩, ⟨7, 1, 1280⟩]⟩,
  ⟨361, 2, 11, [⟨2, 1, 359⟩, ⟨359, 1, 6⟩]⟩,
  ⟨362, 5, 13, [⟨2, 3, 21420⟩, ⟨3, 2, 119⟩, ⟨5, 1, 6875⟩]⟩
]

private lemma ok35 : checkBatch 353 batch35 = true := by rfl

private def batch36 : List Witness := [
  ⟨363, 3, 7, [⟨2, 4, 1080⟩, ⟨3, 3, 522⟩]⟩,
  ⟨364, 4, 14, [⟨2, 6, 4320⟩, ⟨3, 3, 6951⟩]⟩,
  ⟨365, 2, 5, [⟨2, 1, 363⟩, ⟨3, 1, 578⟩, ⟨11, 2, 11⟩]⟩,
  ⟨366, 3, 7, [⟨2, 1, 1089⟩, ⟨3, 2, 1411⟩, ⟨11, 2, 246⟩]⟩,
  ⟨367, 1, 6, [⟨2, 1, 183⟩, ⟨3, 1, 272⟩, ⟨61, 1, 8⟩]⟩,
  ⟨368, 2, 6, [⟨2, 2, 366⟩, ⟨3, 1, 102⟩, ⟨61, 1, 214⟩]⟩,
  ⟨369, 4, 23, [⟨2, 3, 4380⟩, ⟨3, 1, 2342⟩, ⟨5, 1, 2202⟩]⟩,
  ⟨370, 3, 5, [⟨2, 1, 1101⟩, ⟨3, 1, 1373⟩, ⟨367, 1, 955⟩]⟩,
  ⟨371, 2, 3, [⟨2, 1, 369⟩, ⟨3, 2, 139⟩, ⟨41, 1, 110⟩]⟩,
  ⟨372, 5, 11, [⟨2, 3, 22020⟩, ⟨3, 1, 31134⟩, ⟨5, 1, 37185⟩, ⟨367, 1, 17828⟩]⟩
]

private lemma ok36 : checkBatch 363 batch36 = true := by rfl

private def batch37 : List Witness := [
  ⟨373, 1, 2, [⟨2, 2, 186⟩, ⟨3, 1, 29⟩, ⟨31, 1, 233⟩]⟩,
  ⟨374, 5, 7, [⟨2, 3, 22140⟩, ⟨3, 3, 14069⟩]⟩,
  ⟨375, 10, 11, [⟨2, 8, 662256000⟩, ⟨3, 4, 1026429114⟩, ⟨5, 3, 443697274⟩]⟩,
  ⟨376, 3, 3, [⟨2, 1, 1119⟩, ⟨3, 1, 2140⟩, ⟨373, 1, 692⟩]⟩,
  ⟨377, 2, 3, [⟨2, 1, 375⟩, ⟨3, 1, 274⟩, ⟨5, 3, 732⟩]⟩,
  ⟨378, 3, 7, [⟨2, 1, 1125⟩, ⟨3, 2, 1264⟩, ⟨5, 3, 1012⟩]⟩,
  ⟨379, 1, 2, [⟨2, 1, 189⟩, ⟨3, 3, 143⟩]⟩,
  ⟨380, 2, 2, [⟨2, 2, 378⟩, ⟨3, 3, 495⟩]⟩,
  ⟨381, 3, 2, [⟨2, 2, 1134⟩, ⟨3, 4, 27⟩]⟩,
  ⟨382, 2, 6, [⟨2, 3, 380⟩, ⟨5, 1, 565⟩]⟩
]

private lemma ok37 : checkBatch 373 batch37 = true := by rfl

private def batch38 : List Witness := [
  ⟨383, 1, 5, [⟨2, 1, 191⟩, ⟨191, 1, 16⟩]⟩,
  ⟨384, 3, 19, [⟨2, 1, 1143⟩, ⟨3, 2, 1030⟩, ⟨127, 1, 1924⟩]⟩,
  ⟨385, 3, 2, [⟨2, 2, 1146⟩, ⟨3, 1, 1858⟩, ⟨191, 1, 920⟩]⟩,
  ⟨386, 2, 7, [⟨2, 8, 384⟩]⟩,
  ⟨387, 5, 7, [⟨2, 4, 22920⟩, ⟨3, 1, 6892⟩, ⟨5, 1, 25404⟩]⟩,
  ⟨388, 2, 2, [⟨2, 2, 386⟩, ⟨193, 1, 670⟩]⟩,
  ⟨389, 1, 2, [⟨2, 2, 194⟩, ⟨97, 1, 26⟩]⟩,
  ⟨390, 8, 11, [⟨2, 8, 7701120⟩, ⟨3, 2, 12901516⟩, ⟨5, 1, 9926561⟩]⟩,
  ⟨391, 13, 46, [⟨2, 11, 1176906931200⟩, ⟨3, 8, 1607351494592⟩]⟩,
  ⟨392, 5, 7, [⟨2, 3, 23220⟩, ⟨3, 3, 31032⟩]⟩
]

private lemma ok38 : checkBatch 383 batch38 = true := by rfl

private def batch39 : List Witness := [
  ⟨393, 3, 7, [⟨2, 2, 1170⟩, ⟨3, 2, 411⟩, ⟨5, 1, 959⟩]⟩,
  ⟨394, 3, 3, [⟨2, 1, 1173⟩, ⟨3, 1, 1136⟩, ⟨17, 1, 1851⟩]⟩,
  ⟨395, 2, 2, [⟨2, 1, 393⟩, ⟨3, 1, 660⟩, ⟨131, 1, 25⟩]⟩,
  ⟨396, 11, 17, [⟨2, 8, 7683984000⟩, ⟨3, 4, 5679600651⟩, ⟨5, 3, 15178290434⟩]⟩,
  ⟨397, 1, 5, [⟨2, 2, 198⟩, ⟨3, 2, 11⟩]⟩,
  ⟨398, 3, 2, [⟨2, 1, 1185⟩, ⟨3, 1, 635⟩, ⟨5, 1, 2171⟩, ⟨79, 1, 1344⟩]⟩,
  ⟨399, 3, 5, [⟨2, 3, 1188⟩, ⟨3, 3, 2136⟩]⟩,
  ⟨400, 2, 2, [⟨2, 2, 398⟩, ⟨199, 1, 372⟩]⟩,
  ⟨401, 1, 3, [⟨2, 4, 200⟩, ⟨5, 2, 305⟩]⟩,
  ⟨402, 6, 13, [⟨2, 6, 142560⟩, ⟨3, 4, 105377⟩]⟩
]

private lemma ok39 : checkBatch 393 batch39 = true := by rfl

private def batch40 : List Witness := [
  ⟨403, 6, 11, [⟨2, 4, 142920⟩, ⟨3, 2, 33899⟩, ⟨5, 1, 270162⟩]⟩,
  ⟨404, 4, 13, [⟨2, 7, 4800⟩]⟩,
  ⟨405, 6, 13, [⟨2, 4, 143640⟩, ⟨3, 3, 218094⟩, ⟨5, 1, 18762⟩]⟩,
  ⟨406, 2, 3, [⟨2, 3, 404⟩, ⟨101, 1, 285⟩]⟩,
  ⟨407, 2, 3, [⟨2, 1, 405⟩, ⟨3, 4, 43⟩]⟩,
  ⟨408, 4, 10, [⟨2, 5, 4848⟩, ⟨3, 1, 7128⟩, ⟨101, 1, 1400⟩]⟩,
  ⟨409, 1, 7, [⟨2, 3, 204⟩, ⟨3, 1, 118⟩]⟩,
  ⟨410, 7, 17, [⟨2, 4, 1015560⟩, ⟨3, 2, 1842629⟩, ⟨5, 1, 778172⟩, ⟨7, 1, 348203⟩]⟩,
  ⟨411, 4, 13, [⟨2, 3, 4884⟩, ⟨3, 1, 3343⟩, ⟨11, 1, 740⟩]⟩,
  ⟨412, 2, 2, [⟨2, 2, 410⟩, ⟨5, 1, 814⟩, ⟨41, 1, 556⟩]⟩
]

private lemma ok40 : checkBatch 403 batch40 = true := by rfl

private def batch41 : List Witness := [
  ⟨413, 2, 3, [⟨2, 1, 411⟩, ⟨3, 1, 332⟩, ⟨137, 1, 797⟩]⟩,
  ⟨414, 3, 2, [⟨2, 1, 1233⟩, ⟨3, 2, 894⟩, ⟨137, 1, 585⟩]⟩,
  ⟨415, 2, 2, [⟨2, 1, 413⟩, ⟨7, 1, 372⟩, ⟨59, 1, 453⟩]⟩,
  ⟨416, 2, 2, [⟨2, 2, 414⟩, ⟨3, 2, 234⟩]⟩,
  ⟨417, 17, 19, [⟨2, 19, 71137485619200000⟩, ⟨3, 6, 139136009941240478⟩]⟩,
  ⟨418, 8, 13, [⟨2, 8, 8265600⟩, ⟨3, 2, 1283680⟩, ⟨5, 2, 3945653⟩]⟩,
  ⟨419, 1, 2, [⟨2, 1, 209⟩, ⟨11, 1, 190⟩]⟩,
  ⟨420, 3, 3, [⟨2, 1, 1251⟩, ⟨3, 2, 2077⟩, ⟨139, 1, 160⟩]⟩,
  ⟨421, 1, 2, [⟨2, 2, 210⟩, ⟨3, 1, 287⟩, ⟨5, 1, 368⟩]⟩,
  ⟨422, 6, 7, [⟨2, 9, 149760⟩, ⟨3, 2, 209472⟩]⟩
]

private lemma ok41 : checkBatch 413 batch41 = true := by rfl

private def batch42 : List Witness := [
  ⟨423, 3, 17, [⟨2, 3, 1260⟩, ⟨3, 2, 1065⟩]⟩,
  ⟨424, 6, 7, [⟨2, 5, 150480⟩, ⟨3, 2, 151051⟩, ⟨5, 1, 210949⟩]⟩,
  ⟨425, 6, 11, [⟨2, 4, 150840⟩, ⟨3, 2, 75210⟩, ⟨5, 1, 251171⟩]⟩,
  ⟨426, 3, 2, [⟨2, 1, 1269⟩, ⟨3, 3, 1590⟩]⟩,
  ⟨427, 7, 13, [⟨2, 6, 1058400⟩, ⟨3, 3, 1058820⟩]⟩,
  ⟨428, 2, 2, [⟨2, 2, 426⟩, ⟨3, 1, 73⟩, ⟨71, 1, 286⟩]⟩,
  ⟨429, 3, 2, [⟨2, 2, 1278⟩, ⟨3, 2, 2278⟩, ⟨71, 1, 624⟩]⟩,
  ⟨430, 2, 3, [⟨2, 3, 428⟩, ⟨107, 1, 304⟩]⟩,
  ⟨431, 1, 7, [⟨2, 1, 215⟩, ⟨5, 1, 188⟩, ⟨43, 1, 144⟩]⟩,
  ⟨432, 4, 10, [⟨2, 5, 5136⟩, ⟨3, 1, 6175⟩, ⟨107, 1, 1401⟩]⟩
]

private lemma ok42 : checkBatch 423 batch42 = true := by rfl

private def batch43 : List Witness := [
  ⟨433, 1, 5, [⟨2, 4, 216⟩, ⟨3, 3, 222⟩]⟩,
  ⟨434, 4, 7, [⟨2, 4, 5160⟩, ⟨3, 1, 7575⟩, ⟨5, 1, 2095⟩]⟩,
  ⟨435, 3, 7, [⟨2, 5, 1296⟩, ⟨3, 4, 1349⟩]⟩,
  ⟨436, 4, 11, [⟨2, 7, 5184⟩]⟩,
  ⟨437, 10, 17, [⟨2, 8, 774748800⟩, ⟨3, 4, 1302470454⟩, ⟨5, 2, 1318593245⟩]⟩,
  ⟨438, 6, 7, [⟨2, 8, 155520⟩, ⟨3, 5, 42070⟩]⟩,
  ⟨439, 1, 15, [⟨2, 1, 219⟩, ⟨3, 1, 203⟩, ⟨73, 1, 294⟩]⟩,
  ⟨440, 2, 2, [⟨2, 2, 438⟩, ⟨3, 1, 386⟩, ⟨73, 1, 251⟩]⟩,
  ⟨441, 5, 17, [⟨2, 5, 26160⟩, ⟨3, 1, 33625⟩, ⟨5, 1, 21486⟩]⟩,
  ⟨442, 2, 3, [⟨2, 4, 440⟩, ⟨5, 1, 847⟩]⟩
]

private lemma ok43 : checkBatch 433 batch43 = true := by rfl

private def batch44 : List Witness := [
  ⟨443, 1, 2, [⟨2, 1, 221⟩, ⟨13, 1, 430⟩]⟩,
  ⟨444, 3, 3, [⟨2, 1, 1323⟩, ⟨3, 3, 820⟩]⟩,
  ⟨445, 2, 5, [⟨2, 1, 443⟩, ⟨443, 1, 37⟩]⟩,
  ⟨446, 3, 2, [⟨2, 1, 1329⟩, ⟨3, 1, 1471⟩, ⟨443, 1, 1224⟩]⟩,
  ⟨447, 13, 17, [⟨2, 11, 1351263513600⟩, ⟨3, 5, 1795553313558⟩, ⟨5, 2, 999608181747⟩]⟩,
  ⟨448, 3, 7, [⟨2, 1, 1335⟩, ⟨3, 1, 181⟩, ⟨5, 1, 20⟩, ⟨89, 1, 280⟩]⟩,
  ⟨449, 1, 3, [⟨2, 6, 224⟩]⟩,
  ⟨450, 3, 2, [⟨2, 1, 1341⟩, ⟨3, 2, 1106⟩, ⟨149, 1, 251⟩]⟩,
  ⟨451, 3, 13, [⟨2, 7, 1344⟩]⟩,
  ⟨452, 4, 5, [⟨2, 9, 5376⟩]⟩
]

private lemma ok44 : checkBatch 443 batch44 = true := by rfl

private def batch45 : List Witness := [
  ⟨453, 10, 13, [⟨2, 8, 803779200⟩, ⟨3, 4, 1102955642⟩, ⟨5, 2, 342414926⟩]⟩,
  ⟨454, 3, 2, [⟨2, 1, 1353⟩, ⟨3, 1, 2264⟩, ⟨11, 1, 452⟩]⟩,
  ⟨455, 2, 2, [⟨2, 1, 453⟩, ⟨3, 1, 476⟩, ⟨151, 1, 72⟩]⟩,
  ⟨456, 3, 3, [⟨2, 1, 1359⟩, ⟨3, 2, 2234⟩, ⟨151, 1, 178⟩]⟩,
  ⟨457, 1, 13, [⟨2, 3, 228⟩, ⟨3, 1, 44⟩]⟩,
  ⟨458, 3, 3, [⟨2, 1, 1365⟩, ⟨3, 1, 1969⟩, ⟨5, 1, 1655⟩, ⟨7, 1, 967⟩]⟩,
  ⟨459, 12, 17, [⟨2, 10, 107056857600⟩, ⟨3, 6, 126487590849⟩]⟩,
  ⟨460, 5, 22, [⟨2, 3, 27300⟩, ⟨3, 1, 24173⟩, ⟨5, 2, 53364⟩]⟩,
  ⟨461, 1, 2, [⟨2, 2, 230⟩, ⟨5, 1, 53⟩, ⟨23, 1, 325⟩]⟩,
  ⟨462, 4, 7, [⟨2, 4, 5496⟩, ⟨3, 1, 7843⟩, ⟨229, 1, 5526⟩]⟩
]

private lemma ok45 : checkBatch 453 batch45 = true := by rfl

private def batch46 : List Witness := [
  ⟨463, 1, 3, [⟨2, 1, 231⟩, ⟨3, 1, 301⟩, ⟨7, 1, 276⟩]⟩,
  ⟨464, 3, 3, [⟨2, 1, 1383⟩, ⟨3, 1, 2657⟩, ⟨461, 1, 916⟩]⟩,
  ⟨465, 5, 7, [⟨2, 5, 27600⟩, ⟨3, 1, 31670⟩, ⟨5, 2, 15196⟩]⟩,
  ⟨466, 2, 3, [⟨2, 5, 464⟩]⟩,
  ⟨467, 1, 2, [⟨2, 1, 233⟩, ⟨233, 1, 156⟩]⟩,
  ⟨468, 3, 6, [⟨2, 1, 1395⟩, ⟨3, 2, 2760⟩, ⟨5, 1, 1523⟩]⟩,
  ⟨469, 3, 2, [⟨2, 2, 1398⟩, ⟨3, 1, 2231⟩, ⟨233, 1, 821⟩]⟩,
  ⟨470, 2, 5, [⟨2, 3, 468⟩, ⟨3, 2, 107⟩]⟩,
  ⟨471, 5, 21, [⟨2, 4, 27960⟩, ⟨3, 1, 31781⟩, ⟨5, 1, 42761⟩]⟩,
  ⟨472, 2, 2, [⟨2, 2, 470⟩, ⟨5, 1, 854⟩, ⟨47, 1, 619⟩]⟩
]

private lemma ok46 : checkBatch 463 batch46 = true := by rfl

private def batch47 : List Witness := [
  ⟨473, 4, 10, [⟨2, 3, 5628⟩, ⟨3, 1, 1440⟩, ⟨7, 1, 7209⟩]⟩,
  ⟨474, 6, 23, [⟨2, 6, 168480⟩, ⟨3, 4, 184325⟩]⟩,
  ⟨475, 2, 2, [⟨2, 1, 473⟩, ⟨11, 1, 385⟩, ⟨43, 1, 876⟩]⟩,
  ⟨476, 4, 7, [⟨2, 6, 5664⟩, ⟨3, 1, 7143⟩]⟩,
  ⟨477, 4, 7, [⟨2, 3, 5676⟩, ⟨3, 1, 6799⟩, ⟨11, 1, 6163⟩]⟩,
  ⟨478, 2, 3, [⟨2, 3, 476⟩, ⟨7, 1, 216⟩]⟩,
  ⟨479, 1, 13, [⟨2, 1, 239⟩, ⟨239, 1, 345⟩]⟩,
  ⟨480, 6, 7, [⟨2, 5, 170640⟩, ⟨3, 3, 4968⟩]⟩,
  ⟨481, 7, 37, [⟨2, 5, 1194480⟩, ⟨3, 3, 1615606⟩, ⟨5, 1, 1200256⟩]⟩,
  ⟨482, 5, 11, [⟨2, 3, 28620⟩, ⟨3, 3, 2624⟩, ⟨5, 1, 6706⟩]⟩
]

private lemma ok47 : checkBatch 473 batch47 = true := by rfl

private def batch48 : List Witness := [
  ⟨483, 4, 7, [⟨2, 3, 5748⟩, ⟨3, 1, 483⟩, ⟨479, 1, 7895⟩]⟩,
  ⟨484, 3, 3, [⟨2, 1, 1443⟩, ⟨3, 1, 729⟩, ⟨13, 1, 2774⟩]⟩,
  ⟨485, 2, 5, [⟨2, 1, 483⟩, ⟨3, 1, 47⟩, ⟨7, 1, 553⟩]⟩,
  ⟨486, 6, 29, [⟨2, 9, 172800⟩, ⟨3, 3, 18888⟩]⟩,
  ⟨487, 1, 3, [⟨2, 1, 243⟩, ⟨3, 5, 409⟩]⟩,
  ⟨488, 4, 10, [⟨2, 5, 5808⟩, ⟨3, 1, 864⟩, ⟨11, 2, 844⟩]⟩,
  ⟨489, 3, 5, [⟨2, 2, 1458⟩, ⟨3, 6, 2834⟩]⟩,
  ⟨490, 2, 3, [⟨2, 4, 488⟩, ⟨61, 1, 850⟩]⟩,
  ⟨491, 1, 2, [⟨2, 1, 245⟩, ⟨5, 1, 115⟩, ⟨7, 2, 448⟩]⟩,
  ⟨492, 5, 13, [⟨2, 3, 29220⟩, ⟨3, 1, 11971⟩, ⟨5, 1, 54716⟩, ⟨487, 1, 430⟩]⟩
]

private lemma ok48 : checkBatch 483 batch48 = true := by rfl

private def batch49 : List Witness := [
  ⟨493, 2, 5, [⟨2, 1, 491⟩, ⟨491, 1, 41⟩]⟩,
  ⟨494, 6, 11, [⟨2, 7, 175680⟩, ⟨3, 2, 315932⟩]⟩,
  ⟨495, 3, 13, [⟨2, 3, 1476⟩, ⟨3, 2, 717⟩]⟩,
  ⟨496, 5, 13, [⟨2, 3, 29460⟩, ⟨3, 1, 45523⟩, ⟨5, 1, 51420⟩, ⟨491, 1, 29524⟩]⟩,
  ⟨497, 2, 6, [⟨2, 1, 495⟩, ⟨3, 2, 292⟩, ⟨5, 1, 540⟩]⟩,
  ⟨498, 3, 10, [⟨2, 1, 1485⟩, ⟨3, 3, 1008⟩, ⟨5, 1, 2852⟩]⟩,
  ⟨499, 1, 7, [⟨2, 1, 249⟩, ⟨3, 1, 452⟩, ⟨83, 1, 271⟩]⟩,
  ⟨500, 2, 7, [⟨2, 2, 498⟩, ⟨3, 1, 895⟩, ⟨83, 1, 374⟩]⟩,
  ⟨501, 7, 22, [⟨2, 5, 1244880⟩, ⟨3, 2, 1843253⟩, ⟨5, 1, 829245⟩, ⟨7, 1, 2059663⟩]⟩,
  ⟨502, 4, 5, [⟨2, 4, 5976⟩, ⟨3, 2, 9006⟩]⟩
]

private lemma ok49 : checkBatch 493 batch49 = true := by rfl

private def batch50 : List Witness := [
  ⟨503, 1, 5, [⟨2, 1, 251⟩, ⟨251, 1, 21⟩]⟩,
  ⟨504, 7, 13, [⟨2, 4, 1252440⟩, ⟨3, 2, 129744⟩, ⟨5, 1, 1245713⟩, ⟨7, 2, 2497189⟩]⟩,
  ⟨505, 9, 17, [⟨2, 11, 89994240⟩, ⟨3, 4, 145400380⟩]⟩,
  ⟨506, 2, 11, [⟨2, 4, 504⟩, ⟨3, 2, 211⟩]⟩,
  ⟨507, 4, 7, [⟨2, 3, 6036⟩, ⟨3, 1, 8805⟩, ⟨503, 1, 11308⟩]⟩,
  ⟨508, 2, 3, [⟨2, 2, 506⟩, ⟨11, 1, 360⟩]⟩,
  ⟨509, 1, 2, [⟨2, 2, 254⟩, ⟨127, 1, 34⟩]⟩,
  ⟨510, 5, 11, [⟨2, 3, 30300⟩, ⟨3, 1, 55787⟩, ⟨5, 2, 43178⟩]⟩,
  ⟨511, 2, 2, [⟨2, 1, 509⟩, ⟨509, 1, 340⟩]⟩,
  ⟨512, 2, 10, [⟨2, 2, 510⟩, ⟨3, 1, 803⟩, ⟨5, 1, 840⟩]⟩
]

private lemma ok50 : checkBatch 503 batch50 = true := by rfl

private def batch51 : List Witness := [
  ⟨513, 3, 6, [⟨2, 2, 1530⟩, ⟨3, 2, 1853⟩, ⟨5, 1, 453⟩]⟩,
  ⟨514, 3, 2, [⟨2, 1, 1533⟩, ⟨3, 1, 324⟩, ⟨7, 1, 1928⟩, ⟨73, 1, 1150⟩]⟩,
  ⟨515, 15, 19, [⟨2, 13, 326918592000000⟩, ⟨3, 6, 59424788211627⟩, ⟨5, 6, 561862116536888⟩]⟩,
  ⟨516, 3, 6, [⟨2, 1, 1539⟩, ⟨3, 4, 1870⟩]⟩,
  ⟨517, 2, 14, [⟨2, 1, 515⟩, ⟨5, 1, 933⟩, ⟨103, 1, 404⟩]⟩,
  ⟨518, 2, 5, [⟨2, 3, 516⟩, ⟨3, 1, 409⟩, ⟨43, 1, 980⟩]⟩,
  ⟨519, 5, 29, [⟨2, 4, 30840⟩, ⟨3, 1, 34656⟩, ⟨5, 1, 10643⟩, ⟨257, 1, 8342⟩]⟩,
  ⟨520, 6, 11, [⟨2, 5, 185040⟩, ⟨3, 2, 82793⟩, ⟨5, 1, 299273⟩]⟩,
  ⟨521, 1, 3, [⟨2, 3, 260⟩, ⟨5, 1, 152⟩]⟩,
  ⟨522, 4, 5, [⟨2, 4, 6216⟩, ⟨3, 1, 4181⟩, ⟨7, 1, 9422⟩]⟩
]

private lemma ok51 : checkBatch 513 batch51 = true := by rfl

private def batch52 : List Witness := [
  ⟨523, 1, 2, [⟨2, 1, 261⟩, ⟨3, 2, 194⟩, ⟨29, 1, 231⟩]⟩,
  ⟨524, 8, 11, [⟨2, 9, 10402560⟩, ⟨3, 3, 545873⟩]⟩,
  ⟨525, 5, 17, [⟨2, 6, 31200⟩, ⟨3, 1, 47001⟩, ⟨5, 2, 34988⟩]⟩,
  ⟨526, 2, 3, [⟨2, 3, 524⟩, ⟨131, 1, 280⟩]⟩,
  ⟨527, 2, 7, [⟨2, 1, 525⟩, ⟨3, 1, 410⟩, ⟨5, 2, 125⟩]⟩,
  ⟨528, 4, 10, [⟨2, 5, 6288⟩, ⟨3, 1, 9989⟩, ⟨131, 1, 286⟩]⟩,
  ⟨529, 4, 11, [⟨2, 3, 6300⟩, ⟨3, 2, 282⟩, ⟨5, 2, 11301⟩]⟩,
  ⟨530, 3, 3, [⟨2, 1, 1581⟩, ⟨3, 1, 2287⟩, ⟨17, 1, 1663⟩]⟩,
  ⟨531, 3, 7, [⟨2, 5, 1584⟩, ⟨3, 2, 3136⟩]⟩,
  ⟨532, 2, 2, [⟨2, 2, 530⟩, ⟨5, 1, 779⟩, ⟨53, 1, 629⟩]⟩
]

private lemma ok52 : checkBatch 523 batch52 = true := by rfl

private def batch53 : List Witness := [
  ⟨533, 2, 3, [⟨2, 1, 531⟩, ⟨3, 2, 948⟩, ⟨59, 1, 767⟩]⟩,
  ⟨534, 3, 2, [⟨2, 1, 1593⟩, ⟨3, 3, 438⟩, ⟨59, 1, 2351⟩]⟩,
  ⟨535, 5, 7, [⟨2, 4, 31800⟩, ⟨3, 1, 56898⟩, ⟨5, 2, 17153⟩]⟩,
  ⟨536, 2, 6, [⟨2, 2, 534⟩, ⟨3, 1, 327⟩, ⟨89, 1, 140⟩]⟩,
  ⟨537, 5, 17, [⟨2, 5, 31920⟩, ⟨3, 1, 37316⟩, ⟨5, 1, 3203⟩]⟩,
  ⟨538, 6, 11, [⟨2, 6, 191520⟩, ⟨3, 2, 316924⟩, ⟨5, 1, 222368⟩]⟩,
  ⟨539, 3, 5, [⟨2, 4, 1608⟩, ⟨3, 1, 1140⟩, ⟨67, 1, 660⟩]⟩,
  ⟨540, 6, 7, [⟨2, 5, 192240⟩, ⟨3, 3, 49334⟩]⟩,
  ⟨541, 1, 2, [⟨2, 2, 270⟩, ⟨3, 3, 317⟩]⟩,
  ⟨542, 11, 31, [⟨2, 8, 10597910400⟩, ⟨3, 6, 9531487221⟩]⟩
]

private lemma ok53 : checkBatch 533 batch53 = true := by rfl

private def batch54 : List Witness := [
  ⟨543, 6, 7, [⟨2, 4, 193320⟩, ⟨3, 3, 31622⟩, ⟨5, 1, 127840⟩]⟩,
  ⟨544, 7, 11, [⟨2, 4, 1353240⟩, ⟨3, 3, 2259813⟩, ⟨5, 1, 1995341⟩]⟩,
  ⟨545, 2, 3, [⟨2, 1, 543⟩, ⟨3, 1, 810⟩, ⟨181, 1, 109⟩]⟩,
  ⟨546, 3, 3, [⟨2, 1, 1629⟩, ⟨3, 2, 1888⟩, ⟨181, 1, 529⟩]⟩,
  ⟨547, 1, 2, [⟨2, 1, 273⟩, ⟨3, 1, 533⟩, ⟨7, 1, 253⟩]⟩,
  ⟨548, 2, 5, [⟨2, 2, 546⟩, ⟨3, 1, 1042⟩, ⟨7, 1, 410⟩]⟩,
  ⟨549, 6, 11, [⟨2, 4, 195480⟩, ⟨3, 3, 207924⟩, ⟨5, 1, 332735⟩]⟩,
  ⟨550, 2, 3, [⟨2, 3, 548⟩, ⟨137, 1, 349⟩]⟩,
  ⟨551, 5, 17, [⟨2, 4, 32760⟩, ⟨3, 2, 16282⟩, ⟨5, 1, 63248⟩]⟩,
  ⟨552, 6, 23, [⟨2, 5, 196560⟩, ⟨3, 3, 357199⟩]⟩
]

private lemma ok54 : checkBatch 543 batch54 = true := by rfl

private def batch55 : List Witness := [
  ⟨553, 2, 5, [⟨2, 1, 551⟩, ⟨19, 1, 1016⟩]⟩,
  ⟨554, 3, 2, [⟨2, 1, 1653⟩, ⟨3, 1, 2185⟩, ⟨19, 1, 264⟩]⟩,
  ⟨555, 3, 10, [⟨2, 4, 1656⟩, ⟨3, 2, 2938⟩]⟩,
  ⟨556, 2, 2, [⟨2, 2, 554⟩, ⟨277, 1, 74⟩]⟩,
  ⟨557, 1, 2, [⟨2, 2, 278⟩, ⟨139, 1, 260⟩]⟩,
  ⟨558, 3, 3, [⟨2, 1, 1665⟩, ⟨3, 2, 2708⟩, ⟨5, 1, 558⟩]⟩,
  ⟨559, 7, 34, [⟨2, 7, 1391040⟩, ⟨3, 3, 1872063⟩]⟩,
  ⟨560, 2, 2, [⟨2, 2, 558⟩, ⟨3, 2, 412⟩]⟩,
  ⟨561, 5, 13, [⟨2, 5, 33360⟩, ⟨3, 1, 45354⟩, ⟨5, 1, 64558⟩]⟩,
  ⟨562, 5, 7, [⟨2, 3, 33420⟩, ⟨3, 1, 17841⟩, ⟨5, 1, 1302⟩, ⟨557, 1, 27554⟩]⟩
]

private lemma ok55 : checkBatch 553 batch55 = true := by rfl

private def batch56 : List Witness := [
  ⟨563, 1, 2, [⟨2, 1, 281⟩, ⟨281, 1, 188⟩]⟩,
  ⟨564, 4, 11, [⟨2, 7, 6720⟩]⟩,
  ⟨565, 3, 5, [⟨2, 2, 1686⟩, ⟨3, 1, 1342⟩, ⟨281, 1, 607⟩]⟩,
  ⟨566, 2, 11, [⟨2, 3, 564⟩, ⟨3, 1, 623⟩, ⟨47, 1, 1062⟩]⟩,
  ⟨567, 4, 5, [⟨2, 3, 6756⟩, ⟨3, 1, 6369⟩, ⟨563, 1, 3665⟩]⟩,
  ⟨568, 3, 3, [⟨2, 1, 1695⟩, ⟨3, 1, 1315⟩, ⟨5, 1, 1689⟩, ⟨113, 1, 2710⟩]⟩,
  ⟨569, 1, 3, [⟨2, 3, 284⟩, ⟨71, 1, 138⟩]⟩,
  ⟨570, 5, 11, [⟨2, 3, 33900⟩, ⟨3, 1, 3106⟩, ⟨5, 2, 42477⟩]⟩,
  ⟨571, 1, 3, [⟨2, 1, 285⟩, ⟨3, 1, 534⟩, ⟨5, 1, 320⟩]⟩,
  ⟨572, 4, 5, [⟨2, 6, 6816⟩, ⟨3, 1, 5558⟩]⟩
]

private lemma ok56 : checkBatch 563 batch56 = true := by rfl

private def batch57 : List Witness := [
  ⟨573, 5, 13, [⟨2, 6, 34080⟩, ⟨3, 1, 32910⟩, ⟨5, 1, 22832⟩]⟩,
  ⟨574, 4, 14, [⟨2, 4, 6840⟩, ⟨3, 2, 3918⟩]⟩,
  ⟨575, 3, 5, [⟨2, 3, 1716⟩, ⟨3, 1, 3343⟩, ⟨11, 1, 2907⟩]⟩,
  ⟨576, 4, 23, [⟨2, 5, 6864⟩, ⟨3, 1, 2236⟩, ⟨11, 1, 12927⟩]⟩,
  ⟨577, 1, 5, [⟨2, 6, 288⟩]⟩,
  ⟨578, 2, 5, [⟨2, 7, 576⟩]⟩,
  ⟨579, 3, 5, [⟨2, 7, 1728⟩]⟩,
  ⟨580, 3, 3, [⟨2, 1, 1731⟩, ⟨3, 1, 3340⟩, ⟨577, 1, 2250⟩]⟩,
  ⟨581, 3, 2, [⟨2, 2, 1734⟩, ⟨3, 1, 1717⟩, ⟨17, 2, 371⟩]⟩,
  ⟨582, 4, 5, [⟨2, 4, 6936⟩, ⟨3, 1, 6970⟩, ⟨17, 2, 4982⟩]⟩
]

private lemma ok57 : checkBatch 573 batch57 = true := by rfl

private def batch58 : List Witness := [
  ⟨583, 2, 5, [⟨2, 1, 581⟩, ⟨7, 1, 568⟩, ⟨83, 1, 285⟩]⟩,
  ⟨584, 4, 7, [⟨2, 5, 6960⟩, ⟨3, 1, 12931⟩, ⟨5, 1, 6717⟩]⟩,
  ⟨585, 6, 14, [⟨2, 4, 208440⟩, ⟨3, 3, 273200⟩, ⟨5, 1, 308802⟩]⟩,
  ⟨586, 3, 2, [⟨2, 1, 1749⟩, ⟨3, 1, 2280⟩, ⟨11, 1, 2443⟩]⟩,
  ⟨587, 1, 2, [⟨2, 1, 293⟩, ⟨293, 1, 196⟩]⟩,
  ⟨588, 3, 3, [⟨2, 1, 1755⟩, ⟨3, 3, 2088⟩, ⟨5, 1, 1130⟩]⟩,
  ⟨589, 3, 2, [⟨2, 2, 1758⟩, ⟨3, 1, 2258⟩, ⟨293, 1, 3158⟩]⟩,
  ⟨590, 5, 11, [⟨2, 3, 35100⟩, ⟨3, 3, 30910⟩, ⟨5, 2, 17495⟩]⟩,
  ⟨591, 3, 17, [⟨2, 3, 1764⟩, ⟨3, 2, 149⟩]⟩,
  ⟨592, 2, 7, [⟨2, 2, 590⟩, ⟨5, 1, 1062⟩, ⟨59, 1, 681⟩]⟩
]

private lemma ok58 : checkBatch 583 batch58 = true := by rfl

private def batch59 : List Witness := [
  ⟨593, 1, 3, [⟨2, 4, 296⟩, ⟨37, 1, 30⟩]⟩,
  ⟨594, 3, 2, [⟨2, 1, 1773⟩, ⟨3, 2, 387⟩, ⟨197, 1, 3367⟩]⟩,
  ⟨595, 2, 2, [⟨2, 1, 593⟩, ⟨593, 1, 396⟩]⟩,
  ⟨596, 3, 3, [⟨2, 1, 1779⟩, ⟨3, 1, 478⟩, ⟨593, 1, 44⟩]⟩,
  ⟨597, 6, 7, [⟨2, 4, 212760⟩, ⟨3, 3, 104900⟩, ⟨5, 1, 4575⟩]⟩,
  ⟨598, 2, 3, [⟨2, 3, 596⟩, ⟨149, 1, 397⟩]⟩,
  ⟨599, 1, 7, [⟨2, 1, 299⟩, ⟨13, 1, 511⟩]⟩,
  ⟨600, 3, 3, [⟨2, 1, 1791⟩, ⟨3, 2, 2042⟩, ⟨199, 1, 52⟩]⟩,
  ⟨601, 1, 7, [⟨2, 3, 300⟩, ⟨3, 1, 208⟩, ⟨5, 2, 47⟩]⟩,
  ⟨602, 2, 11, [⟨2, 4, 600⟩, ⟨3, 1, 610⟩]⟩
]

private lemma ok59 : checkBatch 593 batch59 = true := by rfl

private def batch60 : List Witness := [
  ⟨603, 5, 22, [⟨2, 4, 35880⟩, ⟨3, 1, 66877⟩, ⟨5, 1, 63252⟩, ⟨13, 1, 8268⟩]⟩,
  ⟨604, 3, 5, [⟨2, 1, 1803⟩, ⟨3, 1, 3140⟩, ⟨601, 1, 3417⟩]⟩,
  ⟨605, 3, 2, [⟨2, 2, 1806⟩, ⟨3, 1, 558⟩, ⟨7, 1, 636⟩]⟩,
  ⟨606, 4, 22, [⟨2, 4, 7224⟩, ⟨3, 1, 10277⟩, ⟨7, 1, 5335⟩]⟩,
  ⟨607, 1, 3, [⟨2, 1, 303⟩, ⟨3, 1, 334⟩, ⟨101, 1, 301⟩]⟩,
  ⟨608, 2, 2, [⟨2, 2, 606⟩, ⟨3, 1, 1140⟩, ⟨101, 1, 540⟩]⟩,
  ⟨609, 3, 2, [⟨2, 2, 1818⟩, ⟨3, 2, 2656⟩, ⟨101, 1, 840⟩]⟩,
  ⟨610, 2, 3, [⟨2, 6, 608⟩]⟩,
  ⟨611, 31, 53, [⟨2, 28, 2384623209711597617140413235200000000⟩, ⟨3, 14, 652757981986680355153065682523393918⟩, ⟨5, 8, 2363759943429314991351839307741484157⟩]⟩,
  ⟨612, 4, 5, [⟨2, 8, 7296⟩]⟩
]

private lemma ok60 : checkBatch 603 batch60 = true := by rfl

private def batch61 : List Witness := [
  ⟨613, 1, 2, [⟨2, 2, 306⟩, ⟨3, 2, 182⟩]⟩,
  ⟨614, 7, 17, [⟨2, 4, 1529640⟩, ⟨3, 2, 724339⟩, ⟨5, 1, 1537201⟩, ⟨7, 1, 2692453⟩]⟩,
  ⟨615, 3, 5, [⟨2, 3, 1836⟩, ⟨3, 3, 2832⟩]⟩,
  ⟨616, 2, 2, [⟨2, 2, 614⟩, ⟨307, 1, 82⟩]⟩,
  ⟨617, 1, 3, [⟨2, 3, 308⟩, ⟨7, 1, 483⟩]⟩,
  ⟨618, 3, 2, [⟨2, 1, 1845⟩, ⟨3, 2, 1388⟩, ⟨5, 1, 1857⟩]⟩,
  ⟨619, 1, 2, [⟨2, 1, 309⟩, ⟨3, 1, 290⟩, ⟨103, 1, 226⟩]⟩,
  ⟨620, 2, 2, [⟨2, 2, 618⟩, ⟨3, 1, 724⟩, ⟨103, 1, 422⟩]⟩,
  ⟨621, 3, 2, [⟨2, 2, 1854⟩, ⟨3, 2, 2306⟩, ⟨103, 1, 2326⟩]⟩,
  ⟨622, 8, 17, [⟨2, 8, 12378240⟩, ⟨3, 2, 18356314⟩, ⟨5, 1, 24473254⟩]⟩
]

private lemma ok61 : checkBatch 613 batch61 = true := by rfl

private def batch62 : List Witness := [
  ⟨623, 5, 7, [⟨2, 4, 37080⟩, ⟨3, 2, 33040⟩, ⟨5, 1, 39606⟩]⟩,
  ⟨624, 3, 3, [⟨2, 1, 1863⟩, ⟨3, 4, 1638⟩]⟩,
  ⟨625, 3, 2, [⟨2, 2, 1866⟩, ⟨3, 1, 2172⟩, ⟨311, 1, 1949⟩]⟩,
  ⟨626, 2, 7, [⟨2, 5, 624⟩, ⟨3, 1, 447⟩]⟩,
  ⟨627, 7, 23, [⟨2, 6, 1562400⟩, ⟨3, 2, 1298282⟩, ⟨5, 2, 3084450⟩]⟩,
  ⟨628, 5, 19, [⟨2, 3, 37380⟩, ⟨3, 1, 22230⟩, ⟨5, 1, 68097⟩, ⟨7, 1, 9421⟩]⟩,
  ⟨629, 6, 29, [⟨2, 4, 224280⟩, ⟨3, 2, 391611⟩, ⟨5, 1, 61543⟩]⟩,
  ⟨630, 19, 23, [⟨2, 16, 37162578174898176000⟩, ⟨3, 8, 57044135712146628581⟩, ⟨5, 3, 55192161574002313086⟩]⟩,
  ⟨631, 1, 3, [⟨2, 1, 315⟩, ⟨3, 2, 14⟩, ⟨5, 1, 487⟩]⟩,
  ⟨632, 4, 5, [⟨2, 5, 7536⟩, ⟨3, 1, 12768⟩, ⟨157, 1, 603⟩]⟩
]

private lemma ok62 : checkBatch 623 batch62 = true := by rfl

private def batch63 : List Witness := [
  ⟨633, 6, 29, [⟨2, 4, 225720⟩, ⟨3, 3, 410064⟩, ⟨5, 1, 313527⟩]⟩,
  ⟨634, 4, 11, [⟨2, 4, 7560⟩, ⟨3, 3, 2609⟩]⟩,
  ⟨635, 3, 5, [⟨2, 4, 1896⟩, ⟨3, 1, 2172⟩, ⟨79, 1, 1569⟩]⟩,
  ⟨636, 5, 11, [⟨2, 3, 37860⟩, ⟨3, 1, 13704⟩, ⟨5, 1, 16883⟩, ⟨631, 1, 20241⟩]⟩,
  ⟨637, 4, 5, [⟨2, 3, 7596⟩, ⟨3, 2, 6594⟩, ⟨211, 1, 644⟩]⟩,
  ⟨638, 4, 10, [⟨2, 4, 7608⟩, ⟨3, 1, 10432⟩, ⟨317, 1, 1785⟩]⟩,
  ⟨639, 4, 11, [⟨2, 3, 7620⟩, ⟨3, 1, 8031⟩, ⟨5, 1, 11917⟩, ⟨127, 1, 14000⟩]⟩,
  ⟨640, 2, 2, [⟨2, 2, 638⟩, ⟨11, 1, 1115⟩]⟩,
  ⟨641, 1, 3, [⟨2, 7, 320⟩]⟩,
  ⟨642, 4, 5, [⟨2, 4, 7656⟩, ⟨3, 1, 7935⟩, ⟨11, 1, 3590⟩]⟩
]

private lemma ok63 : checkBatch 633 batch63 = true := by rfl

private def batch64 : List Witness := [
  ⟨643, 1, 11, [⟨2, 1, 321⟩, ⟨3, 1, 273⟩, ⟨107, 1, 88⟩]⟩,
  ⟨644, 3, 5, [⟨2, 1, 1923⟩, ⟨3, 1, 3195⟩, ⟨641, 1, 1842⟩]⟩,
  ⟨645, 3, 2, [⟨2, 2, 1926⟩, ⟨3, 2, 2948⟩, ⟨107, 1, 1765⟩]⟩,
  ⟨646, 2, 6, [⟨2, 3, 644⟩, ⟨7, 1, 874⟩]⟩,
  ⟨647, 1, 5, [⟨2, 1, 323⟩, ⟨17, 1, 132⟩]⟩,
  ⟨648, 10, 13, [⟨2, 9, 1157587200⟩, ⟨3, 4, 582360422⟩, ⟨5, 2, 1319471135⟩]⟩,
  ⟨649, 3, 2, [⟨2, 2, 1938⟩, ⟨3, 1, 1217⟩, ⟨17, 1, 2439⟩]⟩,
  ⟨650, 2, 10, [⟨2, 4, 648⟩, ⟨3, 4, 310⟩]⟩,
  ⟨651, 3, 11, [⟨2, 4, 1944⟩, ⟨3, 5, 1962⟩]⟩,
  ⟨652, 2, 2, [⟨2, 2, 650⟩, ⟨5, 2, 779⟩]⟩
]

private lemma ok64 : checkBatch 643 batch64 = true := by rfl

private def batch65 : List Witness := [
  ⟨653, 1, 2, [⟨2, 2, 326⟩, ⟨163, 1, 566⟩]⟩,
  ⟨654, 3, 2, [⟨2, 1, 1953⟩, ⟨3, 2, 2625⟩, ⟨7, 1, 90⟩]⟩,
  ⟨655, 2, 2, [⟨2, 1, 653⟩, ⟨653, 1, 436⟩]⟩,
  ⟨656, 3, 3, [⟨2, 1, 1959⟩, ⟨3, 1, 3002⟩, ⟨653, 1, 3020⟩]⟩,
  ⟨657, 5, 19, [⟨2, 5, 39120⟩, ⟨3, 1, 49225⟩, ⟨5, 1, 53205⟩]⟩,
  ⟨658, 3, 2, [⟨2, 1, 1965⟩, ⟨3, 1, 2826⟩, ⟨5, 1, 2173⟩, ⟨131, 1, 704⟩]⟩,
  ⟨659, 1, 2, [⟨2, 1, 329⟩, ⟨7, 1, 28⟩, ⟨47, 1, 308⟩]⟩,
  ⟨660, 3, 3, [⟨2, 1, 1971⟩, ⟨3, 3, 3564⟩, ⟨73, 1, 2318⟩]⟩,
  ⟨661, 1, 2, [⟨2, 2, 330⟩, ⟨3, 1, 121⟩, ⟨5, 1, 352⟩]⟩,
  ⟨662, 2, 13, [⟨2, 3, 660⟩, ⟨3, 1, 781⟩, ⟨5, 1, 1311⟩]⟩
]

private lemma ok65 : checkBatch 653 batch65 = true := by rfl

private def batch66 : List Witness := [
  ⟨663, 4, 5, [⟨2, 3, 7908⟩, ⟨3, 1, 9553⟩, ⟨659, 1, 6734⟩]⟩,
  ⟨664, 3, 6, [⟨2, 1, 1983⟩, ⟨3, 1, 2348⟩, ⟨661, 1, 464⟩]⟩,
  ⟨665, 2, 3, [⟨2, 1, 663⟩, ⟨3, 1, 326⟩, ⟨13, 1, 869⟩]⟩,
  ⟨666, 4, 21, [⟨2, 4, 7944⟩, ⟨3, 1, 10481⟩, ⟨331, 1, 2207⟩]⟩,
  ⟨667, 4, 5, [⟨2, 3, 7956⟩, ⟨3, 2, 4604⟩, ⟨13, 1, 5535⟩]⟩,
  ⟨668, 4, 7, [⟨2, 6, 7968⟩, ⟨3, 1, 13336⟩]⟩,
  ⟨669, 6, 14, [⟨2, 4, 238680⟩, ⟨3, 3, 3115⟩, ⟨5, 1, 6210⟩]⟩,
  ⟨670, 3, 2, [⟨2, 1, 2001⟩, ⟨3, 1, 2394⟩, ⟨23, 1, 1961⟩]⟩,
  ⟨671, 6, 23, [⟨2, 4, 239400⟩, ⟨3, 2, 399⟩, ⟨5, 2, 147010⟩]⟩,
  ⟨672, 4, 5, [⟨2, 5, 8016⟩, ⟨3, 1, 7656⟩, ⟨167, 1, 9045⟩]⟩
]

private lemma ok66 : checkBatch 663 batch66 = true := by rfl

private def batch67 : List Witness := [
  ⟨673, 1, 5, [⟨2, 5, 336⟩]⟩,
  ⟨674, 3, 3, [⟨2, 1, 2013⟩, ⟨3, 1, 3291⟩, ⟨11, 1, 3139⟩]⟩,
  ⟨675, 6, 11, [⟨2, 4, 240840⟩, ⟨3, 3, 88107⟩, ⟨5, 1, 137974⟩]⟩,
  ⟨676, 6, 7, [⟨2, 5, 241200⟩, ⟨3, 2, 231351⟩, ⟨5, 2, 68193⟩]⟩,
  ⟨677, 1, 2, [⟨2, 2, 338⟩, ⟨13, 2, 662⟩]⟩,
  ⟨678, 3, 3, [⟨2, 1, 2025⟩, ⟨3, 4, 1084⟩]⟩,
  ⟨679, 3, 5, [⟨2, 3, 2028⟩, ⟨3, 1, 469⟩, ⟨13, 2, 1621⟩]⟩,
  ⟨680, 5, 11, [⟨2, 3, 40500⟩, ⟨3, 4, 78011⟩]⟩,
  ⟨681, 4, 17, [⟨2, 3, 8124⟩, ⟨3, 1, 13743⟩, ⟨677, 1, 15902⟩]⟩,
  ⟨682, 2, 3, [⟨2, 4, 680⟩, ⟨5, 1, 512⟩]⟩
]

private lemma ok67 : checkBatch 673 batch67 = true := by rfl

private def batch68 : List Witness := [
  ⟨683, 1, 5, [⟨2, 1, 341⟩, ⟨11, 1, 476⟩, ⟨31, 1, 255⟩]⟩,
  ⟨684, 6, 13, [⟨2, 5, 244080⟩, ⟨3, 3, 107507⟩]⟩,
  ⟨685, 2, 5, [⟨2, 1, 683⟩, ⟨683, 1, 57⟩]⟩,
  ⟨686, 3, 2, [⟨2, 1, 2049⟩, ⟨3, 1, 3426⟩, ⟨683, 1, 3058⟩]⟩,
  ⟨687, 8, 11, [⟨2, 7, 13688640⟩, ⟨3, 2, 16586728⟩, ⟨5, 1, 2315019⟩]⟩,
  ⟨688, 2, 2, [⟨2, 2, 686⟩, ⟨7, 3, 244⟩]⟩,
  ⟨689, 9, 11, [⟨2, 10, 123379200⟩, ⟨3, 4, 90590592⟩]⟩,
  ⟨690, 10, 19, [⟨2, 11, 1233792000⟩, ⟨3, 4, 1075881312⟩]⟩,
  ⟨691, 1, 3, [⟨2, 1, 345⟩, ⟨3, 1, 84⟩, ⟨5, 1, 211⟩]⟩,
  ⟨692, 2, 2, [⟨2, 2, 690⟩, ⟨3, 1, 802⟩, ⟨5, 1, 1091⟩]⟩
]

private lemma ok68 : checkBatch 683 batch68 = true := by rfl

private def batch69 : List Witness := [
  ⟨693, 5, 7, [⟨2, 7, 41280⟩, ⟨3, 1, 43006⟩]⟩,
  ⟨694, 4, 7, [⟨2, 4, 8280⟩, ⟨3, 2, 12192⟩]⟩,
  ⟨695, 3, 5, [⟨2, 3, 2076⟩, ⟨3, 1, 2825⟩, ⟨173, 1, 3154⟩]⟩,
  ⟨696, 3, 3, [⟨2, 1, 2079⟩, ⟨3, 3, 851⟩, ⟨7, 1, 1837⟩]⟩,
  ⟨697, 4, 5, [⟨2, 3, 8316⟩, ⟨3, 3, 12425⟩]⟩,
  ⟨698, 4, 5, [⟨2, 4, 8328⟩, ⟨3, 1, 13340⟩, ⟨347, 1, 13230⟩]⟩,
  ⟨699, 3, 5, [⟨2, 4, 2088⟩, ⟨3, 2, 367⟩]⟩,
  ⟨700, 5, 7, [⟨2, 3, 41700⟩, ⟨3, 1, 63020⟩, ⟨5, 2, 40982⟩]⟩,
  ⟨701, 1, 2, [⟨2, 2, 350⟩, ⟨5, 2, 161⟩]⟩,
  ⟨702, 5, 7, [⟨2, 3, 41820⟩, ⟨3, 1, 79866⟩, ⟨5, 1, 18946⟩, ⟨17, 1, 41612⟩]⟩
]

private lemma ok69 : checkBatch 693 batch69 = true := by rfl

private def batch70 : List Witness := [
  ⟨703, 3, 11, [⟨2, 3, 2100⟩, ⟨3, 1, 3175⟩, ⟨5, 2, 2375⟩]⟩,
  ⟨704, 14, 41, [⟨2, 12, 30076510464000⟩, ⟨3, 6, 13282348592239⟩, ⟨5, 3, 5752271893⟩]⟩,
  ⟨705, 11, 13, [⟨2, 9, 13851129600⟩, ⟨3, 4, 23894786643⟩, ⟨5, 2, 26042844063⟩]⟩,
  ⟨706, 2, 3, [⟨2, 7, 704⟩]⟩,
  ⟨707, 7, 31, [⟨2, 6, 1764000⟩, ⟨3, 2, 2173663⟩, ⟨5, 3, 1528984⟩]⟩,
  ⟨708, 3, 3, [⟨2, 1, 2115⟩, ⟨3, 2, 3027⟩, ⟨5, 1, 236⟩]⟩,
  ⟨709, 1, 2, [⟨2, 2, 354⟩, ⟨3, 1, 160⟩, ⟨59, 1, 272⟩]⟩,
  ⟨710, 3, 2, [⟨2, 1, 2121⟩, ⟨3, 1, 4143⟩, ⟨7, 1, 3750⟩, ⟨101, 1, 4131⟩]⟩,
  ⟨711, 7, 17, [⟨2, 10, 1774080⟩, ⟨3, 2, 2096070⟩]⟩,
  ⟨712, 4, 10, [⟨2, 5, 8496⟩, ⟨3, 2, 5968⟩]⟩
]

private lemma ok70 : checkBatch 703 batch70 = true := by rfl

private def batch71 : List Witness := [
  ⟨713, 2, 3, [⟨2, 1, 711⟩, ⟨3, 2, 214⟩, ⟨79, 1, 804⟩]⟩,
  ⟨714, 4, 7, [⟨2, 4, 8520⟩, ⟨3, 1, 6579⟩, ⟨5, 1, 11879⟩]⟩,
  ⟨715, 2, 2, [⟨2, 1, 713⟩, ⟨23, 1, 1014⟩]⟩,
  ⟨716, 2, 2, [⟨2, 2, 714⟩, ⟨3, 1, 221⟩, ⟨7, 1, 21⟩]⟩,
  ⟨717, 10, 13, [⟨2, 8, 1282780800⟩, ⟨3, 4, 1520844027⟩, ⟨5, 2, 1012700094⟩]⟩,
  ⟨718, 2, 3, [⟨2, 3, 716⟩, ⟨179, 1, 739⟩]⟩,
  ⟨719, 1, 11, [⟨2, 1, 359⟩, ⟨359, 1, 6⟩]⟩,
  ⟨720, 6, 11, [⟨2, 5, 257040⟩, ⟨3, 3, 360108⟩]⟩,
  ⟨721, 2, 7, [⟨2, 1, 719⟩, ⟨719, 1, 30⟩]⟩,
  ⟨722, 8, 31, [⟨2, 8, 14394240⟩, ⟨3, 3, 15160305⟩]⟩
]

private lemma ok71 : checkBatch 713 batch71 = true := by rfl

private def batch72 : List Witness := [
  ⟨723, 4, 5, [⟨2, 3, 8628⟩, ⟨3, 1, 11047⟩, ⟨719, 1, 3177⟩]⟩,
  ⟨724, 3, 3, [⟨2, 1, 2163⟩, ⟨3, 1, 1651⟩, ⟨7, 1, 2791⟩, ⟨103, 1, 2422⟩]⟩,
  ⟨725, 2, 3, [⟨2, 1, 723⟩, ⟨3, 1, 247⟩, ⟨241, 1, 161⟩]⟩,
  ⟨726, 3, 10, [⟨2, 1, 2169⟩, ⟨3, 2, 2813⟩, ⟨241, 1, 474⟩]⟩,
  ⟨727, 1, 5, [⟨2, 1, 363⟩, ⟨3, 1, 578⟩, ⟨11, 2, 11⟩]⟩,
  ⟨728, 2, 2, [⟨2, 2, 726⟩, ⟨3, 1, 715⟩, ⟨11, 2, 1263⟩]⟩,
  ⟨729, 3, 2, [⟨2, 2, 2178⟩, ⟨3, 2, 3917⟩, ⟨11, 2, 3605⟩]⟩,
  ⟨730, 3, 2, [⟨2, 1, 2181⟩, ⟨3, 1, 4225⟩, ⟨727, 1, 4086⟩]⟩,
  ⟨731, 2, 3, [⟨2, 1, 729⟩, ⟨3, 6, 859⟩]⟩,
  ⟨732, 17, 19, [⟨2, 15, 127158255544320000⟩, ⟨3, 6, 213015588450773562⟩, ⟨5, 4, 201817874124588392⟩]⟩
]

private lemma ok72 : checkBatch 723 batch72 = true := by rfl

private def batch73 : List Witness := [
  ⟨733, 1, 6, [⟨2, 2, 366⟩, ⟨3, 1, 102⟩, ⟨61, 1, 214⟩]⟩,
  ⟨734, 5, 29, [⟨2, 3, 43740⟩, ⟨3, 7, 42091⟩]⟩,
  ⟨735, 12, 13, [⟨2, 10, 173159078400⟩, ⟨3, 6, 314701629740⟩]⟩,
  ⟨736, 4, 11, [⟨2, 5, 8784⟩, ⟨3, 2, 7540⟩]⟩,
  ⟨737, 2, 6, [⟨2, 1, 735⟩, ⟨3, 1, 1064⟩, ⟨5, 1, 132⟩, ⟨7, 2, 698⟩]⟩,
  ⟨738, 5, 14, [⟨2, 3, 43980⟩, ⟨3, 1, 13171⟩, ⟨5, 1, 15969⟩, ⟨733, 1, 5791⟩]⟩,
  ⟨739, 1, 3, [⟨2, 1, 369⟩, ⟨3, 2, 139⟩, ⟨41, 1, 110⟩]⟩,
  ⟨740, 3, 3, [⟨2, 1, 2211⟩, ⟨3, 1, 2926⟩, ⟨11, 1, 2632⟩, ⟨67, 1, 2174⟩]⟩,
  ⟨741, 5, 22, [⟨2, 8, 44160⟩, ⟨3, 1, 26129⟩]⟩,
  ⟨742, 2, 3, [⟨2, 3, 740⟩, ⟨5, 1, 1107⟩]⟩
]

private lemma ok73 : checkBatch 733 batch73 = true := by rfl

private def batch74 : List Witness := [
  ⟨743, 1, 5, [⟨2, 1, 371⟩, ⟨7, 1, 43⟩, ⟨53, 1, 412⟩]⟩,
  ⟨744, 3, 3, [⟨2, 1, 2223⟩, ⟨3, 2, 4408⟩, ⟨13, 1, 827⟩]⟩,
  ⟨745, 2, 5, [⟨2, 1, 743⟩, ⟨743, 1, 62⟩]⟩,
  ⟨746, 2, 14, [⟨2, 4, 744⟩, ⟨3, 1, 831⟩]⟩,
  ⟨747, 5, 29, [⟨2, 4, 44520⟩, ⟨3, 1, 81189⟩, ⟨5, 1, 28924⟩, ⟨7, 1, 9418⟩]⟩,
  ⟨748, 2, 2, [⟨2, 2, 746⟩, ⟨373, 1, 1294⟩]⟩,
  ⟨749, 4, 7, [⟨2, 3, 8940⟩, ⟨3, 1, 13780⟩, ⟨5, 1, 6375⟩, ⟨149, 1, 15183⟩]⟩,
  ⟨750, 3, 2, [⟨2, 1, 2241⟩, ⟨3, 3, 4314⟩, ⟨83, 1, 2394⟩]⟩,
  ⟨751, 1, 3, [⟨2, 1, 375⟩, ⟨3, 1, 274⟩, ⟨5, 3, 732⟩]⟩,
  ⟨752, 10, 11, [⟨2, 9, 1346284800⟩, ⟨3, 4, 385516527⟩, ⟨5, 2, 2000992773⟩]⟩
]

private lemma ok74 : checkBatch 743 batch74 = true := by rfl

private def batch75 : List Witness := [
  ⟨753, 4, 5, [⟨2, 3, 8988⟩, ⟨3, 1, 13590⟩, ⟨7, 1, 3962⟩]⟩,
  ⟨754, 3, 2, [⟨2, 1, 2253⟩, ⟨3, 1, 3268⟩, ⟨751, 1, 3577⟩]⟩,
  ⟨755, 3, 7, [⟨2, 5, 2256⟩, ⟨3, 1, 271⟩]⟩,
  ⟨756, 3, 3, [⟨2, 1, 2259⟩, ⟨3, 2, 2660⟩, ⟨251, 1, 2351⟩]⟩,
  ⟨757, 1, 2, [⟨2, 2, 378⟩, ⟨3, 3, 495⟩]⟩,
  ⟨758, 4, 5, [⟨2, 4, 9048⟩, ⟨3, 1, 14060⟩, ⟨13, 1, 16363⟩]⟩,
  ⟨759, 4, 23, [⟨2, 3, 9060⟩, ⟨3, 1, 12330⟩, ⟨5, 1, 15075⟩, ⟨151, 1, 11791⟩]⟩,
  ⟨760, 9, 13, [⟨2, 7, 136261440⟩, ⟨3, 4, 107239169⟩, ⟨5, 1, 254708358⟩]⟩,
  ⟨761, 1, 6, [⟨2, 3, 380⟩, ⟨5, 1, 565⟩]⟩,
  ⟨762, 5, 17, [⟨2, 3, 45420⟩, ⟨3, 1, 38823⟩, ⟨5, 1, 29639⟩, ⟨757, 1, 84180⟩]⟩
]

private lemma ok75 : checkBatch 753 batch75 = true := by rfl

private def batch76 : List Witness := [
  ⟨763, 2, 2, [⟨2, 1, 761⟩, ⟨761, 1, 508⟩]⟩,
  ⟨764, 3, 3, [⟨2, 1, 2283⟩, ⟨3, 1, 3415⟩, ⟨761, 1, 1813⟩]⟩,
  ⟨765, 7, 13, [⟨2, 5, 1910160⟩, ⟨3, 2, 3684449⟩, ⟨5, 1, 3308300⟩, ⟨7, 1, 56266⟩]⟩,
  ⟨766, 4, 13, [⟨2, 4, 9144⟩, ⟨3, 2, 13275⟩]⟩,
  ⟨767, 2, 2, [⟨2, 1, 765⟩, ⟨3, 2, 215⟩, ⟨5, 1, 745⟩]⟩,
  ⟨768, 3, 3, [⟨2, 1, 2295⟩, ⟨3, 3, 103⟩, ⟨5, 1, 4366⟩]⟩,
  ⟨769, 1, 7, [⟨2, 8, 384⟩]⟩,
  ⟨770, 3, 2, [⟨2, 1, 2301⟩, ⟨3, 1, 3128⟩, ⟨13, 1, 4174⟩]⟩,
  ⟨771, 5, 13, [⟨2, 4, 45960⟩, ⟨3, 1, 18739⟩, ⟨5, 1, 68546⟩, ⟨383, 1, 21235⟩]⟩,
  ⟨772, 4, 5, [⟨2, 11, 9216⟩]⟩
]

private lemma ok76 : checkBatch 763 batch76 = true := by rfl

private def batch77 : List Witness := [
  ⟨773, 1, 2, [⟨2, 2, 386⟩, ⟨193, 1, 670⟩]⟩,
  ⟨774, 4, 13, [⟨2, 4, 9240⟩, ⟨3, 1, 13751⟩, ⟨5, 1, 3806⟩]⟩,
  ⟨775, 5, 31, [⟨2, 4, 46200⟩, ⟨3, 1, 92225⟩, ⟨5, 2, 3166⟩]⟩,
  ⟨776, 2, 2, [⟨2, 2, 774⟩, ⟨3, 2, 1124⟩, ⟨43, 1, 1158⟩]⟩,
  ⟨777, 4, 5, [⟨2, 3, 9276⟩, ⟨3, 1, 9805⟩, ⟨773, 1, 1722⟩]⟩,
  ⟨778, 2, 3, [⟨2, 4, 776⟩, ⟨97, 1, 520⟩]⟩,
  ⟨779, 3, 15, [⟨2, 4, 2328⟩, ⟨3, 1, 4334⟩, ⟨97, 1, 863⟩]⟩,
  ⟨780, 3, 3, [⟨2, 1, 2331⟩, ⟨3, 2, 3965⟩, ⟨7, 1, 4088⟩]⟩,
  ⟨781, 2, 19, [⟨2, 1, 779⟩, ⟨19, 1, 337⟩, ⟨41, 1, 1314⟩]⟩,
  ⟨782, 5, 13, [⟨2, 3, 46620⟩, ⟨3, 2, 53577⟩, ⟨5, 1, 26517⟩]⟩
]

private lemma ok77 : checkBatch 773 batch77 = true := by rfl

private def batch78 : List Witness := [
  ⟨783, 8, 13, [⟨2, 7, 15624000⟩, ⟨3, 2, 23599037⟩, ⟨5, 3, 7445738⟩]⟩,
  ⟨784, 5, 35, [⟨2, 3, 46740⟩, ⟨3, 1, 14045⟩, ⟨5, 1, 39680⟩, ⟨19, 1, 62522⟩]⟩,
  ⟨785, 2, 3, [⟨2, 1, 783⟩, ⟨3, 3, 1388⟩]⟩,
  ⟨786, 31, 37, [⟨2, 26, 3104121591952165863691399987200000000⟩, ⟨3, 14, 5047372940827202932046555965362714040⟩, ⟨5, 8, 4320249177575478640454742197863865067⟩]⟩,
  ⟨787, 1, 2, [⟨2, 1, 393⟩, ⟨3, 1, 660⟩, ⟨131, 1, 25⟩]⟩,
  ⟨788, 6, 13, [⟨2, 5, 281520⟩, ⟨3, 2, 282301⟩, ⟨5, 1, 204157⟩]⟩,
  ⟨789, 10, 13, [⟨2, 8, 1413417600⟩, ⟨3, 4, 2698488505⟩, ⟨5, 2, 1625770149⟩]⟩,
  ⟨790, 3, 2, [⟨2, 1, 2361⟩, ⟨3, 1, 2909⟩, ⟨787, 1, 2399⟩]⟩,
  ⟨791, 2, 3, [⟨2, 1, 789⟩, ⟨3, 1, 839⟩, ⟨263, 1, 1104⟩]⟩,
  ⟨792, 4, 7, [⟨2, 5, 9456⟩, ⟨3, 1, 10522⟩, ⟨197, 1, 5798⟩]⟩
]

private lemma ok78 : checkBatch 783 batch78 = true := by rfl

private def batch79 : List Witness := [
  ⟨793, 2, 5, [⟨2, 1, 791⟩, ⟨7, 1, 970⟩, ⟨113, 1, 1450⟩]⟩,
  ⟨794, 8, 19, [⟨2, 8, 15845760⟩, ⟨3, 3, 7935650⟩]⟩,
  ⟨795, 14, 17, [⟨2, 11, 34043122713600⟩, ⟨3, 5, 65682595436403⟩, ⟨5, 2, 19619484784592⟩]⟩,
  ⟨796, 3, 3, [⟨2, 1, 2379⟩, ⟨3, 1, 508⟩, ⟨13, 1, 1070⟩]⟩,
  ⟨797, 1, 2, [⟨2, 2, 398⟩, ⟨199, 1, 372⟩]⟩,
  ⟨798, 7, 23, [⟨2, 4, 1993320⟩, ⟨3, 2, 3030931⟩, ⟨5, 1, 2927534⟩, ⟨7, 2, 3467461⟩]⟩,
  ⟨799, 4, 17, [⟨2, 3, 9540⟩, ⟨3, 2, 4717⟩, ⟨5, 1, 3487⟩]⟩,
  ⟨800, 2, 11, [⟨2, 2, 798⟩, ⟨3, 1, 990⟩, ⟨7, 1, 303⟩]⟩,
  ⟨801, 3, 2, [⟨2, 2, 2394⟩, ⟨3, 2, 3752⟩, ⟨7, 1, 1009⟩]⟩,
  ⟨802, 2, 3, [⟨2, 6, 800⟩]⟩
]

private lemma ok79 : checkBatch 793 batch79 = true := by rfl

private def batch80 : List Witness := [
  ⟨803, 3, 7, [⟨2, 6, 2400⟩, ⟨3, 1, 2420⟩]⟩,
  ⟨804, 5, 13, [⟨2, 3, 47940⟩, ⟨3, 1, 72646⟩, ⟨5, 1, 66072⟩, ⟨17, 1, 67574⟩]⟩,
  ⟨805, 2, 5, [⟨2, 1, 803⟩, ⟨11, 1, 654⟩, ⟨73, 1, 1139⟩]⟩,
  ⟨806, 2, 7, [⟨2, 3, 804⟩, ⟨3, 1, 1525⟩, ⟨67, 1, 693⟩]⟩,
  ⟨807, 4, 5, [⟨2, 3, 9636⟩, ⟨3, 1, 13428⟩, ⟨11, 1, 17576⟩]⟩,
  ⟨808, 2, 2, [⟨2, 2, 806⟩, ⟨13, 1, 942⟩]⟩,
  ⟨809, 1, 3, [⟨2, 3, 404⟩, ⟨101, 1, 285⟩]⟩,
  ⟨810, 5, 11, [⟨2, 3, 48300⟩, ⟨3, 1, 31623⟩, ⟨5, 2, 27140⟩]⟩,
  ⟨811, 1, 3, [⟨2, 1, 405⟩, ⟨3, 4, 43⟩]⟩,
  ⟨812, 2, 2, [⟨2, 2, 810⟩, ⟨3, 4, 61⟩]⟩
]

private lemma ok80 : checkBatch 803 batch80 = true := by rfl

private def batch81 : List Witness := [
  ⟨813, 3, 2, [⟨2, 2, 2430⟩, ⟨3, 5, 4754⟩]⟩,
  ⟨814, 4, 13, [⟨2, 4, 9720⟩, ⟨3, 5, 80⟩]⟩,
  ⟨815, 2, 3, [⟨2, 1, 813⟩, ⟨3, 1, 630⟩, ⟨271, 1, 333⟩]⟩,
  ⟨816, 4, 19, [⟨2, 5, 9744⟩, ⟨3, 1, 14332⟩, ⟨7, 1, 4155⟩]⟩,
  ⟨817, 5, 37, [⟨2, 5, 48720⟩, ⟨3, 1, 27163⟩, ⟨5, 1, 11669⟩]⟩,
  ⟨818, 5, 11, [⟨2, 3, 48780⟩, ⟨3, 2, 17976⟩, ⟨5, 1, 17079⟩]⟩,
  ⟨819, 10, 11, [⟨2, 8, 1467849600⟩, ⟨3, 4, 173336639⟩, ⟨5, 2, 1248358867⟩]⟩,
  ⟨820, 2, 2, [⟨2, 2, 818⟩, ⟨409, 1, 764⟩]⟩,
  ⟨821, 1, 2, [⟨2, 2, 410⟩, ⟨5, 1, 814⟩, ⟨41, 1, 556⟩]⟩,
  ⟨822, 5, 7, [⟨2, 3, 49020⟩, ⟨3, 1, 35494⟩, ⟨5, 1, 64708⟩, ⟨19, 1, 28268⟩]⟩
]

private lemma ok81 : checkBatch 813 batch81 = true := by rfl

private def batch82 : List Witness := [
  ⟨823, 1, 3, [⟨2, 1, 411⟩, ⟨3, 1, 332⟩, ⟨137, 1, 797⟩]⟩,
  ⟨824, 4, 11, [⟨2, 5, 9840⟩, ⟨3, 1, 15239⟩, ⟨5, 1, 16439⟩]⟩,
  ⟨825, 3, 2, [⟨2, 2, 2466⟩, ⟨3, 2, 4222⟩, ⟨137, 1, 4175⟩]⟩,
  ⟨826, 30, 31, [⟨2, 28, 105570638205252041337250775040000000⟩, ⟨3, 14, 108550573338678353182307249216423132⟩, ⟨5, 7, 142965310889839050586632506204827582⟩]⟩,
  ⟨827, 1, 2, [⟨2, 1, 413⟩, ⟨7, 1, 372⟩, ⟨59, 1, 453⟩]⟩,
  ⟨828, 3, 6, [⟨2, 1, 2475⟩, ⟨3, 2, 896⟩, ⟨5, 2, 660⟩]⟩,
  ⟨829, 1, 2, [⟨2, 2, 414⟩, ⟨3, 2, 234⟩]⟩,
  ⟨830, 2, 11, [⟨2, 3, 828⟩, ⟨3, 2, 1633⟩]⟩,
  ⟨831, 3, 11, [⟨2, 3, 2484⟩, ⟨3, 3, 1718⟩]⟩,
  ⟨832, 5, 11, [⟨2, 3, 49620⟩, ⟨3, 1, 3155⟩, ⟨5, 1, 35674⟩, ⟨827, 1, 3748⟩]⟩
]

private lemma ok82 : checkBatch 823 batch82 = true := by rfl

private def batch83 : List Witness := [
  ⟨833, 2, 3, [⟨2, 1, 831⟩, ⟨3, 1, 1002⟩, ⟨277, 1, 715⟩]⟩,
  ⟨834, 3, 2, [⟨2, 1, 2493⟩, ⟨3, 2, 3703⟩, ⟨277, 1, 835⟩]⟩,
  ⟨835, 2, 2, [⟨2, 1, 833⟩, ⟨7, 2, 347⟩]⟩,
  ⟨836, 2, 2, [⟨2, 2, 834⟩, ⟨3, 1, 473⟩, ⟨139, 1, 463⟩]⟩,
  ⟨837, 4, 10, [⟨2, 3, 9996⟩, ⟨3, 1, 15315⟩, ⟨7, 2, 3406⟩]⟩,
  ⟨838, 3, 2, [⟨2, 1, 2505⟩, ⟨3, 1, 2371⟩, ⟨5, 1, 2745⟩, ⟨167, 1, 604⟩]⟩,
  ⟨839, 1, 11, [⟨2, 1, 419⟩, ⟨419, 1, 7⟩]⟩,
  ⟨840, 3, 3, [⟨2, 1, 2511⟩, ⟨3, 4, 1356⟩]⟩,
  ⟨841, 4, 7, [⟨2, 3, 10044⟩, ⟨3, 4, 3974⟩]⟩,
  ⟨842, 4, 10, [⟨2, 4, 10056⟩, ⟨3, 1, 11584⟩, ⟨419, 1, 9731⟩]⟩
]

private lemma ok83 : checkBatch 833 batch83 = true := by rfl

private def batch84 : List Witness := [
  ⟨843, 8, 22, [⟨2, 7, 16833600⟩, ⟨3, 2, 8110694⟩, ⟨5, 2, 7268583⟩]⟩,
  ⟨844, 4, 13, [⟨2, 6, 10080⟩, ⟨3, 2, 8778⟩]⟩,
  ⟨845, 5, 11, [⟨2, 6, 50400⟩, ⟨3, 2, 63100⟩]⟩,
  ⟨846, 3, 2, [⟨2, 1, 2529⟩, ⟨3, 2, 637⟩, ⟨281, 1, 3905⟩]⟩,
  ⟨847, 4, 5, [⟨2, 3, 10116⟩, ⟨3, 2, 19074⟩, ⟨281, 1, 18809⟩]⟩,
  ⟨848, 2, 2, [⟨2, 2, 846⟩, ⟨3, 2, 144⟩, ⟨47, 1, 1244⟩]⟩,
  ⟨849, 3, 2, [⟨2, 2, 2538⟩, ⟨3, 3, 2235⟩]⟩,
  ⟨850, 2, 3, [⟨2, 5, 848⟩, ⟨53, 1, 886⟩]⟩,
  ⟨851, 2, 3, [⟨2, 1, 849⟩, ⟨3, 1, 1566⟩, ⟨283, 1, 1692⟩]⟩,
  ⟨852, 4, 5, [⟨2, 7, 10176⟩, ⟨3, 1, 19058⟩]⟩
]

private lemma ok84 : checkBatch 843 batch84 = true := by rfl

private def batch85 : List Witness := [
  ⟨853, 1, 2, [⟨2, 2, 426⟩, ⟨3, 1, 73⟩, ⟨71, 1, 286⟩]⟩,
  ⟨854, 3, 2, [⟨2, 1, 2553⟩, ⟨3, 1, 3508⟩, ⟨23, 1, 298⟩]⟩,
  ⟨855, 3, 19, [⟨2, 3, 2556⟩, ⟨3, 2, 3432⟩]⟩,
  ⟨856, 2, 3, [⟨2, 2, 854⟩, ⟨7, 1, 1151⟩, ⟨61, 1, 25⟩]⟩,
  ⟨857, 1, 3, [⟨2, 3, 428⟩, ⟨107, 1, 304⟩]⟩,
  ⟨858, 6, 14, [⟨2, 6, 306720⟩, ⟨3, 3, 600095⟩]⟩,
  ⟨859, 1, 2, [⟨2, 1, 429⟩, ⟨3, 1, 199⟩, ⟨11, 1, 500⟩]⟩,
  ⟨860, 6, 13, [⟨2, 5, 307440⟩, ⟨3, 2, 487009⟩, ⟨5, 1, 149246⟩]⟩,
  ⟨861, 7, 19, [⟨2, 5, 2152080⟩, ⟨3, 2, 2208672⟩, ⟨5, 1, 247556⟩, ⟨7, 2, 1892727⟩]⟩,
  ⟨862, 2, 3, [⟨2, 3, 860⟩, ⟨5, 1, 627⟩, ⟨43, 1, 68⟩]⟩
]

private lemma ok85 : checkBatch 853 batch85 = true := by rfl

private def batch86 : List Witness := [
  ⟨863, 1, 5, [⟨2, 1, 431⟩, ⟨431, 1, 36⟩]⟩,
  ⟨864, 3, 6, [⟨2, 1, 2583⟩, ⟨3, 2, 41⟩, ⟨7, 1, 3224⟩]⟩,
  ⟨865, 7, 17, [⟨2, 5, 2162160⟩, ⟨3, 3, 1442133⟩, ⟨5, 1, 2410558⟩]⟩,
  ⟨866, 3, 2, [⟨2, 1, 2589⟩, ⟨3, 1, 2953⟩, ⟨863, 1, 2384⟩]⟩,
  ⟨867, 6, 37, [⟨2, 4, 309960⟩, ⟨3, 3, 577183⟩, ⟨5, 1, 364282⟩]⟩,
  ⟨868, 2, 2, [⟨2, 2, 866⟩, ⟨433, 1, 1502⟩]⟩,
  ⟨869, 3, 7, [⟨2, 2, 2598⟩, ⟨3, 1, 2838⟩, ⟨433, 1, 1148⟩]⟩,
  ⟨870, 5, 14, [⟨2, 3, 51900⟩, ⟨3, 1, 31323⟩, ⟨5, 2, 38684⟩]⟩,
  ⟨871, 3, 17, [⟨2, 3, 2604⟩, ⟨3, 1, 397⟩, ⟨7, 1, 1458⟩]⟩,
  ⟨872, 2, 2, [⟨2, 2, 870⟩, ⟨3, 1, 461⟩, ⟨5, 1, 619⟩]⟩
]

private lemma ok86 : checkBatch 863 batch86 = true := by rfl

private def batch87 : List Witness := [
  ⟨873, 4, 10, [⟨2, 3, 10428⟩, ⟨3, 1, 20174⟩, ⟨11, 1, 19492⟩]⟩,
  ⟨874, 3, 2, [⟨2, 1, 2613⟩, ⟨3, 1, 5076⟩, ⟨13, 1, 917⟩]⟩,
  ⟨875, 2, 2, [⟨2, 1, 873⟩, ⟨3, 2, 458⟩, ⟨97, 1, 263⟩]⟩,
  ⟨876, 4, 7, [⟨2, 6, 10464⟩, ⟨3, 1, 8981⟩]⟩,
  ⟨877, 1, 2, [⟨2, 2, 438⟩, ⟨3, 1, 386⟩, ⟨73, 1, 251⟩]⟩,
  ⟨878, 2, 7, [⟨2, 3, 876⟩, ⟨3, 1, 1229⟩, ⟨73, 1, 1071⟩]⟩,
  ⟨879, 4, 11, [⟨2, 3, 10500⟩, ⟨3, 1, 18609⟩, ⟨5, 3, 14647⟩]⟩,
  ⟨880, 6, 37, [⟨2, 5, 314640⟩, ⟨3, 2, 323369⟩, ⟨5, 1, 41272⟩]⟩,
  ⟨881, 1, 3, [⟨2, 4, 440⟩, ⟨5, 1, 847⟩]⟩,
  ⟨882, 8, 17, [⟨2, 8, 17619840⟩, ⟨3, 2, 9002977⟩, ⟨5, 1, 33433996⟩]⟩
]

private lemma ok87 : checkBatch 873 batch87 = true := by rfl

private def batch88 : List Witness := [
  ⟨883, 1, 2, [⟨2, 1, 441⟩, ⟨3, 2, 112⟩, ⟨7, 2, 439⟩]⟩,
  ⟨884, 4, 19, [⟨2, 7, 10560⟩, ⟨3, 1, 2389⟩]⟩,
  ⟨885, 5, 7, [⟨2, 7, 52800⟩, ⟨3, 1, 4599⟩]⟩,
  ⟨886, 4, 13, [⟨2, 4, 10584⟩, ⟨3, 3, 10542⟩]⟩,
  ⟨887, 1, 5, [⟨2, 1, 443⟩, ⟨443, 1, 37⟩]⟩,
  ⟨888, 20, 47, [⟨2, 20, 1055879471548661760000⟩, ⟨3, 8, 1598910373000536600459⟩, ⟨5, 4, 1324258331034139992535⟩]⟩,
  ⟨889, 7, 38, [⟨2, 5, 2222640⟩, ⟨3, 4, 1027642⟩]⟩,
  ⟨890, 2, 5, [⟨2, 4, 888⟩, ⟨3, 1, 382⟩]⟩,
  ⟨891, 5, 13, [⟨2, 4, 53160⟩, ⟨3, 1, 71917⟩, ⟨5, 1, 59086⟩, ⟨443, 1, 41994⟩]⟩,
  ⟨892, 4, 5, [⟨2, 6, 10656⟩, ⟨3, 2, 16040⟩]⟩
]

private lemma ok88 : checkBatch 883 batch88 = true := by rfl

private def batch89 : List Witness := [
  ⟨893, 2, 5, [⟨2, 1, 891⟩, ⟨3, 4, 1718⟩]⟩,
  ⟨894, 3, 3, [⟨2, 1, 2673⟩, ⟨3, 5, 3724⟩]⟩,
  ⟨895, 2, 2, [⟨2, 1, 893⟩, ⟨19, 1, 1233⟩, ⟨47, 1, 356⟩]⟩,
  ⟨896, 2, 6, [⟨2, 2, 894⟩, ⟨3, 1, 545⟩, ⟨149, 1, 499⟩]⟩,
  ⟨897, 4, 5, [⟨2, 3, 10716⟩, ⟨3, 1, 9173⟩, ⟨19, 1, 14244⟩]⟩,
  ⟨898, 6, 11, [⟨2, 6, 321120⟩, ⟨3, 2, 249512⟩, ⟨5, 1, 335546⟩]⟩,
  ⟨899, 4, 13, [⟨2, 3, 10740⟩, ⟨3, 1, 5718⟩, ⟨5, 1, 21406⟩, ⟨179, 1, 17671⟩]⟩,
  ⟨900, 6, 7, [⟨2, 5, 321840⟩, ⟨3, 3, 266481⟩]⟩,
  ⟨901, 4, 11, [⟨2, 3, 10764⟩, ⟨3, 2, 13028⟩, ⟨13, 1, 20321⟩]⟩,
  ⟨902, 2, 11, [⟨2, 3, 900⟩, ⟨3, 2, 24⟩]⟩
]

private lemma ok89 : checkBatch 893 batch89 = true := by rfl

private def batch90 : List Witness := [
  ⟨903, 4, 5, [⟨2, 3, 10788⟩, ⟨3, 1, 12086⟩, ⟨29, 1, 5426⟩]⟩,
  ⟨904, 3, 3, [⟨2, 1, 2703⟩, ⟨3, 1, 347⟩, ⟨17, 1, 4925⟩]⟩,
  ⟨905, 3, 5, [⟨2, 2, 2706⟩, ⟨3, 1, 3200⟩, ⟨11, 1, 5066⟩]⟩,
  ⟨906, 3, 3, [⟨2, 1, 2709⟩, ⟨3, 2, 42⟩, ⟨7, 1, 5333⟩]⟩,
  ⟨907, 1, 2, [⟨2, 1, 453⟩, ⟨3, 1, 476⟩, ⟨151, 1, 72⟩]⟩,
  ⟨908, 3, 3, [⟨2, 1, 2715⟩, ⟨3, 1, 2321⟩, ⟨5, 1, 429⟩, ⟨181, 1, 3566⟩]⟩,
  ⟨909, 3, 5, [⟨2, 2, 2718⟩, ⟨3, 2, 2867⟩, ⟨151, 1, 3113⟩]⟩,
  ⟨910, 3, 2, [⟨2, 1, 2721⟩, ⟨3, 1, 951⟩, ⟨907, 1, 432⟩]⟩,
  ⟨911, 1, 17, [⟨2, 1, 455⟩, ⟨5, 1, 658⟩, ⟨7, 1, 19⟩]⟩,
  ⟨912, 6, 7, [⟨2, 5, 326160⟩, ⟨3, 3, 342234⟩]⟩
]

private lemma ok90 : checkBatch 903 batch90 = true := by rfl

private def batch91 : List Witness := [
  ⟨913, 2, 5, [⟨2, 1, 911⟩, ⟨911, 1, 76⟩]⟩,
  ⟨914, 4, 11, [⟨2, 4, 10920⟩, ⟨3, 1, 11717⟩, ⟨5, 1, 7116⟩]⟩,
  ⟨915, 5, 17, [⟨2, 4, 54600⟩, ⟨3, 1, 100418⟩, ⟨5, 2, 2821⟩]⟩,
  ⟨916, 3, 3, [⟨2, 1, 2739⟩, ⟨3, 1, 925⟩, ⟨11, 1, 3119⟩, ⟨83, 1, 4626⟩]⟩,
  ⟨917, 2, 3, [⟨2, 1, 915⟩, ⟨3, 1, 834⟩, ⟨5, 1, 575⟩, ⟨61, 1, 1448⟩]⟩,
  ⟨918, 4, 7, [⟨2, 4, 10968⟩, ⟨3, 1, 4404⟩, ⟨457, 1, 20011⟩]⟩,
  ⟨919, 1, 7, [⟨2, 1, 459⟩, ⟨3, 3, 17⟩]⟩,
  ⟨920, 3, 3, [⟨2, 1, 2751⟩, ⟨3, 1, 3978⟩, ⟨7, 1, 4163⟩, ⟨131, 1, 2529⟩]⟩,
  ⟨921, 7, 13, [⟨2, 5, 2303280⟩, ⟨3, 2, 148704⟩, ⟨5, 1, 1406798⟩, ⟨7, 1, 1976844⟩]⟩,
  ⟨922, 6, 17, [⟨2, 6, 329760⟩, ⟨3, 2, 141587⟩, ⟨5, 1, 627586⟩]⟩
]

private lemma ok91 : checkBatch 913 batch91 = true := by rfl

private def batch92 : List Witness := [
  ⟨923, 3, 11, [⟨2, 4, 2760⟩, ⟨3, 1, 113⟩, ⟨5, 1, 571⟩]⟩,
  ⟨924, 3, 5, [⟨2, 1, 2763⟩, ⟨3, 2, 3392⟩, ⟨307, 1, 4760⟩]⟩,
  ⟨925, 2, 5, [⟨2, 1, 923⟩, ⟨13, 1, 683⟩, ⟨71, 1, 468⟩]⟩,
  ⟨926, 4, 19, [⟨2, 4, 11064⟩, ⟨3, 1, 13918⟩, ⟨461, 1, 4478⟩]⟩,
  ⟨927, 4, 5, [⟨2, 3, 11076⟩, ⟨3, 1, 18623⟩, ⟨13, 1, 17802⟩]⟩,
  ⟨928, 7, 29, [⟨2, 4, 2320920⟩, ⟨3, 3, 57824⟩, ⟨5, 1, 299304⟩]⟩,
  ⟨929, 1, 3, [⟨2, 5, 464⟩]⟩,
  ⟨930, 3, 2, [⟨2, 1, 2781⟩, ⟨3, 3, 3471⟩, ⟨103, 1, 5473⟩]⟩,
  ⟨931, 3, 13, [⟨2, 6, 2784⟩, ⟨3, 1, 4821⟩]⟩,
  ⟨932, 2, 2, [⟨2, 2, 930⟩, ⟨3, 1, 151⟩, ⟨5, 1, 1802⟩]⟩
]

private lemma ok92 : checkBatch 923 batch92 = true := by rfl

private def batch93 : List Witness := [
  ⟨933, 3, 6, [⟨2, 2, 2790⟩, ⟨3, 2, 4761⟩, ⟨5, 1, 3507⟩]⟩,
  ⟨934, 13, 19, [⟨2, 10, 2867543078400⟩, ⟨3, 6, 3058643752938⟩, ⟨5, 2, 4290280973919⟩]⟩,
  ⟨935, 2, 2, [⟨2, 1, 933⟩, ⟨3, 1, 966⟩, ⟨311, 1, 326⟩]⟩,
  ⟨936, 4, 11, [⟨2, 5, 11184⟩, ⟨3, 1, 19376⟩, ⟨233, 1, 5263⟩]⟩,
  ⟨937, 1, 5, [⟨2, 3, 468⟩, ⟨3, 2, 107⟩]⟩,
  ⟨938, 2, 10, [⟨2, 4, 936⟩, ⟨3, 2, 1210⟩]⟩,
  ⟨939, 4, 14, [⟨2, 3, 11220⟩, ⟨3, 1, 675⟩, ⟨5, 1, 21885⟩, ⟨11, 1, 4262⟩]⟩,
  ⟨940, 2, 2, [⟨2, 2, 938⟩, ⟨7, 1, 1207⟩, ⟨67, 1, 869⟩]⟩,
  ⟨941, 1, 2, [⟨2, 2, 470⟩, ⟨5, 1, 854⟩, ⟨47, 1, 619⟩]⟩,
  ⟨942, 6, 7, [⟨2, 7, 336960⟩, ⟨3, 4, 66845⟩]⟩
]

private lemma ok93 : checkBatch 933 batch93 = true := by rfl

private def batch94 : List Witness := [
  ⟨943, 3, 14, [⟨2, 3, 2820⟩, ⟨3, 1, 681⟩, ⟨5, 1, 4332⟩]⟩,
  ⟨944, 3, 3, [⟨2, 1, 2823⟩, ⟨3, 1, 5362⟩, ⟨941, 1, 3669⟩]⟩,
  ⟨945, 3, 5, [⟨2, 2, 2826⟩, ⟨3, 2, 4015⟩, ⟨157, 1, 3287⟩]⟩,
  ⟨946, 2, 3, [⟨2, 5, 944⟩, ⟨59, 1, 1182⟩]⟩,
  ⟨947, 1, 2, [⟨2, 1, 473⟩, ⟨11, 1, 385⟩, ⟨43, 1, 876⟩]⟩,
  ⟨948, 5, 7, [⟨2, 3, 56580⟩, ⟨3, 1, 44056⟩, ⟨5, 1, 88094⟩, ⟨23, 1, 9405⟩]⟩,
  ⟨949, 11, 19, [⟨2, 9, 18720979200⟩, ⟨3, 4, 8860875233⟩, ⟨5, 2, 21764918819⟩]⟩,
  ⟨950, 3, 2, [⟨2, 1, 2841⟩, ⟨3, 1, 2264⟩, ⟨947, 1, 2616⟩]⟩,
  ⟨951, 3, 11, [⟨2, 3, 2844⟩, ⟨3, 2, 4882⟩, ⟨79, 1, 4167⟩]⟩,
  ⟨952, 2, 2, [⟨2, 2, 950⟩, ⟨5, 2, 463⟩]⟩
]

private lemma ok94 : checkBatch 943 batch94 = true := by rfl

private def batch95 : List Witness := [
  ⟨953, 1, 3, [⟨2, 3, 476⟩, ⟨7, 1, 216⟩]⟩,
  ⟨954, 8, 13, [⟨2, 8, 19071360⟩, ⟨3, 2, 4163225⟩, ⟨5, 1, 27723722⟩]⟩,
  ⟨955, 2, 2, [⟨2, 1, 953⟩, ⟨953, 1, 636⟩]⟩,
  ⟨956, 7, 11, [⟨2, 4, 2391480⟩, ⟨3, 2, 2793222⟩, ⟨5, 1, 268188⟩, ⟨7, 1, 4494708⟩]⟩,
  ⟨957, 15, 31, [⟨2, 12, 615914627328000⟩, ⟨3, 7, 257206444034273⟩, ⟨5, 3, 1156489351436344⟩]⟩,
  ⟨958, 2, 3, [⟨2, 3, 956⟩, ⟨239, 1, 240⟩]⟩,
  ⟨959, 3, 5, [⟨2, 3, 2868⟩, ⟨3, 1, 2735⟩, ⟨239, 1, 3722⟩]⟩,
  ⟨960, 3, 10, [⟨2, 1, 2871⟩, ⟨3, 2, 1847⟩, ⟨11, 1, 1228⟩]⟩,
  ⟨961, 3, 2, [⟨2, 2, 2874⟩, ⟨3, 1, 2026⟩, ⟨479, 1, 3090⟩]⟩,
  ⟨962, 4, 5, [⟨2, 4, 11496⟩, ⟨3, 1, 14846⟩, ⟨479, 1, 14343⟩]⟩
]

private lemma ok95 : checkBatch 953 batch95 = true := by rfl

private def batch96 : List Witness := [
  ⟨963, 4, 5, [⟨2, 3, 11508⟩, ⟨3, 1, 1872⟩, ⟨7, 1, 4639⟩]⟩,
  ⟨964, 4, 11, [⟨2, 9, 11520⟩]⟩,
  ⟨965, 5, 13, [⟨2, 9, 57600⟩]⟩,
  ⟨966, 3, 2, [⟨2, 1, 2889⟩, ⟨3, 3, 4828⟩, ⟨107, 1, 5671⟩]⟩,
  ⟨967, 1, 5, [⟨2, 1, 483⟩, ⟨3, 1, 47⟩, ⟨7, 1, 553⟩]⟩,
  ⟨968, 2, 5, [⟨2, 2, 966⟩, ⟨3, 1, 841⟩, ⟨7, 1, 1220⟩]⟩,
  ⟨969, 28, 31, [⟨2, 25, 143449966139811371365957632000000⟩, ⟨3, 13, 238900791147774727740816468667680⟩, ⟨5, 6, 152875411197842371898232557512295⟩]⟩,
  ⟨970, 6, 7, [⟨2, 6, 347040⟩, ⟨3, 2, 101237⟩, ⟨5, 1, 363795⟩]⟩,
  ⟨971, 1, 6, [⟨2, 1, 485⟩, ⟨5, 1, 654⟩, ⟨97, 1, 709⟩]⟩,
  ⟨972, 5, 11, [⟨2, 3, 58020⟩, ⟨3, 1, 95358⟩, ⟨5, 1, 15443⟩, ⟨967, 1, 28631⟩]⟩
]

private lemma ok96 : checkBatch 963 batch96 = true := by rfl

private def batch97 : List Witness := [
  ⟨973, 3, 6, [⟨2, 2, 2910⟩, ⟨3, 1, 3164⟩, ⟨5, 1, 5019⟩, ⟨97, 1, 2677⟩]⟩,
  ⟨974, 3, 2, [⟨2, 1, 2913⟩, ⟨3, 1, 3434⟩, ⟨971, 1, 185⟩]⟩,
  ⟨975, 6, 7, [⟨2, 4, 348840⟩, ⟨3, 3, 435080⟩, ⟨5, 1, 419634⟩]⟩,
  ⟨976, 2, 2, [⟨2, 2, 974⟩, ⟨487, 1, 130⟩]⟩,
  ⟨977, 1, 3, [⟨2, 4, 488⟩, ⟨61, 1, 850⟩]⟩,
  ⟨978, 3, 2, [⟨2, 1, 2925⟩, ⟨3, 2, 192⟩, ⟨5, 2, 3802⟩]⟩,
  ⟨979, 3, 7, [⟨2, 5, 2928⟩, ⟨3, 1, 421⟩]⟩,
  ⟨980, 8, 11, [⟨2, 9, 19595520⟩, ⟨3, 7, 8660384⟩]⟩,
  ⟨981, 3, 2, [⟨2, 2, 2934⟩, ⟨3, 2, 2215⟩, ⟨163, 1, 2197⟩]⟩,
  ⟨982, 4, 5, [⟨2, 4, 11736⟩, ⟨3, 2, 22549⟩, ⟨163, 1, 19343⟩]⟩
]

private lemma ok97 : checkBatch 973 batch97 = true := by rfl

private def batch98 : List Witness := [
  ⟨983, 1, 5, [⟨2, 1, 491⟩, ⟨491, 1, 41⟩]⟩,
  ⟨984, 6, 19, [⟨2, 5, 352080⟩, ⟨3, 3, 514328⟩]⟩,
  ⟨985, 13, 17, [⟨2, 12, 3026332108800⟩, ⟨3, 10, 4527006048081⟩]⟩,
  ⟨986, 5, 22, [⟨2, 3, 58860⟩, ⟨3, 3, 55532⟩, ⟨5, 1, 90066⟩]⟩,
  ⟨987, 4, 5, [⟨2, 3, 11796⟩, ⟨3, 1, 5585⟩, ⟨983, 1, 1047⟩]⟩,
  ⟨988, 2, 2, [⟨2, 2, 986⟩, ⟨17, 1, 1290⟩]⟩,
  ⟨989, 5, 11, [⟨2, 6, 59040⟩, ⟨3, 2, 31155⟩]⟩,
  ⟨990, 3, 2, [⟨2, 1, 2961⟩, ⟨3, 2, 4091⟩, ⟨7, 1, 381⟩]⟩,
  ⟨991, 1, 6, [⟨2, 1, 495⟩, ⟨3, 2, 292⟩, ⟨5, 1, 540⟩]⟩,
  ⟨992, 6, 31, [⟨2, 5, 354960⟩, ⟨3, 2, 37608⟩, ⟨5, 1, 323318⟩]⟩
]

private lemma ok98 : checkBatch 983 batch98 = true := by rfl

private def batch99 : List Witness := [
  ⟨993, 6, 19, [⟨2, 4, 355320⟩, ⟨3, 3, 272943⟩, ⟨5, 1, 281523⟩]⟩,
  ⟨994, 4, 7, [⟨2, 4, 11880⟩, ⟨3, 3, 10845⟩]⟩,
  ⟨995, 2, 2, [⟨2, 1, 993⟩, ⟨3, 1, 446⟩, ⟨331, 1, 1577⟩]⟩,
  ⟨996, 7, 11, [⟨2, 4, 2492280⟩, ⟨3, 2, 4121049⟩, ⟨5, 1, 4644534⟩, ⟨7, 1, 781558⟩]⟩,
  ⟨997, 1, 7, [⟨2, 2, 498⟩, ⟨3, 1, 895⟩, ⟨83, 1, 374⟩]⟩,
  ⟨998, 2, 5, [⟨2, 3, 996⟩, ⟨3, 1, 768⟩, ⟨83, 1, 1210⟩]⟩,
  ⟨999, 7, 19, [⟨2, 9, 2499840⟩, ⟨3, 2, 1295752⟩]⟩,
  ⟨1000, 2, 2, [⟨2, 2, 998⟩, ⟨499, 1, 932⟩]⟩
]

private lemma ok99 : checkBatch 993 batch99 = true := by rfl


end OMA.Sol_a231631_H1

theorem OMA.solution : OMA.R_oeis_a231631_R1.H1 := by
  intro n h2 h1000

  by_cases h_0 : n < 13

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch0 3 OMA.Sol_a231631_H1.ok0 n (by omega) h_0 h2

  by_cases h_1 : n < 23

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch1 13 OMA.Sol_a231631_H1.ok1 n (by omega) h_1 h2

  by_cases h_2 : n < 33

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch2 23 OMA.Sol_a231631_H1.ok2 n (by omega) h_2 h2

  by_cases h_3 : n < 43

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch3 33 OMA.Sol_a231631_H1.ok3 n (by omega) h_3 h2

  by_cases h_4 : n < 53

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch4 43 OMA.Sol_a231631_H1.ok4 n (by omega) h_4 h2

  by_cases h_5 : n < 63

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch5 53 OMA.Sol_a231631_H1.ok5 n (by omega) h_5 h2

  by_cases h_6 : n < 73

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch6 63 OMA.Sol_a231631_H1.ok6 n (by omega) h_6 h2

  by_cases h_7 : n < 83

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch7 73 OMA.Sol_a231631_H1.ok7 n (by omega) h_7 h2

  by_cases h_8 : n < 93

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch8 83 OMA.Sol_a231631_H1.ok8 n (by omega) h_8 h2

  by_cases h_9 : n < 103

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch9 93 OMA.Sol_a231631_H1.ok9 n (by omega) h_9 h2

  by_cases h_10 : n < 113

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch10 103 OMA.Sol_a231631_H1.ok10 n (by omega) h_10 h2

  by_cases h_11 : n < 123

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch11 113 OMA.Sol_a231631_H1.ok11 n (by omega) h_11 h2

  by_cases h_12 : n < 133

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch12 123 OMA.Sol_a231631_H1.ok12 n (by omega) h_12 h2

  by_cases h_13 : n < 143

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch13 133 OMA.Sol_a231631_H1.ok13 n (by omega) h_13 h2

  by_cases h_14 : n < 153

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch14 143 OMA.Sol_a231631_H1.ok14 n (by omega) h_14 h2

  by_cases h_15 : n < 163

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch15 153 OMA.Sol_a231631_H1.ok15 n (by omega) h_15 h2

  by_cases h_16 : n < 173

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch16 163 OMA.Sol_a231631_H1.ok16 n (by omega) h_16 h2

  by_cases h_17 : n < 183

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch17 173 OMA.Sol_a231631_H1.ok17 n (by omega) h_17 h2

  by_cases h_18 : n < 193

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch18 183 OMA.Sol_a231631_H1.ok18 n (by omega) h_18 h2

  by_cases h_19 : n < 203

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch19 193 OMA.Sol_a231631_H1.ok19 n (by omega) h_19 h2

  by_cases h_20 : n < 213

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch20 203 OMA.Sol_a231631_H1.ok20 n (by omega) h_20 h2

  by_cases h_21 : n < 223

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch21 213 OMA.Sol_a231631_H1.ok21 n (by omega) h_21 h2

  by_cases h_22 : n < 233

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch22 223 OMA.Sol_a231631_H1.ok22 n (by omega) h_22 h2

  by_cases h_23 : n < 243

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch23 233 OMA.Sol_a231631_H1.ok23 n (by omega) h_23 h2

  by_cases h_24 : n < 253

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch24 243 OMA.Sol_a231631_H1.ok24 n (by omega) h_24 h2

  by_cases h_25 : n < 263

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch25 253 OMA.Sol_a231631_H1.ok25 n (by omega) h_25 h2

  by_cases h_26 : n < 273

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch26 263 OMA.Sol_a231631_H1.ok26 n (by omega) h_26 h2

  by_cases h_27 : n < 283

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch27 273 OMA.Sol_a231631_H1.ok27 n (by omega) h_27 h2

  by_cases h_28 : n < 293

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch28 283 OMA.Sol_a231631_H1.ok28 n (by omega) h_28 h2

  by_cases h_29 : n < 303

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch29 293 OMA.Sol_a231631_H1.ok29 n (by omega) h_29 h2

  by_cases h_30 : n < 313

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch30 303 OMA.Sol_a231631_H1.ok30 n (by omega) h_30 h2

  by_cases h_31 : n < 323

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch31 313 OMA.Sol_a231631_H1.ok31 n (by omega) h_31 h2

  by_cases h_32 : n < 333

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch32 323 OMA.Sol_a231631_H1.ok32 n (by omega) h_32 h2

  by_cases h_33 : n < 343

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch33 333 OMA.Sol_a231631_H1.ok33 n (by omega) h_33 h2

  by_cases h_34 : n < 353

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch34 343 OMA.Sol_a231631_H1.ok34 n (by omega) h_34 h2

  by_cases h_35 : n < 363

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch35 353 OMA.Sol_a231631_H1.ok35 n (by omega) h_35 h2

  by_cases h_36 : n < 373

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch36 363 OMA.Sol_a231631_H1.ok36 n (by omega) h_36 h2

  by_cases h_37 : n < 383

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch37 373 OMA.Sol_a231631_H1.ok37 n (by omega) h_37 h2

  by_cases h_38 : n < 393

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch38 383 OMA.Sol_a231631_H1.ok38 n (by omega) h_38 h2

  by_cases h_39 : n < 403

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch39 393 OMA.Sol_a231631_H1.ok39 n (by omega) h_39 h2

  by_cases h_40 : n < 413

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch40 403 OMA.Sol_a231631_H1.ok40 n (by omega) h_40 h2

  by_cases h_41 : n < 423

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch41 413 OMA.Sol_a231631_H1.ok41 n (by omega) h_41 h2

  by_cases h_42 : n < 433

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch42 423 OMA.Sol_a231631_H1.ok42 n (by omega) h_42 h2

  by_cases h_43 : n < 443

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch43 433 OMA.Sol_a231631_H1.ok43 n (by omega) h_43 h2

  by_cases h_44 : n < 453

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch44 443 OMA.Sol_a231631_H1.ok44 n (by omega) h_44 h2

  by_cases h_45 : n < 463

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch45 453 OMA.Sol_a231631_H1.ok45 n (by omega) h_45 h2

  by_cases h_46 : n < 473

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch46 463 OMA.Sol_a231631_H1.ok46 n (by omega) h_46 h2

  by_cases h_47 : n < 483

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch47 473 OMA.Sol_a231631_H1.ok47 n (by omega) h_47 h2

  by_cases h_48 : n < 493

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch48 483 OMA.Sol_a231631_H1.ok48 n (by omega) h_48 h2

  by_cases h_49 : n < 503

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch49 493 OMA.Sol_a231631_H1.ok49 n (by omega) h_49 h2

  by_cases h_50 : n < 513

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch50 503 OMA.Sol_a231631_H1.ok50 n (by omega) h_50 h2

  by_cases h_51 : n < 523

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch51 513 OMA.Sol_a231631_H1.ok51 n (by omega) h_51 h2

  by_cases h_52 : n < 533

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch52 523 OMA.Sol_a231631_H1.ok52 n (by omega) h_52 h2

  by_cases h_53 : n < 543

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch53 533 OMA.Sol_a231631_H1.ok53 n (by omega) h_53 h2

  by_cases h_54 : n < 553

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch54 543 OMA.Sol_a231631_H1.ok54 n (by omega) h_54 h2

  by_cases h_55 : n < 563

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch55 553 OMA.Sol_a231631_H1.ok55 n (by omega) h_55 h2

  by_cases h_56 : n < 573

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch56 563 OMA.Sol_a231631_H1.ok56 n (by omega) h_56 h2

  by_cases h_57 : n < 583

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch57 573 OMA.Sol_a231631_H1.ok57 n (by omega) h_57 h2

  by_cases h_58 : n < 593

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch58 583 OMA.Sol_a231631_H1.ok58 n (by omega) h_58 h2

  by_cases h_59 : n < 603

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch59 593 OMA.Sol_a231631_H1.ok59 n (by omega) h_59 h2

  by_cases h_60 : n < 613

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch60 603 OMA.Sol_a231631_H1.ok60 n (by omega) h_60 h2

  by_cases h_61 : n < 623

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch61 613 OMA.Sol_a231631_H1.ok61 n (by omega) h_61 h2

  by_cases h_62 : n < 633

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch62 623 OMA.Sol_a231631_H1.ok62 n (by omega) h_62 h2

  by_cases h_63 : n < 643

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch63 633 OMA.Sol_a231631_H1.ok63 n (by omega) h_63 h2

  by_cases h_64 : n < 653

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch64 643 OMA.Sol_a231631_H1.ok64 n (by omega) h_64 h2

  by_cases h_65 : n < 663

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch65 653 OMA.Sol_a231631_H1.ok65 n (by omega) h_65 h2

  by_cases h_66 : n < 673

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch66 663 OMA.Sol_a231631_H1.ok66 n (by omega) h_66 h2

  by_cases h_67 : n < 683

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch67 673 OMA.Sol_a231631_H1.ok67 n (by omega) h_67 h2

  by_cases h_68 : n < 693

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch68 683 OMA.Sol_a231631_H1.ok68 n (by omega) h_68 h2

  by_cases h_69 : n < 703

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch69 693 OMA.Sol_a231631_H1.ok69 n (by omega) h_69 h2

  by_cases h_70 : n < 713

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch70 703 OMA.Sol_a231631_H1.ok70 n (by omega) h_70 h2

  by_cases h_71 : n < 723

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch71 713 OMA.Sol_a231631_H1.ok71 n (by omega) h_71 h2

  by_cases h_72 : n < 733

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch72 723 OMA.Sol_a231631_H1.ok72 n (by omega) h_72 h2

  by_cases h_73 : n < 743

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch73 733 OMA.Sol_a231631_H1.ok73 n (by omega) h_73 h2

  by_cases h_74 : n < 753

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch74 743 OMA.Sol_a231631_H1.ok74 n (by omega) h_74 h2

  by_cases h_75 : n < 763

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch75 753 OMA.Sol_a231631_H1.ok75 n (by omega) h_75 h2

  by_cases h_76 : n < 773

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch76 763 OMA.Sol_a231631_H1.ok76 n (by omega) h_76 h2

  by_cases h_77 : n < 783

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch77 773 OMA.Sol_a231631_H1.ok77 n (by omega) h_77 h2

  by_cases h_78 : n < 793

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch78 783 OMA.Sol_a231631_H1.ok78 n (by omega) h_78 h2

  by_cases h_79 : n < 803

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch79 793 OMA.Sol_a231631_H1.ok79 n (by omega) h_79 h2

  by_cases h_80 : n < 813

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch80 803 OMA.Sol_a231631_H1.ok80 n (by omega) h_80 h2

  by_cases h_81 : n < 823

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch81 813 OMA.Sol_a231631_H1.ok81 n (by omega) h_81 h2

  by_cases h_82 : n < 833

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch82 823 OMA.Sol_a231631_H1.ok82 n (by omega) h_82 h2

  by_cases h_83 : n < 843

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch83 833 OMA.Sol_a231631_H1.ok83 n (by omega) h_83 h2

  by_cases h_84 : n < 853

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch84 843 OMA.Sol_a231631_H1.ok84 n (by omega) h_84 h2

  by_cases h_85 : n < 863

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch85 853 OMA.Sol_a231631_H1.ok85 n (by omega) h_85 h2

  by_cases h_86 : n < 873

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch86 863 OMA.Sol_a231631_H1.ok86 n (by omega) h_86 h2

  by_cases h_87 : n < 883

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch87 873 OMA.Sol_a231631_H1.ok87 n (by omega) h_87 h2

  by_cases h_88 : n < 893

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch88 883 OMA.Sol_a231631_H1.ok88 n (by omega) h_88 h2

  by_cases h_89 : n < 903

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch89 893 OMA.Sol_a231631_H1.ok89 n (by omega) h_89 h2

  by_cases h_90 : n < 913

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch90 903 OMA.Sol_a231631_H1.ok90 n (by omega) h_90 h2

  by_cases h_91 : n < 923

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch91 913 OMA.Sol_a231631_H1.ok91 n (by omega) h_91 h2

  by_cases h_92 : n < 933

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch92 923 OMA.Sol_a231631_H1.ok92 n (by omega) h_92 h2

  by_cases h_93 : n < 943

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch93 933 OMA.Sol_a231631_H1.ok93 n (by omega) h_93 h2

  by_cases h_94 : n < 953

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch94 943 OMA.Sol_a231631_H1.ok94 n (by omega) h_94 h2

  by_cases h_95 : n < 963

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch95 953 OMA.Sol_a231631_H1.ok95 n (by omega) h_95 h2

  by_cases h_96 : n < 973

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch96 963 OMA.Sol_a231631_H1.ok96 n (by omega) h_96 h2

  by_cases h_97 : n < 983

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch97 973 OMA.Sol_a231631_H1.ok97 n (by omega) h_97 h2

  by_cases h_98 : n < 993

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch98 983 OMA.Sol_a231631_H1.ok98 n (by omega) h_98 h2

  · exact OMA.Sol_a231631_H1.checkBatch_sound OMA.Sol_a231631_H1.batch99 993 OMA.Sol_a231631_H1.ok99 n (by omega) (by show n < 1001; omega) h2
