-- Credit: @MBimrose
import OMAStatements.S_oeis_a186265
-- Builds on reductions/oeis-a186265.R2.lean (lefttosolve main).
-- Credit: the sharp-deficit criterion is inspired by that reduction; the
-- recurrence, window, block and square-root arguments below are rewritten
-- from scratch in a different vocabulary and proof shape.

/-!
# A186265 sharp deficit reduction, standalone R3

The recurrence is packaged through the potential `pot n = n + val n` and a
parity switch `turn`.  On a positive run the potential never increases; a
full window either drops it by at least two or exhibits a forbidden common
divisor of the step pair.  If the endpoint is not twin prime, the number of
full windows before the next zero is bounded, and the resulting gap
inequality contradicts the squared sharp criterion.  The residual hypotheses
H1 and H2 cover exactly the failures of that criterion.
-/

namespace OMA.R_oeis_a186265_R3
open OMA.S_oeis_a186265

/-- Absolute value of the current term. -/
private def val (n : ℕ) : ℕ := (u n).natAbs

/-- Parity-dependent incoming shift at index `m`. -/
private def turn (m : ℕ) : ℕ := if Even m then m + 1 else m - 1

/-- Index plus current absolute value. -/
private def pot (n : ℕ) : ℕ := n + val n

/-- Divisor sitting opposite `turn (n+1)` at transition `n → n+1`. -/
private def guard (n : ℕ) : ℕ := pot n + (if Even (n + 1) then 2 else 0)

/-- gcd cost of the transition `n → n+1`. -/
private def stepG (n : ℕ) : ℕ := Nat.gcd (guard n) (turn (n + 1))

private lemma val_nonneg : ∀ n, 0 ≤ u n
  | 0 => by simp [u]
  | 1 => by simp [u]
  | (_ + 2) => abs_nonneg _

private lemma val_cast (n : ℕ) : (val n : ℤ) = u n := by
  unfold val
  exact Int.natAbs_of_nonneg (val_nonneg n)

private lemma turn_cast {m : ℕ} (hm : 1 ≤ m) : (turn m : ℤ) = (m : ℤ) + f m := by
  unfold turn f
  by_cases he : Even m
  · rw [if_pos he, he.neg_one_pow]
    push_cast
    ring
  · have ho : Odd m := Nat.not_even_iff_odd.mp he
    rw [if_neg he, ho.neg_one_pow]
    have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub hm]
      simp
    rw [hsub]
    ring

private lemma natAbs_gcd_sub (a b : ℕ) :
    (|(a : ℤ) - (Nat.gcd a b : ℤ)|).natAbs =
      if a = 0 then b else a - Nat.gcd a b := by
  by_cases ha : a = 0
  · subst a
    simp [Nat.gcd_zero_left]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have hle : Nat.gcd a b ≤ a := Nat.gcd_le_left b hapos
    have hnn : (0 : ℤ) ≤ (a : ℤ) - (Nat.gcd a b : ℤ) := by omega
    rw [if_neg ha, abs_of_nonneg hnn]
    omega

private lemma val_succ {n : ℕ} (hn : 1 ≤ n) :
    val (n + 1) =
      if val n = 0 then turn (n + 1)
      else val n - Nat.gcd (val n) (turn (n + 1)) := by
  have hrec : u (n + 1) =
      |u n - (Int.gcd (u n) ((n + 1 : ℕ) + f (n + 1)) : ℤ)| := by
    rcases n with _ | m
    · omega
    · rfl
  have hg : (Int.gcd (u n) ((n + 1 : ℕ) + f (n + 1)) : ℤ) =
      (Nat.gcd (val n) (turn (n + 1)) : ℤ) := by
    rw [← turn_cast (show 1 ≤ n + 1 by omega), ← val_cast n, Int.gcd_eq_natAbs]
    simp only [Int.natAbs_natCast]
  have hval : val (n + 1) =
      (|(val n : ℤ) - (Nat.gcd (val n) (turn (n + 1)) : ℤ)|).natAbs := by
    change (u (n + 1)).natAbs = _
    rw [hrec]
    have hinside : u n - (Int.gcd (u n) ((n + 1 : ℕ) + f (n + 1)) : ℤ) =
        (val n : ℤ) - (Nat.gcd (val n) (turn (n + 1)) : ℤ) := by
      rw [hg, ← val_cast n]
    rw [hinside]
  rw [hval]
  exact natAbs_gcd_sub (val n) (turn (n + 1))

private lemma guard_eq (n : ℕ) : guard n = val n + turn (n + 1) := by
  unfold guard pot turn
  split_ifs <;> omega

private lemma stepG_gcd (n : ℕ) : stepG n = Nat.gcd (val n) (turn (n + 1)) := by
  unfold stepG
  rw [guard_eq n, Nat.gcd_add_self_left]

private lemma pot_step {n : ℕ} (hn : 1 ≤ n) (hv : val n ≠ 0) :
    pot (n + 1) + stepG n = pot n + 1 := by
  have hle : Nat.gcd (val n) (turn (n + 1)) ≤ val n :=
    Nat.gcd_le_left (turn (n + 1)) (Nat.pos_of_ne_zero hv)
  have hs := val_succ hn
  rw [if_neg hv] at hs
  unfold pot
  rw [hs, stepG_gcd]
  omega

private lemma turn_pos {n : ℕ} (hn : 1 ≤ n) : 0 < turn (n + 1) := by
  unfold turn
  split_ifs <;> omega

private lemma pot_nonincreasing {n : ℕ} (hn : 1 ≤ n) (hv : 0 < val n) :
    pot (n + 1) ≤ pot n := by
  have hs := pot_step hn (Nat.ne_of_gt hv)
  have hg : 0 < stepG n := by
    rw [stepG_gcd]
    exact Nat.gcd_pos_of_pos_right _ (turn_pos hn)
  omega

private lemma pot_antitone {s y : ℕ} (hs : 1 ≤ s)
    (hpos : ∀ j, s ≤ j → j < y → 0 < val j) {a b : ℕ}
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ y) :
    pot b ≤ pot a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
      have hv : 0 < val j := hpos j (by omega) (by omega)
      have hdrop := pot_nonincreasing (n := j) (by omega) hv
      have hpre := ih (by omega)
      omega

private lemma odd_mod_of_dvd {a b : ℕ} (hb : b % 2 = 1) (h : a ∣ b) : a % 2 = 1 := by
  have hbpos : 0 < b := by omega
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos h hbpos
  by_contra hcon
  have h2a : 2 ∣ a := by omega
  have h2b : 2 ∣ b := h2a.trans h
  have hb0 : b % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2b
  omega

private lemma pot_odd {n : ℕ} (hn : 3 ≤ n) : Odd (pot n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [Nat.odd_iff] at ih ⊢
      by_cases hv : val k = 0
      · have hs := val_succ (n := k) (by omega)
        rw [if_pos hv] at hs
        unfold pot
        rw [hs]
        unfold turn
        split_ifs <;> omega
      · have hs := pot_step (n := k) (by omega) hv
        have hguard : guard k % 2 = 1 := by
          unfold guard
          split_ifs <;> omega
        have hgodd : stepG k % 2 = 1 :=
          odd_mod_of_dvd hguard (by unfold stepG; exact Nat.gcd_dvd_left _ _)
        omega

private lemma prime_factor_le_sqrt {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ N.Prime) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q ≤ N.sqrt := by
  have hNne : N ≠ 1 := by omega
  refine ⟨N.minFac, Nat.minFac_prime hNne, Nat.minFac_dvd N, ?_⟩
  obtain ⟨k, hk⟩ := Nat.minFac_dvd N
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, Nat.mul_zero] at hk
    omega
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by omega
    have hNp : N = N.minFac := by
      calc N = N.minFac * k := hk
        _ = N.minFac := by rw [hk1, Nat.mul_one]
    exact hcomp (hNp.symm ▸ Nat.minFac_prime hNne)
  have hpk : N.minFac ≤ k := by
    apply Nat.minFac_le_of_dvd hk2
    exact ⟨N.minFac, by
      calc N = N.minFac * k := hk
        _ = k * N.minFac := by ring⟩
  rw [Nat.le_sqrt]
  calc N.minFac * N.minFac ≤ N.minFac * k := Nat.mul_le_mul_left _ hpk
    _ = N := by rw [← hk]

private lemma nat_le_real_sqrt {q N : ℕ} (h : q ≤ N.sqrt) :
    (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hsq : q * q ≤ N := by
    calc q * q ≤ N.sqrt * N.sqrt := Nat.mul_le_mul h h
      _ ≤ N := Nat.sqrt_le N
  have hsqR : (q : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [sq]
    exact_mod_cast hsq
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsqR

private lemma exists_multiple_window (m k b : ℕ) (hm : 0 < m) :
    ∃ j, k ≤ j ∧ j < k + m ∧ m ∣ j + b := by
  let r := (k + b) % m
  have hrlt : r < m := Nat.mod_lt (k + b) hm
  have hdiv := Nat.div_add_mod (k + b) m
  by_cases hzero : r = 0
  · refine ⟨k, le_rfl, by omega, ?_⟩
    have hz : (k + b) % m = 0 := hzero
    simpa using Nat.dvd_of_mod_eq_zero hz
  · refine ⟨k + (m - r), by omega, by omega, ?_⟩
    have hkb : k + b = m * ((k + b) / m) + r := by
      dsimp [r]
      omega
    have hsum : k + (m - r) + b = m * ((k + b) / m + 1) := by
      calc k + (m - r) + b = (k + b) + (m - r) := by omega
        _ = (m * ((k + b) / m) + r) + (m - r) := by
              conv_lhs => rw [hkb]
        _ = m * ((k + b) / m) + m := by omega
        _ = m * ((k + b) / m + 1) := by ring
    exact ⟨_, hsum⟩

private lemma find_bad_step {C C₀ k : ℕ} (hC3 : 3 ≤ C) (hCodd : Odd C)
    (hnot : ¬ (C.Prime ∧ (C + 2).Prime)) (hk : C ≤ C₀) :
    ∃ j, k ≤ j ∧ j < k + 2 * (C₀ + 2).sqrt ∧
      ¬ Nat.Coprime (if Even (j + 1) then C + 2 else C) (turn (j + 1)) := by
  by_cases hp : C.Prime
  · have hn : ¬ (C + 2).Prime := fun h2 => hnot ⟨hp, h2⟩
    obtain ⟨q, hq, hqdiv, hqsqrt⟩ :=
      prime_factor_le_sqrt (by omega : 2 ≤ C + 2) hn
    have hqsub : q ≤ (C₀ + 2).sqrt :=
      hqsqrt.trans (Nat.sqrt_le_sqrt (by omega))
    have hC2odd : Odd (C + 2) := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp hCodd
      omega
    have hqodd : Odd q := Odd.of_dvd_nat hC2odd hqdiv
    have hqmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
    obtain ⟨j, hjk, hjlt, hjm⟩ :=
      exists_multiple_window (2 * q) k (q + 2) (by omega)
    have hq_mem : q ∣ j + (q + 2) := (dvd_mul_left q 2).trans hjm
    have hq_j2 : q ∣ j + 2 := by
      have hsub := Nat.dvd_sub hq_mem (dvd_refl q)
      rw [show j + (q + 2) - q = j + 2 by omega] at hsub
      exact hsub
    have h2j : 2 ∣ j + (q + 2) := (dvd_mul_right 2 q).trans hjm
    have h2jmod : (j + (q + 2)) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2j
    have hjodd : Odd j := by
      rw [Nat.odd_iff]
      omega
    have hej1 : Even (j + 1) := by
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp hjodd
      omega
    have hturn : turn (j + 1) = j + 2 := by
      simp [turn, hej1]
    have hguard : (if Even (j + 1) then C + 2 else C) = C + 2 := by
      simp [hej1]
    refine ⟨j, hjk, by omega, ?_⟩
    rw [hguard, hturn]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqdiv, hq_j2⟩
  · obtain ⟨q, hq, hqdiv, hqsqrt⟩ :=
      prime_factor_le_sqrt (by omega : 2 ≤ C) hp
    have hqpos : 0 < q := hq.pos
    have hqsub : q ≤ (C₀ + 2).sqrt :=
      hqsqrt.trans (Nat.sqrt_le_sqrt (by omega))
    obtain ⟨j, hjk, hjlt, hjm⟩ :=
      exists_multiple_window (2 * q) k 0 (by omega)
    simp only [Nat.add_zero] at hjm
    have h2j : 2 ∣ j := (dvd_mul_right 2 q).trans hjm
    have hqj : q ∣ j := (dvd_mul_left q 2).trans hjm
    have hjeven : Even j := Nat.even_iff.mpr (by
      have := Nat.dvd_iff_mod_eq_zero.mp h2j
      omega)
    have hnoj1 : ¬ Even (j + 1) := by
      have hoddj1 : Odd (j + 1) := by
        rw [Nat.odd_iff]
        have := Nat.even_iff.mp hjeven
        omega
      exact Nat.not_even_iff_odd.mpr hoddj1
    have hturn : turn (j + 1) = j := by
      simp [turn, hnoj1]
    have hguard : (if Even (j + 1) then C + 2 else C) = C := by
      simp [hnoj1]
    refine ⟨j, hjk, by omega, ?_⟩
    rw [hguard, hturn]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqdiv, hqj⟩

private lemma coprime_of_lt_prime {p q : ℕ} (hp : p.Prime)
    (hqpos : 0 < q) (hqp : q < p) : Nat.Coprime p q := by
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hdiv
  have hle := Nat.le_of_dvd hqpos hdiv
  omega

private lemma twin_certificate {n z : ℕ} (hn : 1 ≤ n) (hv : 0 < val n)
    (hs : pot n = z) (hp : z.Prime) (hp2 : (z + 2).Prime) :
    val z = 0 ∧ ∀ k, n ≤ k → k < z → 0 < val k := by
  have hzn : z - n = val n := by
    unfold pot at hs
    omega
  have hmain : ∀ d, d ≤ z - n → val (n + d) = (z - n) - d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro hd
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp [hzn]
        · set m := n + (d - 1) with hmdef
          have hm_step : m + 1 = n + d := by
            rw [hmdef]
            omega
          have hprev : val m = (z - n) - (d - 1) := by
            have := ih (d - 1) (by omega) (by omega)
            simpa [hmdef] using this
          have hvm : 0 < val m := by
            rw [hprev]
            omega
          have hpotm : pot m = z := by
            unfold pot
            rw [hprev]
            omega
          have hm1 : 1 ≤ m := by
            rw [hmdef]
            omega
          have hmlt : m < z := by
            rw [hmdef]
            omega
          have hgu : guard m = val m + turn (m + 1) := guard_eq m
          have hgp : (guard m).Prime := by
            unfold guard
            rw [hpotm]
            by_cases he : Even (m + 1)
            · rw [if_pos he]
              exact hp2
            · rw [if_neg he]
              simpa using hp
          have hgt : turn (m + 1) < guard m := by
            unfold guard turn
            rw [hpotm]
            split_ifs <;> omega
          have hqpos : 0 < turn (m + 1) := turn_pos hm1
          have hcop : Nat.Coprime (guard m) (turn (m + 1)) :=
            coprime_of_lt_prime hgp hqpos hgt
          have hgcd : Nat.gcd (val m) (turn (m + 1)) = 1 := by
            have h := hcop.gcd_eq_one
            rw [hgu, Nat.gcd_add_self_left] at h
            exact h
          have hrec := val_succ (n := m) hm1
          rw [if_neg (Nat.ne_of_gt hvm), hgcd] at hrec
          calc val (n + d) = val (m + 1) := by rw [hm_step]
            _ = val m - 1 := hrec
            _ = (z - n) - (d - 1) - 1 := by rw [hprev]
            _ = (z - n) - d := by omega
  have hzd : n ≤ z := by omega
  refine ⟨?_, ?_⟩
  · have hz_eq : z = n + (z - n) := by omega
    rw [hz_eq, hmain (z - n) le_rfl]
    omega
  · intro k hk hkz
    have hd : k - n ≤ z - n := by omega
    have hk_eq : n + (k - n) = k := by omega
    rw [← hk_eq, hmain (k - n) hd]
    omega

private lemma plateau_gcd_one {s y C a b j : ℕ} (hs : 1 ≤ s)
    (hpos : ∀ i, s ≤ i → i < y → 0 < val i)
    (ha : s ≤ a) (hb : b ≤ y) (_hab : a ≤ b)
    (hpa : pot a = C) (hpb : pot b = C)
    (haj : a ≤ j) (hjb : j < b) :
    Nat.gcd (guard j) (turn (j + 1)) = 1 := by
  have hjy : j < y := by omega
  have hposj : 0 < val j := hpos j (by omega) hjy
  have hstep := pot_step (n := j) (by omega) (Nat.ne_of_gt hposj)
  have hsj : s ≤ j := by omega
  have hanti1 := pot_antitone (s := s) (y := y) (by omega) hpos
    (a := a) (b := j) ha (by omega) (by omega)
  have hanti2 := pot_antitone (s := s) (y := y) (by omega) hpos
    (a := j) (b := b) hsj (by omega) hb
  have hpotj : pot j = C := by omega
  have hanti3 := pot_antitone (s := s) (y := y) (by omega) hpos
    (a := a) (b := j + 1) ha (by omega) (by omega)
  have hanti4 := pot_antitone (s := s) (y := y) (by omega) hpos
    (a := j + 1) (b := b) (by omega) (by omega) hb
  have hpotj1 : pot (j + 1) = C := by omega
  have hgone : stepG j = 1 := by omega
  rw [stepG_gcd] at hgone
  rw [guard_eq j, Nat.gcd_add_self_left]
  exact hgone

private lemma block_drop {s y C₀ : ℕ} (hs : 3 ≤ s)
    (hy0 : val y = 0) (_hy7 : 7 ≤ y)
    (hpos : ∀ j, s ≤ j → j < y → 0 < val j)
    (hC : pot s ≤ C₀)
    (hbad : ¬ (y.Prime ∧ (y + 2).Prime))
    (hlen : s + 2 * (C₀ + 2).sqrt ≤ y) :
    pot (s + 2 * (C₀ + 2).sqrt) + 2 ≤ pot s := by
  let W := 2 * (C₀ + 2).sqrt
  let C := pot s
  have hC0pos : 0 < C₀ + 2 := by
    have : 3 ≤ pot s := by unfold pot; omega
    omega
  have hWpos : 0 < W := by
    have hsq : 0 < (C₀ + 2).sqrt := Nat.sqrt_pos.mpr hC0pos
    dsimp [W]
    omega
  have hsW : s + W ≤ y := hlen
  have hsy : s ≤ y := by omega
  have hpoty : pot y = y := by
    unfold pot
    simp [hy0]
  have htop0 := pot_antitone (s := s) (y := y) (by omega) hpos
    (a := s) (b := y) le_rfl hsy le_rfl
  have hyC : y ≤ C := by
    dsimp [C]
    simpa [hpoty] using htop0
  have hnotC : ¬ (C.Prime ∧ (C + 2).Prime) := by
    rintro ⟨hcp, hcp2⟩
    have hvs : 0 < val s := hpos s le_rfl (by omega)
    obtain ⟨hzeroC, hnoC⟩ := twin_certificate (n := s) (z := C)
      (by omega) hvs rfl hcp hcp2
    have hCy : C ≤ y := by
      by_contra hcon
      have hyC' : y < C := by omega
      have hposy := hnoC y (by omega) hyC'
      omega
    have heq : C = y := by omega
    exact hbad (heq ▸ ⟨hcp, hcp2⟩)
  have hC3 : 3 ≤ C := by
    have : s ≤ C := by dsimp [C, pot]; omega
    omega
  have hCodd : Odd C := by
    simpa [C] using pot_odd hs
  have hend : s + W ≤ y := hlen
  have hass : pot (s + W) ≤ C := by
    have h := pot_antitone (s := s) (y := y) (by omega) hpos
      (a := s) (b := s + W) le_rfl (by omega) (by omega)
    dsimp [C]
    exact h
  change pot (s + W) + 2 ≤ C
  by_contra hneg
  have hgt : C < pot (s + W) + 2 := by omega
  have hoddS : pot (s + W) % 2 = 1 := by
    have := pot_odd (n := s + W) (by omega)
    exact Nat.odd_iff.mp this
  have hoddC : C % 2 = 1 := Nat.odd_iff.mp hCodd
  have hEqEnd : pot (s + W) = C := by omega
  obtain ⟨j, hsj, hjlt, hbadstep⟩ :=
    find_bad_step (C := C) (C₀ := C₀) (k := s) hC3 hCodd hnotC (by simpa [C] using hC)
  have hjb : j < s + W := by
    dsimp [W]
    exact hjlt
  have hcop : Nat.Coprime (if Even (j + 1) then C + 2 else C) (turn (j + 1)) := by
    have hg := plateau_gcd_one (s := s) (y := y) (C := C) (a := s) (b := s + W)
      (j := j) (by omega) hpos le_rfl (by omega) (by omega) rfl hEqEnd hsj hjb
    have hpotj : pot j = C := by
      have h1 := pot_antitone (s := s) (y := y) (by omega) hpos
        (a := s) (b := j) le_rfl hsj (by omega)
      have h2 := pot_antitone (s := s) (y := y) (by omega) hpos
        (a := j) (b := s + W) hsj (by omega) (by omega)
      omega
    have hguardC : guard j = (if Even (j + 1) then C + 2 else C) := by
      unfold guard
      rw [hpotj]
      split_ifs <;> omega
    rw [← hguardC]
    exact Nat.coprime_iff_gcd_eq_one.mpr hg
  exact hbadstep hcop

private theorem twin_from_sharp {x y : ℕ} (hx : 3 ≤ x) (hxy : x < y) (hy7 : 7 ≤ y)
    (hx0 : val x = 0) (hy0 : val y = 0)
    (hpos : ∀ j, x < j → j < y → 0 < val j)
    (hclose : (2 * x + 3 - y + 2)^2 * (2 * x + 5) ≤ (y - (x + 1))^2) :
    y.Prime ∧ (y + 2).Prime := by
  by_contra hbad
  let s := x + 1
  let C := 2 * x + 3
  let W := 2 * (C + 2).sqrt
  have hs3 : 3 ≤ s := by dsimp [s]; omega
  have hWpos : 0 < W := by
    have : 0 < (C + 2).sqrt := Nat.sqrt_pos.mpr (by dsimp [C]; omega)
    dsimp [W]
    omega
  have hsy : s ≤ y := by dsimp [s]; omega
  have hreg : ∀ j, s ≤ j → j < y → 0 < val j := by
    intro j hj hjy
    exact hpos j (by dsimp [s] at hj; omega) hjy
  have hpoty : pot y = y := by
    unfold pot
    simp [hy0]
  have hxodd : Odd x := by
    have h := pot_odd hx
    unfold pot at h
    rw [hx0] at h
    simpa using h
  have hsval : val s = x + 2 := by
    dsimp [s]
    have hstep := val_succ (n := x) (by omega)
    rw [if_pos hx0] at hstep
    have heven : Even (x + 1) := by
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp hxodd
      omega
    simpa [turn, heven] using hstep
  have hsC : pot s = C := by
    unfold pot
    rw [hsval]
    dsimp [C, s]
    ring
  have htop : y ≤ C := by
    have h := pot_antitone (s := s) (y := y) (by omega) hreg
      (a := s) (b := y) le_rfl hsy le_rfl
    rw [hpoty, hsC] at h
    exact h
  have hblocks : ∀ t : ℕ, s + t * W ≤ y →
      pot (s + t * W) + 2 * t ≤ C := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using hsC.le
    | succ t ih =>
        intro ht
        have heq : s + (t + 1) * W = s + t * W + W := by ring
        have htW : s + t * W + W ≤ y := by
          rwa [heq] at ht
        have hnow : s + t * W ≤ y := by omega
        have hprev := ih hnow
        have hdrop := block_drop (s := s + t * W) (y := y) (C₀ := C)
          (by omega) hy0 hy7
          (by intro j hj hlt; exact hreg j (by omega) hlt)
          (by omega) hbad (by simpa [W] using htW)
        change pot (s + t * W + W) + 2 ≤ pot (s + t * W) at hdrop
        rw [heq]
        omega
  let m := (C - y) / 2 + 1
  have hgap_nat : y - s < m * W := by
    by_contra hge
    have hr : s + m * W ≤ y := by omega
    have hlow := pot_antitone (s := s) (y := y) (by omega) hreg
      (a := s + m * W) (b := y) (by omega) hr le_rfl
    rw [hpoty] at hlow
    have hhi := hblocks m hr
    have hcost : C - y < 2 * m := by dsimp [m]; omega
    omega
  let R : ℝ := Real.sqrt (((2 * x + 5 : ℕ) : ℝ))
  let g := y - (x + 1)
  let t := 2 * x + 3 - y + 2
  have hgapR : (g : ℝ) < (t : ℝ) * R := by
    have hcast : (g : ℝ) < ((m * (2 * (2 * x + 5).sqrt) : ℕ) : ℝ) := by
      have hgap' : g < m * (2 * (2 * x + 5).sqrt) := by
        dsimp [g, m, W, C, s] at hgap_nat ⊢
        simpa [show 2 * x + 3 + 2 = 2 * x + 5 by omega] using hgap_nat
      exact_mod_cast hgap'
    have hsqrtR : (((2 * x + 5).sqrt : ℕ) : ℝ) ≤ R := by
      dsimp [R]
      exact nat_le_real_sqrt (q := (2 * x + 5).sqrt) (N := 2 * x + 5) le_rfl
    have htwice : ((2 * (2 * x + 5).sqrt : ℕ) : ℝ) ≤ 2 * R := by
      push_cast
      linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hmul : (g : ℝ) < (m : ℝ) * ((2 * (2 * x + 5).sqrt : ℕ) : ℝ) := by
      simpa [Nat.cast_mul] using hcast
    have hm2 : 2 * m ≤ t := by
      dsimp [m, t, C]
      have hdiv := Nat.div_mul_le_self (2 * x + 3 - y) 2
      have hdiv' : 2 * ((2 * x + 3 - y) / 2) ≤ 2 * x + 3 - y := by
        simpa [Nat.mul_comm] using hdiv
      omega
    have hm2r : (2 * m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hm2
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    calc (g : ℝ) < (m : ℝ) * ((2 * (2 * x + 5).sqrt : ℕ) : ℝ) := hmul
      _ ≤ (m : ℝ) * (2 * R) := mul_le_mul_of_nonneg_left htwice hm0
      _ = (2 * m : ℝ) * R := by ring
      _ ≤ (t : ℝ) * R := mul_le_mul_of_nonneg_right hm2r hR0
  have hnat_sq : t^2 * (2 * x + 5) ≤ g^2 := by
    dsimp [t, g]
    exact hclose
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have htR0 : 0 ≤ (t : ℝ) * R := mul_nonneg (by positivity) hR0
  have hg0 : 0 ≤ (g : ℝ) := by positivity
  have hsqR : ((t : ℝ) * R)^2 ≤ (g : ℝ)^2 := by
    have hcast : ((t^2 * (2 * x + 5) : ℕ) : ℝ) ≤ ((g^2 : ℕ) : ℝ) := by
      exact_mod_cast hnat_sq
    have hR2 : R^2 = ((2 * x + 5 : ℕ) : ℝ) := by
      dsimp [R]
      rw [Real.sq_sqrt]
      positivity
    calc ((t : ℝ) * R)^2 = (t : ℝ)^2 * R^2 := by ring
      _ = (t : ℝ)^2 * ((2 * x + 5 : ℕ) : ℝ) := by rw [hR2]
      _ = ((t^2 * (2 * x + 5) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((g^2 : ℕ) : ℝ) := hcast
      _ = (g : ℝ)^2 := by push_cast; ring
  have hge : (t : ℝ) * R ≤ (g : ℝ) := by
    have hs := Real.sqrt_le_sqrt hsqR
    rw [Real.sqrt_sq htR0, Real.sqrt_sq hg0] at hs
    exact hs
  linarith

/-- Residual lower-member hypothesis: no sharp-criterion pair at rank `i`
implies the lower zero is prime. -/
def H1 : Prop :=
  ∀ i : ℕ, 7 ≤ i →
    (¬ ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
      (u (a i)).natAbs = 0 ∧
      (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
      7 ≤ a i ∧
      (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2) →
    (a i).Prime

/-- Residual upper-member hypothesis: no sharp-criterion pair at rank `i`
implies the upper zero is prime. -/
def H2 : Prop :=
  ∀ i : ℕ, 7 ≤ i →
    (¬ ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
      (u (a i)).natAbs = 0 ∧
      (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
      7 ≤ a i ∧
      (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2) →
    (a i + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186265.main := by
  intro hLow hHigh i hi
  by_cases hpair :
      ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
        (u (a i)).natAbs = 0 ∧
        (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
        7 ≤ a i ∧
        (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2
  · obtain ⟨x, hx, hxa, hx0, hya, hpos, hya7, hclose⟩ := hpair
    exact twin_from_sharp hx hxa hya7 hx0 hya hpos hclose
  · exact ⟨hLow i hi hpair, hHigh i hi hpair⟩

end OMA.R_oeis_a186265_R3
