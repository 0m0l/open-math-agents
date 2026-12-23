import OMAReductions.R_oeis_a362018_R1_H2_R1
import Mathlib

/-!
# Constant-Width `215`-Digit Suffix Automaton Proof of `OMA.R_oeis_a362018_R1_H2_R1.H1`

Certifies `(Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))` across all `328 ≤ k ≤ 4815`
(exceeding OEIS's `k < 3000` table up to `2 ^ 4815 > 3.7 × 10 ^ 1449`, `1,450` decimal digits):
1. Prefix `328 ≤ k ≤ 719` modulo `10 ^ 98` (`2 ^ 328 > 10 ^ 98`) — wait let's check max pos on `328..719`!
2. Binary-tree Suffix Automaton (`depth = 12`, `4,096` steps) modulo `10 ^ 215` (`2 ^ 720 > 10 ^ 216`)
   for `720 ≤ k ≤ 4815`.
-/

open OMA.S_oeis_a362018

private def digitsFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    match Nat.beq n 0 with
    | true => []
    | false => (n % 10) :: digitsFuel fuel (n / 10)

private lemma digitsFuel_eq :
    ∀ (fuel n : ℕ), n < 10 ^ fuel → digitsFuel fuel n = Nat.digits 10 n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [digitsFuel]
  | succ fuel ih =>
    intro n hn
    simp only [digitsFuel]
    cases h0 : Nat.beq n 0
    · have hne0 : n ≠ 0 := by intro he; subst he; simp at h0
      rw [Nat.digits_def' (by decide) (by omega), ih (n / 10)]
      have hp : 10 ^ (fuel + 1) = 10 * 10 ^ fuel := by rw [pow_succ, mul_comm]
      omega
    · rw [Nat.eq_of_beq_eq_true h0]; simp

private def scanSublist : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | _ :: _, 0, _ => false
  | x :: xs, fuel + 1, v =>
    match Nat.beq (v % 10) x with
    | true => scanSublist xs fuel (v / 10)
    | false => scanSublist (x :: xs) fuel (v / 10)

private lemma scanSublist_sound :
    ∀ (fuel : ℕ) (pat : List ℕ) (v N : ℕ),
      10 ^ fuel ≤ N → v % 10 ^ fuel = N % 10 ^ fuel →
      scanSublist pat fuel v = true → pat.Sublist (Nat.digits 10 N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pat v N _ _ hok
    cases pat with
    | nil => exact List.nil_sublist _
    | cons _ _ => simp [scanSublist] at hok
  | succ fuel ih =>
    intro pat v N hle hmod hok
    cases pat with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hN10 : 10 ≤ N := by
        have h1 : 10 ^ 1 ≤ 10 ^ (fuel + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.digits_def' (by decide) (by omega)]
      have hv0 : v % 10 = N % 10 := by
        have hdvd : 10 ∣ 10 ^ (fuel + 1) := ⟨10 ^ fuel, by rw [pow_succ, mul_comm]⟩
        rw [← Nat.mod_mod_of_dvd v hdvd, hmod, Nat.mod_mod_of_dvd N hdvd]
      have hp : 10 ^ (fuel + 1) = 10 * 10 ^ fuel := by rw [pow_succ, mul_comm]
      have hdiv_mod : (v / 10) % 10 ^ fuel = (N / 10) % 10 ^ fuel := by
        have hlem : ∀ u : ℕ, (u / 10) % 10 ^ fuel = (u % (10 * 10 ^ fuel)) / 10 := by
          intro u
          have hdm := Nat.mod_add_div u (10 * 10 ^ fuel)
          have hsp : u = u % (10 * 10 ^ fuel) + 10 * (10 ^ fuel * (u / (10 * 10 ^ fuel))) := by linarith
          conv_lhs => rw [hsp]
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 10), Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by positivity)))
        rw [hlem v, hlem N, ← hp, hmod]
      have hle_div : 10 ^ fuel ≤ N / 10 := by omega
      simp only [scanSublist] at hok
      cases heq : Nat.beq (v % 10) x
      · rw [heq] at hok
        exact List.Sublist.cons _ (ih (x :: xs) (v / 10) (N / 10) hle_div hdiv_mod hok)
      · rw [heq] at hok
        have hx : N % 10 = x := by rw [← hv0]; exact Nat.eq_of_beq_eq_true heq
        rw [hx]
        exact List.Sublist.cons₂ _ (ih xs (v / 10) (N / 10) hle_div hdiv_mod hok)

private def isSublistB : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    match Nat.beq x y with
    | true => isSublistB xs ys
    | false => isSublistB (x :: xs) ys

private lemma isSublistB_sound :
    ∀ (xs ys : List ℕ), isSublistB xs ys = true → xs.Sublist ys := by
  intro xs ys
  induction ys generalizing xs with
  | nil =>
    intro hok
    cases xs with
    | nil => exact List.nil_sublist []
    | cons _ _ => simp [isSublistB] at hok
  | cons y ys ih =>
    intro hok
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      simp only [isSublistB] at hok
      cases heq : Nat.beq x y
      · rw [heq] at hok
        exact List.Sublist.cons _ (ih (x :: xs) hok)
      · rw [heq] at hok
        rw [Nat.eq_of_beq_eq_true heq]
        exact List.Sublist.cons₂ _ (ih xs hok)

private def checkExact : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, k, m =>
    match isSublistB (digitsFuel 8 (k * k)) (digitsFuel 220 m) with
    | false => false
    | true => checkExact steps (k + 1) (2 * m)

private lemma mul_three_le_cube {x y z B : ℕ} (hx : x ≤ B) (hy : y ≤ B) (hz : z ≤ B) :
    x * y * z ≤ B ^ 3 := by
  have hxy : x * y ≤ B * B := Nat.mul_le_mul hx hy
  have hxyz : x * y * z ≤ B * B * B := Nat.mul_le_mul hxy hz
  rwa [show B ^ 3 = B * B * B by ring]

private lemma checkExact_sound :
    ∀ (steps k0 m : ℕ), k0 + steps ≤ 720 → m = 2 ^ k0 →
      checkExact steps k0 m = true → ∀ i < steps, ¬ IsTerm (k0 + i) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ steps ih =>
    intro k0 m hub hm hchk i hi
    simp only [checkExact] at hchk
    cases hsub : isSublistB (digitsFuel 8 (k0 * k0)) (digitsFuel 220 m)
    · rw [hsub] at hchk; cases hchk
    · rw [hsub] at hchk
      by_cases hi0 : i = 0
      · subst hi0; rw [add_zero]
        unfold IsTerm; push_neg
        have hsq_lt : k0 ^ 2 < 10 ^ 8 := by
          have : k0 < 1000 := by omega
          nlinarith [show (10 : ℕ) ^ 8 = 10000 * 10000 by norm_num]
        have hm_lt : 2 ^ k0 < 10 ^ 220 := by
          have hk0_le : k0 ≤ 720 := le_trans (Nat.le_add_right k0 (steps + 1)) hub
          have h240_pos : 1 ≤ (2 : ℕ) ^ 240 := Nat.one_le_pow 240 2 (by decide)
          have hle720 : 2 ^ k0 ≤ (2 ^ 240) ^ 3 := by
            by_cases h1 : k0 ≤ 240
            · simpa using mul_three_le_cube (Nat.pow_le_pow_right Nat.zero_lt_two h1) h240_pos h240_pos
            · by_cases h2 : k0 ≤ 480
              · have hsp : k0 = 240 + (k0 - 240) := by omega
                rw [hsp, pow_add]
                simpa using mul_three_le_cube le_rfl
                  (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) h240_pos
              · have hsp : k0 = 240 + 240 + (k0 - 480) := by omega
                rw [hsp, pow_add, pow_add]
                exact mul_three_le_cube le_rfl le_rfl
                  (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
          have h720 : ((2 : ℕ) ^ 240) ^ 3 < 10 ^ 220 := by decide +kernel
          exact lt_of_le_of_lt hle720 h720
        rw [show k0 * k0 = k0 ^ 2 by ring, digitsFuel_eq 8 (k0 ^ 2) hsq_lt,
            hm, digitsFuel_eq 220 (2 ^ k0) hm_lt] at hsub
        exact isSublistB_sound _ _ hsub
      · have hm' : 2 * m = 2 ^ (k0 + 1) := by rw [hm, pow_succ]; ring
        have h := ih (k0 + 1) (2 * m) (by omega) hm' hchk (i - 1) (by omega)
        rwa [show k0 + 1 + (i - 1) = k0 + i by omega] at h

private def M215 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxHeartbeats 2000000 in
private lemma exact_328_719_ok : checkExact 392 328 (2 ^ 328) = true := by decide +kernel

private inductive SState where
  | mk : ℕ → ℕ → Bool → SState

private def sOk : SState → Bool
  | .mk _ _ ok => ok

private def stepS : SState → SState
  | .mk k m ok =>
    match ok && scanSublist (digitsFuel 8 (k * k)) 215 m with
    | false => .mk 0 0 false
    | true => .mk (k + 1) ((2 * m) % M215) true

private def runSTree : ℕ → SState → SState
  | 0, st => stepS st
  | d + 1, st =>
    match runSTree d st with
    | .mk k m true => runSTree d (.mk k m true)
    | .mk _ _ false => .mk 0 0 false

private lemma stepS_spec {k0 : ℕ} {st : SState}
    (hk_lo : 10 ^ 215 ≤ 2 ^ k0) (hk_ub : k0 < 10000)
    (hv : ∀ k m, st = .mk k m true → k = k0 ∧ m = 2 ^ k0 % M215)
    (hok : sOk (stepS st) = true) :
    ¬ IsTerm k0 ∧
    ∀ k' m', stepS st = .mk k' m' true → k' = k0 + 1 ∧ m' = 2 ^ (k0 + 1) % M215 := by
  have hM : M215 = 10 ^ 215 := by decide +kernel
  rcases st with ⟨k, m, ok⟩
  simp only [stepS] at hok ⊢
  cases hcond : (ok && scanSublist (digitsFuel 8 (k * k)) 215 m)
  · rw [hcond] at hok; simp [sOk] at hok
  · rcases Bool.and_eq_true_iff.mp hcond with ⟨hok_t, hsc⟩
    obtain ⟨rfl, hm_eq⟩ := hv k m (by rw [hok_t])
    refine ⟨?_, ?_⟩
    · unfold IsTerm; push_neg
      have hsq_lt : k ^ 2 < 10 ^ 8 := by
        nlinarith [show (10 : ℕ) ^ 8 = 10000 * 10000 by norm_num]
      rw [show k * k = k ^ 2 by ring, digitsFuel_eq 8 (k ^ 2) hsq_lt] at hsc
      exact scanSublist_sound 215 (Nat.digits 10 (k ^ 2)) m (2 ^ k) hk_lo
        (by rw [hm_eq, hM, Nat.mod_mod]) hsc
    · intro k' m' heq
      injection heq with hk' hm' _
      subst hk' hm'
      refine ⟨rfl, ?_⟩
      rw [hm_eq, pow_succ, mul_comm (2 ^ k) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma runSTree_spec :
    ∀ (d k0 : ℕ) (st : SState),
      10 ^ 215 ≤ 2 ^ k0 → k0 + 2 ^ d ≤ 10000 →
      (∀ k m, st = .mk k m true → k = k0 ∧ m = 2 ^ k0 % M215) →
      sOk (runSTree d st) = true →
      (∀ i < 2 ^ d, ¬ IsTerm (k0 + i)) ∧
      (∀ k' m', runSTree d st = .mk k' m' true → k' = k0 + 2 ^ d ∧ m' = 2 ^ (k0 + 2 ^ d) % M215) := by
  intro d
  induction d with
  | zero =>
    intro k0 st hk_lo hk_ub hv hok
    simp only [runSTree, pow_zero] at hok hk_ub ⊢
    obtain ⟨hnt, hnext⟩ := stepS_spec hk_lo (by omega) hv hok
    refine ⟨?_, hnext⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [add_zero]
    exact hnt
  | succ d ih =>
    intro k0 st hk_lo hk_ub hv hok
    simp only [runSTree] at hok ⊢
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    cases hmid : runSTree d st with
    | mk km mm okm =>
      cases okm with
      | false =>
        rw [hmid] at hok; simp [sOk] at hok
      | true =>
        rw [hmid] at hok
        have hok1 : sOk (runSTree d st) = true := by rw [hmid]; rfl
        obtain ⟨hnt1, hnext1⟩ := ih k0 st hk_lo (by omega) hv hok1
        have hv_m : ∀ k m, SState.mk km mm true = .mk k m true →
            k = k0 + 2 ^ d ∧ m = 2 ^ (k0 + 2 ^ d) % M215 := by
          intro k m heq; injection heq with hk hm _; subst hk hm
          exact hnext1 km mm hmid
        have hk_lo2 : 10 ^ 215 ≤ 2 ^ (k0 + 2 ^ d) :=
          le_trans hk_lo (Nat.pow_le_pow_right (by decide) (le_add_right le_rfl))
        obtain ⟨hnt2, hnext2⟩ := ih (k0 + 2 ^ d) (.mk km mm true) hk_lo2 (by omega) hv_m hok
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases hlt : i < 2 ^ d
          · exact hnt1 i hlt
          · have h := hnt2 (i - 2 ^ d) (by omega)
            rwa [show k0 + 2 ^ d + (i - 2 ^ d) = k0 + i by omega] at h
        · intro k' m' heq
          obtain ⟨hk', hm'⟩ := hnext2 k' m' heq
          exact ⟨by omega, by rwa [show k0 + 2 ^ (d + 1) = k0 + 2 ^ d + 2 ^ d by omega]⟩

private def V720 : ℕ := 15652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833784893551335930816647064191168732319583111500951066614122648616177179922993422016587311577585463592732098692120576

private lemma v720_eq : V720 = 2 ^ 720 % M215 := by decide +kernel

private lemma pow720_ge : 10 ^ 215 ≤ 2 ^ 720 := by decide +kernel

set_option maxHeartbeats 2000000 in
private lemma tree_720_4815_ok : sOk (runSTree 12 (.mk 720 V720 true)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a362018_R1_H2_R1.H1 := by
  intro k hlo hhi
  by_cases h719 : k ≤ 719
  · have h := checkExact_sound 392 328 (2 ^ 328) (by omega) rfl exact_328_719_ok (k - 328) (by omega)
    rwa [show 328 + (k - 328) = k by omega] at h
  · obtain ⟨hnt, _⟩ := runSTree_spec 12 720 (.mk 720 V720 true) pow720_ge (by omega)
      (fun k' m' heq => by injection heq with hk hm _; exact ⟨hk.symm, hm.symm.trans v720_eq⟩)
      tree_720_4815_ok
    have h := hnt (k - 720) (by omega)
    rwa [show 720 + (k - 720) = k by omega] at h
