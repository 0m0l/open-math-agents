import OMAReductions.R_oeis_a068192_R1

namespace OMA.R_oeis_a068192_R1_H3_R1

open OMA.S_oeis_a068192

-- The previous-prime bounds and Bertrand argument are adapted from
-- reductions/oeis-a068192.R1.lean (credit: @perturbedmuffin).
private lemma prevPrime_bdd (x : ℕ) : BddAbove {p : ℕ | p < x ∧ Nat.Prime p} := by
  refine ⟨x, ?_⟩
  intro p hp
  exact (show p < x from hp.1).le

private lemma prevPrime_bounds {x : ℕ} (hx : 3 ≤ x) :
    prevPrime x < x ∧ (prevPrime x).Prime := by
  have hne : {p : ℕ | p < x ∧ Nat.Prime p}.Nonempty :=
    ⟨2, by omega, Nat.prime_two⟩
  exact Nat.sSup_mem hne (prevPrime_bdd x)

private lemma two_le_prod {n : ℕ} (hn : 0 < n) (hpos : ∀ j < n, 0 < aSeq j) :
    2 ≤ ∏ j : Fin n, aSeq j.1 := by
  have hPpos : 0 < ∏ j : Fin n, aSeq j.1 :=
    Finset.prod_pos fun j _ => hpos j.1 j.2
  let j : Fin n := ⟨0, hn⟩
  have hdvd : 2 ∣ ∏ j : Fin n, aSeq j.1 := by
    have hd := Finset.dvd_prod_of_mem (fun j : Fin n => aSeq j.1) (Finset.mem_univ j)
    simpa only [j, aSeq] using hd
  exact Nat.le_of_dvd hPpos hdvd

private theorem two_le_aSeq (n : ℕ) : 2 ≤ aSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [aSeq]
    | succ m =>
      let P := ∏ j : Fin (m + 1), aSeq j.1
      have hP : 2 ≤ P := two_le_prod (Nat.zero_lt_succ m) fun j hj => by
        have := ih j hj
        omega
      have hq := (prevPrime_bounds (x := 4 * P - 1) (by omega)).1
      rw [aSeq]
      change 2 ≤ 4 * P - prevPrime (4 * P - 1)
      omega

/-!
The alternative least-Goldbach-summand construction was proposed by Carl R. White
in the comments on https://oeis.org/A068192. The strict predecessor convention
is the one in the upstream definition by @Dugongue.
-/

private theorem center_ge_eight {n : ℕ} (hn : n ≠ 0) : 8 ≤ (4 * ∏ j : Fin n, aSeq j.val) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : 2 ≤ ∏ j : Fin (m+1), aSeq j.val := by
    let j : Fin (m+1) := ⟨0, by omega⟩
    exact (two_le_aSeq j.val).trans (Nat.le_of_dvd
      (Finset.prod_pos (fun i _ => by have := two_le_aSeq i.val; omega))
      (Finset.dvd_prod_of_mem (fun i : Fin (m+1) => aSeq i.val) (Finset.mem_univ j)))
  exact Nat.mul_le_mul_left 4 h

private theorem term_succ (n : ℕ) : aSeq (n+1) = let F := 4 * ∏ j : Fin (n+1), aSeq j.val
    F - prevPrime (F - 1) := by
  rw [aSeq]

private theorem offset_spec {F : ℕ} (hF : 5 ≤ F) :
    let offset := F - prevPrime (F - 1)
    2 ≤ offset ∧ offset < F ∧ (F - offset).Prime ∧
    ∀ d, 2 ≤ d → d < F → (F-d).Prime → offset ≤ d := by
  have bounded : BddAbove {q : ℕ | q < F-1 ∧ q.Prime} := ⟨F, fun q hq => by
    have := hq.1; omega⟩
  have nonempty : Set.Nonempty {q : ℕ | q < F-1 ∧ q.Prime} := ⟨2,by omega,Nat.prime_two⟩
  have hm : prevPrime (F-1) < F-1 ∧ (prevPrime (F-1)).Prime := Nat.sSup_mem nonempty bounded
  have := hm.2.two_le
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.sub_sub_self (by omega)]
    exact hm.2
  · intro d hd hdF hp
    have mem : F-d ∈ {q : ℕ | q < F-1 ∧ q.Prime} := ⟨by omega,hp⟩
    have hh : F-d ≤ prevPrime (F-1) := le_csSup bounded mem
    omega

private theorem width_mono : Monotone (fun n : ℕ => (2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2) := by
  intro m n h
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.pow_le_pow_left h 3)))) _) 2

private theorem width_ge_three {n : ℕ} (hn : 1000 ≤ n) : 3 ≤ ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2) := by
  exact (by decide : 3 ≤ ((2 * Nat.sqrt (Nat.sqrt (1 ^ 3)) + 1) ^ 2)).trans (width_mono (by omega : 1≤n))

private theorem width_le_square (n : ℕ) : ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2) ≤ (2*n+1)^2 := by
  have cube : n^3 ≤ (n^2)^2 := by
    by_cases hz : n=0
    · simp [hz]
    · calc
        n^3 ≤ n^3 * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (n^2)^2 := by ring
  have h := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt cube)
  have hh : Nat.sqrt (Nat.sqrt ((n^2)^2)) = n := by simp
  rw [hh] at h
  exact Nat.pow_le_pow_left (by omega) 2

private theorem square_le_exp (n : ℕ) (hn : 10 ≤ n) : (2*n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    calc
      (2*(n+1)+1)^2 ≤ (2*n+1)^2 * 2 := by nlinarith
      _ ≤ 2^n * 2 := Nat.mul_le_mul_right 2 ih

private theorem width_small {n : ℕ} (hn : 1000 ≤ n) :
    2 * ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2) ≤ 4 * ∏ i : Fin n, aSeq i.val := by
  have prod : 2^n ≤ ∏ i : Fin n, aSeq i.val := by
    calc
      (2:ℕ)^n = ∏ _ : Fin n, (2:ℕ) := by simp
      _ ≤ ∏ i : Fin n, aSeq i.val := Finset.prod_le_prod' (fun i _ => two_le_aSeq i.val)
  have := (width_le_square n).trans ((square_le_exp n (by omega)).trans prod)
  omega

/-- Failure of the short interval to contain a prime is equivalent to an
injective assignment of prime factors above the sieve cutoff, each bounded by
the square root of its interval entry. -/
private theorem no_prime_iff_certificate {F W : ℕ} (hW : 3 ≤ W) (hF : 2 * W ≤ F) :
    let S := (Finset.Ico 2 W).filter fun d => Nat.Coprime (F - d) W.factorial
    (¬ ∃ p : ℕ, p.Prime ∧ p < F - 1 ∧ F - p < W) ↔
      ∃ q : ℕ → ℕ, Set.InjOn q (↑S : Set ℕ) ∧
        ∀ d ∈ S, (q d).Prime ∧ W < q d ∧
          q d ^ 2 ≤ F - d ∧ q d ∣ F - d := by
  intro S
  constructor
  · intro hno
    let q : ℕ → ℕ := fun d => (F - d).minFac
    have hfactors (d : ℕ) (hd : d ∈ S) :
        (q d).Prime ∧ W < q d ∧ q d ^ 2 ≤ F - d ∧ q d ∣ F - d := by
      obtain ⟨hdI, hdCop⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdLower, hdUpper⟩ := Finset.mem_Ico.mp hdI
      have hqPrime : (q d).Prime := Nat.minFac_prime (by omega)
      have hqDvd : q d ∣ F - d := Nat.minFac_dvd _
      have hqUpper : W < q d := by
        by_contra! hle
        have hCommon := Nat.dvd_gcd hqDvd (hqPrime.dvd_factorial.mpr hle)
        change (F - d).gcd W.factorial = 1 at hdCop
        rw [hdCop, Nat.dvd_one] at hCommon
        exact hqPrime.ne_one hCommon
      have hComposite : ¬ (F - d).Prime := by
        intro hp
        exact hno ⟨F - d, hp, by omega, by omega⟩
      exact ⟨hqPrime, hqUpper, Nat.minFac_sq_le_self (by omega) hComposite, hqDvd⟩
    refine ⟨q, ?_, hfactors⟩
    have ordered {d e : ℕ} (hd : d ∈ S) (he : e ∈ S)
        (hle : d ≤ e) (hq : q d = q e) : d = e := by
      have hdUpper := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2
      have heUpper := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2
      obtain ⟨_, hqUpper, _, hdDvd⟩ := hfactors d hd
      have heDvd := (hfactors e he).2.2.2
      rw [← hq] at heDvd
      have hDiff := Nat.dvd_sub hdDvd heDvd
      have hSub : (F - d) - (F - e) = e - d := by omega
      rw [hSub] at hDiff
      by_contra hne
      have hSmall := Nat.le_of_dvd (by omega : 0 < e - d) hDiff
      omega
    intro d hd e he hq
    rcases le_total d e with hle | hle
    · exact ordered hd he hle hq
    · exact (ordered he hd hle hq.symm).symm
  · rintro ⟨q, _, hfactors⟩ ⟨p, hp, hpUpper, hpLower⟩
    let d := F - p
    have hEntry : F - d = p := by dsimp [d]; omega
    have hd : d ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨?_, hpLower⟩, ?_⟩
      · dsimp [d]; omega
      rw [hEntry]
      exact hp.coprime_factorial_of_lt (by omega)
    obtain ⟨hqPrime, _, hqSq, hqDvd⟩ := hfactors d hd
    rw [hEntry] at hqDvd hqSq
    have hqEq := (Nat.prime_dvd_prime_iff_eq hqPrime hp).mp hqDvd
    rw [hqEq] at hqSq
    have hpTwo := hp.two_le
    nlinarith

/-- Each actual sequence step supplies the arithmetic checks required by H1. -/
private theorem actual_step_certificate (i : ℕ) :
    let F := 4 * ∏ j : Fin (i + 1), aSeq j.val
    2 ≤ aSeq (i + 1) ∧ aSeq (i + 1) < F ∧ (F - aSeq (i + 1)).Prime ∧
    ∀ e, 2 ≤ e → e < aSeq (i + 1) → ∃ q : ℕ, q.Prime ∧ q ^ 2 ≤ F - e ∧ q ∣ F - e := by
  let F := 4 * ∏ j : Fin (i + 1), aSeq j.val
  have hF : 5 ≤ F := (by decide : 5 ≤ 8).trans (center_ge_eight (by omega))
  rw [term_succ i]
  dsimp only
  obtain ⟨hoff, hoffF, hcomp, hmin⟩ := offset_spec hF
  refine ⟨hoff, hoffF, hcomp, fun e he heoff => ?_⟩
  have heGap : e + 2 ≤ F :=
    (Nat.succ_le_succ (Nat.succ_le_of_lt heoff)).trans (Nat.succ_le_of_lt hoffF)
  have heF : e < F := by omega
  have hn : ¬(F - e).Prime := fun hp => (not_le_of_gt heoff) (hmin e he heF hp)
  exact ⟨(F - e).minFac, Nat.minFac_prime (by omega),
    Nat.minFac_sq_le_self (by omega) hn, Nat.minFac_dvd _⟩

private theorem term_at {n : ℕ} (hn : 1000 ≤ n) :
    aSeq n = let F := 4 * ∏ j : Fin n, aSeq j.val
      F - prevPrime (F - 1) := by
  cases n with
  | zero => omega
  | succ m => exact term_succ m

private theorem short_iff {n : ℕ} (hn : 1000 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ p < (4 * ∏ j : Fin n, aSeq j.val) - 1 ∧ (4 * ∏ j : Fin n, aSeq j.val) - p < ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2)) ↔
      aSeq n < ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2) := by
  let F := (4 * ∏ j : Fin n, aSeq j.val)
  have hf : 5 ≤ F := (by decide : 5≤8).trans (center_ge_eight (by omega))
  obtain ⟨hd,hF,hp,least⟩ := offset_spec hf
  rw [term_at hn]
  change (∃ p : ℕ, p.Prime ∧ p < F - 1 ∧ F-p < ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2)) ↔ (F - prevPrime (F - 1)) < ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2)
  constructor
  · rintro ⟨p,hp',hlt,hclose⟩
    have e : F-(F-p)=p := by omega
    exact (least (F-p) (by omega) (by have := hp'.two_le; omega) (e.symm ▸ hp')).trans_lt hclose
  · intro bound
    exact ⟨F-(F - prevPrime (F - 1)),hp,by omega,by rwa [Nat.sub_sub_self (by omega)]⟩

/-- At a record in a certified prime prefix, a short Goldbach split exists.
Every prefix test uses primality, a proper factor, or arithmetic on the supplied entries. -/
def H1 : Prop := ∀ (n : ℕ), 1000 ≤ n → ∀ x : ℕ → ℕ, x 0 = 2 →
  (∀ i, i+1 ≤ n → let F := 4 * ∏ j : Fin (i+1), x j.val
    2 ≤ x (i+1) ∧ x (i+1) < F ∧ (F - x (i+1)).Prime ∧
    ∀ e, 2 ≤ e → e < x (i+1) → ∃ q : ℕ, q.Prime ∧ q^2 ≤ F-e ∧ q ∣ F-e) →
  (∀ i ≤ n, (x i).Prime) →
  (∀ i, 1000 ≤ i → i < n → x i < x n) →
  let F := 4 * ∏ j : Fin n, x j.val
  ∃ d : ℕ, d.Prime ∧ d < F ∧ (F-d).Prime ∧
    d < (2 * Nat.sqrt (Nat.sqrt (n^3)) + 1)^2

/-- At the first composite term the offsets surviving the factorial sieve cannot
be covered by distinct intermediate prime divisors. At most one index is eligible. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → (∀ i < n, (aSeq i).Prime) → ¬(aSeq n).Prime →
  let F := 4 * ∏ j : Fin n, aSeq j.val
  let W := (2 * Nat.sqrt (Nat.sqrt (n^3)) + 1)^2
  let S := (Finset.Ico 2 W).filter fun d => Nat.Coprime (F-d) W.factorial
  ¬∃ q : ℕ → ℕ, Set.InjOn q (↑S : Set ℕ) ∧
    ∀ d ∈ S, (q d).Prime ∧ W < q d ∧ q d ^ 2 ≤ F-d ∧ q d ∣ F-d

theorem main : H1 → H2 → OMA.R_oeis_a068192_R1.H3 := by
  intro onRecord onComposite
  have bound : ∀ n, 1000 ≤ n → (∀ i < n, (aSeq i).Prime) → aSeq n < ((2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1) ^ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn prior
      by_cases prime : (aSeq n).Prime
      · by_cases record : ∀ i, 1000 ≤ i → i<n → aSeq i < aSeq n
        · have allp : ∀ i ≤ n, (aSeq i).Prime := by
            intro i hi
            rcases lt_or_eq_of_le hi with h|rfl
            · exact prior i h
            · exact prime
          obtain ⟨d,dp,df,dc,dw⟩ := onRecord n hn aSeq
            (by rw [aSeq]) (fun i _ => actual_step_certificate i) allp record
          have hf : 5 ≤ (4 * ∏ j : Fin n, aSeq j.val) := (by decide : 5≤8).trans (center_ge_eight (by omega))
          rw [term_at hn]
          exact ((offset_spec hf).2.2.2 d dp.two_le df dc).trans_lt dw
        · push Not at record
          obtain ⟨i,hi,hin,prev⟩ := record
          have smaller := ih i hin hi (fun j hj => prior j (hj.trans hin))
          exact (prev.trans_lt smaller).trans_le (width_mono hin.le)
      · apply (short_iff hn).mp
        by_contra none
        exact onComposite n hn prior prime
          ((no_prime_iff_certificate (width_ge_three hn) (width_small hn)).mp none)
  intro n hn prior
  exact (short_iff hn).mpr (bound n hn prior)

end OMA.R_oeis_a068192_R1_H3_R1
