import OMAReductions.R_oeis_a257315_R1

-- Reduction oeis-a257315.R1.H1.R1 of step oeis-a257315.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a257315_R1_H1_R1

open Filter OMA.S_oeis_a257315
open OMA.R_oeis_a257315_R1

/- If the least factors escape, any admissible candidate with a bounded
divisor greater than one is permanently unused once it is sufficiently
large. Compare against it for *every* prime divisor of the current term. -/
private lemma unused_small_factor
    (esc : ∀ Q : ℕ, ∀ᶠ n in atTop, Q < (a n).minFac) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ q : ℕ, q.Prime → q ∣ a n → ∀ p : ℕ, p.Prime →
      q ∣ p + 32 → (∃ c : ℕ, 2 ≤ c ∧ c ≤ B ∧ c ∣ p + 32) → a (n+1) ≤ p + 32 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (esc B)
  filter_upwards [eventually_ge_atTop 2, esc (L K).sum] with n hn hbig
  intro q hq hqn p hp hd hc
  obtain ⟨c,hc2,hcB,hcd⟩ := hc
  have hqbig := hbig.trans_le (Nat.minFac_le_of_dvd hq.two_le hqn)
  apply (a_step_props hn).2.2 (p + 32) ⟨p,hp,rfl⟩
  · rw [mem_L_iff_exists_a]
    rintro ⟨i,hi,_,he⟩
    by_cases h : i ≤ K + 1
    · have hmem : p + 32 ∈ L K := (mem_L_iff_exists_a _ _).mpr ⟨i,hi,h,he⟩
      exact (not_le_of_gt hqbig) ((Nat.le_of_dvd (by omega) hd).trans
        (List.le_sum_of_mem hmem))
    · have hmin := hK i (by omega)
      rw [he] at hmin
      exact (not_le_of_gt hmin) ((Nat.minFac_le_of_dvd hc2 hcd).trans hcB)
  · exact hq.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd hqn))

/-- The factor q shared with the last term consumes q of the available
size budget qY. Any different prime factor therefore costs at most Y. -/
private lemma propagate_cut {n Y : ℕ} (hn : 2 ≤ n)
    (bound : ∀ q : ℕ, q.Prime → q ∣ a n → q ≤ Y)
    (step_bound : ∀ q : ℕ, q.Prime → q ∣ a n → a (n+1) ≤ q * Y) :
    ∀ r : ℕ, r.Prime → r ∣ a (n+1) → r ≤ Y := by
  have hg := (a_step_props hn).2.1
  let g := Nat.gcd (a (n+1)) (a n)
  let q := g.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : g ≠ 1)
  have hqn : q ∣ a n := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  have hqs : q ∣ a (n+1) := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  intro r hr hrs
  by_cases e : q = r
  · exact e ▸ bound q hq hqn
  have hqr : q * r ∣ a (n+1) :=
    (Nat.coprime_primes hq hr |>.mpr e).mul_dvd_of_dvd_of_dvd hqs hrs
  have hpos := (a_odd_and_ge_35 (show 2 ≤ n + 1 by omega)).2
  exact Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd (by omega) hqr).trans
    (step_bound q hq hqn)) hq.pos

/-- A coarse polynomial upper bound, as would follow from Linnik applied
to the residue -32 modulo 3q. No particular exponent is needed. -/
def H1 : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q < q →
    ∃ p : ℕ, p.Prime ∧ q ∣ p + 32 ∧ 3 ∣ p + 32 ∧ p + 32 ≤ q * q^d

/-- For arbitrarily remote power windows, find a shifted prime multiple
with a bounded nontrivial divisor, up to the common cofactor cut X^d.
Only the primes inside the chosen window need the sharper estimate. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ d : ℕ, d ≠ 0 → ∀ N : ℕ, ∃ X ≥ N, ∀ q : ℕ, q.Prime →
    X ≤ q → q ≤ X^d → ∃ p : ℕ, p.Prime ∧ q ∣ p + 32 ∧
      (∃ c : ℕ, 2 ≤ c ∧ c ≤ B ∧ c ∣ p + 32) ∧ p + 32 ≤ q * X^d

/-- Neither the prime-spike assumption nor the multiplier obstruction
is needed. The two progression estimates alone preclude escape. -/
lemma no_escape (coarse : H1) (windows : H2) :
    ¬ ∀ Q : ℕ, ∀ᶠ n in atTop, Q < (a n).minFac := by
  intro esc
  obtain ⟨d,hd,Q,coarse⟩ := coarse
  obtain ⟨B,windows⟩ := windows
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop 2).and (esc Q)).and (unused_small_factor esc (max 3 B)))
  obtain ⟨X,hX,win⟩ := windows d hd (a N)
  have base : a N ≤ X^d := hX.trans (Nat.le_self_pow hd X)
  have closed (n : ℕ) (hn : N ≤ n) : ∀ q : ℕ, q.Prime → q ∣ a n → q ≤ X^d := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hpos := (a_odd_and_ge_35 (hN N le_rfl).1.1).2
      exact fun _ _ hq => (Nat.le_of_dvd (by omega) hq).trans base
    | succ n hn ih =>
      obtain ⟨⟨hn2,hlarge⟩,use⟩ := hN n hn
      apply propagate_cut hn2 ih
      intro q hq hqn
      rcases lt_or_ge q X with hlow | hhigh
      · obtain ⟨p,hp,hpq,hp3,hsize⟩ :=
          coarse q hq (hlarge.trans_le (Nat.minFac_le_of_dvd hq.two_le hqn))
        exact (use q hq hqn p hp hpq ⟨3,by decide,le_max_left _ _,hp3⟩).trans
          (hsize.trans (Nat.mul_le_mul_left q (Nat.pow_le_pow_left hlow.le d)))
      · obtain ⟨p,hp,hpq,⟨c,hc,hcB,hcp⟩,hsize⟩ := win q hq hhigh (ih q hq hqn)
        exact (use q hq hqn p hp hpq ⟨c,hc,hcB.trans (le_max_right _ _),hcp⟩).trans hsize
  obtain ⟨n,hn,hex⟩ := ((eventually_ge_atTop N).and (esc (X^d))).exists
  have hpos := (a_odd_and_ge_35 (hN n hn).1.1).2
  exact hex.not_ge (closed n hn _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _))

/-- With the parent reduction's infection argument, the same analytic
inputs suffice for the permutation conjecture in both regimes. -/
lemma permutation_of_bounds (coarse : H1) (windows : H2) :
    Set.BijOn (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} := by
  apply bijOn_of_exists_prime_infinite_dvd
  by_contra hno
  apply no_escape coarse windows
  intro Q
  obtain ⟨N,_,hN⟩ := minFac_eventually_gt_of_no_infinite hno Q
  exact eventually_atTop.mpr ⟨N,hN⟩

theorem main : H1 → H2 → OMA.R_oeis_a257315_R1.H1 := by
  intro coarse windows _ h
  exact no_escape coarse windows fun Q => (h Q).mono fun _ hn => hn.1

end OMA.R_oeis_a257315_R1_H1_R1
