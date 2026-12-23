import OMAReductions.R_oeis_a370500_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a370500.R1.H1

/-!
# A370500 surjectivity from a small coprime candidate

The even-sum recurrence criterion specializes billylubanski's desk note 2405748
at https://lefttosolve.com/p/oeis-a370500.R1.H1. The greedy properties follow
the setup of PR 249154 (jiyongparkphysics) and root desk note 954258
(ssseeesss83). Root desk note 2397853 (wzwzwz9394) suggested prime avoidance.
The new step below uses a simultaneous bound on values and on prime divisors
of their prime-factor sums to force arbitrarily large terms with even sum.
-/

namespace OMA.R_oeis_a370500_R1_H1_R3

open OMA.S_oeis_a370500

/-- Positivity, injectivity, unboundedness and the greedy step of A370500. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn a (Set.Ici 1) ∧
  (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ B < a n) ∧
  a 2 = 2 ∧ sopfr (a 2) = 2 ∧
  (∀ n : ℕ, 2 ≤ n →
    0 < sopfr (a (n + 1)) ∧ sopfr (a (n + 1)) ≤ a (n + 1) ∧
    ∃ t : ℕ, t.Prime ∧ t ∣ sopfr (a n) ∧ t ∣ sopfr (a (n + 1))) ∧
  (∀ n y t : ℕ, 2 ≤ n → 2 ≤ y →
    (∀ j : ℕ, 1 ≤ j → j ≤ n → a j ≠ y) → y.Coprime (a n) →
    t.Prime → t ∣ sopfr (a n) → t ∣ sopfr y → a (n + 1) ≤ y)

/-- Arbitrarily large terms with an even prime-factor sum imply surjectivity. -/
def H2 : Prop :=
  (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ B < a n ∧ 2 ∣ sopfr (a n)) →
    Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

/-- A small integer of prescribed even sum can avoid the prime divisors of x. -/
def H3 : Prop :=
  ∃ U : ℕ, ∀ u : ℕ, U ≤ u → ∀ x : ℕ, 1 ≤ x → x ≤ u ^ 8 →
    ∃ y : ℕ, u ≤ y ∧ y ≤ u ^ 2 ∧ sopfr y = 2 * u ∧ y.Coprime x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370500_R1.H1 := by
  intro hgreedy hsurj havoid
  obtain ⟨hpos, hinj, hunbounded, htwo, hsumTwo, hadjacent, hleast⟩ := hgreedy
  obtain ⟨U, hU⟩ := havoid
  have hevenUnbounded : ∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ B < a n ∧ 2 ∣ sopfr (a n) := by
    intro B
    by_contra hnone
    let M : ℕ := U + B + a 1 + 2
    have hUM : U ≤ M := by
      dsimp [M]
      omega
    have hBM : B < M := by
      dsimp [M]
      omega
    have hfirstM : a 1 < M := by
      dsimp [M]
      omega
    have hM2 : 2 ≤ M := by
      dsimp [M]
      omega
    have hMpos : 0 < M := by omega
    have hM4 : M ≤ M ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hMpos (show 1 ≤ (4 : ℕ) by decide)
    have hM48 : M ^ 4 ≤ M ^ 8 :=
      Nat.pow_le_pow_right hMpos (by decide)
    have hinvariant : ∀ n : ℕ, 2 ≤ n →
        a n ≤ M ^ 8 ∧ ∀ r : ℕ, r.Prime → r ∣ sopfr (a n) → r ≤ M ^ 4 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        refine ⟨?_, ?_⟩
        · rw [htwo]
          exact hM2.trans (hM4.trans hM48)
        · intro r _ hrSum
          rw [hsumTwo] at hrSum
          exact (Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hrSum).trans (hM2.trans hM4)
      | succ n hn ih =>
        obtain ⟨hnextPos, hnextSum, t, ht, htPrev, htNext⟩ := hadjacent n hn
        have htUpper : t ≤ M ^ 4 := ih.2 t ht htPrev
        have hxPos : 1 ≤ a n := hpos (show n ∈ Set.Ici 1 from by
          change 1 ≤ n
          omega)
        have hstep (u : ℕ) (hMu : M ≤ u) (htu : t ∣ u) : a (n + 1) ≤ u ^ 2 := by
          have hxUpper : a n ≤ u ^ 8 := ih.1.trans (Nat.pow_le_pow_left hMu 8)
          obtain ⟨y, huy, hyUpper, hySum, hyCoprime⟩ := hU u (hUM.trans hMu) (a n) hxPos hxUpper
          have hMy : M ≤ y := hMu.trans huy
          have hyEven : 2 ∣ sopfr y := by
            rw [hySum]
            exact ⟨u, rfl⟩
          have hty : t ∣ sopfr y := by
            rw [hySum]
            exact dvd_mul_of_dvd_right htu 2
          have hyUnused : ∀ j : ℕ, 1 ≤ j → j ≤ n → a j ≠ y := by
            intro j hj _ heq
            by_cases hj2 : 2 ≤ j
            · refine hnone ⟨j, hj2, ?_, ?_⟩
              · rw [heq]
                exact hBM.trans_le hMy
              · rw [heq]
                exact hyEven
            · have hj1 : j = 1 := by omega
              rw [hj1] at heq
              exact (ne_of_lt (hfirstM.trans_le hMy)) heq
          exact (hleast n y t hn (hM2.trans hMy) hyUnused hyCoprime ht htPrev hty).trans hyUpper
        by_cases htSmall : t < M
        · have hMmul : M ≤ M * t := by
            calc
              M = M * 1 := (mul_one M).symm
              _ ≤ M * t := Nat.mul_le_mul_left M ht.one_le
          have hnextBound : a (n + 1) ≤ M ^ 4 := by
            calc
              a (n + 1) ≤ (M * t) ^ 2 := hstep (M * t) hMmul (dvd_mul_left t M)
              _ ≤ (M * M) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left M htSmall.le) 2
              _ = M ^ 4 := by ring
          refine ⟨hnextBound.trans hM48, ?_⟩
          intro r _ hrSum
          exact (Nat.le_of_dvd hnextPos hrSum).trans (hnextSum.trans hnextBound)
        · have hnextBound : a (n + 1) ≤ t ^ 2 := hstep t (le_of_not_gt htSmall) dvd_rfl
          have htSquare : t ^ 2 ≤ M ^ 8 := by
            calc
              t ^ 2 ≤ (M ^ 4) ^ 2 := Nat.pow_le_pow_left htUpper 2
              _ = M ^ 8 := by ring
          refine ⟨hnextBound.trans htSquare, ?_⟩
          intro r hr hrSum
          by_contra hlarge
          have htr : t < r := htUpper.trans_lt (lt_of_not_ge hlarge)
          have hcop : t.Coprime r := (Nat.coprime_primes ht hr).mpr (ne_of_lt htr)
          have hprodDiv : t * r ∣ sopfr (a (n + 1)) :=
            hcop.mul_dvd_of_dvd_of_dvd htNext hrSum
          have hprodUpper : t * r ≤ t ^ 2 :=
            (Nat.le_of_dvd hnextPos hprodDiv).trans (hnextSum.trans hnextBound)
          have hprodLower : t ^ 2 < t * r := by
            simpa only [pow_two] using Nat.mul_lt_mul_of_pos_left htr ht.pos
          exact (not_le_of_gt hprodLower) hprodUpper
    obtain ⟨n, hn, hbig⟩ := hunbounded (M ^ 8)
    exact (not_le_of_gt hbig) (hinvariant n hn).1
  exact ⟨hpos, hinj, hsurj hevenUnbounded⟩

end OMA.R_oeis_a370500_R1_H1_R3
