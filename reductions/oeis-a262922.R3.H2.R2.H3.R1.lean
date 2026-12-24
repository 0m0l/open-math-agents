import OMAReductions.R_oeis_a262922_R3_H2_R2

-- Reduction oeis-a262922.R3.H2.R2.H3.R1 of step oeis-a262922.R3.H2.R2.H3
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a262922_R3_H2_R2_H3_R1

open OMA.S_oeis_a262922

/-- Every term of `sequence R u` stays strictly positive when `u > 0`. -/
private lemma sequence_pos {R u : ℕ} (hu : 0 < u) : ∀ n, 0 < sequence R u n
  | 0 => hu
  | n + 1 => by
      have ih : 0 < sequence R u n := sequence_pos hu n
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
      by_cases hg : Nat.gcd (sequence R u n) (n + 2) = 1
      · rw [if_pos hg]
        omega
      · rw [if_neg hg]
        exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by omega))

/-- No tail can have every even index add: `a(2*k)` odd forces every odd step `2*k+1`
to divide by `d_k ≥ 3`, trapping `2 * a(2*k) ≤ 2*k + 2 + R` forever, after which a large
prime odd modulus `p = 2*k + 3` forces `p < a(2*k+1) < 2*p` against `p ∣ a(2*k+1)`. -/
private theorem no_all_even_add {R u K : ℕ} (hR : 4 ≤ R) (hu : 0 < u)
    (heven : ∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) = 1) :
    False := by
  have hodd_val : ∀ k ≥ K, sequence R u (2 * k) % 2 = 1 := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 1 := heven k hk
    by_contra hpar
    have h2a : 2 ∣ sequence R u (2 * k) := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ 2 * k + 2 := ⟨k + 1, by omega⟩
    have h2g : 2 ∣ Nat.gcd (sequence R u (2 * k)) (2 * k + 2) := Nat.dvd_gcd h2a h2m
    rw [hg] at h2g
    omega
  have hadd_eq : ∀ k ≥ K,
      sequence R u (2 * k + 1) = sequence R u (2 * k) + (2 * k + 2) + R := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 1 := heven k hk
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
    rw [if_pos hg]
  have hmid_div : ∀ k ≥ K,
      let d := Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3)
      3 ≤ d ∧ d ∣ 2 * k + 3 ∧ d * sequence R u (2 * k + 2) = sequence R u (2 * k + 1) := by
    intro k hk
    have ha_odd := hodd_val k hk
    have ha2_odd := hodd_val (k + 1) (by omega)
    have h1 := hadd_eq k hk
    have hne1 : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) ≠ 1 := by
      intro hg1
      have h2eq : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
        have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
        rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
        rw [hmod, if_pos hg1]
      have hidx2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx2] at ha2_odd
      omega
    have hpos : 0 < Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    have hne2 : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) ≠ 2 := by
      intro h2
      have h2d : 2 ∣ 2 * k + 3 := by
        have h := Nat.gcd_dvd_right (sequence R u (2 * k + 1)) (2 * k + 3)
        rwa [h2] at h
      obtain ⟨s, hs⟩ := h2d
      omega
    have hdvd_a : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) ∣ sequence R u (2 * k + 1) :=
      Nat.gcd_dvd_left _ _
    have hval : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) / Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) := by
      have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
      rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
      rw [hmod, if_neg hne1]
    exact ⟨by omega, Nat.gcd_dvd_right _ _, by rw [hval]; exact Nat.mul_div_cancel' hdvd_a⟩
  have h3le : ∀ k ≥ K, 3 * sequence R u (2 * k + 2) ≤ sequence R u (2 * k) + (2 * k + 2) + R := by
    intro k hk
    obtain ⟨hd3, _, hmul⟩ := hmid_div k hk
    have h1 := hadd_eq k hk
    calc 3 * sequence R u (2 * k + 2)
        ≤ Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) * sequence R u (2 * k + 2) :=
          Nat.mul_le_mul_right _ hd3
      _ = sequence R u (2 * k + 1) := hmul
      _ = sequence R u (2 * k) + (2 * k + 2) + R := h1
  have hex_trap : ∃ K1 ≥ K, 2 * sequence R u (2 * K1) ≤ 2 * K1 + 2 + R := by
    have hdesc : ∀ m : ℕ, ∀ k ≥ K, sequence R u (2 * k) ≤ m →
        ∃ K1 ≥ K, 2 * sequence R u (2 * K1) ≤ 2 * K1 + 2 + R := by
      intro m
      induction m with
      | zero =>
        intro k hk hm
        exact ⟨k, hk, by omega⟩
      | succ m ih =>
        intro k hk hm
        by_cases hbd : 2 * sequence R u (2 * k) ≤ 2 * k + 2 + R
        · exact ⟨k, hk, hbd⟩
        · have hstep := h3le k hk
          have hlt : sequence R u (2 * (k + 1)) ≤ m := by
            have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [hidx]
            omega
          exact ih (k + 1) (by omega) hlt
    exact hdesc (sequence R u (2 * K)) K le_rfl le_rfl
  obtain ⟨K1, hK1_ge, hK1_bd⟩ := hex_trap
  have htrap_shift : ∀ t : ℕ, 2 * sequence R u (2 * (K1 + t)) ≤ 2 * (K1 + t) + 2 + R := by
    intro t
    induction t with
    | zero => simpa using hK1_bd
    | succ t ih =>
      have hstep := h3le (K1 + t) (by omega)
      have hidx : 2 * (K1 + (t + 1)) = 2 * (K1 + t) + 2 := by omega
      rw [hidx]
      omega
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (2 * K1 + 3) (4 * R + 3))
  have hp_ge_K : 2 * K1 + 3 ≤ p := (le_max_left _ _).trans hp_ge
  have hp_ge_R : 4 * R + 3 ≤ p := (le_max_right _ _).trans hp_ge
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let k : ℕ := (p - 3) / 2
  have hk_eq : 2 * k + 3 = p := by dsimp [k]; omega
  have hk_ge_K1 : K1 ≤ k := by omega
  obtain ⟨hd3, hd_dvd, hmul⟩ := hmid_div k (by omega)
  rw [hk_eq] at hd3 hd_dvd hmul
  have hd_eq_p : Nat.gcd (sequence R u (2 * k + 1)) p = p := by
    rcases hp.eq_one_or_self_of_dvd _ hd_dvd with h1 | hs
    · omega
    · exact hs
  rw [hd_eq_p] at hmul
  have hbd_k : 2 * sequence R u (2 * k) ≤ 2 * k + 2 + R := by
    have h := htrap_shift (k - K1)
    rwa [show K1 + (k - K1) = k by omega] at h
  have ha_pos : 1 ≤ sequence R u (2 * k) := sequence_pos hu (2 * k)
  have ha1_eq := hadd_eq k (by omega)
  have hp_lt : p < sequence R u (2 * k + 1) := by omega
  have ha1_lt_2p : sequence R u (2 * k + 1) < 2 * p := by omega
  have hq_cases : sequence R u (2 * k + 2) ≤ 1 ∨ 2 ≤ sequence R u (2 * k + 2) := by omega
  rcases hq_cases with hle1 | hge2
  · have : p * sequence R u (2 * k + 2) ≤ p * 1 := Nat.mul_le_mul_left p hle1
    omega
  · have : p * 2 ≤ p * sequence R u (2 * k + 2) := Nat.mul_le_mul_left p hge2
    omega

/-- Even period `T ≥ 6` tail where every even position satisfies the atom. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 6 ≤ T → Even T →
    ¬ ((∀ n ≥ N,
          ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
              sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
            ((sequence R u n).gcd (n + 2) ≠ 1 ∨
              sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) ∧
      (∀ k ≥ N,
        (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
          sequence R u (2 * k + 1 + T) ≤ sequence R u (2 * k + 1)))

/-- Even period `T ≥ 6` tail where both true and false occur among the even residues. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 6 ≤ T → Even T →
    ¬ ((∀ n ≥ N,
          ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
              sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
            ((sequence R u n).gcd (n + 2) ≠ 1 ∨
              sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) ∧
      (∃ j < T / 2,
        (sequence R u (2 * (N + j))).gcd (2 * (N + j) + 2) ≠ 1 ∨
          sequence R u (2 * (N + j) + 1 + T) ≤ sequence R u (2 * (N + j) + 1)) ∧
      (∃ j < T / 2,
        ¬ ((sequence R u (2 * (N + j))).gcd (2 * (N + j) + 2) ≠ 1 ∨
          sequence R u (2 * (N + j) + 1 + T) ≤ sequence R u (2 * (N + j) + 1))))

/-- Split the even period `T ≥ 6` tail on whether the even residues are all true, all
false, or mixed; the all-false even case is eliminated unconditionally by
`no_all_even_add`. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H2_R2.H3 := by
  intro h1 h2 R u T N hR hu hT heven hper
  let P : ℕ → Prop := fun n =>
    (sequence R u n).gcd (n + 2) ≠ 1 ∨ sequence R u (n + 1 + T) ≤ sequence R u (n + 1)
  have hstep : ∀ n ≥ N, P (n + T) ↔ P n := by
    intro n hn
    exact hper n hn
  have hshift : ∀ a, N ≤ a → ∀ q : ℕ, P (a + T * q) ↔ P a := by
    intro a ha q
    induction q with
    | zero => simp
    | succ q ih =>
      have hidx : a + T * (q + 1) = (a + T * q) + T := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hidx]
      exact (hstep (a + T * q) (by omega)).trans ih
  let h : ℕ := T / 2
  have h2h : 2 * h = T := by
    obtain ⟨m, hm⟩ := heven
    dsimp [h]
    omega
  have hh_pos : 0 < h := by dsimp [h]; omega
  have hP_even : ∀ k ≥ N, P (2 * k) ↔ P (2 * (N + (k - N) % h)) := by
    intro k hk
    have hdiv : k - N = h * ((k - N) / h) + (k - N) % h := (Nat.div_add_mod (k - N) h).symm
    have hidx : 2 * k = 2 * (N + (k - N) % h) + T * ((k - N) / h) := by
      have h0' : N + (k - N) = k := by omega
      have h1' : 2 * (k - N) = 2 * (h * ((k - N) / h) + (k - N) % h) := congrArg (2 * ·) hdiv
      have h2' : T * ((k - N) / h) = (2 * h) * ((k - N) / h) := by rw [h2h]
      linarith
    rw [hidx]
    exact hshift (2 * (N + (k - N) % h)) (by omega) ((k - N) / h)
  by_cases hallT : ∀ j < h, P (2 * (N + j))
  · exact h1 R u T N hR hu hT heven
      ⟨hper, fun k hk => (hP_even k hk).mpr (hallT _ (Nat.mod_lt _ hh_pos))⟩
  · by_cases hallF : ∀ j < h, ¬ P (2 * (N + j))
    · apply no_all_even_add hR hu (K := N)
      intro k hk
      by_contra hne
      exact hallF _ (Nat.mod_lt _ hh_pos) ((hP_even k hk).mp (Or.inl hne))
    · push Not at hallT hallF
      obtain ⟨jF, hjF, hnp⟩ := hallT
      obtain ⟨jT, hjT, hp⟩ := hallF
      exact h2 R u T N hR hu hT heven ⟨hper, ⟨jT, hjT, hp⟩, ⟨jF, hjF, hnp⟩⟩

end OMA.R_oeis_a262922_R3_H2_R2_H3_R1
