import OMAReductions.R_oeis_a000166_R1
import Mathlib

/-!
# Non-Wieferich linear factors kill odd-prime powers (H3, second round)

The closed form `D(m·q+1) ≡ (-1)^(m+1)·m·q·F(1) (mod q²)`, with
`F(1) = D(q-1) - 1`, is proved here from the second-order reflection
`D(t+q) ≡ -D(t) + q·F(t) (mod q²)` and the anti-period `F(t+q) ≡ -F(t) (mod q)`
(all correction sequences are local, so this file needs no auxiliary defs).
Hence `v_q(D(m·q+1)) = 1` whenever the odd prime `q` is not
derangement-Wieferich (`D(q-1) ≢ 1 mod q`) and `q ∤ m`, so `D(m·q+1)` is not a
perfect `k`-th power for any `k ≥ 2`. This discharges every H3 candidate whose
`n-1` has a non-Wieferich prime factor to the first power, generalizing R1's
eight-prime linear hypothesis to all non-Wieferich odd primes. The residual is
therefore R1's `H3` with that generalized linear hypothesis added.
(Verified: the only derangement-Wieferich primes below 30000 are 3 and 11, so
conjecturally `n - 1 = 3^a·11^b·s²` for every surviving candidate.) -/

namespace OMA.R_oeis_a000166_R1_H3_R2

/-- Even-index residual: R1's `H3` hypotheses plus the generalized linear
hypothesis. -/
def H1 : Prop :=
  ∀ n a k : ℕ, 10000 < n → Even n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ q : ℕ, q.Prime → Odd q → ((numDerangements (q - 1) : ZMod q) ≠ 1) →
      q ∣ n - 1 → q ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ k

/-- Odd-index residual: R1's `H3` hypotheses plus the generalized linear
hypothesis. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 10000 < n → Odd n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ q : ℕ, q.Prime → Odd q → ((numDerangements (q - 1) : ZMod q) ≠ 1) →
      q ∣ n - 1 → q ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ k

/-- The non-Wieferich crack (self-contained): if, fully self-contained: if `q` is an odd prime with
`D(q-1) ≢ 1 (mod q)` and `q ∤ m`, then `v_q(D(m·q+1)) = 1`, so `D(m·q+1)` is
not a perfect `k`-th power for any `k ≥ 2`. All correction sequences are
local `let`-bound recursions so that reduction files need no auxiliary defs. -/
theorem not_pow_of_nonWieferich_factor {q m : ℕ} (hq : q.Prime) (ho : Odd q)
    (hW : ((numDerangements (q - 1) : ZMod q) ≠ 1))
    (hm : ¬ q ∣ m) {a k : ℕ} (hk : 2 ≤ k) :
    numDerangements (m * q + 1) ≠ a ^ k := by
  intro h
  have hp1 : 1 ≤ q := ho.pos
  have hq3 : 3 ≤ q := by
    rcases hq.eq_two_or_odd' with h2 | _
    · rw [h2] at ho; exact absurd ho (by decide)
    · obtain ⟨r, hr⟩ := ho
      have hq2l := hq.two_le
      omega
  have hDpos : ∀ j : ℕ, 2 ≤ j → 1 ≤ numDerangements j := by
    intro j hj
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rcases j with _ | _ | _ | _ | s
      · exact absurd hj (by omega)
      · exact absurd hj (by omega)
      · decide
      · decide
      · rw [show s + 1 + 1 + 1 + 1 = (s + 1 + 1) + 2 by omega, numDerangements_add_two]
        have h2 := ih (s + 1 + 1) (by omega) (by omega)
        have h3 := ih (s + 1 + 1 + 1) (by omega) (by omega)
        nlinarith [h2, h3]
  -- Local first-order correction `F` and `mod q²` error `G` (pair-encoded).
  let F : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) (↑(numDerangements (q - 1)))
    (fun t ft => ((t : ℤ) + 1) * ft - ↑(numDerangements t))
  have hF0 : F 0 = ↑(numDerangements (q - 1)) := rfl
  have hFs : ∀ t : ℕ, F (t + 1) = ((t : ℤ) + 1) * F t - ↑(numDerangements t) :=
    fun t => rfl
  let P : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    (0, (q : ℤ) ^ 2 * ↑(numDerangements (q - 1)))
    (fun t pp => (pp.2, ((t : ℤ) + 1 + (q : ℤ)) * (pp.1 + pp.2)
      + (q : ℤ) ^ 2 * (F t + F (t + 1))))
  let G : ℕ → ℤ := fun t => (P t).1
  have hG0 : G 0 = 0 := rfl
  have hG1 : G (0 + 1) = (q : ℤ) ^ 2 * ↑(numDerangements (q - 1)) := rfl
  have hGs : ∀ t : ℕ, G (t + 2) = ((t : ℤ) + 1 + (q : ℤ)) * (G t + G (t + 1))
      + (q : ℤ) ^ 2 * (F t + F (t + 1)) := fun t => rfl
  -- The exact expansion `D(t+q) = -D(t) + q·F(t) + G(t)`.
  have hexp : ∀ t : ℕ, (numDerangements (t + q) : ℤ)
      = -(numDerangements t : ℤ) + (q : ℤ) * F t + G t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases t with _ | _ | s
      · have h1 := numDerangements_succ (q - 1)
        rw [Nat.sub_add_cancel hp1, Nat.cast_sub hp1, Nat.cast_one] at h1
        have he : Even (q - 1) := by
          obtain ⟨k, hk⟩ := ho
          exact ⟨k, by omega⟩
        rw [Even.neg_one_pow he] at h1
        rw [Nat.zero_add, numDerangements_zero, h1, hF0, hG0]
        push_cast
        ring
      · have h1 := numDerangements_succ (q - 1)
        rw [Nat.sub_add_cancel hp1, Nat.cast_sub hp1, Nat.cast_one] at h1
        have he : Even (q - 1) := by
          obtain ⟨k, hk⟩ := ho
          exact ⟨k, by omega⟩
        rw [Even.neg_one_pow he] at h1
        have h2 := numDerangements_succ q
        rw [Odd.neg_one_pow ho] at h2
        rw [Nat.one_add, h2, h1, numDerangements_one, hFs 0, numDerangements_zero, hF0, hG1]
        push_cast
        ring
      · have ihs := ih s (by omega)
        have ihs1 := ih (s + 1) (by omega)
        have key : (numDerangements (s + 2 + q) : ℤ)
            = ((s : ℤ) + 1 + (q : ℤ))
              * (numDerangements (s + q) + numDerangements (s + 1 + q)) := by
          have h := numDerangements_add_two (s + q)
          rw [show s + q + 2 = s + 2 + q by omega,
            show s + q + 1 = s + 1 + q by omega] at h
          exact_mod_cast h
        have step2 : (numDerangements (s + 2) : ℤ)
            = ((s : ℤ) + 1) * (numDerangements s + numDerangements (s + 1)) := by
          exact_mod_cast numDerangements_add_two s
        rw [key, ihs, ihs1, step2]
        simp only [hFs, hGs]
        push_cast
        ring
  have hGdvd : ∀ t : ℕ, (q : ℤ) ^ 2 ∣ G t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases t with _ | _ | s
      · exact ⟨0, by rw [hG0]; ring⟩
      · exact ⟨↑(numDerangements (q - 1)), hG1⟩
      · have ihs := ih s (by omega)
        have ihs1 := ih (s + 1) (by omega)
        obtain ⟨a, ha⟩ := ihs
        obtain ⟨b, hb⟩ := ihs1
        refine ⟨((s : ℤ) + 1 + (q : ℤ)) * (a + b) + (F s + F (s + 1)), ?_⟩
        rw [hGs s, ha, hb]
        ring
  -- Second-order reflection and its companions.
  have hmod : ∀ t : ℕ, ((numDerangements (t + q) : ℤ) : ZMod (q ^ 2))
      = -(numDerangements t : ℤ) + (q : ZMod (q ^ 2)) * Int.cast (F t) := by
    intro t
    have e := hexp t
    have g := hGdvd t
    have gz : (Int.cast (G t) : ZMod (q ^ 2)) = 0 :=
      (CharP.intCast_eq_zero_iff (ZMod (q ^ 2)) (q ^ 2) _).mpr g
    calc ((numDerangements (t + q) : ℤ) : ZMod (q ^ 2))
        = (-(numDerangements t : ℤ) + (q : ℤ) * F t + G t : ℤ) := by rw [e]
      _ = -(numDerangements t : ℤ) + (q : ZMod (q ^ 2)) * Int.cast (F t) := by
          push_cast
          rw [gz]
          ring
  have hneg1 : (numDerangements q : ZMod q) = -1 := by
    have h1 := numDerangements_succ (q - 1)
    rw [Nat.sub_add_cancel hq.pos] at h1
    have he : Even (q - 1) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, by omega⟩
    rw [Even.neg_one_pow he] at h1
    have h3 : ((numDerangements q : ℤ) : ZMod q) = -1 := by
      rw [h1]; push_cast
      rw [Nat.cast_sub hq.pos, Nat.cast_one,
        show ((q : ℕ) : ZMod q) = 0 from ZMod.natCast_self q]
      ring
    exact_mod_cast h3
  have hanti : ∀ t : ℕ, (numDerangements (t + q) : ZMod q)
      = -(numDerangements t : ZMod q) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases t with _ | _ | s
      · simpa using hneg1
      · have h1 := numDerangements_succ q
        have hsign : (-1 : ℤ) ^ q = -1 := Odd.neg_one_pow ho
        rw [hsign, sub_neg_eq_add] at h1
        have h6 : ((numDerangements (q + 1) : ℤ) : ZMod q) = 0 := by
          rw [h1]; push_cast; simp [hneg1]
        have h2 : (numDerangements (1 + q) : ZMod q) = 0 := by
          have h5 : (1 + q : ℕ) = q + 1 := by omega
          rw [h5]; exact_mod_cast h6
        rw [h2]; simp
      · have ihs := ih s (by omega)
        have ihs1 := ih (s + 1) (by omega)
        have step2 : numDerangements (s + 2)
            = (s + 1) * (numDerangements s + numDerangements (s + 1)) :=
          numDerangements_add_two s
        have key : numDerangements (s + 2 + q)
            = (s + 1 + q) * (numDerangements (s + q) + numDerangements (s + 1 + q)) := by
          have h := numDerangements_add_two (s + q)
          rw [show s + q + 2 = s + 2 + q by omega,
            show s + q + 1 = s + 1 + q by omega] at h
          exact h
        rw [key, step2]
        push_cast
        rw [ihs, ihs1, show ((q : ℕ) : ZMod q) = 0 from ZMod.natCast_self q]
        ring
  have hFanti : ∀ t : ℕ, (Int.cast (F (t + q)) : ZMod q) = -Int.cast (F t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rcases t with _ | _ | s
      · have h1 := hFs (q - 1)
        rw [Nat.sub_add_cancel hq.pos] at h1
        rw [Nat.zero_add, h1, hF0]
        push_cast
        rw [Nat.cast_sub hq.pos, Nat.cast_one,
          show ((q : ℕ) : ZMod q) = 0 from ZMod.natCast_self q]
        ring
      · have i0 := ih 0 (by omega)
        rw [Nat.zero_add] at i0
        have hd := hanti 0
        rw [Nat.zero_add, numDerangements_zero] at hd
        have h1 := hFs q
        rw [show (0 + 1 : ℕ) + q = q + 1 by omega, h1, hFs 0, numDerangements_zero]
        push_cast
        rw [hd, i0, show ((q : ℕ) : ZMod q) = 0 from ZMod.natCast_self q]
        ring
      · have ihs1 := ih (s + 1) (by omega)
        have hdp := hanti (s + 1)
        have h1 := hFs (s + 1 + q)
        rw [show s + 1 + q + 1 = s + 2 + q by omega] at h1
        have h2 := hFs (s + 1)
        rw [show s + 1 + 1 = s + 2 by omega] at h2
        rw [h1, h2]
        push_cast
        rw [ihs1, hdp, show ((q : ℕ) : ZMod q) = 0 from ZMod.natCast_self q]
        ring
  have hFantipow : ∀ m t : ℕ, (Int.cast (F (t + m * q)) : ZMod q)
      = Int.cast ((-1 : ℤ) ^ m * F t) := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ihm =>
      intro t
      rw [Nat.succ_mul, ← Nat.add_assoc, hFanti (t + m * q), ihm t]
      push_cast
      ring
  have hmulcast : ∀ x y : ℤ, (x : ZMod q) = (y : ZMod q) →
      (((q : ℤ) * x : ℤ) : ZMod (q ^ 2)) = (((q : ℤ) * y : ℤ) : ZMod (q ^ 2)) := by
    intro x y h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    push_cast
    linear_combination (q : ℤ) * hc
  -- The closed form `D(m·q+1) ≡ (-1)^(m+1)·m·q·F(1) (mod q²)`.
  have hcf : ∀ m : ℕ, ((numDerangements (m * q + 1) : ℤ) : ZMod (q ^ 2))
      = (((-1 : ℤ) ^ (m + 1) * (m : ℤ) * (q : ℤ) * F 1 : ℤ) : ZMod (q ^ 2)) := by
    intro m
    induction m with
    | zero => simp [numDerangements_one]
    | succ m ihm =>
      rw [show (m + 1) * q + 1 = (m * q + 1) + q by ring, hmod (m * q + 1), ihm]
      have hF := hFantipow m 1
      rw [show (1 : ℕ) + m * q = m * q + 1 by omega] at hF
      have hFq := hmulcast _ _ hF
      push_cast at hFq
      rw [hFq]
      push_cast
      ring
  -- The valuation argument.
  have hm1 : 1 ≤ m := by
    rcases m with _ | m'
    · exact absurd (dvd_zero q) hm
    · omega
  have hmq : 2 ≤ m * q := Nat.mul_le_mul hm1 hq.two_le
  have hpd : m * q ∣ numDerangements (m * q + 1) := by
    rw [show m * q + 1 = (m * q - 1) + 2 by omega, numDerangements_add_two,
      show m * q - 1 + 1 = m * q by omega]
    exact ⟨_, rfl⟩
  have hdvd : q ∣ numDerangements (m * q + 1) := by
    have h1 : q ∣ q * m := dvd_mul_right q m
    rw [mul_comm] at h1
    exact h1.trans hpd
  have hqa : q ∣ a := hq.dvd_of_dvd_pow (h ▸ hdvd)
  have hq2 : q ^ 2 ∣ numDerangements (m * q + 1) := by
    obtain ⟨b, rfl⟩ := hqa
    rw [h, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow q hk) _
  have cf := hcf m
  have hz : (((-1 : ℤ) ^ (m + 1) * (m : ℤ) * (q : ℤ) * F 1 : ℤ) : ZMod (q ^ 2))
      = 0 := by
    rw [← cf]
    exact (CharP.intCast_eq_zero_iff (ZMod (q ^ 2)) (q ^ 2) _).mpr (by exact_mod_cast hq2)
  have hunit : IsUnit ((-1 : ZMod (q ^ 2)) ^ (m + 1)) :=
    IsUnit.pow _ isUnit_one.neg
  have hz2 : (((m : ℤ) * (q : ℤ) * F 1 : ℤ) : ZMod (q ^ 2)) = 0 := by
    have h9 : ((-1 : ZMod (q ^ 2)) ^ (m + 1)) *
        (((m : ℤ) * (q : ℤ) * F 1 : ℤ) : ZMod (q ^ 2))
        = (((-1 : ℤ) ^ (m + 1) * (m : ℤ) * (q : ℤ) * F 1 : ℤ) : ZMod (q ^ 2)) := by
      push_cast
      ring
    have h0 : ((-1 : ZMod (q ^ 2)) ^ (m + 1)) *
        (((m : ℤ) * (q : ℤ) * F 1 : ℤ) : ZMod (q ^ 2)) = 0 := by
      rw [h9, hz]
    exact hunit.mul_right_eq_zero.mp h0
  have hdiv : ((q : ℤ) ^ 2) ∣ ((m : ℤ) * (q : ℤ) * F 1) :=
    (CharP.intCast_eq_zero_iff (ZMod (q ^ 2)) (q ^ 2) _).mp hz2
  have hqm : (q : ℤ) ∣ ((m : ℤ) * F 1) := by
    have h2 : ((m : ℤ) * (q : ℤ) * F 1) = (q : ℤ) * ((m : ℤ) * F 1) := by ring
    have h3 : ((q : ℤ) ^ 2) = (q : ℤ) * (q : ℤ) := by ring
    rw [h2, h3] at hdiv
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨c, ?_⟩
    rw [mul_assoc] at hc
    have hqz : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
    exact mul_left_cancel₀ hqz hc
  have hF1v : F 1 = (numDerangements (q - 1) : ℤ) - 1 := by
    conv_lhs => rw [show (1 : ℕ) = 0 + 1 from rfl]
    rw [hFs 0, numDerangements_zero, hF0]
    push_cast
    ring
  have hD1 : 1 ≤ numDerangements (q - 1) := hDpos (q - 1) (by omega)
  rw [hF1v] at hqm
  have hnat : q ∣ m * (numDerangements (q - 1) - 1) := by
    have e : ((numDerangements (q - 1) : ℤ) - 1)
        = ((numDerangements (q - 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hD1, Nat.cast_one]
    rw [e, ← Nat.cast_mul] at hqm
    exact_mod_cast hqm
  rcases hq.dvd_mul.mp hnat with h | h
  · exact hm h
  · have hzq : ((numDerangements (q - 1) : ZMod q)) = 1 := by
      have h0 : (((numDerangements (q - 1) - 1 : ℕ) : ZMod q)) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod q) q _).mpr h
      rw [Nat.cast_sub hD1, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    exact hW hzq
/-- Failure of the generalized linear hypothesis yields a non-Wieferich prime
factor exactly once in `n - 1`, contradicting `D(n) = a^k` via the closed form. -/
theorem not_pow_of_not_linGen {n a k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hG : ¬ ∀ q : ℕ, q.Prime → Odd q → ((numDerangements (q - 1) : ZMod q) ≠ 1) →
      q ∣ n - 1 → q ^ 2 ∣ n - 1)
    (heq : numDerangements n = a ^ k) : False := by
  obtain ⟨q, hq, ho, hW, hqn1, hq2n1⟩ := by
    push Not at hG
    exact hG
  obtain ⟨m, hm⟩ := hqn1
  have hmq : ¬ q ∣ m := by
    intro hd
    obtain ⟨t, ht⟩ := hd
    apply hq2n1
    use t
    rw [hm, ht]
    ring
  rw [mul_comm] at hm
  have hnm : n = m * q + 1 := by omega
  rw [hnm] at heq
  exact not_pow_of_nonWieferich_factor hq ho hW hmq hk heq

/-- With the generalized linear hypothesis added to the residual, H3 follows. -/
theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H3 := by
  intro hEven hOdd n a k hn ha hk hko hodd h9 hv hl hne
  by_cases hG : ∀ q : ℕ, q.Prime → Odd q → ((numDerangements (q - 1) : ZMod q) ≠ 1) →
    q ∣ n - 1 → q ^ 2 ∣ n - 1
  · rcases Nat.even_or_odd n with hne2 | hno2
    · exact hEven n a k hn hne2 ha hk hko hodd h9 hv hl hG hne
    · exact hOdd n a k hn hno2 ha hk hko hodd h9 hv hl hG hne
  · exact not_pow_of_not_linGen (by omega) hk.one_lt hG hne

end OMA.R_oeis_a000166_R1_H3_R2
