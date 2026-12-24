-- Prefix-coverage and prime-obstruction ideas are credited to reductions/oeis-a309387.R1.lean by @changeMa37; the odd-multiplier induction and four-way split are new.
-- Credit: @MBimrose
import OMAStatements.S_oeis_a309387
import Mathlib

/-!
# A309387 reduction R2: splitting the window lemma by the multiplier value

The target, for large odd primes `p` and `q ≠ p` with `2*p < q`, is that
`q` is the least unused divisor at index `q`, namely
`leastUnusedDivisor p q (usedPrefix p (q - 1)) = q`.

We split that statement into four hypotheses:

* `H1`: the case `e = 2`;
* `H2`: the case `e = 4`;
* `H3`: the case `e = 6`;
* `H4`: `e` even and `8 ≤ e`.

Every odd positive integer is covered unconditionally here, and the case
`e = 1` is handled by the value `p` itself.  The remaining argument proves
the target directly from these four cases without any additional assumption.
-/

namespace OMA.R_oeis_a309387_R2

open OMA.S_oeis_a309387

/-! ## Prefix monotonicity and first value -/

private lemma mono_prefix (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    usedPrefix p m ⊆ usedPrefix p n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
      intro x hx
      rw [usedPrefix]
      exact Finset.mem_insert_of_mem (ih hx)

private lemma first_value (p : ℕ) :
    leastUnusedDivisor p 1 (usedPrefix p 0) = 1 := by
  have hS : (1 : ℕ) ∈ {d : ℕ | 0 < d ∧ d ∣ p * (1 : ℕ).choose 2 ∧ d ∉ (∅ : Finset ℕ)} := by
    refine ⟨by norm_num, ?_, by simp⟩
    rw [show (1 : ℕ).choose 2 = 0 by decide, Nat.mul_zero]
    exact one_dvd 0
  change sInf {d : ℕ | 0 < d ∧ d ∣ p * (1 : ℕ).choose 2 ∧ d ∉ (∅ : Finset ℕ)} = 1
  exact le_antisymm (Nat.sInf_le hS) (le_csInf ⟨1, hS⟩ fun d hd => hd.1)

private lemma first_prefix (p : ℕ) : usedPrefix p 1 = {1} := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, usedPrefix]
  change insert (leastUnusedDivisor p 1 (usedPrefix p 0)) (usedPrefix p 0) = {1}
  rw [first_value]
  change insert (1 : ℕ) (∅ : Finset ℕ) = {1}
  rfl

/-! ## The value `p` is present by index 2 -/

private lemma p_mem_two (p : ℕ) (hp : p.Prime) : p ∈ usedPrefix p 2 := by
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hL : leastUnusedDivisor p 2 (usedPrefix p 1) = p := by
    let S := {d : ℕ | 0 < d ∧ d ∣ p * (2 : ℕ).choose 2 ∧ d ∉ usedPrefix p 1}
    have hMem : p ∈ S := by
      refine ⟨hp.pos, ?_, ?_⟩
      · rw [hc2]; exact dvd_mul_right p 1
      · rw [first_prefix]; simp [hp.ne_one]
    change sInf S = p
    apply le_antisymm
    · exact Nat.sInf_le hMem
    · apply le_csInf ⟨p, hMem⟩
      rintro d ⟨hdpos, hddvd, hdnot⟩
      rw [first_prefix] at hdnot
      have hdne1 : d ≠ 1 := by simpa using hdnot
      have hdp : d ∣ p := by simpa [hc2] using hddvd
      rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
      · exact absurd rfl hdne1
      · exact le_rfl
  rw [show (2 : ℕ) = 1 + 1 from rfl, usedPrefix, hL]
  exact Finset.mem_insert_self _ _

/-! ## Claim A: every positive value is used by twice its index -/

private lemma all_half_covered (p : ℕ) :
    ∀ d : ℕ, 0 < d → d ∈ usedPrefix p (2 * d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases seen : d ∈ usedPrefix p (2 * d - 1)
    · exact mono_prefix p (by omega) seen
    · have hchoose : (2 * d).choose 2 = d * (2 * d - 1) := by
        rw [Nat.choose_two_right, Nat.mul_assoc]
        have hsub : 2 * d - 1 = 2 * d - 1 := rfl
        rw [hsub]
        exact Nat.mul_div_cancel_left (d * (2 * d - 1)) (by norm_num : 0 < 2)
      let S := {e : ℕ | 0 < e ∧ e ∣ p * (2 * d).choose 2 ∧ e ∉ usedPrefix p (2 * d - 1)}
      have hMem : d ∈ S := by
        refine ⟨hd, ?_, seen⟩
        rw [hchoose]
        exact ⟨p * (2 * d - 1), by ring⟩
      have hL : leastUnusedDivisor p (2 * d) (usedPrefix p (2 * d - 1)) = d := by
        change sInf S = d
        apply le_antisymm
        · exact Nat.sInf_le hMem
        · apply le_csInf ⟨d, hMem⟩
          rintro e ⟨hepos, _, henot⟩
          by_contra hle
          have hlt : e < d := Nat.lt_of_not_le hle
          have hUsed : e ∈ usedPrefix p (2 * d - 1) :=
            mono_prefix p (by omega) (ih e hlt hepos)
          exact henot hUsed
      have hsuc : 2 * d = (2 * d - 1) + 1 := by omega
      rw [hsuc, usedPrefix, show (2 * d - 1) + 1 = 2 * d by omega, hL]
      exact Finset.mem_insert_self _ _

/-! ## Odd values are used one step after their index -/

private lemma odd_mem_add_one (p K : ℕ) (hp : Odd p) (hK : Odd K) :
    K ∈ usedPrefix p (K + 1) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    have hKpos : 0 < K := hK.pos
    have hmod : K % 4 = 1 ∨ K % 4 = 3 := by
      obtain ⟨t, ht⟩ := hK
      omega
    rcases hmod with hmod | hmod
    · have hhalf : Odd ((K + 1) / 2) := by
        refine ⟨(K - 1) / 4, ?_⟩
        omega
      have hchoose : (K + 1).choose 2 = K * ((K + 1) / 2) := by
        rw [Nat.choose_two_right, show K + 1 - 1 = K by omega, Nat.mul_comm (K + 1) K]
        exact Nat.mul_div_assoc K (by omega : 2 ∣ K + 1)
      have hoddprod : Odd (p * (K + 1).choose 2) := by
        rw [hchoose]
        exact Odd.mul hp (Odd.mul hK hhalf)
      by_cases seen : K ∈ usedPrefix p K
      · exact mono_prefix p (by omega) seen
      · let S := {d : ℕ | 0 < d ∧ d ∣ p * (K + 1).choose 2 ∧ d ∉ usedPrefix p K}
        have hMem : K ∈ S := by
          refine ⟨hKpos, ?_, seen⟩
          rw [hchoose]
          exact ⟨p * ((K + 1) / 2), by ring⟩
        have hL : leastUnusedDivisor p (K + 1) (usedPrefix p K) = K := by
          change sInf S = K
          apply le_antisymm
          · exact Nat.sInf_le hMem
          · apply le_csInf ⟨K, hMem⟩
            rintro d ⟨hdpos, hddvd, hdnot⟩
            by_contra hle
            have hlt : d < K := Nat.lt_of_not_le hle
            have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
            have hmemd : d ∈ usedPrefix p (d + 1) := ih d hlt hdodd
            obtain ⟨a, ha⟩ := hdodd
            obtain ⟨b, hb⟩ := hK
            have hidx : d + 1 ≤ K := by omega
            exact hdnot (mono_prefix p hidx hmemd)
        change K ∈ insert (leastUnusedDivisor p (K + 1) (usedPrefix p K)) (usedPrefix p K)
        rw [hL]
        exact Finset.mem_insert_self _ _
    · have hhalf : Odd ((K - 1) / 2) := by
        refine ⟨(K - 3) / 4, ?_⟩
        omega
      have hchoose : K.choose 2 = K * ((K - 1) / 2) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_assoc K (by omega : 2 ∣ K - 1)
      have hoddprod : Odd (p * K.choose 2) := by
        rw [hchoose]
        exact Odd.mul hp (Odd.mul hK hhalf)
      by_cases old : K ∈ usedPrefix p (K - 1)
      · exact mono_prefix p (by omega) old
      · let S := {d : ℕ | 0 < d ∧ d ∣ p * K.choose 2 ∧ d ∉ usedPrefix p (K - 1)}
        have hMem : K ∈ S := by
          refine ⟨hKpos, ?_, old⟩
          rw [hchoose]
          exact ⟨p * ((K - 1) / 2), by ring⟩
        have hL : leastUnusedDivisor p K (usedPrefix p (K - 1)) = K := by
          change sInf S = K
          apply le_antisymm
          · exact Nat.sInf_le hMem
          · apply le_csInf ⟨K, hMem⟩
            rintro d ⟨hdpos, hddvd, hdnot⟩
            by_contra hle
            have hlt : d < K := Nat.lt_of_not_le hle
            have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
            have hmemd : d ∈ usedPrefix p (d + 1) := ih d hlt hdodd
            obtain ⟨a, ha⟩ := hdodd
            obtain ⟨b, hb⟩ := hK
            have hidx : d + 1 ≤ K - 1 := by omega
            exact hdnot (mono_prefix p hidx hmemd)
        have hmemK : K ∈ usedPrefix p K := by
          have hKsucc : K = (K - 1) + 1 := by omega
          rw [hKsucc, usedPrefix, show (K - 1) + 1 = K by omega, hL]
          exact Finset.mem_insert_self _ _
        exact mono_prefix p (by omega) hmemK

/-! ## Prime values do not occur before their own index -/

private lemma prime_absent_early (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    ∀ n : ℕ, n < q → q ∉ usedPrefix p n := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [usedPrefix]
  | succ k ih =>
      intro hlt hmem
      have hkq : k < q := by omega
      rw [usedPrefix, Finset.mem_insert] at hmem
      rcases hmem with heq | hold
      · by_cases hk0 : k = 0
        · subst k
          have hv : leastUnusedDivisor p 1 (usedPrefix p 0) = 1 := first_value p
          have hq1 : q = 1 := by rw [heq, hv]
          exact hq.ne_one hq1
        · let S := {d : ℕ | 0 < d ∧ d ∣ p * (k + 1).choose 2 ∧ d ∉ usedPrefix p k}
          have hLq : leastUnusedDivisor p (k + 1) (usedPrefix p k) = q := heq.symm
          have hposL : 0 < leastUnusedDivisor p (k + 1) (usedPrefix p k) := by
            rw [hLq]; exact hq.pos
          have hneS : S.Nonempty := by
            by_contra hne
            have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            have hzero : leastUnusedDivisor p (k + 1) (usedPrefix p k) = 0 := by
              change sInf S = 0
              rw [hempty]
              simp
            omega
          have hmemS := Nat.sInf_mem hneS
          have hasInf : sInf S = q := by
            change leastUnusedDivisor p (k + 1) (usedPrefix p k) = q
            exact hLq
          rw [hasInf] at hmemS
          have hdvdC : q ∣ p * (k + 1).choose 2 := hmemS.2.1
          have hqnotp : ¬ q ∣ p := by
            intro hqp
            exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
          have hqC : q ∣ (k + 1).choose 2 := by
            rcases (hq.dvd_mul).mp hdvdC with hpdiv | hcdiv
            · exact absurd hpdiv hqnotp
            · exact hcdiv
          have h2C : 2 * (k + 1).choose 2 = (k + 1) * k := by
            rw [Nat.choose_two_right, show k + 1 - 1 = k by omega]
            have heven : 2 ∣ (k + 1) * k := by
              rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
              · exact ⟨(k + 1) * r, by rw [hr]; ring⟩
              · exact ⟨k * (r + 1), by rw [hr]; ring⟩
            exact Nat.mul_div_cancel' heven
          have hq2C : q ∣ 2 * (k + 1).choose 2 := dvd_mul_of_dvd_right hqC 2
          rw [h2C] at hq2C
          rcases (hq.dvd_mul).mp hq2C with hleft | hright
          · have := Nat.le_of_dvd (by omega : 0 < k + 1) hleft
            omega
          · have := Nat.le_of_dvd (by omega : 0 < k) hright
            omega
      · exact ih hkq hold

/-! ## The four residual hypotheses -/

/-- The `e = 2` window. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ (p q : ℕ), P ≤ p → p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ≠ p →
    2 * p < q → 2 ∣ (q - 1) / 2 → p * 2 < q → p * 2 ∈ usedPrefix p (q - 1)

/-- The `e = 4` window. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ (p q : ℕ), P ≤ p → p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ≠ p →
    2 * p < q → 4 ∣ (q - 1) / 2 → p * 4 < q → p * 4 ∈ usedPrefix p (q - 1)

/-- The `e = 6` window. -/
def H3 : Prop :=
  ∃ P : ℕ, ∀ (p q : ℕ), P ≤ p → p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ≠ p →
    2 * p < q → 6 ∣ (q - 1) / 2 → p * 6 < q → p * 6 ∈ usedPrefix p (q - 1)

/-- The even `e ≥ 8` window. -/
def H4 : Prop :=
  ∃ P : ℕ, ∀ (p q e : ℕ), P ≤ p → p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ≠ p →
    2 * p < q → e ∣ (q - 1) / 2 → p * e < q → Even e → 8 ≤ e →
    p * e ∈ usedPrefix p (q - 1)

/-! ## Assembly -/

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a309387.main := by
  rintro ⟨P1, h1⟩ ⟨P2, h2⟩ ⟨P3, h3⟩ ⟨P4, h4⟩
  refine ⟨max (max P1 P2) (max P3 P4), ?_⟩
  intro p hpP hp hp2 q hq hq2 hqp
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hP12 : max P1 P2 ≤ p := le_trans (le_max_left _ _) hpP
  have hP34 : max P3 P4 ≤ p := le_trans (le_max_right _ _) hpP
  have hP1 : P1 ≤ p := le_trans (le_max_left P1 P2) hP12
  have hP2 : P2 ≤ p := le_trans (le_max_right P1 P2) hP12
  have hP3 : P3 ≤ p := le_trans (le_max_left P3 P4) hP34
  have hP4 : P4 ≤ p := le_trans (le_max_right P3 P4) hP34
  have hchoose_q : q.choose 2 = q * ((q - 1) / 2) := by
    rw [Nat.choose_two_right]
    obtain ⟨t, ht⟩ := hqodd
    exact Nat.mul_div_assoc q (by exact ⟨t, by omega⟩)
  have hfactor : p * q.choose 2 = q * (p * ((q - 1) / 2)) := by
    rw [hchoose_q]
    ring
  change leastUnusedDivisor p q (usedPrefix p (q - 1)) = q
  let S := {d : ℕ | 0 < d ∧ d ∣ p * q.choose 2 ∧ d ∉ usedPrefix p (q - 1)}
  have hq_absent : q ∉ usedPrefix p (q - 1) :=
    prime_absent_early p q hp hq hqp (q - 1) (by omega)
  have hq_mem : q ∈ S := by
    refine ⟨hq.pos, ?_, hq_absent⟩
    rw [hfactor]
    exact dvd_mul_right q (p * ((q - 1) / 2))
  have hmin : ∀ d ∈ S, q ≤ d := by
    rintro d ⟨hdpos, hddvd, hdnot⟩
    by_contra hle
    have hlt : d < q := Nat.lt_of_not_le hle
    have hcopq : q.Coprime d := hq.coprime_iff_not_dvd.mpr
      (fun qd => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hdpos qd))
    have hdvdph : d ∣ p * ((q - 1) / 2) := by
      rw [hfactor] at hddvd
      exact (hcopq.symm).dvd_of_dvd_mul_left hddvd
    by_cases small : 2 * d ≤ q - 1
    · exact hdnot (mono_prefix p small (all_half_covered p d hdpos))
    · have hle_even : q ≤ 2 * d := by omega
      have hne_even : q ≠ 2 * d := by
        intro h; obtain ⟨r, hr⟩ := hqodd; omega
      have hbig : q < 2 * d := by omega
      by_cases pd : p ∣ d
      · rcases pd with ⟨e, rfl⟩
        have hepos : 0 < e := by
          by_contra h; have he0 : e = 0 := by omega
          subst e; simp at hdpos
        have heh : e ∣ (q - 1) / 2 := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvdph
        have hltpe : p * e < q := hlt
        by_cases he1 : e = 1
        · subst e
          have hmem := mono_prefix p (by omega : 2 ≤ q - 1) (p_mem_two p hp)
          exact hdnot (by simpa using hmem)
        · have he2 : 2 ≤ e := by omega
          have h2p : 2 * p < q := by
            have := Nat.mul_le_mul_left p he2
            omega
          rcases Nat.even_or_odd e with heven | heodd
          · by_cases hee2 : e = 2
            · subst e
              exact hdnot (h1 p q hP1 hp hp2 hq hq2 hqp h2p heh hltpe)
            · by_cases hee4 : e = 4
              · subst e
                exact hdnot (h2 p q hP2 hp hp2 hq hq2 hqp h2p heh hltpe)
              · by_cases hee6 : e = 6
                · subst e
                  exact hdnot (h3 p q hP3 hp hp2 hq hq2 hqp h2p heh hltpe)
                · have he8 : 8 ≤ e := by
                    rcases heven with ⟨t, ht⟩
                    omega
                  exact hdnot (h4 p q e hP4 hp hp2 hq hq2 hqp h2p heh hltpe heven he8)
          · have he3 : 3 ≤ e := by
              obtain ⟨t, ht⟩ := heodd
              omega
            have hoddprod : Odd (p * e) := Odd.mul hpodd heodd
            have hmem := odd_mem_add_one p (p * e) hpodd hoddprod
            obtain ⟨a, ha⟩ := hoddprod
            obtain ⟨b, hb⟩ := hqodd
            have hidx : p * e + 1 ≤ q - 1 := by omega
            exact hdnot (mono_prefix p hidx hmem)
      · have hcopp : p.Coprime d := hp.coprime_iff_not_dvd.mpr pd
        have hdvdh : d ∣ (q - 1) / 2 :=
          (hcopp.symm).dvd_of_dvd_mul_left hdvdph
        have hdle : d ≤ (q - 1) / 2 := Nat.le_of_dvd (by omega : 0 < (q - 1) / 2) hdvdh
        have h2d : 2 * d ≤ q - 1 := by omega
        exact hdnot (mono_prefix p h2d (all_half_covered p d hdpos))
  have hsInf : sInf S = q :=
    le_antisymm (Nat.sInf_le hq_mem) (le_csInf ⟨q, hq_mem⟩ hmin)
  change sInf S = q
  exact hsInf

end OMA.R_oeis_a309387_R2
