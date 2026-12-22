/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Sudharsan Rajendiran (@SudharsanAnimations, upstream commit co-credits Claude Opus 5.5), statement commit 12007e0328dfd76c570b756b780c1a9a783929f0, based on OEIS A361929.
Proof adapted from @MBMMurad (upstream PR credits GPT-6.2 Extra High and Claude Opus 5.5), lefttosolve2/open-math-agents PR #104933.
Source: https://github.com/MBMMurad/open-math-agents/blob/4764fda6f3fce758a1e6060dbbeeb775656ecab4/proofs/oeis-a361929.lean
Source commit: 4764fda6f3fce758a1e6060dbbeeb775656ecab4
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_oeis_a361929

open OMA.S_oeis_a361929

theorem OMA.solution : type_of% @OMA.S_oeis_a361929.main := by
  classical
  -- Convert the reversed lists to the positive-indexed recurrence.
  have hhead : ∀ k : ℕ, (terms k).headD 0 = a (k + 1) := by
    intro k
    simp [a]
  have hget : ∀ k i : ℕ, i ≤ k → (terms k).getD i 0 = a (k + 1 - i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have h : i = 0 := by omega
      subst i
      simp [terms, a]
    | succ k ih =>
      intro i hi
      cases i with
      | zero =>
        change (terms (k + 1)).headD 0 = a (k + 1 + 1 - 0)
        simpa only [Nat.sub_zero] using hhead (k + 1)
      | succ i =>
        rw [terms]
        change (terms k).getD i 0 = a (k + 1 + 1 - (i + 1))
        rw [ih i (by omega)]; congr 1; omega
  let C (n : ℕ) : Set ℕ := {m | 1 < m ∧ ∀ i : ℕ,
    i < Nat.gcd n (a n) → Nat.Coprime m (a (n - i))}
  have hrec : ∀ n : ℕ, 1 ≤ n → a (n + 1) = sInf (C n) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    have hh : k + 1 + 1 - 1 = k + 1 := by omega
    have hs : a (k + 1 + 1) = next k (terms k) := by
      rw [a, if_neg (by omega : k + 1 + 1 ≠ 0), hh, terms]; rfl
    rw [hs, next, hhead]
    apply congrArg sInf
    ext m
    change (1 < m ∧ ∀ i : ℕ, i < Nat.gcd (k + 1) (a (k + 1)) →
      Nat.Coprime m ((terms k).getD i 0)) ↔
      (1 < m ∧ ∀ i : ℕ, i < Nat.gcd (k + 1) (a (k + 1)) →
        Nat.Coprime m (a (k + 1 - i)))
    have hg := Nat.gcd_le_left (a (k + 1)) (by omega : 0 < k + 1)
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro i hi
      rw [← hget k i (by omega)]
      exact h.2 i hi
    · intro h
      refine ⟨h.1, ?_⟩
      intro i hi
      rw [hget k i (by omega)]
      exact h.2 i hi
  -- The greedy choice is always a prime.
  have hnonempty : ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → (a j).Prime) → (C n).Nonempty := by
    intro n hn hpast
    let B := (Finset.range (n + 1)).sup a
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨p, hp.one_lt, ?_⟩
    intro i hi
    have hg := Nat.gcd_le_left (a n) (by omega : 0 < n)
    have hpi := hpast (n - i) (by omega) (by omega)
    have hB : a (n - i) ≤ B := by
      exact Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : n - i < n + 1))
    exact (Nat.coprime_primes hp hpi).2 (by omega)
  have hprime : ∀ n : ℕ, 1 ≤ n → (a n).Prime := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst n
        simpa [a, terms] using Nat.prime_two
      · let k := n - 1
        have hk : 1 ≤ k := by dsimp [k]; omega
        have hkn : k + 1 = n := by dsimp [k]; omega
        have hne := hnonempty k hk (fun j hj hjk => ih j (by omega) hj)
        have hr : a n = sInf (C k) := by rw [← hkn]; exact hrec k hk
        have hm : a n ∈ C k := by rw [hr]; exact Nat.sInf_mem hne
        have hm' : 1 < a n ∧ ∀ i : ℕ, i < Nat.gcd k (a k) →
            Nat.Coprime (a n) (a (k - i)) := hm
        have hp : (a n).minFac.Prime := Nat.minFac_prime (by have := hm'.1; omega)
        have hfac : (a n).minFac ∈ C k := by
          refine ⟨hp.one_lt, ?_⟩
          intro i hi
          exact Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd (a n)) (hm'.2 i hi)
        have hle : a n ≤ (a n).minFac := by
          have h := Nat.sInf_le hfac
          rw [← hr] at h
          exact h
        have hle' : (a n).minFac ≤ a n := Nat.minFac_le (by have := hm'.1; omega)
        have he : (a n).minFac = a n := by omega
        rwa [he] at hp
  have hspec : ∀ n : ℕ, 1 ≤ n → 1 < a (n + 1) ∧
      ∀ i : ℕ, i < Nat.gcd n (a n) → Nat.Coprime (a (n + 1)) (a (n - i)) := by
    intro n hn
    have hm : a (n + 1) ∈ C n := by
      rw [hrec n hn]
      exact Nat.sInf_mem (hnonempty n hn (fun j hj _ => hprime j hj))
    exact hm
  have hmin : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ∈ C n → a (n + 1) ≤ m := by
    intro n hn m hm
    rw [hrec n hn]
    exact Nat.sInf_le hm
  have hseen : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p < a (n + 1) →
      ∃ i : ℕ, i < Nat.gcd n (a n) ∧ a (n - i) = p := by
    intro n hn p hp hlt
    by_contra h
    have hc : p ∈ C n := by
      refine ⟨hp.one_lt, ?_⟩
      intro i hi
      have hg := Nat.gcd_le_left (a n) (by omega : 0 < n)
      apply (Nat.coprime_primes hp (hprime (n - i) (by omega))).2
      intro he
      exact h ⟨i, hi, he.symm⟩
    have := hmin n hn p hc
    omega
  have hdiff : ∀ n : ℕ, 1 ≤ n → a (n + 1) ≠ a n := by
    intro n hn he
    have hg : 0 < Nat.gcd n (a n) := Nat.gcd_pos_iff.mpr (Or.inl (by omega))
    have hc := (hspec n hn).2 0 hg
    rw [Nat.sub_zero, he] at hc
    exact (Nat.coprime_primes (hprime n hn) (hprime n hn)).1 hc rfl
  -- A missing prime gives a bound on the entire sequence.
  intro p hp
  by_contra hmiss
  have hbound0 : ∀ n : ℕ, 1 ≤ n → a n ≤ p := by
    intro n hn
    by_cases h1 : n = 1
    · subst n
      simpa [a, terms] using hp.two_le
    · let k := n - 1
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkn : k + 1 = n := by dsimp [k]; omega
      have hc : p ∈ C k := by
        refine ⟨hp.one_lt, ?_⟩
        intro i hi
        have hg := Nat.gcd_le_left (a k) (by omega : 0 < k)
        apply (Nat.coprime_primes hp (hprime (k - i) (by omega))).2
        intro he
        exact hmiss ⟨k - i, by omega, he.symm⟩
      rw [← hkn]
      exact hmin k hk p hc
  -- Choose the least eventual upper bound, which occurs arbitrarily late.
  let E (q : ℕ) : Prop := ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → a n ≤ q
  have hE : ∃ q, E q := ⟨p, 1, by omega, hbound0⟩
  let q := Nat.find hE
  have hEq : E q := Nat.find_spec hE
  obtain ⟨N, hN, hbound⟩ := hEq
  have hq2 : 2 ≤ q := le_trans (hprime N hN).two_le (hbound N le_rfl)
  have hhit : ∀ T : ℕ, ∃ n : ℕ, T ≤ n ∧ a n = q := by
    intro T
    by_contra h
    have hsm : E (q - 1) := by
      refine ⟨max T N, by omega, ?_⟩
      intro n hn
      have htn : T ≤ n := le_trans (le_max_left T N) hn
      have hnn : N ≤ n := le_trans (le_max_right T N) hn
      have hne : a n ≠ q := fun he => h ⟨n, htn, he⟩
      have := hbound n hnn
      omega
    have hh : q ≤ q - 1 := Nat.find_min' hE hsm
    omega
  have hq : q.Prime := by
    obtain ⟨n, hn, he⟩ := hhit N
    rw [← he]
    exact hprime n (by omega)
  -- A visit to q cannot occur at an index divisible by q in the tail.
  have hinactive : ∀ n : ℕ, N + 1 ≤ n → a n = q → ¬ q ∣ n := by
    intro n hn he hd
    let k := n - 1
    have hk : N ≤ k := by dsimp [k]; omega
    have hk1 : 1 ≤ k := by omega
    have hkn : k + 1 = n := by dsimp [k]; omega
    have hlt : a k < q := by
      have hb := hbound k hk
      have hne := hdiff k hk1
      rw [hkn, he] at hne
      omega
    have hg : Nat.gcd k (a k) ≤ a k := Nat.gcd_le_right k (hprime k hk1).pos
    have hg' : Nat.gcd n (a n) = q := by
      rw [he]
      exact Nat.gcd_eq_right hd
    have hall : ∀ r : ℕ, r.Prime → r ≤ q →
        ∃ i : ℕ, i < q ∧ a (n - i) = r := by
      intro r hr hrq
      by_cases hrq' : r = q
      · exact ⟨0, hq.pos, by simpa [hrq'] using he⟩
      · have hlt' : r < a (k + 1) := by rw [hkn, he]; omega
        obtain ⟨i, hi, hei⟩ := hseen k hk1 r hr hlt'
        refine ⟨i + 1, by omega, ?_⟩
        have hs : n - (i + 1) = k - i := by omega
        rw [hs]
        exact hei
    have hpr := hprime (n + 1) (by omega)
    obtain ⟨i, hi, hei⟩ := hall (a (n + 1)) hpr (hbound (n + 1) (by omega))
    have hc := (hspec n (by omega)).2 i (by rwa [hg'])
    rw [hei] at hc
    exact (Nat.coprime_primes hpr hpr).1 hc rfl
  -- Sample one value after multiples of the factorial of q-1.
  let P := (q - 1).factorial
  have hP : 0 < P := Nat.factorial_pos _
  have hstart : ∀ i : ℕ, N + 1 ≤ (N + 1 + i) * P := by
    intro i
    have h := Nat.mul_le_mul_left (N + 1 + i) (show 1 ≤ P by omega)
    simp only [Nat.mul_one] at h
    omega
  let f : Fin q → Fin (q - 1) := fun i =>
    ⟨a ((N + 1 + i.val) * P + 1) - 2, by
      have h := hbound ((N + 1 + i.val) * P + 1) (by have := hstart i.val; omega)
      omega⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hc
    omega
  have hpair : ∃ i j : Fin q, i.val < j.val ∧ f i = f j := by
    by_contra h
    apply hnotinj
    intro i j heq
    by_contra hne
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hij : i.val < j.val
    · exact h ⟨i, j, hij, heq⟩
    · exact h ⟨j, i, by omega, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hpair
  let U := (N + 1 + i.val) * P
  let V := (N + 1 + j.val) * P
  let D := (j.val - i.val) * P
  have hU : N + 1 ≤ U := hstart i.val
  have hV : N + 1 ≤ V := hstart j.val
  have hD : 0 < D := Nat.mul_pos (by omega) hP
  have hUV : U + D = V := by
    dsimp [U, D, V]
    rw [← Nat.add_mul]; congr 1; omega
  have hbase : a (U + 1) = a (V + 1) := by
    have hv := congrArg Fin.val heq
    change a (U + 1) - 2 = a (V + 1) - 2 at hv
    have hu2 := (hprime (U + 1) (by omega)).two_le
    have hv2 := (hprime (V + 1) (by omega)).two_le
    omega
  -- Equal first values imply equal entire suffixes. Any active smaller prime
  -- divides the factorial, hence its window cannot cross the block start.
  have hperiod : ∀ t : ℕ, a (U + t + 1) = a (V + t + 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => simpa only [Nat.add_zero] using hbase
      | succ k =>
        have hprev := ih k (by omega)
        let r := a (U + k + 1)
        have hr : r.Prime := hprime (U + k + 1) (by omega)
        have hru : a (U + k + 1) = r := rfl
        have hrv : a (V + k + 1) = r := hprev.symm
        have hrq : r ≤ q := hbound (U + k + 1) (by omega)
        have hg : Nat.gcd (U + k + 1) r = Nat.gcd (V + k + 1) r ∧
            Nat.gcd (U + k + 1) r ≤ k + 1 := by
          by_cases hrq' : r = q
          · have hnu : ¬ r ∣ U + k + 1 := by
              rw [hrq']
              exact hinactive _ (by omega) (hru.trans hrq')
            have hnv : ¬ r ∣ V + k + 1 := by
              rw [hrq']
              exact hinactive _ (by omega) (hrv.trans hrq')
            have hgu : Nat.gcd (U + k + 1) r = 1 := by
              rw [Nat.gcd_comm]
              exact (hr.coprime_iff_not_dvd.mpr hnu).gcd_eq_one
            have hgv : Nat.gcd (V + k + 1) r = 1 := by
              rw [Nat.gcd_comm]
              exact (hr.coprime_iff_not_dvd.mpr hnv).gcd_eq_one
            rw [hgu, hgv]
            exact ⟨rfl, by omega⟩
          · have hrP : r ∣ P := Nat.dvd_factorial hr.pos (by omega)
            have hrU : r ∣ U := dvd_trans hrP (by dsimp [U]; exact dvd_mul_left P _)
            have hrV : r ∣ V := dvd_trans hrP (by dsimp [V]; exact dvd_mul_left P _)
            have hmu : Nat.ModEq r (k + 1) (U + k + 1) := by
              apply (Nat.modEq_iff_dvd' (by omega : k + 1 ≤ U + k + 1)).2
              rwa [show U + k + 1 - (k + 1) = U by omega]
            have hmv : Nat.ModEq r (k + 1) (V + k + 1) := by
              apply (Nat.modEq_iff_dvd' (by omega : k + 1 ≤ V + k + 1)).2
              rwa [show V + k + 1 - (k + 1) = V by omega]
            refine ⟨hmu.gcd_eq.symm.trans hmv.gcd_eq, ?_⟩
            rw [← hmu.gcd_eq]
            exact Nat.gcd_le_left r (by omega)
        have hw : ∀ d : ℕ, d < Nat.gcd (V + k + 1) r →
            a (U + k + 1 - d) = a (V + k + 1 - d) := by
          intro d hd
          have hle : d ≤ k := by have := hg.1; have := hg.2; omega
          rw [show U + k + 1 - d = U + (k - d) + 1 by omega,
              show V + k + 1 - d = V + (k - d) + 1 by omega]
          exact ih (k - d) (by omega)
        have hC : C (U + k + 1) = C (V + k + 1) := by
          ext m
          change (1 < m ∧ ∀ d : ℕ, d < Nat.gcd (U + k + 1) (a (U + k + 1)) →
            Nat.Coprime m (a (U + k + 1 - d))) ↔
            (1 < m ∧ ∀ d : ℕ, d < Nat.gcd (V + k + 1) (a (V + k + 1)) →
            Nat.Coprime m (a (V + k + 1 - d)))
          rw [hru, hrv, hg.1]
          constructor
          · intro hm
            refine ⟨hm.1, ?_⟩
            intro d hd
            rw [← hw d hd]
            exact hm.2 d hd
          · intro hm
            refine ⟨hm.1, ?_⟩
            intro d hd
            rw [hw d hd]
            exact hm.2 d hd
        have hl := hrec (U + k + 1) (by omega)
        have hh := hrec (V + k + 1) (by omega)
        rw [hC] at hl
        have he' := hl.trans hh.symm
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using he'
  have hshift : ∀ n : ℕ, U + 1 ≤ n → a (n + D) = a n := by
    intro n hn
    have h := hperiod (n - U - 1)
    rw [show U + (n - U - 1) + 1 = n by omega,
        show V + (n - U - 1) + 1 = n + D by omega] at h
    exact h.symm
  -- The period is coprime to q: both factors have no prime divisor q.
  have hcop : q.Coprime D := by
    have hc1 : q.Coprime (j.val - i.val) :=
      Nat.coprime_of_lt_prime (by omega) (by have := j.isLt; omega) hq
    have hc2 : q.Coprime P := hq.coprime_factorial_of_lt (by omega)
    exact hc1.mul_right hc2
  obtain ⟨n, hn, hen⟩ := hhit (U + 1)
  have hiter : ∀ t : ℕ, a (n + D * t) = q := by
    intro t
    induction t with
    | zero => simpa using hen
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hshift (n + D * t) (by omega)]
      exact ih
  -- CRT puts some visit in this arithmetic progression at a multiple of q.
  let c := Nat.chineseRemainder hcop 0 n
  let z := c.val + n * (q * D)
  have hzge : n ≤ z := by
    have hpos := Nat.mul_pos hq.pos hD
    have hm := Nat.mul_le_mul_left n (show 1 ≤ q * D by omega)
    simp only [Nat.mul_one] at hm
    dsimp [z]
    omega
  have hmq : Nat.ModEq q (n * (q * D)) 0 := by simp [Nat.ModEq, Nat.mul_mod]
  have hmD : Nat.ModEq D (n * (q * D)) 0 := by simp [Nat.ModEq, Nat.mul_mod]
  have hzq : Nat.ModEq q z 0 := by
    simpa only [z, Nat.add_zero] using c.property.1.add hmq
  have hzD : Nat.ModEq D n z := by
    have h := c.property.2.add hmD
    simpa only [z, Nat.add_zero] using h.symm
  have hdvd : q ∣ z := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using hzq
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hzge).1 hzD
  have haz : a z = q := by rw [ht]; exact hiter t
  exact hinactive z (by omega) haz hdvd
