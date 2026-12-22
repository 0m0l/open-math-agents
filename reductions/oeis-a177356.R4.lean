import OMAStatements.S_oeis_a177356

/-!
# Reduction R4 of A177356: coprime offsets are never minimal counterexamples

State `(n, z)` with `z < n` stands for `rumorSeq b n z`; its successor is `(n + 1, b * z % (n + 1))`.
By strong induction on the offset `n` (for a fixed base `b`) it suffices to show that every
state at offset `n` terminates once every state at a smaller offset does.

New here, for every base `b ≥ 2` (`coprime_offset`): if `gcd(b, n) = 1` and `b < n`, every state at
offset `n` terminates once all states at offset `n - 1` do.  Every `z ≠ n - b` has a predecessor at
offset `n - 1`, and the orphan `n - b` is the successor of the extended start `(n - 1, n - 1)`.
Let `f` be the first `m > n` with `g = gcd(b, f) > 1`, `q = f / g`, `p = minFac b`, so `f ≤ n + p - 1`
and `g ≥ p`.  Every step into the moduli `n, ..., f - 1` is a bijection on the extended range, so
every value `≤ f - 1` at offset `f - 1` descends from a start `y ≤ n - 1` at offset `n - 1` or from
one of the `f - n` top states `(m, m)` (`cover`).  The residue class mod `q` of the orphan's value
has `g` elements below `f`.  If none of them came from a `y < n - 1`, then `g - 1 ≤ f - n ≤ p - 1 ≤ g - 1`,
so every top descendant lies in that class.  The tops `f - 1` and `f - 2` then force `q ∣ b`, so
`f = p ^ 2` and `b = p` is prime, and the top `f - 3` lands in another class for `p ≥ 5`.  For `p = 2`
only `(b, n) = (2, 3)` survives; it and `(3, 7)` are checked directly.  So the orphan merges at
offset `f` with the trajectory of a start `y < n - 1` (`coprime_merge`).

Also used (idea of @maximredmond, re-proved here): if `1 < gcd(b, n) < gcd(b, n + 1)`, the Chinese
remainder theorem gives a covered start that every state at offset `n` merges with at `n + 1`
(`gcd_increase`).

What is left are the offsets that share a factor with `b`, with no gcd increase, starting from a
state with no predecessor.  Both hypotheses keep the induction hypothesis (all states at smaller
offsets terminate):
* `H1`: base 2, even offset, odd start.
* `H2`: base `b ≥ 3`, `1 < gcd(b, n)`, `gcd(b, n + 1) ≤ gcd(b, n)`, a start with no predecessor.
For a prime base `p`, `H2` is exactly the offsets divisible by `p`.
-/

namespace OMA.R_oeis_a177356_R4

open OMA.S_oeis_a177356



theorem rs_succ (b n z k : ℕ) :
    rumorSeq b n z (k + 1) = (b * rumorSeq b n z k) % (k + 1 + n) := rfl

theorem rs_zero (b n z : ℕ) : rumorSeq b n z 0 = z := rfl

theorem restart (b n z j k : ℕ) :
    rumorSeq b (n + j) (rumorSeq b n z j) k = rumorSeq b n z (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (b * rumorSeq b (n + j) (rumorSeq b n z j) k) % (k + 1 + (n + j)) =
        (b * rumorSeq b n z (j + k)) % (j + k + 1 + n)
      rw [ih, show k + 1 + (n + j) = j + k + 1 + n by omega]

theorem zero_stays (b n k : ℕ) : rumorSeq b n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rumorSeq, ih]

theorem tail_hits {b n z : ℕ} (j : ℕ) (h : ∃ m : ℕ, rumorSeq b n z m = 0) :
    ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [restart, Nat.add_comm j m, ← restart, hm, zero_stays]

theorem hit_of_merge {b n z y j : ℕ}
    (h : rumorSeq b n z j = rumorSeq b n y j) (hy : ∃ m : ℕ, rumorSeq b n y m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := tail_hits j hy
  rw [← h, restart] at hk
  exact ⟨j + k, hk⟩

/-- `b * (n - 1) mod n = n - b`. -/
theorem mul_pred_mod {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) : (b * (n - 1)) % n = n - b := by
  have hm : b * (n - 1) = (n - b) + n * (b - 1) := by
    have h1 : b * (n - 1) + b = b * n := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h2 : n * (b - 1) + n = b * n := by
      rw [Nat.mul_comm b n, ← Nat.mul_succ]; congr 1; omega
    omega
  rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Multiplication by a unit modulo `M` is onto. -/
theorem mul_surj {b M v : ℕ} (hcop : Nat.Coprime b M) (hv : v < M) :
    ∃ u < M, b * u % M = v := by
  obtain ⟨u, hu, hbu⟩ := Nat.exists_mul_mod_eq_of_coprime v hcop (by omega)
  exact ⟨u, hu, hbu.trans (Nat.mod_eq_of_lt hv)⟩

/-- Covering: across moduli coprime to `b`, every value at offset `N + j` (extended range
`[0, N + j]`) descends from a start `y ≤ N` at offset `N`, or from a top state `(m, m)`. -/
theorem cover (b N : ℕ) : ∀ j : ℕ, (∀ i, 1 ≤ i → i ≤ j → Nat.Coprime b (N + i)) →
    ∀ v ≤ N + j, (∃ y ≤ N, rumorSeq b N y j = v) ∨
      (∃ m, N < m ∧ m ≤ N + j ∧ rumorSeq b m m (N + j - m) = v) := by
  intro j
  induction j with
  | zero =>
      intro _ v hv
      exact Or.inl ⟨v, by omega, rfl⟩
  | succ j ih =>
      intro hcop v hv
      by_cases hvt : v = N + (j + 1)
      · refine Or.inr ⟨N + (j + 1), by omega, le_refl _, ?_⟩
        rw [Nat.sub_self, rs_zero, hvt]
      obtain ⟨u, hu, hbu⟩ := mul_surj (hcop (j + 1) (by omega) le_rfl) (show v < N + (j + 1) by omega)
      rcases ih (fun i hi hij => hcop i hi (by omega)) u (by omega) with
        ⟨y, hy, hyu⟩ | ⟨m, hm1, hm2, hmu⟩
      · refine Or.inl ⟨y, hy, ?_⟩
        rw [rs_succ, hyu, show j + 1 + N = N + (j + 1) by omega]
        exact hbu
      · refine Or.inr ⟨m, hm1, by omega, ?_⟩
        rw [show N + (j + 1) - m = (N + j - m) + 1 by omega, rs_succ, hmu,
          show N + j - m + 1 + m = N + (j + 1) by omega]
        exact hbu

theorem arith_top3 (b : ℕ) (hb : 4 ≤ b) : (b * (b * b - 2 - b)) % (b * b - 1) = b * b - b - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  have e1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
  rw [e1, show k * k + 8 * k + 16 - 2 - (k + 4) = k * k + 7 * k + 10 by omega,
    show k * k + 8 * k + 16 - 1 = k * k + 8 * k + 15 by omega,
    show k * k + 8 * k + 16 - (k + 4) - 2 = k * k + 7 * k + 10 by omega,
    show (k + 4) * (k * k + 7 * k + 10) = (k * k + 7 * k + 10) + (k * k + 8 * k + 15) * (k + 2) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem arith_mod_a (b : ℕ) (hb : 4 ≤ b) : (b * b - 1) % b = b - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  have e1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
  have e2 : (k + 4) * (k + 3) = k * k + 7 * k + 12 := by ring
  rw [e1, show k * k + 8 * k + 16 - 1 = (k + 3) + (k + 4) * (k + 3) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega
  
theorem arith_mod_b (b : ℕ) (hb : 4 ≤ b) : (b * b - b - 2) % b = b - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  have e1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by ring
  have e2 : (k + 4) * (k + 2) = k * k + 6 * k + 8 := by ring
  rw [e1, show k * k + 8 * k + 16 - (k + 4) - 2 = (k + 2) + (k + 4) * (k + 2) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- At an offset `n` coprime to `b`, the orphan `n - b` (the successor of the extended start
`(n - 1, n - 1)`) merges with the trajectory of a start `y < n - 1` at offset `n - 1`. -/
theorem coprime_merge (b n : ℕ) (hb : 2 ≤ b) (hbn : b < n) (hcop : Nat.Coprime b n)
    (hex : ¬ (b = 2 ∧ n = 3)) (hex' : ¬ (b = 3 ∧ n = 7)) :
    ∃ y < n - 1, ∃ L, rumorSeq b (n - 1) y L = rumorSeq b (n - 1) (n - 1) L := by
  classical
  have hexf : ∃ m, n < m ∧ 1 < Nat.gcd b m :=
    ⟨b * n, by nlinarith, by rw [Nat.gcd_eq_left (Dvd.intro n rfl)]; omega⟩
  obtain ⟨hnf, hgf⟩ := Nat.find_spec hexf
  set f := Nat.find hexf with hfdef
  have hmin : ∀ m, n < m → m < f → Nat.Coprime b m := by
    intro m h1 h2
    have h := Nat.find_min hexf h2
    have hpos : 0 < Nat.gcd b m := Nat.gcd_pos_of_pos_left _ (by omega)
    unfold Nat.Coprime
    by_contra hne
    exact h ⟨h1, by omega⟩
  set p := Nat.minFac b with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpb : p ∣ b := Nat.minFac_dvd b
  have hp2 : 2 ≤ p := hp.two_le
  have hpn : n % p ≠ 0 := by
    intro h
    have h1 : p ∣ Nat.gcd b n := Nat.dvd_gcd hpb (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hfle : f ≤ n + p - 1 := by
    have hdm := Nat.div_add_mod n p
    have hlt := Nat.mod_lt n (show 0 < p by omega)
    have hm0 : n + (p - n % p) = p * (n / p + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hg : 1 < Nat.gcd b (n + (p - n % p)) := by
      have h1 : p ∣ Nat.gcd b (n + (p - n % p)) := Nat.dvd_gcd hpb ⟨n / p + 1, hm0⟩
      have hpos : 0 < Nat.gcd b (n + (p - n % p)) := Nat.gcd_pos_of_pos_left _ (by omega)
      have := Nat.le_of_dvd hpos h1
      omega
    have := Nat.find_min' hexf ⟨show n < n + (p - n % p) by omega, hg⟩
    omega
  set g := Nat.gcd b f with hgdef
  have hpg : p ≤ g := Nat.minFac_le_of_dvd hgf (Nat.gcd_dvd_left b f)
  have hgb : g ∣ b := Nat.gcd_dvd_left b f
  set q := f / g with hqdef
  have hfq : f = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b f)).symm
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hfq; omega
    · exact h
  set N := n - 1 with hN
  have hcov := cover b N (f - 1 - N) (by
    intro i hi hij
    by_cases hin : N + i = n
    · rw [hin]; exact hcop
    · exact hmin _ (by omega) (by omega))
  rw [show N + (f - 1 - N) = f - 1 by omega] at hcov
  have key : ∃ y < N, rumorSeq b N y (f - 1 - N) % q = rumorSeq b N N (f - 1 - N) % q := by
    by_contra hcon
    push Not at hcon
    set c := rumorSeq b N N (f - 1 - N) % q with hc
    have hcq : c < q := Nat.mod_lt _ hq
    set T := Finset.Ioc N (f - 1) with hT
    set S := T.filter (fun m => rumorSeq b m m (f - 1 - m) % q = c) with hS
    have hsub : (Finset.range g).image (fun k => c + k * q) ⊆
        insert (rumorSeq b N N (f - 1 - N)) (S.image (fun m => rumorSeq b m m (f - 1 - m))) := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨k, hkK, rfl⟩ := hv
      rw [Finset.mem_range] at hkK
      rw [Finset.mem_insert]
      by_cases hkne : c + k * q = rumorSeq b N N (f - 1 - N)
      · exact Or.inl hkne
      right
      have hvlt : c + k * q ≤ f - 1 := by
        have : (k + 1) * q ≤ g * q := Nat.mul_le_mul_right q (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hvmod : (c + k * q) % q = c := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcq]
      rcases hcov (c + k * q) hvlt with ⟨y, hy, hyv⟩ | ⟨m, hm1, hm2, hmv⟩
      · exfalso
        rcases Nat.lt_or_ge y N with hyN | hyN
        · apply hcon y hyN
          rw [hyv, hvmod]
        · have hyN' : y = N := by omega
          rw [hyN'] at hyv
          exact hkne hyv.symm
      · rw [Finset.mem_image]
        refine ⟨m, ?_, hmv⟩
        rw [hS, Finset.mem_filter, hT, Finset.mem_Ioc]
        exact ⟨⟨hm1, hm2⟩, by rw [hmv, hvmod]⟩
    have hcard : g - 1 ≤ S.card := by
      have e1 : ((Finset.range g).image (fun k => c + k * q)).card = g := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a a' h
        have : a * q = a' * q := by simp only at h; omega
        exact Nat.eq_of_mul_eq_mul_right hq this
      have e2 := Finset.card_le_card hsub
      have e3 := Finset.card_insert_le (rumorSeq b N N (f - 1 - N))
        (S.image (fun m => rumorSeq b m m (f - 1 - m)))
      have e4 : (S.image (fun m => rumorSeq b m m (f - 1 - m))).card ≤ S.card :=
        Finset.card_image_le
      omega
    have hTcard : T.card = f - 1 - N := Nat.card_Ioc N (f - 1)
    have hST : S.card ≤ T.card := Finset.card_filter_le _ _
    have hgp : g = p := by omega
    have hfn : f = n + p - 1 := by omega
    have hSeq : S = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hall : ∀ m, N < m → m ≤ f - 1 → rumorSeq b m m (f - 1 - m) % q = c := by
      intro m h1 h2
      have hmT : m ∈ T := by rw [hT]; exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
      rw [← hSeq, hS] at hmT
      exact (Finset.mem_filter.mp hmT).2
    have hc1 : (f - 1) % q = c := by
      have := hall (f - 1) (by omega) le_rfl
      rwa [Nat.sub_self, rs_zero] at this
    rcases Nat.lt_or_ge p 3 with hp3 | hp3
    · -- p = 2: only (b, n) = (2, 3) survives
      have hp2' : p = 2 := by omega
      have hΦN : rumorSeq b N N (f - 1 - N) = n - b := by
        rw [show f - 1 - N = 0 + 1 by omega, rs_succ, rs_zero, show 0 + 1 + N = n by omega]
        exact mul_pred_mod (by omega) (by omega)
      have hmod : n % q = (n - b) % q := by
        rw [hc, hΦN, show f - 1 = n by omega] at hc1
        exact hc1
      have hqb : q ∣ b := by
        have := Nat.sub_mod_eq_zero_of_mod_eq hmod
        rw [show n - (n - b) = b by omega] at this
        exact Nat.dvd_of_mod_eq_zero this
      have hqg : q ∣ g := Nat.dvd_gcd hqb ⟨g, by rw [hfq, Nat.mul_comm]⟩
      rw [hgp, hp2'] at hqg
      have hq2 : q ≤ 2 := Nat.le_of_dvd (by omega) hqg
      rw [hgp, hp2'] at hfq
      exact hex ⟨by omega, by omega⟩
    · -- p ≥ 3: the tops f - 1 and f - 2 force q ∣ b, hence f = p * p and b = p
      have hc2 : (f - 1 - b) % q = c := by
        have := hall (f - 2) (by omega) (by omega)
        rwa [show f - 1 - (f - 2) = 0 + 1 by omega, rs_succ, rs_zero,
          show 0 + 1 + (f - 2) = f - 1 by omega, show f - 2 = (f - 1) - 1 by omega,
          mul_pred_mod (by omega) (by omega)] at this
      have hqb : q ∣ b := by
        have := Nat.sub_mod_eq_zero_of_mod_eq (hc1.trans hc2.symm)
        rw [show f - 1 - (f - 1 - b) = b by omega] at this
        exact Nat.dvd_of_mod_eq_zero this
      have hqg : q ∣ g := Nat.dvd_gcd hqb ⟨g, by rw [hfq, Nat.mul_comm]⟩
      rw [hgp] at hqg
      rcases Nat.Prime.eq_one_or_self_of_dvd hp q hqg with hq1 | hqp
      · rw [hq1, hgp, Nat.mul_one] at hfq
        have := Nat.minFac_le (show 0 < b by omega)
        omega
      · rw [hqp, hgp] at hfq
        have hbprime : b.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (show 0 < b by omega) hnp
          rw [← hpdef, sq] at this
          omega
        have hbp : p = b := by rw [hpdef]; exact hbprime.minFac_eq
        rw [hbp] at hfq hfn hqp
        rcases Nat.lt_or_ge b 4 with hb4 | hb4
        · have hb3 : b = 3 := by omega
          rw [hb3] at hfq hfn
          exact hex' ⟨hb3, by omega⟩
        · have hc3 : (b * b - b - 2) % q = c := by
            have := hall (f - 3) (by omega) (by omega)
            rw [show f - 1 - (f - 3) = (0 + 1) + 1 by omega, rs_succ, rs_succ, rs_zero,
              show 0 + 1 + (f - 3) = f - 2 by omega, show 0 + 1 + 1 + (f - 3) = f - 1 by omega,
              show f - 3 = (f - 2) - 1 by omega, mul_pred_mod (by omega) (by omega), hfq,
              show b * b - 2 - b = b * b - 2 - b from rfl, arith_top3 b hb4] at this
            exact this
          rw [hfq, hqp, arith_mod_a b hb4] at hc1
          rw [hqp, arith_mod_b b hb4] at hc3
          omega
  obtain ⟨y, hy, hyq⟩ := key
  refine ⟨y, hy, f - N, ?_⟩
  rw [show f - N = (f - 1 - N) + 1 by omega, rs_succ, rs_succ,
    show f - 1 - N + 1 + N = f by omega]
  have h2 := Nat.ModEq.mul_left' b (show rumorSeq b N y (f - 1 - N) ≡ rumorSeq b N N (f - 1 - N) [MOD q] from hyq)
  have h3 : f ∣ b * q := by rw [hfq]; exact Nat.mul_dvd_mul_right hgb q
  exact Nat.ModEq.of_dvd h3 h2

/-- Coprime offsets are never minimal counterexamples. -/
theorem coprime_offset (b n : ℕ) (hb : 2 ≤ b) (hbn : b < n) (hcop : Nat.Coprime b n)
    (ih : ∀ k < n, ∀ x < k, ∃ m, rumorSeq b k x m = 0) :
    ∀ z < n, ∃ m, rumorSeq b n z m = 0 := by
  intro z hz
  by_cases hzo : z = n - b
  · by_cases hex : b = 2 ∧ n = 3
    · obtain ⟨rfl, rfl⟩ := hex
      subst hzo
      exact ⟨5, by decide⟩
    by_cases hex' : b = 3 ∧ n = 7
    · obtain ⟨rfl, rfl⟩ := hex'
      subst hzo
      exact ⟨23, by decide⟩
    obtain ⟨y, hy, L, hL⟩ := coprime_merge b n hb hbn hcop hex hex'
    have htop : ∃ m, rumorSeq b (n - 1) (n - 1) m = 0 :=
      hit_of_merge hL.symm (ih (n - 1) (by omega) y hy)
    obtain ⟨k, hk⟩ := tail_hits 1 htop
    have h1 : rumorSeq b (n - 1) (n - 1) 1 = n - b := by
      rw [rs_succ, rs_zero, show 0 + 1 + (n - 1) = n by omega]
      exact mul_pred_mod (by omega) (by omega)
    rw [h1, show n - 1 + 1 = n by omega, ← hzo] at hk
    exact ⟨k, hk⟩
  · obtain ⟨u, hu, hbu⟩ := mul_surj hcop hz
    have hu' : u < n - 1 := by
      by_contra h
      have hu1 : u = n - 1 := by omega
      rw [hu1, mul_pred_mod (by omega) (by omega)] at hbu
      exact hzo hbu.symm
    obtain ⟨k, hk⟩ := tail_hits 1 (ih (n - 1) (by omega) u hu')
    have h1 : rumorSeq b (n - 1) u 1 = z := by
      rw [rs_succ, rs_zero, show 0 + 1 + (n - 1) = n by omega]
      exact hbu
    rw [h1, show n - 1 + 1 = n by omega] at hk
    exact ⟨k, hk⟩


theorem hit_from_tail {b n z j : ℕ}
    (h : ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨j + k, (restart b n z j k).symm.trans hk⟩

theorem at_base_modulus {b n z : ℕ} (h : n < b) : ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - n ≠ 0 by omega)
  refine ⟨k + 1, ?_⟩
  rw [rs_succ, show k + 1 + n = b by omega, Nat.mul_mod_right]

theorem prior_start {b n z y : ℕ} (hn : 0 < n) (hy : y < n - 1) (heq : (b * y) % n = z)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := tail_hits 1 (ih (n - 1) (by omega) y hy)
  have h1 : rumorSeq b (n - 1) y 1 = z := by
    rw [rs_succ, rs_zero, show 0 + 1 + (n - 1) = n by omega]
    exact heq
  rw [h1, show n - 1 + 1 = n by omega] at hk
  exact ⟨k, hk⟩

/-- Every multiple of `gcd(b, n) > 1` below `n` has a predecessor at offset `n - 1`. -/
theorem covered_of_dvd {b n y : ℕ} (hd2 : 1 < Nat.gcd b n) (hy : y < n)
    (hd : Nat.gcd b n ∣ y) : ∃ w < n - 1, (b * w) % n = y := by
  set d := Nat.gcd b n with hdd
  have hdpos : 0 < d := by omega
  have hcop : Nat.Coprime (b / d) (n / d) := Nat.coprime_div_gcd_div_gcd hdpos
  have hbd : b = d * (b / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b n)).symm
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b n)).symm
  have hyd : y = d * (y / d) := (Nat.mul_div_cancel' hd).symm
  have hyn : y / d < n / d := by
    rcases Nat.lt_or_ge (y / d) (n / d) with h | h
    · exact h
    · have := Nat.mul_le_mul_left d h
      omega
  obtain ⟨u, hu, hbu⟩ := mul_surj hcop hyn
  have hn2 : n / d < n - 1 + 1 := by
    have h2 : 2 * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ hd2
    omega
  refine ⟨u, ?_, ?_⟩
  · have h2 : 2 * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ hd2
    have hpos : 0 < n / d := by omega
    omega
  · rw [hbd, hnd, Nat.mul_assoc, Nat.mul_mod_mul_left, hbu, ← hyd]

/-- Gcd increase (idea of @maximredmond): if `1 < gcd(b, n) < gcd(b, n + 1)`, every state at
offset `n` merges at offset `n + 1` with a covered state, found by the Chinese remainder theorem. -/
theorem gcd_increase {b n z : ℕ} (hd : 1 < Nat.gcd b n)
    (he : Nat.gcd b n < Nat.gcd b (n + 1))
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  set d := Nat.gcd b n with hdd
  set e := Nat.gcd b (n + 1) with hee
  set r := (n + 1) / e with hrr
  have her : n + 1 = e * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b (n + 1))).symm
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, Nat.mul_zero] at her; omega
    · exact h
  have hcop : Nat.Coprime d r := by
    have h1 : Nat.Coprime n (n + 1) := by
      have := (Nat.coprime_self_add_right (m := n) (n := 1)).mpr (Nat.coprime_one_right n)
      exact this
    exact Nat.Coprime.coprime_dvd_right ⟨e, by rw [her, Nat.mul_comm]⟩
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right b n) h1)
  let y := Nat.chineseRemainder hcop 0 z
  have hy0 : (y : ℕ) ≡ 0 [MOD d] := y.2.1
  have hyz : (y : ℕ) ≡ z [MOD r] := y.2.2
  have hylt : (y : ℕ) < d * r := Nat.chineseRemainder_lt_mul hcop 0 z (by omega) (by omega)
  have hdr : d * r < n + 1 := by
    rw [her]; exact Nat.mul_lt_mul_of_pos_right he hrpos
  have hyn : (y : ℕ) < n := by omega
  have hdy : d ∣ (y : ℕ) := Nat.dvd_of_mod_eq_zero hy0
  obtain ⟨w, hw, hbw⟩ := covered_of_dvd hd hyn hdy
  have hycov := prior_start (by omega) hw hbw ih
  refine hit_of_merge (j := 1) (y := (y : ℕ)) ?_ hycov
  rw [rs_succ, rs_succ, rs_zero, rs_zero, show 0 + 1 + n = n + 1 by omega]
  have h2 := Nat.ModEq.mul_left' b hyz.symm
  have h3 : n + 1 ∣ b * r := by rw [her]; exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left b (n + 1)) r
  exact Nat.ModEq.of_dvd h3 h2

/-- Binary leaf: even offset, odd start (the even starts have predecessors). -/
def H1 : Prop :=
  ∀ n z : ℕ, 2 ≤ n → n % 2 = 0 → z < n → z % 2 = 1 →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

/-- Higher bases: an offset sharing a factor with `b`, no gcd increase at the next step, and a
start with no predecessor. -/
def H2 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n → 1 < Nat.gcd b n → Nat.gcd b (n + 1) ≤ Nat.gcd b n → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) →
    ∃ m : ℕ, rumorSeq b n z m = 0

theorem normalized (h1 : H1) (h2 : H2) {b : ℕ} (hb : 2 ≤ b) :
    ∀ n z : ℕ, z < n → ∃ m : ℕ, rumorSeq b n z m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro z hz
      have ih' : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0 :=
        fun k hk x hx => ih k hk x hx
      by_cases hn : n < b
      · exact at_base_modulus hn
      by_cases hcop : Nat.Coprime b n
      · have hbn : b < n := by
          rcases Nat.lt_or_ge b n with h | h
          · exact h
          · have hbn : b = n := by omega
            rw [hbn, Nat.Coprime, Nat.gcd_self] at hcop
            omega
        exact coprime_offset b n hb hbn hcop ih' z hz
      have hd : 1 < Nat.gcd b n := by
        have hpos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_left _ (by omega)
        unfold Nat.Coprime at hcop
        omega
      by_cases hp : ∃ y < n - 1, (b * y) % n = z
      · obtain ⟨y, hy, heq⟩ := hp
        exact prior_start (by omega) hy heq ih'
      push Not at hp
      by_cases hinc : Nat.gcd b n < Nat.gcd b (n + 1)
      · exact gcd_increase hd hinc ih'
      by_cases hb2 : b = 2
      · subst hb2
        have hn2 : n % 2 = 0 := by
          have : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
          have hle := Nat.le_of_dvd (by omega) this
          have hg2 : Nat.gcd 2 n = 2 := by omega
          have := Nat.gcd_dvd_right 2 n
          rw [hg2] at this
          omega
        have hz2 : z % 2 = 1 := by
          by_contra hze
          exact hp (z / 2) (by omega) (by rw [show 2 * (z / 2) = z by omega, Nat.mod_eq_of_lt hz])
        exact h1 n z (by omega) hn2 hz hz2 ih'
      · exact h2 b n z (by omega) (by omega) hd (by omega) hz hp ih'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z hb hn
  apply hit_from_tail (j := 1)
  apply normalized h1 h2 (by omega)
  rw [rs_succ, rs_zero, show 0 + 1 + n = n + 1 by omega]
  exact Nat.mod_lt _ (by omega)

end OMA.R_oeis_a177356_R4
