import OMAReductions.R_oeis_a075343_R1

/-!
# Proof of oeis-a075343.R1.H2

Credit: @equitus

For every 0 < n <= 15000, n + 1 < a (n + 1) - a n.

Strategy:
1. Mod-210 prime-counting bound: at most 48/210 = 8/35 of integers exceed 7 and are prime,
   yielding 54 * a n <= 35 * n * (n + 1) + 3780 for all n >= 1. In particular,
   a 15000 <= 145843125 < 146000000 and for a n >= 65521 any s with s^2 <= a n satisfies
   (124 * s) / 100 <= n.
2. Direct computation of a 1 .. a 14 settles 1 <= n <= 13 and gives 127 < 133 = a 14 <= a n
   for all n >= 14.
3. A 534-step prime chain from 127 to 65521 (certified by a 54-prime GMP sieve up to 65535)
   with gaps <= sqrt(cur) covers 127 <= a n < 65521.
4. A 20-chunk, 19319-step base-2 single-factor Pocklington prime chain from 65521 to
   146010451 > 146000000 with gaps <= (124 * s') / 100 covers 65521 <= a n <= a 15000.
   Each prime in (a n, a n + n] precludes a (n + 1) = a n + n + 1 via advance.
-/

namespace OMA.A075343Finite

open OMA.S_oeis_a075343 OMA.R_oeis_a075343_R1 Finset

-- Part 1: 54-prime GMP sieve up to 65535

private def geoMask (p q : ℕ) : ℕ := ((1 <<< (q * p)) - 1) / ((1 <<< p) - 1)

private def P54 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251
]

private def sieveMask : ℕ :=
  P54.foldl (fun acc p => acc ||| (geoMask p ((65536 - 2 * p + p - 1) / p) <<< (2 * p))) 3

private def isPrime65k (sm q : ℕ) : Bool :=
  q < 65536 && !(sm.testBit q)

private lemma shiftLeft_one_eq (k : ℕ) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma sum_range_lt_pow (b : ℕ) (hb : 0 < b) (c : ℕ → ℕ) (hc : ∀ k, c k < b) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, c k * b ^ k < b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hcn : c n + 1 ≤ b := hc n
    nlinarith [pow_pos hb n]

private lemma geom_sum_mul_nat (a : ℕ) (ha : 1 ≤ a) :
    ∀ q : ℕ, (∑ j ∈ Finset.range q, a ^ j) * (a - 1) = a ^ q - 1 := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have h1 : 1 ≤ a ^ q := Nat.one_le_pow q a ha
    have h2 : a ^ q ≤ a ^ (q + 1) := Nat.pow_le_pow_right ha (Nat.le_succ q)
    omega

private lemma testBit_geoMask (p q k : ℕ) (hp : 0 < p) (hk : k < q) :
    (geoMask p q).testBit (k * p) = true := by
  have hgeo : geoMask p q = (2 ^ (q * p) - 1) / (2 ^ p - 1) := by
    simp [geoMask, shiftLeft_one_eq]
  have hsum : geoMask p q = ∑ j ∈ Finset.range q, (2 ^ p) ^ j := by
    rw [hgeo]
    have hpos : 0 < 2 ^ p - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hp.ne')
    apply Nat.div_eq_of_eq_mul_left hpos
    have hgeom := geom_sum_mul_nat (2 ^ p) (Nat.one_le_pow p 2 (by decide)) q
    have hpow : (2 ^ p) ^ q = 2 ^ (q * p) := by rw [← pow_mul, mul_comm]
    rw [hpow] at hgeom
    exact hgeom.symm
  have hsplit : ∑ j ∈ Finset.range q, (2 ^ p) ^ j =
      (∑ j ∈ Finset.range k, (2 ^ p) ^ j) + (2 ^ p) ^ k +
        (2 ^ p) ^ (k + 1) * (∑ j ∈ Finset.range (q - (k + 1)), (2 ^ p) ^ j) := by
    have hr1 : Finset.range q = Finset.range (k + 1) ∪ Finset.Ico (k + 1) q := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) q) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hr1, Finset.sum_union hd1, Finset.sum_range_succ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - (k + 1)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + (k + 1), ?_, by omega⟩
      simp only [Finset.mem_Ico]; omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      rw [← pow_add, Nat.add_sub_cancel' hj.1]
  have hlow : ∑ j ∈ Finset.range k, (2 ^ p) ^ j < 2 ^ (k * p) := by
    have hlt := sum_range_lt_pow (2 ^ p) (Nat.pow_pos (by decide)) (fun _ => 1)
      (fun _ => Nat.one_lt_two_pow hp.ne') k
    simpa [one_mul, ← pow_mul, mul_comm] using hlt
  have hpowk : (2 ^ p) ^ k = 2 ^ (k * p) := by rw [← pow_mul, mul_comm]
  have hpowk1 : (2 ^ p) ^ (k + 1) = 2 ^ (k * p) * 2 ^ p := by rw [pow_succ, hpowk]
  set R := ∑ j ∈ Finset.range (q - (k + 1)), (2 ^ p) ^ j
  have hrew : (∑ j ∈ Finset.range k, (2 ^ p) ^ j) + 2 ^ (k * p) + 2 ^ (k * p) * 2 ^ p * R =
      (∑ j ∈ Finset.range k, (2 ^ p) ^ j) + 2 ^ (k * p) * (1 + 2 ^ p * R) := by ring
  have heven : 2 ∣ 2 ^ p * R := dvd_mul_of_dvd_left (dvd_pow_self 2 hp.ne') R
  have hodd : (1 + 2 ^ p * R) % 2 = 1 := by
    obtain ⟨t, ht⟩ := heven
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hsum, hsplit, hpowk, hpowk1, hrew,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow, zero_add, hodd]
  rfl

private lemma testBit_foldl_or (f : ℕ → ℕ) (L : List ℕ) (init m : ℕ) :
    (L.foldl (fun acc p => acc ||| f p) init).testBit m =
      (init.testBit m || L.any (fun p => (f p).testBit m)) := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

private lemma prime_le_251_mem_P54 (p : ℕ) (hp : p.Prime) (hle : p ≤ 251) : p ∈ P54 := by
  have hsmall : ∀ q : Fin 252,
      (2 ≤ q.val ∧ ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => d >= q.val || q.val % d != 0) = true) →
        q.val ∈ P54 := by
    decide +kernel
  apply hsmall ⟨p, by omega⟩
  refine ⟨hp.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hge : d ≥ p
  · exact Or.inl hge
  · refine Or.inr fun hmod => ?_
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma isPrime65k_sound (q : ℕ) (h : isPrime65k sieveMask q = true) : q.Prime := by
  simp only [isPrime65k, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hlt, hbit⟩ := h
  unfold sieveMask at hbit
  rw [testBit_foldl_or] at hbit
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hbit
  obtain ⟨h3, hnone⟩ := hbit
  have hq2 : 2 ≤ q := by
    by_contra hlt2
    interval_cases q <;> exact Bool.noConfusion h3
  by_contra hnp
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ q := Nat.minFac_dvd q
  have hsq : p ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hp251 : p ≤ 251 := by
    have hp255 : p ≤ 255 := by nlinarith
    have hnot : p ≠ 252 ∧ p ≠ 253 ∧ p ≠ 254 ∧ p ≠ 255 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hp; norm_num at hp)
    omega
  have hmem : p ∈ P54 := prime_le_251_mem_P54 p hp hp251
  have hne : p ≠ q := fun heq => hnp (heq ▸ hp)
  have h2p : 2 * p ≤ q := by
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · omega
      · rw [Nat.zero_add, mul_one] at hm; exact absurd hm.symm hne
      · omega
    nlinarith
  have hdiff_dvd : p ∣ (q - 2 * p) := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨m - 2, by rw [Nat.mul_sub_left_distrib]; omega⟩
  set k := (q - 2 * p) / p
  have hq_eq : q = 2 * p + k * p := by
    have hk : k * p = q - 2 * p := Nat.div_mul_cancel hdiff_dvd
    omega
  have hk_lt : k < (65536 - 2 * p + p - 1) / p := by
    have hle : k + 1 ≤ (65536 - 2 * p + p - 1) / p := by
      rw [Nat.le_div_iff_mul_le hp.pos]
      have : (k + 1) * p = k * p + p := Nat.succ_mul k p
      omega
    omega
  have htb : (geoMask p ((65536 - 2 * p + p - 1) / p) <<< (2 * p)).testBit q = true := by
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : 2 * p ≤ q), Bool.true_and]
    have hsub : q - 2 * p = k * p := by omega
    rw [hsub]
    exact testBit_geoMask p _ k hp.pos hk_lt
  have hfalse := hnone p hmem
  rw [htb] at hfalse
  exact hfalse rfl

-- Part 2: Mod-210 upper bound on a(n)

private lemma prime_card_Ioo_bound (M : ℕ) :
    35 * ((Ioo 1 M).filter Nat.Prime).card ≤ 8 * M + 1820 := by
  let R48 := (Finset.range 210).filter (fun r => Nat.Coprime r 210)
  have hR48 : R48.card = 48 := by decide
  let q := M / 210 + 1
  let f : ℕ × ℕ → ℕ := fun tr => 210 * tr.1 + tr.2
  have hsub : (Ioo 1 M).filter Nat.Prime ⊆ ({2, 3, 5, 7} : Finset ℕ) ∪ ((Finset.range q ×ˢ R48).image f) := by
    intro p hp
    simp only [mem_filter, mem_Ioo] at hp
    obtain ⟨⟨_, hpM⟩, hpr⟩ := hp
    by_cases hle7 : p ≤ 7
    · apply mem_union_left
      have hp2 : 2 ≤ p := hpr.two_le
      interval_cases p
      · decide
      · decide
      · exact absurd hpr (by decide)
      · decide
      · exact absurd hpr (by decide)
      · decide
    · apply mem_union_right
      rw [mem_image]
      refine ⟨(p / 210, p % 210), ?_, ?_⟩
      · rw [mem_product, mem_range]
        refine ⟨?_, ?_⟩
        · have : p / 210 ≤ M / 210 := Nat.div_le_div_right hpM.le
          omega
        · rw [mem_filter, mem_range]
          refine ⟨Nat.mod_lt p (by decide), ?_⟩
          dsimp only
          have hcop : Nat.Coprime p 210 := by
            rw [hpr.coprime_iff_not_dvd]
            intro hdvd
            have hfac : 210 = 2 * 3 * 5 * 7 := by decide
            rw [hfac] at hdvd
            rcases hpr.dvd_mul.mp hdvd with h1 | h7
            · rcases hpr.dvd_mul.mp h1 with h2 | h5
              · rcases hpr.dvd_mul.mp h2 with h2' | h3
                · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2'; omega
                · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3; omega
              · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_five).mp h5; omega
            · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_seven).mp h7; omega
          rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 210 p, Nat.gcd_comm]
          exact hcop
      · dsimp [f]
        exact Nat.div_add_mod p 210
  have hcard : ((Ioo 1 M).filter Nat.Prime).card ≤ 4 + 48 * q := by
    calc ((Ioo 1 M).filter Nat.Prime).card
        ≤ (({2, 3, 5, 7} : Finset ℕ) ∪ ((Finset.range q ×ˢ R48).image f)).card := card_le_card hsub
      _ ≤ ({2, 3, 5, 7} : Finset ℕ).card + ((Finset.range q ×ˢ R48).image f).card := card_union_le _ _
      _ ≤ 4 + (Finset.range q ×ˢ R48).card := by
          have h4 : ({2, 3, 5, 7} : Finset ℕ).card ≤ 4 := by decide
          have him : ((Finset.range q ×ˢ R48).image f).card ≤ (Finset.range q ×ˢ R48).card :=
            card_image_le
          omega
      _ = 4 + 48 * q := by
          rw [card_product, card_range, hR48, mul_comm]
  have hdiv : 210 * (M / 210) ≤ M := Nat.mul_div_le M 210
  dsimp [q] at hcard
  omega

private lemma comp_card_bound :
    ∀ n : ℕ, 1 ≤ n →
      2 * ((Ioo 1 (a n)).filter (fun k => 1 < k ∧ ¬ k.Prime)).card ≤ n * (n + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp [a]
  | succ k hk ih =>
    have hadv := advance (n := k) (by omega)
    have hpos : 1 ≤ a k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact (growth j).1
    have hsub : (Ioo 1 (a (k + 1))).filter (fun m => 1 < m ∧ ¬ m.Prime) ⊆
        ((Ioo 1 (a k)).filter (fun m => 1 < m ∧ ¬ m.Prime)) ∪
          (({a k} : Finset ℕ) ∪ ((Ioo (a k) (a (k + 1))).filter (fun m => 1 < m ∧ ¬ m.Prime))) := by
      intro m hm
      simp only [mem_filter, mem_Ioo] at hm
      obtain ⟨⟨h1m, hma⟩, hmcomp⟩ := hm
      rcases lt_trichotomy m (a k) with hlt | heq | hgt
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1m, hlt⟩, hmcomp⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr heq))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hgt, hma⟩, hmcomp⟩))
    have hstep : ((Ioo 1 (a (k + 1))).filter (fun m => 1 < m ∧ ¬ m.Prime)).card ≤
        ((Ioo 1 (a k)).filter (fun m => 1 < m ∧ ¬ m.Prime)).card +
          (({a k} : Finset ℕ).card +
            ((Ioo (a k) (a (k + 1))).filter (fun m => 1 < m ∧ ¬ m.Prime)).card) :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_singleton, hadv.2.2] at hstep
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

private lemma a_bound_mod210 (n : ℕ) (hn : 1 ≤ n) :
    54 * a n ≤ 35 * (n * (n + 1)) + 3780 := by
  have hcomp := comp_card_bound n hn
  have hprime := prime_card_Ioo_bound (a n)
  have hsplit : (Ioo 1 (a n)).card ≤
      ((Ioo 1 (a n)).filter Nat.Prime).card +
        ((Ioo 1 (a n)).filter (fun k => 1 < k ∧ ¬ k.Prime)).card := by
    have hsub : Ioo 1 (a n) ⊆
        ((Ioo 1 (a n)).filter Nat.Prime) ∪
          ((Ioo 1 (a n)).filter (fun k => 1 < k ∧ ¬ k.Prime)) := by
      intro m hm
      have h1m : 1 < m := (mem_Ioo.mp hm).1
      by_cases hp : m.Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨hm, hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm, h1m, hp⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hcard_ioo : a n - 2 ≤ (Ioo 1 (a n)).card := by
    rw [Nat.card_Ioo]
    omega
  omega

-- Part 3: Modular powering & Pocklington's theorem

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
    if e = 0 then acc
    else if e % 2 = 0 then powModAux f ((b * b) % m) (e / 2) m acc
    else powModAux f ((b * b) % m) (e / 2) m ((acc * b) % m)

private lemma powModAux_eq : ∀ f b e m acc : ℕ, 0 < m → acc < m → e < 2 ^ f →
    powModAux f b e m acc = (acc * b ^ e) % m := by
  intro f
  induction f with
  | zero =>
    intro b e m acc _ hacc he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro b e m acc hm hacc he
    unfold powModAux
    split_ifs with h0 hev
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · have he2 : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
      rw [ih _ _ _ _ hm hacc he2]
      have hpow : b ^ e = (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul]
        congr 1
        omega
      rw [hpow, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    · have he2 : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
      rw [ih _ _ _ _ hm (Nat.mod_lt _ hm) he2]
      have hpow : b ^ e = b * (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul, ← pow_succ']
        congr 1
        omega
      rw [hpow, ← mul_assoc, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod,
          ← Nat.pow_mod, ← Nat.mul_mod]

private lemma pocklington_prime (q k : ℕ)
    (hq : q.Prime) (hq_lt : q < 65536) (hk_lt : k < 16384)
    (hp_gt2 : 2 < k * q + 1)
    (hsq : k * q + 1 < q * q)
    (hr_gt : 1 < powModAux 14 (2 % (k * q + 1)) k (k * q + 1) 1)
    (hgcd : Nat.gcd (powModAux 14 (2 % (k * q + 1)) k (k * q + 1) 1 - 1) (k * q + 1) = 1)
    (hpow : powModAux 16 (powModAux 14 (2 % (k * q + 1)) k (k * q + 1) 1) q (k * q + 1) 1 = 1) :
    (k * q + 1).Prime := by
  set p := k * q + 1
  set r := powModAux 14 (2 % p) k p 1
  have hp_pos : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have hr_eq : r = 2 ^ k % p := by
    have h1 := powModAux_eq 14 (2 % p) k p 1 hp_pos hp1 (by omega)
    rw [one_mul, ← Nat.pow_mod] at h1
    exact h1
  have hr_lt : r < p := by rw [hr_eq]; exact Nat.mod_lt _ hp_pos
  have h2kq : 2 ^ (k * q) % p = 1 := by
    have h1 := powModAux_eq 16 r q p 1 hp_pos hp1 (by omega)
    rw [one_mul] at h1
    rw [hpow] at h1
    rw [pow_mul, Nat.pow_mod, ← hr_eq]
    exact h1.symm
  by_contra hnp
  set d := p.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hd_lt_q : d < q := by nlinarith
  have : Fact d.Prime := ⟨hd⟩
  have h2kq_d : (2 : ZMod d) ^ (k * q) = 1 := by
    have hmod : 2 ^ (k * q) ≡ 1 [MOD p] := by
      show 2 ^ (k * q) % p = 1 % p
      rw [h2kq, Nat.mod_eq_of_lt hp1]
    have hmod_d : 2 ^ (k * q) ≡ 1 [MOD d] := hmod.of_dvd hd_dvd
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ d).mpr hmod_d
    simpa [Nat.cast_pow] using hcast
  have hord_dvd : orderOf (2 : ZMod d) ∣ k * q := orderOf_dvd_of_pow_eq_one h2kq_d
  have hord_ndvd_k : ¬ orderOf (2 : ZMod d) ∣ k := by
    intro hdvd_k
    have h2k_d : (2 : ZMod d) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_k
    have hr_mod : r ≡ 2 ^ k [MOD p] := by
      show r % p = 2 ^ k % p
      rw [hr_eq, Nat.mod_mod]
    have hr_d : (r : ZMod d) = 1 := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (hr_mod.of_dvd hd_dvd)
      simpa [Nat.cast_pow, h2k_d] using hcast
    have hr1_d : ((r - 1 : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), hr_d, Nat.cast_one, sub_self]
    have hd_r1 : d ∣ r - 1 := (ZMod.natCast_eq_zero_iff (r - 1) d).mp hr1_d
    have hd_gcd : d ∣ Nat.gcd (r - 1) p := Nat.dvd_gcd hd_r1 hd_dvd
    rw [hgcd] at hd_gcd
    exact hd.ne_one (Nat.dvd_one.mp hd_gcd)
  have hq_dvd_ord : q ∣ orderOf (2 : ZMod d) := by
    by_contra hndvd
    have hcop : Nat.Coprime (orderOf (2 : ZMod d)) q := by
      rw [Nat.coprime_comm]
      exact hq.coprime_iff_not_dvd.mpr hndvd
    exact hord_ndvd_k (hcop.dvd_of_dvd_mul_right hord_dvd)
  have h2_ne0 : (2 : ZMod d) ≠ 0 := by
    intro h0
    have hkq_pos : 0 < k * q := by omega
    rw [h0, zero_pow hkq_pos.ne'] at h2kq_d
    exact zero_ne_one h2kq_d
  have hflt : (2 : ZMod d) ^ (d - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hord_dvd_d1 : orderOf (2 : ZMod d) ∣ d - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hq_dvd_d1 : q ∣ d - 1 := hq_dvd_ord.trans hord_dvd_d1
  have hd1_pos : 0 < d - 1 := by have := hd.two_le; omega
  have hq_le_d1 : q ≤ d - 1 := Nat.le_of_dvd hd1_pos hq_dvd_d1
  omega

-- Part 4: Small prime chain (127 -> 65521)

private def smallStep (sm cur s p : ℕ) : Option (ℕ × ℕ) :=
  let s' := if (s + 1) * (s + 1) <= cur then s + 1 else s
  if isPrime65k sm p && cur < p && p <= cur + s' then
    some (p, s')
  else none

private def checkSmall (sm : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, cur, s => some (cur, s)
  | n + 1, ptab, cur, s =>
    match smallStep sm cur s (ptab % 65536) with
    | none => none
    | some (p, s') => checkSmall sm n (ptab >>> 16) p s'

private def smallTab : ℕ := 0xfff1ffd9fee9fdf3fcfbfc01fb1bfa25f941f847f755f661f56bf485f38ff2a7f1b7f0d3efe1eef1edfbed11ec21eb31ea43e951e869e77fe695e5a5e4cde3e1e2ffe219e135e053df69de83dda1dcb7dbcddae9da05d91bd837d757d67bd597d4b1d3c9d2fdd21fd141d06fcf89cea5cdc1cce9cc1dcb3bca5bc97dc8a1c7cfc6f1c623c551c473c395c2bdc1e7c119c047bf7bbea9bdcdbcf3bc23bb4fba79b9a1b8cdb7f5b71db647b573b49db3cbb2ffb22db15bb08dafcfaefdae2bad65acababddab19aa5da993a8c7a7fba72da673a5a9a4eda421a355a28ba1c5a105a03f9f7d9ebf9e279d619ca39bdd9b1d9a57999198cf9815975d96a995f99539947b93c793119257919d90df90258f698eb18df78d418c8f8bdb8b218a8589d1891b886187a986f5864d85a984f78441838f82df8233817d80c980157f617ead7e057d537ca37bfd7b557aa57a23797378d9782b778176df763d759174e77441739f72fd725571ad710570636fbf6f1f6e816ddb6d4f6cb36c196b756ae16a3d69a3690d686b67cd6737669b6607657164db644f63b3631d628d61f1615b60cd60375fa15f115e8b5dfd5d675cd15c395ba35b0f5a7f59ed595758c1582d57b55723569b5617558554fd547153f5536352eb526151d3514950d550474fbb4f2d4ea14e194d8d4d054c7f4c014b774aef4a6b49e7497348f74879480b4789470546814603457f45054483440b4393431f429d422f41b7413b40bd40453fdd3f5f3ee13e653df33d7b3d033c893c113b9b3b233aa93a3139bf394d38dd386537f7378d371b36af363b35d5356534f1348b341b33ad334132d1327732093199312d30bf30552fe72f7d2f112ea52e3f2ddf2d892d1f2cb72c592bfd2b992b332acd2a652a0129a1293f28d92875281b27b9275526f5269f263f25e12581252724cb246b240b23b1235322f722a3224f21fb21a1214f20fb20a1204d1ff31f9d1f4b1ef71ea11e491df51d9f1d4b1cf91ca51c551c191bd11b831b311ae31a931a511a1719cf1981193318eb189d1855180717bf177b173316eb169f1655161b15d7159b155f151714d5148d144513ff13bb137b133712fd12b91279123711fb11c511831147110510c910a51069102b0fef0fbb0f7f0f470f0d0ed50e9b0e710e350dff0dc70d8d0d550d2d0cfb0cc70c910c5b0c250bf50bc30b8d0b5d0b2d0b030ad90aab0a7b0a490a2109fd09d909ad09850955092508f908cb089f087108530829080507e107b5078d076d0745071f06fb06d306ad068506650641061f05fb05db05bf059f058105650551052f0529050b04eb04d504bd049d048104690449042d041b03fd03e503cb03ad038f0377035f03470337031d030502f502dd02c502ab02950283026b025902410233021d020b01fd01e701d301c901b701a50191017f016f015d014b013d013301250115010700fb00f100e900df00d300c700bf00b300a7009d0095008b0089

private lemma hSmallChain :
    checkSmall sieveMask 534 smallTab 127 11 = some (65521, 255) := by
  decide +kernel

private lemma checkSmall_covers :
    ∀ n ptab cur s endP endS : ℕ,
      s * s ≤ cur →
      checkSmall sieveMask n ptab cur s = some (endP, endS) →
      ∀ x : ℕ, cur ≤ x → x < endP →
        ∃ p s' : ℕ, p.Prime ∧ x < p ∧ s' * s' ≤ x ∧ p ≤ x + s' := by
  intro n
  induction n with
  | zero =>
    intro ptab cur s endP endS _ h x hlo hhi
    simp only [checkSmall, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | succ n ih =>
    intro ptab cur s endP endS hs h x hlo hhi
    unfold checkSmall at h
    cases hst : smallStep sieveMask cur s (ptab % 65536) with
    | none => rw [hst] at h; simp at h
    | some ps =>
      rw [hst] at h
      obtain ⟨p, s'⟩ := ps
      unfold smallStep at hst
      set s1 := if (s + 1) * (s + 1) ≤ cur then s + 1 else s
      have hs1_le : s1 * s1 ≤ cur := by
        dsimp only [s1]
        split_ifs with hc
        · exact hc
        · exact hs
      by_cases hok : (isPrime65k sieveMask (ptab % 65536) && decide (cur < ptab % 65536) &&
          decide (ptab % 65536 ≤ cur + s1)) = true
      · rw [if_pos hok, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨hp_eq, hs_eq⟩ := hst
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hpr_b, hlt_p⟩, hle_p⟩ := hok
        rw [hp_eq] at hpr_b hlt_p hle_p
        rw [hs_eq] at hs1_le hle_p
        by_cases hxp : x < p
        · exact ⟨p, s', isPrime65k_sound p hpr_b, hxp, hs1_le.trans hlo, by omega⟩
        · exact ih (ptab >>> 16) p s' endP endS (hs1_le.trans hlt_p.le) h x (by omega) hhi
      · rw [if_neg hok] at hst
        simp at hst

-- Part 5: Pocklington prime chain (65521 -> 146010451)

private def pockStep (sm cur s q : ℕ) : Option (ℕ × ℕ) :=
  let s' := if (s + 1) * (s + 1) <= cur then s + 1 else s
  let step := (124 * s') / 100
  let hi := cur + step
  if !isPrime65k sm q then none
  else
    let k := (hi - 1) / q
    let p := k * q + 1
    if cur < p && p <= hi && p < q * q && k < 16384 then
      let r := powModAux 14 (2 % p) k p 1
      if 1 < r && Nat.gcd (r - 1) p == 1 && powModAux 16 r q p 1 == 1 then
        some (p, s')
      else none
    else none

private def checkChunk (sm : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, cur, s => some (cur, s)
  | n + 1, qtab, cur, s =>
    match pockStep sm cur s (qtab % 65536) with
    | none => none
    | some (p, s') => checkChunk sm n (qtab >>> 16) p s'

private lemma pockStep_sound (cur s q p s' : ℕ)
    (hcur2 : 2 ≤ cur) (hs : s * s ≤ cur)
    (h : pockStep sieveMask cur s q = some (p, s')) :
    p.Prime ∧ cur < p ∧ s' * s' ≤ cur ∧ p ≤ cur + 124 * s' / 100 := by
  unfold pockStep at h
  set s1 := if (s + 1) * (s + 1) ≤ cur then s + 1 else s
  set step := 124 * s1 / 100
  set hi := cur + step
  have hs1 : s1 * s1 ≤ cur := by
    dsimp only [s1]
    split_ifs with hc
    · exact hc
    · exact hs
  by_cases hq_bad : (!isPrime65k sieveMask q) = true
  · rw [if_pos hq_bad] at h
    simp at h
  · rw [if_neg hq_bad] at h
    have hq_ok : isPrime65k sieveMask q = true := by
      cases hqb : isPrime65k sieveMask q
      · rw [hqb] at hq_bad; exact absurd rfl hq_bad
      · rfl
    set k := (hi - 1) / q
    set pc := k * q + 1
    by_cases hcond1 : (decide (cur < pc) && decide (pc ≤ hi) && decide (pc < q * q) && decide (k < 16384)) = true
    · rw [if_pos hcond1] at h
      set r := powModAux 14 (2 % pc) k pc 1
      by_cases hcond2 : (decide (1 < r) && (Nat.gcd (r - 1) pc == 1) && (powModAux 16 r q pc 1 == 1)) = true
      · rw [if_pos hcond2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hp_eq, hs_eq⟩ := h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
        obtain ⟨⟨⟨hcur_lt, hle_hi⟩, hlt_qq⟩, hk_lt⟩ := hcond1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond2
        obtain ⟨⟨hr_gt, hgcd⟩, hpow⟩ := hcond2
        have hqp : q.Prime := isPrime65k_sound q hq_ok
        have hq_lt : q < 65536 := by
          simp only [isPrime65k, Bool.and_eq_true, decide_eq_true_eq] at hq_ok
          exact hq_ok.1
        have hpc_pr : pc.Prime :=
          pocklington_prime q k hqp hq_lt hk_lt (by omega) hlt_qq hr_gt hgcd hpow
        rw [← hp_eq, ← hs_eq]
        exact ⟨hpc_pr, hcur_lt, hs1, hle_hi⟩
      · rw [if_neg hcond2] at h
        simp at h
    · rw [if_neg hcond1] at h
      simp at h

private lemma checkChunk_covers :
    ∀ n qtab cur s endP endS : ℕ,
      2 ≤ cur ∧ s * s ≤ cur →
      checkChunk sieveMask n qtab cur s = some (endP, endS) →
      ∀ x : ℕ, cur ≤ x → x < endP →
        ∃ p s' : ℕ, p.Prime ∧ x < p ∧ s' * s' ≤ x ∧ p ≤ x + 124 * s' / 100 := by
  intro n
  induction n with
  | zero =>
    intro qtab cur s endP endS _ h x hlo hhi
    simp only [checkChunk, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | succ n ih =>
    intro qtab cur s endP endS hinv h x hlo hhi
    unfold checkChunk at h
    cases hst : pockStep sieveMask cur s (qtab % 65536) with
    | none => rw [hst] at h; simp at h
    | some ps =>
      rw [hst] at h
      obtain ⟨p, s'⟩ := ps
      obtain ⟨hpr, hcur_lt, hs'_le, hp_le⟩ := pockStep_sound cur s (qtab % 65536) p s' hinv.1 hinv.2 hst
      by_cases hxp : x < p
      · exact ⟨p, s', hpr, hxp, hs'_le.trans hlo, by omega⟩
      · exact ih (qtab >>> 16) p s' endP endS ⟨by omega, hs'_le.trans hcur_lt.le⟩ h x (by omega) hhi

private def qTab0 : ℕ := 0x1c9905f31faf10f3044f07790b6f534704cf0bdd160705bfea4d9bf9c83f03fd7f150a57e84f128f2b6f8acb737f316d06ad03a9227303b33941e4b5042755850a1f09e3aa4d0fa396ef6857e1bf037136050f532ce308ad0665bf8d2531ded1107b1d9f033b09ebbd95060d1b9132d106df04e1068391f11279a3b704bd2d0715bb079db9b7481d63b323f35c4d12b307db2fa5038fa0570905061708bfd48303b9122904c1058f035934a57e2905d503fb05958b5708590c610d010c77f8ef52dbced7529d3aeb16e1cd971d5303f13a7905115e2bcbb91f4b658f4c0d1b9d11d70fbbc98f08e10527032b1a21c80305d104b15551aa5d3b8907ed2a65033d337307d3c4996b11452b045582433a870c91042726d506f710210593c0ef118343e10925030503734c73115903a136591459bd9bbd4f149f040f036d35bfbbcf08270b0305e71b4f184d4fb70bfb05fb172319330a8b1a5104a3059fb7554937095f79a3b629793f071378d987bb044907134d2f6be104eb6b87038b5273d60342c50d2b4c0f329f04191613077306c5166f1c733a63d1d73a3105a71733115f08534541acd9079d1cb70529039705bf7217069d0923ff6507c92a6d05cf043f048b2bf9075143331d99a76f539502e70355032b47296e81c691631d1c450751a4590f2533b9139f0d0f05c9335f06170373085ff2570dd3c1333037092b0773bfdd6a6904934f870c892d491fa504bd43934eb5127d16693745753d0d0154f7050b048bb9ef1eef1c139a25b8a503d772fd2203b75502e30bdd8243820706bb64c796e596a129032ae311fb0377954b51493b8115bb1da516c32ea349b503f10dfd1d53af9f06d90e9514cb03fb0713115f2da1903b03ad0c252fd10da30e4b0a311459031d32171b6b1d412f0b34d3051569438c171583d15d02e707734bb5cfd11ebb5c050a99370144a106a15b2b03f5884302ddcb9f49e70335094f187f069d18670527074b038f075509d9c70d161303130c9183b10281c4d3417b0c410f59094d13ff08bf21c705090277337f09a305c90859ff7f04a30ef932cf195bfd0f5eb7055d049306d903f5083f276b042d11c35d1307371993166f03adf5c90e2706475171b6e179b191bd06535abb1e2f7883785318d904552cdbeec11b7f36e31ef704bd05110fbb121d363b04c1750705278bdb1ad7637d03d712bf2e2507c3045d04690a674c213e29103f30a309d9a98570c707c3e09f0373431f6fa3336b058f0529049d373f2f41dc0d2beb06d904c126830be14133044f09fd2b311d6335c308410ab503f502c517a55b012351067902830e092303032904c129bf138702cf03a92fc333a10dbd040f023b06fb024143f905a721d7654d794b183503df96a7042d368b558506a302331085317305fb2d71274d0c410a7b186720772cdb298f0595405d07eb735703f116150cbb39291faf472310390ae503fb5dfd8cab05810c7332d10295051b5c8904810449153702cf10a5032b0649886703a10d3f0529029313430bf53ba50b65155f183b02951d7b160f119b0c41349122f7ae6b57010923032b11471327abf580ab15656673aa5754f7a98b0eed38410c07a7fb1bef04c7a6cf1bbf022d098f05b346a920e7a41df59561ff03136187a22901f7050b2be7100f280d5fe314cb04eb249b038b0f470de507db9cbf026b02235d5b100f055702779a1320ef0bcb20c52dc503010eb11e49149904a970bb59f502c503cb094d083f06a131391d7558270dbd065b091d16f7305b303b033506f701f3033b028d033d02b32a891349d3932ee703cb05d5098501d30b9367e5038b52b101cf0e2f02f9cc9102f501c9050302b3166f863f01c9033b115f03970d3f075762d50e9b04bd02dd41330d010713037780ff05ad080505d12a8908e1be5d03b91d210c2f3ec904e11f3904274a8f0a9f11a702bd28f7020b02ef02e7799108150df302b33c1f3bf5166d029332f9163d3b2375f575a117771d3f74ab05d156ff3191022d158f03370e4b1c8138d706cd7105092302f538056fb56f6529a74273026b0757a4ad0fa328ed122301f351236bdb0ac1051b03730aa90bcf08270c313f370a81074f687106f126ef1f0d07094d270b651ead263b01eb980b2b4f64c902830281214905db03ad062f01bb62530443138b03b33091077305cb0e7103d705515f6528c11f9905c928615deb159b8bff01d30527127d1709050303d188f307618821033b0ce30565599f1655036d1837051b25cd83dd02bd1d211a21094d33eb33c102810449027709773fad549dfcfb07e10aed085918f511c552a5032b5215016706fd0a991615f227016150290199125f042d769f4ecd05bf1a17018526dd0dab035be6b701f702dd01e7028703c770ed043f1c090bc30c5f028d01510305493701af01f70e7dd88f47ed0a3d358d47230641469d465d05650241343707b51d9fce930b6f1d4b014bcb8705cb061fc9410bcb214901bb16070377625f2737094dc29301bb0c11401b02650cb9151f1f910a7b020b07cd3e29013d3dab044924b53cf101c91223041b049d0eef01390ed101cf139d0bb90305014b116302e33983022d021d044301b7021d01c1a7aba6f702690dcda4ed01c9015d28bb015d0137507105570b650a97018d064d049d9c351f1b03290f6b0815038f32c903cb970d9665025718d9083f24f524cb49450119042790b9100317e98ed347178d9b467b2ecd2e970653025903350f430f31440b010d011907132c9f05cb1a89841101cd045d010d40db031301c9
private def qTab1 : ℕ := 0x1b23065b1949f53509fd39cd7e0121c7074f6d27cf3739835bf10be11db7364d18d70e352f514f191e712605076141110d791e17467f74b9ff1d125f9cbb18adb8eb14bd5c4d0bc30c1173bd06530f17ca097e2b07270a7f30851e07bf712b3120a1bef3c8532e03392311d711838e79753b06178e1f109152c307453d0307270cbb32b71ae309d9224f67bd1bef3f7944fb12b5e6e3279d0599a321134590c17655a291b9a107f72f753bd139fb24f706a1950509890f0d2af11e2b41655bc9af1315256ddb13670679ffa905ab3923addb5afd496d13f912537ef164210a6318fdc7bb0c3172cb1843b41359f50f290db7d159166916a986390655341b06f10883085f8a771da5114714b752c9287509899acf293f066506d3843b70190ae714a10db71d41115f0bcb4e37aee5083f98c330d709eb4c2de45356e77dbf0fa306830e9b327730671cc90a816db7062fb4b52c098ac16d3905db118d08bf4fcfc7570e578f4509c72e6f550d202729f31ac909e3ed110c61a9071ff3062f0aed0d8d933b93190dd58285dc0d090506790abd15431df507131f8514710557061f119b065b0fd14d410cb9122b17bf205f275305ab07096f5307cd0f0b056505cf164f139d0fbb1b3116f90ac1e3c5062f9445e3270e5d15cd138793973ffd06b905d1e1772ac51993075530232ce341f30595145913d93e0f4fb7078d0bcf5cbf46f9273507b520ef05290f298a35191b9da90d137a650a4910033f5f63c5095f07d3cd318333da771cf933eb3857d9a51079364f055d076d78591bbf0b572881817d0b8d3cf70d2d073780e11b83083f1e0707610515356520ff4a5dd4f90b9b06c505db0925074f0b1b08330647080f79b107790e09963b835309350515058126c31faf11691a1716070abdd01f064d2dd3875b0a8b10871bf721b51271586f067f6a87089f071f0fa30dfd0a633ffd05bf0d8106bb0e5d094307570e753f7d422fcac30f951ca30ac183b9541308f90b93070909230a6373bdc86b18072addb053170912d123951b2523833cd10cc71c99e48f1feb8d3705f3c5510c9510692ac50611d2618c1d12b924b51093a2d109350a990737393d4ed105ab0827ab070a3132e93c652a97074506cdb47714e7099b66d13fe94fcf8f83109388671aff2fa5dbad4d1b20639e2d0a7507c937a9ec510641253d0fb50e8f08590f67a5a30a7fd829063d7f79144d0bcf5d31253d7441179f1cb57e715435296f2e393d914ce104cf2287b7f50527a1fb3d214c5507571ae30b2330df0823429d45f5529729e35aa9762112970b11157f681104a951d31c192ce956d50d3f07cf13bb79d914711777f2ef3b53410b0f0d7eb90e4b283d0851933bdc9d07eb43bd3aa5dbaf04d57d458365dac322f7123199f10dd518df826f0cf7a2b3ad5d07cd18071d7505cb2f092fdb0d3dea6d1813254b0829335b7a27585d4fff08f91a11ff2f05291c4b25f7050334e18cdd24b5696b78590f075a11193116134c2de449059306a105ade34d07e1075109a91271a5cb3c970a210e95370720fb08cb143b0823465d21b31999af57252705e78fef04fd075508ef06fb0d853605ca5b0f2959bd04a373216901b9936065abf108f93d970bc34d510f5909f7146b6c77078b9ebd0a1f2a6d139d063d058f08cb517936e30a570ae708e9152b50ef494530cb0c8344bdb39309250f07e8a90481048b388f90c5909b24af094f29ed05d1065b4f3fbf4d047f0607062f7ef7982f09f52bcd1f997e415413ae6b04a996d104fd157f134504810b891df506cd83dd189b3541595d17ff05814f854a230883049d09a38a5f18d9b81329a1096b580d1b25175d10033cdd04a30c2506a30a310821305b16e10bdd260b13df050b0a5709a3a5dd0859058f8f3f265385fd1c8d0b515903768b0b47166925f9405da33112970c07041b4e371c81259f57af0dbd139f21490b15507704bd73f3a05b411108bd9463e68d940924f72b1333a10443139f120d8909187112fd33351e89109de2c910fd7f430407e1b5fd9f384b0d0f14a10bcf08334327050bc8f9100f091d064716390b7b0f590af316e163670e2f0eb124aff7513fbf047f124105650773da3f2da109551795436907270d8b0925d829818905cb1c81c19704a34297214103fd07271369055118e50b1113eb0b9307c904812b3f9e5f9e2d6f85bd59050bbce1274d0d2d103908510f4314d5aa3b4ded54e9cf4d156b38652c41092504c1582d12dfe6e910790a9718df993114a11d1b262704bd17b932ad0971064104cf6ac9049d1115113913d92209337905ad04c111c518e5952d05ad04e15ddd54d110f108f906d306a30ceb0e7d16ed43cf8771753b87179f7317ff4f85c2210989135d5707d951286107eb03d7428506f7d7a13139395babd707cd724328c103f517638e159acf06f1bcb70aab12375dfd23331b37d2a3f06b690b37f3096b085f1ef70a1f215b063d24f70ed504cfcf19422f0f290a6144ab060d0e6b051122e1b5e70481083fb52d87b303f505f305db064108215507158309350da30427052916935e2704a903f15dc7587358551e89842509350a8b1d3f098f5ca7aec504250c1103a9684b082313430a7509439b638153c1bd9ac70acf17bf07572ea503f1059531735a0d06ad6d0f060d08f503d706df0a63481d1da729f318b906851d7d962f04191b3b2659baaf07cf3e0f06bb0509227f07e1226705cb7aed150b2c9304ff107b05b306f704a31c99046335dd135d4c5503ad41bd153d067f085313f906df05ab06b9
private def qTab2 : ℕ := 0x9fd0a3d0a1f122b0f319aeb09d90dfffd0d1e3d328d31090ad90869299b738183ed21a140db5f5de65313bb27d1994709d90dfd17e12d1f67270b8d09c760e912411fa53a510f0d2875166d0ceb3bd708273d91245f7beb2ce908f591c910c112533341388f22a33cb50a136f4d392f22632ccf0ddb136dd50d353b86c563c52c9f09f7462548a12b8d0aed0af3468dec692f4114b17f5b5d3dc8570a13fa214b7711150bb7721141f312971d6928d958737a65acd90ffd10c1178d253ddc3114bd3e5756f31bbf0c6d532338c98cdd18553847089b21a110f351df2681280d089f266f4d951e010e2707f7d34308210d1f60530dcd30671febb501106926ad3bc308dd12375fbd36f7560f1a6ba1291877d69d4bb30f670c253ad52719c55f8e753c89db85170f0be10b111c139085085918850c5f17955e4509fd2d65f5db8d0d09a91f91d9390db70af13f3db8f94bcb625f15911069679119452861a7b1467b73f30b03d71147a5e3d161937b17e363254f95e35c77242937010bfb58f135b7d5310c730dcd0f430b475f5d09f71d7b254f245f09e30ec3a493a0e5d98b394d49df07bb4b491c091a5181310e272c931c45160f1f1b16edf4631b23f41332d10dd32d1d0fb5425b1813ca7f652f0f0b737f16090c774e171afb1d2126c37ce5c9170edbdb1708152afb2141ce0b16e152c94e3d09770a6f120d0a8b4d27151709710a611bd95f5d8c273c891ec51f911eddb21f710516970a85118107c3ddcb47a508f90e75483d24d93aeba83bac392e1f07b527d11b83d5490b5d3ec361911d9f1bd7e22bdaf50f5b29a7748d127d66b5143b12cd1471bc455f5d094d0c5f2b6d39dd0fb30e27b65f08e10d0f09a907eb505319db89fb611b2da1b08d6d3970bb1d9f099b0b5d14992d650a613d1f5171105197d3c313fcb50a9ffc61a2236c0571596be129ab1dc519fd191b1cf311f5e1834b1f08f9175d29e9555b3e651951b1192d710a578ee78ecf0829138b0eb909a979a31c73149f42c5316d24d7434faabf1655521b11a10cb309d99ded0be14fcf1549299bec1b54b31997bc8308e936e963c50c952a6d12b9144519a307c30a8108f97703147109f762fb2c6912cd24050fb390af2e25e83729a7af7f0b3f1cf3120d09a33ad5a5d308410fad16690b152011890b10030edb0d4f23e3281fdd354f253e3321850d015a0d1e6d26ef0b650a6771cb19792a6d34ff09070e1d26b3199319a9144dea6d16973a87cbc3205f175d540d31ff07cd43a5160f08692b992e7927ef3a03bdbb3cbf0ed11ea1153d7a59103dcfb56d3fcf6d9f7320891ddb076172d70d790c9d7bc780db2ed32135116366cd0a1f39911a6b2f5154353b11a5e944297d1b91db472f58a954e90da35b1f177713bb5aef0dff2ecd14335d794dd74dc91eef1421899b0f0d2197124107792d0708bd1d894b430aab11479a0f078b137b31f7406d091d0d1f0b2d403f44a163710dff253d32751efdf7bbb40b15971e6d55ed071f0b472e390c110c775975166f16158015416b88d309f70dfd653992ab7a23406111451d1b13af1ca372770c7726dd8ab399315dd316b5f20980ff2f2908510aab4289079f3a63177baee90c91224f979377e90c7309ad77a72f0badcb2635368b13dfee49366d1a51074552a5109d151708210727538f0db716e1bcff6ae780ad099b55a908271a230eb164ab082110395dc11231503f07371a170dbd08696ff1364d06d3df671e2b7bef079da8c1e7df0a135fcf195b7b4f3d9dd51f153713d5199933a310fd2cdb0ffb3d370de70805073726270761a63d2fab98291a5111a52a5f13190a7f4283ecf509c7e2c1af6d54e956334a5713079275399b09f720c511272a831df969b5c06507d31f751fff14450cf7138107d307511f7b0c610f5b29650d8b1a870c73d4f91813189d1ee317b30f07fc6ddcb511c3128f69b5485906cd6b9f074f074bb56f50e3614b078bbb5b0713574d06d30d4f5bb10fbb8d0b476ff821f7f120b9125ff76312372597d7fbd7d19cd716af0a8107d345bb0f4d9c23beb1127111ab07db0c9db735836f0c410a5728970d4f1b054d5165fb7f61307d1fff18350c83619d073723b11e2509ad0b9913492b271777224bc97d64ab0a39246ba765626521356641220f0815071f32750edb5e1b0a5713c37c6734570773082706df6e2956e775d90dbd62d718354e530b935b3d0a85ea433229d591c4555ad3d5130fd95a9d15bb1df9ae591565e81b09050e3b510db3f909771ce107613071ba2b13452e07925709053469e56d42dd09c706b923514ffd06fb0685e40108231de1259d06ad9efb06857a1b329fedbb99410a6f7cd50e5d2e6f074510f3834116cfa87d574d24cd36bb1c815707230b253d10910ffd0e9510a585871b4f85513091ca8d0b8d204d0d2151791aab0fefdc9f06533cdd0a7be6e919a306cd0a3d0e090cc7c7d5188f254f18a7bee77879d9d3335b657d1d71384b08c30f4718b95cc314bd69890653526174152beb0dbd0d2110691169122b0f6bf9e909fd0d870a5709357c73dfd50a671a231b910dfd22090f0d0dd37f150a758f3f0d030e7d18355e2d550d0e5907370607351d0bb70949078b0cb3268316d909ad3f790e59312157610fd1074560d9912750936f7935a106a333a1c4f7905345c7179f18670c950a8b7eb908a533350b1bbab50f530f0b09d9064985a5188f57230ec3aa81b92f079d0d01ec0b794b1a2f0a8b1241128fc953260f06a3061f1faf0e2139a1c8298bff0a4906f711fb06fd16db
private def qTab3 : ℕ := 0xc8f90e5d1b9d5aa33865a91b1d99147129d7a6c91b310acf254f1c99d70b65fb2821357b2273195b36071e070c619c671795357d0c119a6125bd6f0dc0b50bcb3afd0a6f3d03668b249b0edb159188cf54372d430b2354190c411f5153fb38e31a030b23179f5a67f9b90ec30ac10ab52e7942856e75368b2821b8d55e49127160df293f443b0ec30e1d64f1175d745d550d0a854c6142f158c718f53daf56f3ca5b4fb70cbb33ad0f4f2735283d768b5a0d5a9d2513b8c7a673206510870f0b0c6d2e394ab1392f0c250b299fc113df634f1d630b3f0a676ccb66e326dd112d13875eaf2f270b3f0dcd5dd7fb4d77ef7b35ddab0af119812383e1010eed82076ca9ac152ab985b72275351d19ab27356b5f89810f531b6b32b332ad4ded810daf6d5a1362d5247f40b10ed585e12e2d486b0a939fb3143b19db232773ab463d1d691b31a10f9283d93987b3c8531709215b1e4f440bb46b21354c570c31263f246754a90c95a5e975976439eaf52b332fd1160f788b1ab123350cc70b9950ed0c252a6d5fe32f0b44a51fff91bb41112417149f154370398e15295d2f5145c76ff515c58dad54f70a578d79bb270d2b22bd18ebbd956c830a7f1b6549b529691cc9123718f546435da3572310511a930b7baa6b5789d58b0e710c83c18d5b1f4b436e330a8b298f2f293941bde32f450a6f9a7f48b91ae30a6112c10d0f20690b1128bde6bd148dc59557010dfdea851eadfd6d119b16091ca30f4de567e54b38c5211322edbb3d1345986b39ef0d1f2a130ae56cfdbd6172fd751f3e6513d9420597870f1717ff363b6139170ff4c32ac5166f10e7b105224b3d036beff8c919991a6bfd9944bd269b0a21fd19dcc711fb251983cb132d35991aab34632d4d1fbb37f1159b8621299b42435aa12ab9fadf189da291b62f64270d87d2a30da31cf93d7b0d2b353b357109d99d5b346da3a961e1aa816c7314a16f612861fd51191bd0ab189d658f0fbb1fffa97f103909addf87753d189b2fb33d4310a53d85832d9d55236b2ba91a6b22a3c42d7357130761f115c111fb0a494307477d0af10db730c70be125d9668954a90e5d0a67958f59b12cff2e3927550e8739dd9aff9aeb6b872bcd223910a352c986b35b2b3c97caed4fbb1d410c253dbb147558b54de10ad91079098ff4bd2a1d77b31cc91b5512df283d26350dfdfe75149f2ba9222117f518b961936db70fbb9e511fd320b9d2c76593415927530d551ad748477e05b6d7109d1f75230b351d1b83335f969d368b795714e31b3b0d8b1517aa8d1d394c7f5da917b30bf5634f53152f4d169716c34b1f33cb20691c4b305b394148effd7b20fb46131ddb661d0b7b7b8b2b132a131fe7b2f96dcf0cf70b5d0fe93b818dd322e1838f42f10cc7408723039fc10bcfef630a3d98c90dfd3d0d109120c5263b7883103d107339ef2519745d18071afbf2b35213a2d72159f233fd55e2d322e12333224b2c5936073afd127310f113d917e943a918d10cb94e537f190a670abd1ad57beb16095579128f18490fa1e4a90cf10c2523e311ab2a8920771297b88512310fad824f1a2d13bb103d344509771a4d86c310934bf7179f10930ceb17f5092b15c5862113810b7bb053102b11c331213ed75a2f2d43b5bb14e7587bd2791105116f39bb16e115bb1f990c83150b20a11e2b0acf0ad91a2142895a0117091af32fd111d742538e91149933b9422f775f526109eb44ab70a52acd71c30a4984950a810e59bf3335bf43697f430935680322314e85316d2eeb9947a061092b78a123d553f5146fb0690ae712c11df5364fff1d0d5509773e8128bbbc771afb9c67e1cb91130fefa10519ab5f991ff30fd1335b3191eb07817f221b0a49371ba7fb1db710f31b6b32cb6faf1d094133103d54491c3d470f9a0f2c1739298ed34bb3a6733ab72285107b0f676d730be10e2708e931b189f50b99ca7f09f510390e2716f913df3eff13bb8d2329d7855d13271bd965930af10cb3a3f1287513bb268344295d6d4d330a672ea3357d0f0d166da87d1e3d1c8b2d61100310f354b30bb70a49959b2da1652f18550ae710b1e6c558df1ca5810582b122e50a392cb30d21c8ed0d557d1d1d8931192813da7723950c890edb22030b15bbdb38ff9ce3d48d9f531f39281f1c27283f1b654393103989ef6ae13e23be09204d2327c1973c010b990ad9cdc1b27b5e8b16e11867657d146b58f17a5f08cb0e171f9111691bf708cb179516e1238308adfd190f25116332cf18559e47566b222b511193e53f593a2b33ad2c0f19cf27af32b74645204d166fa55b24df13451e4f510b99e5141b94c3161b307d09f712710a210e352149bb612f4d10a58119d0330d81cff70f311675099b20b90eef1979fd2b0df389ef0c611b251d2108e1926b30011b65142f08ad0b2d10c953b982f9179519492291d1b180bdbfa10f0719ed0907763d1cc936bb0d8d085f6e9f52eb89b39517085faf3321133b1b7f6d7f5b1db35ebb0a852d9d353b2b8d2777efdb09fd49df5a670b93a0e50cb50c735efd0b2d0e5908dd138b8785215917e90e2f0ce34b131cf95e57314317e16d7b79932c2f26591d9f6109632f0dd319450fb31c8d1357c14915417703838f0f7f2203bc6f0d3f201109c79d3d16ed8d9b2eeb8d71297513f312af1ef76fbb2f81210d44292ee70af10d21358d30ef099b122912df25f989b90f0dece908e133a12ba91ddb0ae74df9158fad3f15c1345780650a31582b3e331421127d86095cbd85e1a8977dbd16e13fbf166d37a9c7ff08db
private def qTab4 : ℕ := 0x1bd7127dc9e30e2f27d147894369be9f0dd3427d49636a2b1a4d490d16553ec9a37995818f591b253e1da32b1df9377f85eb0d8d10c1476f13eb12c1aa8d15bb66412c35341b143b2f090d03f067316d1a7d13f9109313fff2a70db71c55c6852113615572673b2116bd2f2950456d611669d1c33b7b274d800b51f5150b299b2f81227310c930cb4ce132cb4f7b9b510e570cf1d93316eb13bb316d3c11894d620927a730fb20e73dbb112717ff31993aa53623f42b0e950eb12225819de375832d5227160fe09f2ccfa76b1625345527c511270f17dff1157d10a31f512e3f18376e812f7d1d7d612da7c969b3da231e0b10f35c876fe933eb696b7a9f3b23118130594d1bc5fb319915052ba9580d52451327c57542e31a23430fa7956ca91dc55ddde6cb16f713930eefeeab17095f65252713ebf115fd31de29167513c3202966610f072f294c678a6d3191152516f7f5b733add82b49e7c0ef17277a93b2d3ab0da14129a72f4d580d49e52d9d5491247f2fc369b3c99d2eb15b673d7b4ee93571122b1eef3029553dc4d3a829974944fb3e63279be7051a35122ba37312d12afb0e35249b3c0d279d32cf0d81397de095bf7b86a52e3f5fa124dd36e9a7fb0eed26dd1db79e2d0f4722f73b11629b18e550350c9111692e0df55137ab4bf11981585b161b3bad24436d27819d35092b13125fc8db0c5b343744c9214fdd3526c93b890e1d1387ae9d1faf4e052be744bd9e6f4adb36e3420753f31471236b9b6f98e3e629a60df7e718a713af1a7b29e3871d1505443b1e4d115f1139994754112209242924d920c32b9714b770c73833398b451110c979ff0e6b221b1b4111fb10bb195b57b53f41158f586d2ae343f1406d489b17a51a5110c964f114b70fb3594d632f188f0c9d2eb10f314a895fe746cfad0520c55aa36d25204796655dad27d115371a693a87298712731709a5e921f58ed319c70cb5a897159b96a7ed7912970f4f1231fd551445124727b910c9668916eb24f52c3573e5f5991163aa6b1fff9941dd7d8923ce652a4f0ffda0f1202da52913af25b10dfd233384951bf71d95115f72e3c45730ef43933a1516192a2f0ec32e3721e56485244d33cb2eb70f477525134f3eff7b5f220315f727357dbd6641692f28bb24852e3718ad40b7c211199730590cbbd3fd6f2f121d39af8ec79c5f83353b1b0dfd215f16930cc7121d36d110a3919da5c533b919ed2a130f470e574b0bbbed103dedd9aed17aed1499d18739cd189d4e054f073aa979b12e9d1127266983650c252fe7e323332f1e01116fa3c7fc95ad4518c7139f9319a80b685d43cf0eb93bb728db4fa52db324431d1b142114bd4c575f6399e50bc3b1111bc56e2941932bf921b5440b23bf1ad77a236dcd13439d27914f279d5c2f7aa52ff512791d95214f0c610dd5250737a30cc7148d4e1932f912df0e872a6d457d158311690ce32add82cf4e19425b0dc9112767cd6f1f13ff4e95134912412755eb5b13571af383ff11272467a4cb84cd0e2152b1511768edb215a5e91f493d330fbb658d51351c2dcad91c275c871c453b113275d7271d4b0f5b0f17420732097357eb6383530d8133731b83143b0e3b51a34b133f3d92c313d945af66291105565f1ab90c8325cd0db71d2122db0d0f6db738e10c1161791327374924cd0ddb10bb296510fd14a153833bd733fdf8f95dad0e951da5de0b1181335b13d98f533feb1391881b99af1093684d0d03cc911a3592830d2d46b17f317e2bb9a11acf215933672fabe8331505512533f10c3129210ec321af1051f52110afa279526d0c4168631ecb118d325d68e149abd19517c90be1c25d20510ed196fb1aad12fd23f38b2113191241128f0be14adbbaa1fd9722bd7faf2a8b6403e419ee0f479977cf1ab923d54729658d13ed2f091d8941cb1b73265978251b2f37a946d55dfd120d0bf514bd4c6742d3151f2627191bb1e5279d13ff480740f91597122b16b50b510dc98bd96a3d78ad59f516133e631421835d10a30e3b5c4b8dad3e331fa512c1ff7f1807244df731a4b94d1b742d1ab90b5140250dab26152d4933251c2b1b470b8d0b1b18df3b110f0b1a35197943072ccb2975bcb91d997f3dadd1517141f3d04f4c8d276b131943cf244127731a1780ab17b92cb3c75716db679112c1141bfe573ec90de7276d120d142f1697f5837baf16e510c124294a8f12b318df0b992159a5970bb78be1652f6dcf0d8d53ef38dd434f0fa324c579a38dd951e3e7e97e710fa30f954fff67e54ad55e313b590fa33b1139b343f93d1f18d12267159722ed101f19991387f0bbbb27ecc3568d0de73379251345ad1b3b21590e570e754f6727af1bf7fb1b7973da29eed55cd77e558f1d0d85293f25cd120d0c0b0f47c7bdc27759172b3d5aa143f1183795571bbf1c27470522312c59c6972b270fd9a90712fd110b2bf3e0f93761142f1b9d0e6bf6eb10870b5118370b3f227510875fe711832851f9fd118d2e578af510bb8843a1a560bb174113271ba7fd0d66976079118335dd79073d3f51490d818285adf32573813142070cf743cf116912bff2a7ad3fba7d8d2965a136d120690fb539917bef15110eb9a0e510a3273523f90e5754fd6f170be92f27963b141b0af3230b2e972bbd0dc756171a2d2581334717e11bbf280d309529e313d599e5328da0ab7b379ebdc6552addd82b0fa30b5712dfce650c0b4c7f75890fd998c913678f65268f8b0d147510bbba5f260f4bad2addfc79bef9c9cbe01d24d9293fc69772956b891a6b19c7
private def qTab5 : ℕ := 0x21b51337738d1357bb61120d247d17cb2f752159201d6a8d22a343377939268f3b7b109d35411223262730956ceb5bb113812b973e296c59151fc9171087e6cbb41319797af9ab89634fa4b9d28b7ded259f1a517a271fa551b9ba256a8735d5c3e3c3d386b3ca73443f18491c338fb7a1ed1a2313dfd2a711c38f711ae32cb749455d133f3d2e6fb9f959892ec373c115652089285d8ecf1079fd2b9feb1387208912b310c192c32047ee0925cd1537195178d930e5570bcd810f43103913679e23159b13f9700f8dad38a73b11a4ff29a7f0774b1ff679233349e519794ccd141b690bb9a1db91ebb135a18ef737759725acf1ed2f16d3778133c11d7d2db350031b9d0fd3e8a92395169712b918438e2589510fa329211381728f2fed30fb136d51a1564d83332573269bcf9d159714990fe918b99dc3b053553946393e0f2b8d3d7b10c90f47e0b9440b1af31145279bd48d264b2b99223122db13ebb4dd5a676a67c3bf29bfddcf6727690b37f3575f4205312729f3105141ef26ad1565454980ad277faaef92b922b716eb17bfa0d92c691a11109dbe258f4b8f3f1475136d634fe68d30d74f6d1b23a10b95bdd15720ab116f682d1ecb122be3c5122bd74538e34ed7f35b181310b13b5914bd1981b62946f9425b24fb1ab11d215dad1c9924df118d1bef2ec330fd1a2f327b1a514dcf3c1f3b531bf7230b151f39835347b01ba987ecad1f67557957a110873eb945053e412f75421f2ba5276b1e49abf16b2d67194d272e5b0ec34bcb1fe7100f5ffb26c31ac920c53a4b10a51459290534ff359bd29d465d2e2d36b91a171367121d142f94131b9d195b68edd6c77d3f15910e8f3059e1253b9f3541161b7aa51a93bc8f13c317b3a05713271fb51d693c9715655ad33bb94a03b1dd10391471a7b13af31ad7817d2e85139164ab136d11d729693cc754111f4b25939b4533251c55ae6117a5993bb4170e71cb5335417d8fddbf5815b01b229daa592821c4b748efa2d19debf11bdb1dd259d2471c73563f3091265929652a83e0036a8d2ec15bb144bf10f3229f21f11d4bcc4d1f9710c16f171fe717d57d3f4021f35f4133406113071297396b82814e0b4dc95a0d2a2f8249253d3c29f23be369c491152527e33b391fe11d4bb04b25cd11052e370f6bdea1661d26cbea6d4d6bde4159f31d5d2807451127d111271ff3130713bb150515411c272b271127c89310873bb758d3a5a32653c6a125bd5c7da55b0fad36bb12298cc532cb1e252da146df1c332e9385db1d213d9731a947b17a2d3c110e5710c9841386cf4f85266f44c923ad11f528f793b568b133471c3d15177f8d61b57cf7591b3ee788eb1ca3e97b41bd17bf40db4c8d1db710fd0eedf1b770c32db310a33d853e4113432e1f1fe154e97e794e0b0e8761f111e74a45492b103d51a340a986170fbb608512736fe3799368636bef21412a4f0e593ea1ef1b79d5eef1ae2ba0b75e39624141654bdf5e73206977ad41f912316f0d43251d6923dd73852065298f359b4e1dd6bd1af3de411b7f10c925f762a5586f1c4b279b2e9350d5ac45b6577b55a6513a6d22e10e4b195b2c93f9cd332f29e31d7b3d21addb27ef5cbf6f171391144d508318077e412f835d3130e5244380ad37f7b5ed2395ee4957014bb33b3919b132351c27290329e9a7950e8f4b3bef9f31f72dd3b0ed19819e6f354115c58ce3993d66c52a6b17b9723b1d21546d0ffbd17777a718ada88f31ed26ef0e71296f824554fd7d755cbda6df12532b6917271beff3fb2c391bd7293f19a92afbd1991e4f2a2f8f53413b57d1a05b1639223120b19bf989ff54d116cf83cb67cd94e173c1ce7d42831d7111277bef306741211d3fa27d261541936efba243137b5cbfc34f241750b7493d49e513df4cf332771247f25f3c6b9d314e4f1867e1d1189d115f22871f672fd1df37f661650b4067b2ff36cdaee55da9157d1e3d24d7254ba27d72558eb11cf396d113370e711ef70ed59881cdf11093478799497a1b1105b9ef7de911a15d3d7897187d1d7bfe050d8b166f1999bc334a0f92ab36b9230b303bac7f9539107b2a73c02fb01b9aeb2f8116db0d873ba7afbbae592b3f3a133277d8673ff1107b12af295d899530232417158f2273751f80238243195baaab307d5c770e5724850f955a29f47f332b0de760dfb915606534014903d4333e411ab1269b221b109d39e51181120d25738f9f6d391e6d14d55dd71b231343669b169731454bd9229f1c2d1885243d45e338575a110e7d30910eed72774b85a41d4b77c68544f93d1f49e12acd6b936b8916eb399119fd59212a5f229d222180ab3dab12fd1c4b582d2dc77ef14d2f1241108711a74ac32b338fab908b1a03ac371c4bb2f9e1e51f394f3f9f915c47191564f94adb45af10c92263a4ff385f7f3118b90e3b1d69657d3be316754729d5671e4f67270fd30d2d6fe31d4b7187402559ed6b593991adff21850dcd742ddee339256785ef951c2d0f674c73491f9d2799cd39412b6f3ec533eb12afddab0dab5c87420738c5426116bd394d654d122396cbb1b3143b52bb3ba71b6b402b7b37b8c1e7d74b1f1a4d12533d791dd76265a4ade003e24326290e713cc72f4117772275df5b483130fb602f0d8136e374399301470fe8315d0be323101f1ac916cf438b3f596efb8cab73ab0d8b23a73f65f9cd1efd31033853cc4d981516ed1ef71e6dc2a72c39a0df3c6b0ed1e5cf1a3fa829de6124bbed0744593f4147bf0f533f5f210d2cb31073135ddfb7314b83e920c3204d
private def qTab6 : ℕ := 0x1b6b59e38e7f1ebbae23132d56d547894ffd17d58143c90581315eb75c0f1db766b5149f1e8f438bbfcf11d76e3b2cadf971a74d9133ea7dadc3277343eb3c292a5f1dc55fc5cf0779a351d3857b201d2d49beb72975e17711d16a4b3cbf1f0fae59221b91dbe0f957a9293f4a81311997cd300dd34321357b1d8c3962213ec9768527d174b178fbbd4f5db968714297139f23299faf849525199151122b4a8f1727e1b57e553a132c0935811669b20143a9163d22f7258d6ee94705aced1d23179525f73749538f4e7998e37edfa693adff16edc0ef2fdd83d5546b133745c79f532737759d371b1b41be752273bd6b188f30371ae334bb5a9531c7802140b1275514a1562f16752e39819b11a759e35a7f147123b11fb5465d349d5293e8a57ea7177712bf183512b378837fb51efd1e8912fd21c71c273c8537a938e3803f90b926b36371556758c1b5af1609177b154923c96bef4799194998e31ca34d051c3d856d1543188521dd29ed13811931a397210d810518677a4b9deb79d5161387bb65c517e12755d6ed1763694f555174fb8329aba79c01671f2fc34c0d38e12e252da11c193af317b33ebf7d7527d11e95829311e713f32fed79913d4331a9577d1d395053188f75e5ed3753151b253f79a7232ee759176a9311691faf36f7eb0122e11169159b5ebbeaad2531477126f55453fbc323e37d63607380c9ceb74fff8cdd135da4752e37143313674e53671920b1c133c541654b85cd18a713eda6cf5eaf4ac5655f2a5f95b71c33296f1a51376123e33d1f16d3266f3dc9c6411609e65720eda18d1357fa6d39af4fcf2ce94b0b3c11175d32ad715df193128f7f6d610f13c343e73c97264b25b1ceed2b975a2941591d8767511223197910e712716697307d18d94b65871d76696c83222125e116ed1edd8ec72cb767aba1ad17f5b07db7914faf11abd8297d9f78fb82fdb8218da7481383cbe3e176c31a2f676fac571b59e663b303184317233497483dc5517075139ded5bea3527e364f937df5a114121374f4289ecbf16f92a83132d3ed76d3992a1eabb4bbfd463316d43f15855a9eb2737d7db7835621d160f9521c49985f951171e6dd603fd67121d25ab1bef328d82b113dfcbc31ab91b2f12cd98dda59d1f9d82d5538318df1e71571f3b533023548f25f94b85e095bdb32063775f13694c332c396409cca32069830b24bb202d5e4516691e0b20e32bf9af9f1f7b28bd2063a4c359b15a5b9881ae592e25dd5f7a9b80db1c45c6a112fd109d62651c811e3dc88d135dabf1184d7d33a87d2c933143132d2c412a6b39bb289f183ba673220fb41339eb538712d111ab73212881205f539551cbdf4bddcf3bb745e37a155c05dab3f319b501134556d5d12d2c81692934a5925713f927ef445943ed8d5b2683670310afa3f1901729a76f7d10b125815171141b86cf263529033b5916933cc72501708d28211de1283f316d4ac34b3b630d59f312b3127910bb22e143254d4115bb7183138720a1309530a357c559d12d9df60b76b793f76e95fb2d79f73aa936591b25314b1f497aa174b75d171475e0051da784ef1e078351760f32cf50b7bed9353b22b71247476f41bd86098d413c85326b83cb2beb128f2bf31ab9560f1cf9157d83ffef952bf94b319ff5116959f3154326cb1ec76c55484711a113eb2b97157f158f20c578793325582bf3595615410b26b353dbd43b2b33a6bb31db1d8926ef1bd94c9322bdd66177d515435d13ab4d71331445b65fab19232fb34527af392954c53e05808d183523f919b5358d16392849c8275563445356393a6d3d197f131cb54c33269f5c05247930678d7199e5881f3f592eb13fad1ead887b405d4fbb920316f923b144f91b83594b11a7ece7130d299b796775773ab79f9118e51bd72c9f21c73995b449175d33b92b31471713d53e6316bd1e4f3b9b46cf29233be112d1afab18d7103f2d071bf73b892b337e612303455537072bf38717240b1c19489b166d20e72db59301676f11c390437e4312df51471d351d6955b7569b18b33f791229620964c1121d4d832ce120ff118d90c54b3b23c54e19238370511d234c57279d7fc3824f395b8bdb9b59215953e927534b65378d586df3194c6118eb6fb57967823f9887c211ed1f51a3277f2ccb3bc318c79b1d908b76b716bdcde71981d1d753413299f52126272bfd75eb773574fb5345571f69f7f65b1fb5332510fdf077bce1b43d1d5dd4c5cb296e03e8e55afdb91da4d15633808f1241cbe939231c2720ff111589cf30fd118d3fd3823f8465a6ab1bc52405d4a57d59116336af24fb52431d3971c970872b69e01d222b2b8d293f399b184928d5f87b3b8129e31ca51cb783e73215159bfdeb549d7b5f4c1bd7214c0fe8a593016e7ba4cb6bbd3e41aed124afc25d3daf3ba7df858675194918712d4d50c91d8982430f954e0b177717639b8d9d1520fb1591294754e913f9c37f3ec31a5156718ed36d5d276d27c5ddab4dfb139da837403f14710fb31cb5c8e342f12dc71855edf7dcc74783409112afc70744db1675166f19932581336b9829eb31dd7de25762dbb7f50f7fa98b1ab179078c811a877a5f9497751fabfd16c3279d2a6b41ab2d3b4d51195b264b0f7f1acf279b8e632f272d714f8715973c7111594fd9c47391673167efe110bb16eb19813ea138d530d13e2f8c3b2507aa3b5a2f981578e54a7dbd35576d183558a91525c83fde6df60d45772a9d44c987a9dfab39bb7eeb1b7fb8c711592d1f229d243d6601c20319a91145795751c1
private def qTab7 : ℕ := 0x14b717cb2d9d2f0524a18329aa355fb337c9e6575453d8a17faf1efd565fb3f9db251a2f2e2d46c741ef565ff067222169f72275201dab0d160f765529a716696ddbe9331bd722251fff246b42f1c7fd6da54f074c671f91d51f2c17cef59103380b1d71be7f13f9452b7c932fabc7391fa526351993bbf929c3f8ab16db29a136afa85f2c0f3a6d2ec342b5bd95ddf5a22952c980ad2335529738b78acb77f915112fc371ad8cf33ee76d2b5111855d47b135d554191a2d3707358dd71119fd22bda12f32c9427d55e72a2f864d93439185c72da987472970751ae31505245f3145493d3cb5395b30ef16bd6a75152925cd986f4783481d7e2b1b91d82f30913ec95a67b8c797258cddd7d11ca533a3dd694db36f651b4751b94459f17bacaf4fcf341b20efbc33875916bd39bb300117ff242922a321e5183b16af4d2f156b3fd32f4b23b115b570335aef738df25f503f40db2beb8f2d51176db71e4d727f3a51464364a34ea182bd17776c83332514751b6522db2359289f8e8d28df4a41a231be6f99fb1b31bd8f986f90c19ac3ce15a5a939018c6fa0213a871b413c012b8d8281759d7dbf428977d532a7281f74e1422f6efb69711ad52e57e61d1a032f57201d32ed9103f605874795cf73e52911854b18eb32f93ab751478eeb266f19452be75c77f79d3703ad3fbbf93325d1d7720786f5df3773933c7134453b03205146813cbfffc7366d15971c551e17cbb9368b221b1871e2758d014f6d27ef602f3d736df74b1f2c691619445916f9dea7ebb1d0ff4adb58f91c3d4bdd3ed717d5a85f727f170f4c99af9947bf6d2525319fa341f3815f271940912c351f51ab5b326b27e3cfb5a7951d9f683b14e3396bd4f5587bdcbd2c233dbb9dc3277f187f20635aa91f49179f63eb3fe931c717a5d8f550832f4128c12395312d3cbf54191733279b2f111723555b476f25ab36599e471b31a8555d172e374b253cd139792593446f383318d72fe730efe85129651a2197872f056f17dd154ccd43eb53232c773c11293f47e136059e33670384a9de8390df7853d171b7ef26c944bd151f321d3a312ae320ed3ae142195f7b59f31cf969c5136d6f8592e7fc7324b5509f2eb744831e4f23a78db5398b6fbf25b12d65491924af43f1681799851f5137f3155f2ff5e84bc4cf49971c8d66011d4b5e498dd33afd33ad1d4b2ddf2f753821cdc114992267302318eb143369893feb68878e1fb0ed444b359b13f32da1944b480b8a6d15b56ceb16255f57d52347b1285d47e17ca317e951cb222b1a17214f23455cbf6109c941f2b95cd75cd1c09b98c324cdbedbcb8716135ca78143c4574429233318b98119d9914c2114bd1ba71bbf6fd72bbd6c9717c9501d72cb534bb4c17d1b213593c79c5f548f3199510d12fd40bd177b28bdc2115219f6ad246b630d244154e92d493edb1edd5a3b1d99472f486b5c8913f93f413637cc8b2aeb1c1947ed649321132ce94bf732597fc3756b6b953e811381e37d2ec318b935e7899b3b596a93afa355c98b9182fd1381283d96a72a8b9715373f43a51d5321c1d463463977718a35acd939297aed1da5b22d1d3932e9fc7984f71633359b285d4a2318df20651915813bbf4d2c571b7329031ad7a0219007c24ba699663bbb972e03961f1c27680361cd62a541bf15973df31efd43afb2b74255293fa10b8ed33bd164933afd3d2d2d1faf6d47dd365960df1d5d397d71c345ef336b792b16eb356f5c33191bf8dd632f2ce141354d33f1b7607320e32b4f68636ef3210d2a2f79f36c5fc5a7259718c7ee49b0bf3cdd2cef63c51e897dcb416b30c7d99f17335e39be09f847166d146b19816e3bdea75fe395e31b41bcb986ef24cd15c54297c18122bda4d53835363b161b1c734d9b4a454c792e3f275315f71b23229f4903a8b548017f1536051b05314339919a9129ed4d1b89b93bb717a5e8511633576d39cd45d91d7578831b9d7be951f51bc5132d1b9d1ad520b141b743a9417beef16e89af755c393dbb694722db1f971795297566611951361113eb295d3995b04175f56dc327b38c47184392f37dbd7e731d7d476f149fe58b2e251625bd9b651113d57669385f4d2f888514b14393135d136721496779a2476cfd1afb36ad6f2f23d5421f281313493d7913df20c3cbc3b8391807d8114109132717bf15f75bf14c99142117631993a5a37a6516eb1f9d13f3243d31091d091f1b6f7942079e53152bc3c7149912b935b7215fdf994d654717425b316724cb29113d9d1241327783d71c2b4111ecad462712af24d941151a1116db1777132d279d4445ebfd3d0d1675a1c534afd94318f5e027312741ef142f2527289f58c1576d1eddcff75c33fa6da63d2cad377528d569a337c93607267b15c57c814043635fda0978bf122b5f9921b3223125431cb72443215b1e95ac1bbc8f58f913df9eb329ab183b263fbb5b7e67ee21b311187779c91ef7d2fb7ca31885135d78855cbf88033ad51d533c8911f580ff2c876703fe9567bd4fdb147531273b1113af29bf44db719595bdbe151a17240513dfe2cd37d52195d59134d3f4211d89a65151f71a3512c1143b959b753d452b16db47b15f65b9832a4f153722f7335f31a9856dc11975d953e93e871949163d3a2b17f329a134e121491ce13c6b2221c7fdff9d204dc037c115120d71ef7c73c1cd94b517b33841d0a3293f4a4126c31c2b501bd397413f54c51a69427d6b59980935ef32151dd733674a8113ff1ae3a4d13f41259f14d51ae33841224b1efd42f13c8918852e01
private def qTab8 : ℕ := 0x59998eb19da92737481931c321595551e1f7205f692fc4371e955e0d84e318b9238f832d480b98f9dcbd549d9f53335b959b25e122b725931aa7d3972a0133259fc75f778bd5c59fa805a5618c535df13b39719516f9d5c73d911c09e4234109cbff6c9183533e41fc2948e5fa13c91f9c9d486b18d7cc2b29c3b25b28f79a1bc0d319cf3bb96c55166d5b973d1bb0fb6341215b5d3dbb4335d51d87993d19791d393d6f2eeb94c321af7f33b683d53123e318778735958f4d8326656ca121e930fd3b45234558d3643948e569e519fdced7468dab5b5a954bf123c9223921f5a2bb6661429df2ff18552149609dbd67b7d37eb9289ff1a5cc9b4e672f11743f51d368edb5d59f2f6b5f1e2f2f57434f345767319fc1dbaffd6d36cd45ad3d73959f2c8123e3f4253ebdee736df7b5016fe31c459d9729c33e41da0f8db5161b281b224bde7d444b9da5188f85db1ebb1ca554498861d37b940117f35cbde1e5599f808f41592c3555791c1948cd3853fd0f2333ce933ff18bd5332f1609285b5a172b551e1719b5458f6f6521fbdbeba0e5bfd5a603711557af5c8718d7d3fda5cbbee7f4a3463331dbd82b2add605f749be3fbdd5f1a5118e5585d1a7bc3c7a7ed4c55a5975c3919db1da51ea129bf88a59f53215952db8153891bbb612a831a35aa17a187d7832d651e8f55c95189178d38219929a8c78e6336b9f155c0917b8b20c52089adc3a7fb1e49ea6defe96295d4f943bda7b94451340f1bc5b855e9032287d48d16ed6cb340f93a1f3b035b4b240b166f37a93c896c1933832bfd2afb16937dad96a722bd9da523c5b0692e37b48bb0cf214f856d31211de11c3d3daf741b2975c031232965b9343785fd357d1b6524a124fb554f70f92807438da5c5280732f93d9d970fb7d11e2bfe95cb9f6a7b254b2011adf539411af3e6ad64c76a4b2209346d1d53244d430f20c52e791a51f637263f512520c32b311e2f27c13f5924fb6e9319331a3f1fd36be156b1249b1b9d65e399fbfd8572fdeb61684516f73c6bd2fd24a1a5a9690d899b6901361147bf7d4d3a6336d118497c67538f58a9197947ddf2edac45f3d152452903562f189d2abbc941bf7121b3417b4f754bad44a11609e6b775a1dc4918f517e93c5370ff599f166dc289341b389969c1686b76b51df5358d215b3ff123f34b31991718853fcd1763b0e9172391514561568d999563c14a234c57259368176811830bfd85e131e3c51ef7a3e5f9fd652f2429df1fc8271ec554e99d013979a93796d12ba546f9d04fcec9f70959f3280d44c9cc6116452c69ff4d759153f5217d1ae33623bd599bcf9c9d44bfffd9e7551d5d2db33a512f83b53f4bb3d78331095e39fbe338c9a31f416b160f5cbd742d54712cef8675955d3be38065b1312c41abd745771e136e89723bb201236bdb312c9398092b27a2b31f0f20b14e4f683fe8eb7895368f38337e9b3cbf618b563fd32185d5f65b7d4d2333406128bb1a4d786da6993dcfe351d3552159f4a3671fdb3b9c4da459dda17a271981438b5347903b58ab153719331fe134d32983444b8cc5f8e727af99fb26ef23275e1b4be5b82b2ff96c592d07b3ed4ed7e7057e432683352d1639a05b9e87c45525011b5523e35b498891cb1763e9db8521131d1b6901f82d3277360531ff247927553effd397565d2011771b2b2727531c27332f34375a7face716151d357ce5236b95bd428965f3328ddf3715d7bd4f606baf13c3172d4d85b75ca77beb21b55567bafdd20d421f34c9e1fd25cf73819ab73ae12629686b1f9d17c9364d374f356570752a551f1b765587dd247d29a71669671f67197b19412139b3279b28f740b133c131453ab7d537bc99eab331f7832127171c8bd6851bbf34973899ae8f8077d49585fd2b4bd96fd4632d9d3c2928511ddb387132f91e4fe0031fe7654b4e19653f5d0be36315832531254f18c769bb545f3db518b344d778e5c9e3164f7ca317b3b5bb1d99fc79906d38b7d6032f29d1d58bdb262916d3f769189d7f1536e36c05d0992db54ccd4e8b15b52fd1346d5d4f19516ff5d6a5e7df4a89af4f5da3402b88fd64a367ab1565275f28ed9cd93d3f1b2f299b1c8db7912063157db8af1d5ddab3fe691871af8b3b23183595cf5a9d23f347992a831c8b16af2605241761c788511b6530552803d217d6317a9358f12615243dfa978bd528d55d1934196aa31a8988cf1a2d8dc53925788322032f41486b21c118d154c58a35545516f72e6fc10363b32c691f1b49193dc134d31f0f1feb374994693ae5148d1f0d2eeb4ce1170937df15414a4115294f63183bf02f1607412165f319ed1cf3b24936ad753d7d77189d9c358ecf715f4ac5e41735417d3bba7dc1e732ad2813e6ada4ef14e3abc5ea85631d170956154d6b993d98c31fbb7a276fd72659661d37031bef5d173d9d7e47bd5f3dc958552cb7242923c9534154b318c731216557401b955d20b11e6d433917331bd71f0f1e4958ff1ead928775fb28674b85166d1693e027f07982f9687116af316716398f4b1c2d615737f7dae9297593199e23c8571d99d2b316f729211871512345af645d2e6f5dadf4a3e48ffb933ab751b959b174b11aa71fb558ff6983346dc211808d22ed9a5775772f7da8296fd73cf153151d75722f2ea53dcf305b14b11f7b66f5ad455815769f19db827b75bb1e0120c33a6dabc18c891f67c8e734d36bef6493aa57205179c9c289650ba0211aab60738d37d74d18675683653fadd1158f293f85a5a0ab3aa9af574b59e819e0f399473f91
private def qTab9 : ℕ := 0x2e0d281b94c344db1d711c73e6cb18df26653bc3697154b36ffd2029640343ed1c8b1fa55cdd7a1125cf462522e1507140433b712aeb7b37b735cca36a7572d719972a899161fd3131c38bdb7039ae4949376dcd2c095e319b27fbe31a1736319257413b615724af1feb92bf481330fd1e8972435eb72c77f66741e7615b260b2a6bd5353d7b1ab9215f4f6740f7a8b54c2d71695d67e1bf38e11a17bc03465d83a7357773bde35fa5c54dcf2ff9694941ab8333b07d1997cd5b22211ad7540d4997d93921597fb59ba14bbf24c54ded854bb62fa0f1c7ff18a78441276d6e03416b4bcb4429363b4ce133a318b92fe760bfb3edbe8def9f37612ecd37a3609dc2a74ecd77d54df9198157b52987d9735171653f6887e91523c9310935d54c8d1a231d092383d2fb77f943575b97af337dfb92abf5cf6073969d191b26c38c536bbd544121f1684d3a131f3942975707704fa04f26352861605f5da3269fd14120e38951215923bf5c7d3925f223c82749e1477180bd92417db734918bfd6aa31fd3637d891b3085685732b3da7d1e3d72a3296f57a11aa737a35ad34c73279d40874f879301850db0bf37a980778405a45930ef1afb3d4340df574dabfd1c131d1b254b4c6147dd1bd749df356f486d5179363532772fdd3c53625f2a55a021220f3ba518c131737e351bbf96efe869481da745a97f4f49b8d53b211c451c8b230b60793fad263b9f776cfd7fafcec933cb413f4d6b277f28511bf71a3f7c49e68d4d8da2792e572629263b1dc53e331ac92f29a86d65b969bb67cd3dc118c148073b813c11417b1951595d7321f8a11b051e4faa95f06b28314c2d3517ea2f20e3560f38992db5230b619d239538334bb3bf8d78d355973df3eec98ce33f3b92ad1b3b314343bdd17d3f5f6f79326bbb1f37df23e347353c715f6522e5317f811d3df3ed07a6e7421f1949353383b1430733d39bc51a112fdd2b27696538a7f92548131ec1377563d98353f319404319ed5453298381192bf3acab1fa51bbf4603431f42dd279b7f158a0b7f79da7b3cb5269f2c3961cdea4d28d946b11ebb354146c9886720b93cddcbe9a0db7b9b34c93ed788f3eef140b12ff53d3322dbb96332ed1a35bd9b3a635bc9ddbf21f537ab6265335f70a58acb5f7b79cd54495dd3328d9e8f5c393e0539dd18ad52277f87341937a35a95d82b3e113139ae138b9123d5565d2a97ce997bef90af1d3f75d11807ff07624191618893733d7baf4dc91d3942c582f944a549ab1ea13ba7664db9a127e31bef66cd19ed61e163c1478917bf2a73eb813b1b328d793f44511ab95633ff2f565f287518d13e41b11195bd22b760f5ad81fb1b37a9811d189d462555b722672197bf335d19386f18c71ad520b12f7d66b91db78687566b472f30b9277749b57ef73b9b5d672b7b1b23bb6de7cd2ccf18c1364dbcb97bd36c5f24bbaaefadd1e75537df2eeb19a92b69d7b1d32b90072fe78df5d973e0f92c57668b67df1a054717686b37f1582b5ddd5ed91945860f7115824fa40f41cbb8f9f36733ebe7612e2d20e74f8126c9ed593b2d1ecb975d4fdbcfd13ffdb25b6a07af9f83331febfb1735335b1f1da797491de129112c1720634c8d6c2976b7f4631df55cd15245ada5963def1ba757991738d72db32c3938658c1dcf07927d32a7f463f6eb24b57807e80f1a7b621d19fd217d4ed79c97531d20ed5957e48f5cbd7dbd76df44836d2b90075a778245553d38a774b1181324d969d32c693775244329ed32ede39f227583dd80ababd7748d206329472351417740a962ff9c237b2b7685ef7123efdaf53aa9e14331d547cb66b9c34760cd54d118f52239653f19c7831b3d8552156221198134456d0d321729234a23c32582cf259746cf2cffaf9949df18552abba05b378d28d5c07d4b0da6c941e72b8d4d596d3f2e071f75d2fdb5ed36235f356511236b41bd1ebbb2d3850d1edd1bf71b2f1aff3a1f93c71a2d336b5e2159e9c3b538999073e071409124d9266fc641274d47711b7f8c0b296929873b711f391f51e20342b59bc591c1430f9a9d3373529d2ecd243d4b59538fba071afb98417019514741b7a061413f36d173613379cdd91dd7ed6b85a324d92ff5d0c1b7d335719043d48125971b239bbdd2591a893b712987348b59db1ae332b33bd728134a1d5789a4631b592a6564c732e9fae766b5467f25cf37df6b05b82d22678fabd483321dde3d93f71aab2fdd48e52309258de329c24b29bf2291417b907350b71a2d6a8d725551a12b973347d4e143ed1ae31d239ce9dae91f392f7d588d6d5db7556ef37885dcb585fdfb4d1c33eea31c991b2faa5948552ea529d770e5c27bbe8d39bb8a4f3e0f21852285d62d384b1a516929b1797e051aa7872f314bdcdf18e55f3592ab3d735117bb914c21374f197937491e6d5c7d28672ce141bf1fd32a1d3ab727c5634121af602fa1c3315d41bd6779667d33795989ca07863f1bef314551174bf1bc832807963b6c731aab9947312dcd3d276b61ff680318d7a7e3319f86878d716a9323459c7f232972434bad6ac953db271929475d13e171ecc9371b3ebd44232cdb6f0d2b3dcac354613b2328c19a5572c71f0f247924fb2b6f31f7963516c365931aa7169f84651bd72ff921852a137d6389d16d2be177681155edac453aeb1bd1991fe93329d51c7343a9c9e3a1ad430fdcf97c314f631c8d34a518b92da92cad2dc57a9319795f0936afda239095aa6bd7d11a69d1715c6fa5df6ae71bd964db1fafb79519eda38761ff20b17991358fa1b7
private def qTab10 : ℕ := 0x5bc98c173a155da3229feb85b2b74c55683f258120ff78a140451ecbf96150fb5ebb222b3b5f804b79d556d560f51e13763fd96d3341946db15b321db9a7a577546b5bc9e2fffbc56e89a10f239557473c1f6f9d43a55d41f8b72a135cbf9faf973326351edd2fdd2eb76209221b1d4128072263f5834e379355550d9f435ced2519258d62d7d117259f58df254f428955a944db1e95e4199f23d9f15ea5303729a126c381af5491c6b91ca539dd78dd1c4f5e45b58d3307f5512f57e6216e29bbedfa5bb54bc14577815c4dcf5552eb467fabbbc8ef22edd8bf23c92627634fd42764c7c40127ef31098dd968111bef2bf9bfb9d34b4bf11da5a8555aa386094e5f21dd2a7335e7510d27a76fa33bf51e17a7ab2737f0bf263b2983628d5ffb215fbdbb97431df936e3fabde58b84e31bc5ed1123bfc293260b24173b2d20edaee35f478759cf655e8b205f279b4f817a4b4d054cf120ed448fa64b6193a2238a412ea37d3b28bdca39422f31b12f29259f1e9541bf98a7545f502996d184836aa35579416b276b335f8ce9210d345745ef23dd614ba10b20512dc7217321491e6d1d8752733263a3a9675ba3e51d5d50d5ca39de5b26d5cb0379c9bac18f1d35332e19f74f299b4c67565f2ddf62ff4d95ff4d222b77412fab49735f277ded54716c9bd12f7e2f375d664d1b2f69976ff11e0b7dad64f1bf3928ed21c13c29204d58731d5d775d9b93b4492d61374f91f36be15527230be6751cf3621728bd473534d37bef6a2bb7131db72f29b69b8eff617959453c6b548f81bb1d638d79c9e33e8725434e91531d319f4255335b3b2142974177f21b3fdd2755974972114d81a829de192ae33a6d1f9131a93419416535c31e957a5925f75083250720b17fcf23632fcffb2f1c091f3996a120fb3b23954b2d0746c9b4dd9d972dc723dd8eaf315d83213ee18bafa2831fff6d7f95e36f17244d78fb326f1b6592877b3b42859f43775f70ff27b9c371e2bb7dd5a28b6887b215e1611b2373937e35db1d254bb9a71c8b446f4db16d2b3139269bbd5f8909801d636733a143395a29366b90e929abd19523c58dcb53ab3d8580bd37df32f9368b35bd812f2303a5a7634370a52479e801240b8d9b2665457fcb05244320c51ab9416b346d66d11b55b57370511b4f420537f3a91b23352275546d441770ff45d99bbd4219fef52f835fe3b5a32aeb222b52452221f607df735a0d20e759edf3c163b332cb20ff1f0d1cb572958c39addb3277280d8db5619df1d532a73c652f45a83b82bd2ba3a7d128319af7336796e55bf3b0cb31ed875b917b860fc1e744db8015457ddcbd539521fbb6b11ce16c5934c9232f2ddf86f5422f57a12821874748796bbf3b81282151119f6d3455b2b71e17d661d12d2441e76766eb2b97d17d2309cb0921c1708d5197b015337f3a153ee19f6d551b54195c898ce321f52773e869c88fcd49baa1a2b3395b61092e0d30bfca9d25abc6596d0fcd5b33a337f3441738719fdf48477e7d2cff5e1b31399b1796fb5d05e1cb9247c4c9f9375c6f926b522730df54f783ed2e5721b55135da5f32171d953835771b48b948e5b1734df953ab9ce33623c811db853c893d7bbe2536e92573b46b2c591d3f1aab5f7b928d6ff530952ff9fc972ea5c4a52033c9af22732da13e77e98f27193badda77597bd03d383523a79103baa3660746a96c5b55e73d375ad3bce1e29d4ed165218c27d02175eb3f652da1204d2eb15f33605f44452dd34133689f4ed161b51c2d26ef759784e36e334f872c69444532298c396d397bef247d273531b126d52ae3c905fe415f5d37a91a7d326be70d1a514451a6932dd32e7984a91cf91a7b2ff9cbd11b2f1bd1b9b739bb503f1c132e93feb3d9251c4f1aab88919ebd3103d6af35e7dfc31a9347b11b7fc81d32b72e073dc136052e97754d701989b3a56dea6d9faf3fe944c9325962d51e07eac73a5b29a11c99754d267b2b8d19b1403fff2b6d7b6e9f8dd381df1ca3d5b5c7d590256f11b9e72beb97a521b3a7c968ed52c726592b6d366182b5281351a141933dabce157f8dea85c70dc2cf20ed591b7a272e1fb69f91f12429980b73df201b8d91c3bff4ed7a9fa24343b546399ebf2e251f5133d31f851bd74847e1ad54b3a6cddfb79b6fa7b9411172e32b4b1b6539e5da0fe4eb4bbb57d321e5a3b737abb22dcdc1470f53453bff2e2d2eb124af33672eb11a11be2732f3364f3b895a4d3cbf65ad73df76df19b52fdd61797441422325ab4511fcc524cdabfd580369bb59211b55864dfa13686babbb53e92cff5e57adcb293fd15d5e0d86e95219456137f327533ea13635454122634c4b22a31c738143c1db6a692ccb7e297e5526151ad5824f6053975d890b43e1cb99777133b9f607281bbfdd31f7220fda0b4159286132cb5aa92a2f6253fc59a24daee33f0dc383296525bd1ff322039bcf8c5d1cf92029569b2dd32c173f7d917b7e5564a3872b3d1f254b276b6e7548a18fef34e124b5b56f3bcb763f20ffaddbc541416b1bef40eb70799aeb1a935f57834d55edd0a33b9f296940a32b271ead3d3fd28b1d69c97950fb9a251f9d95351931d9a58bff5f33b5ed329f358ff6ebcb03dd871bd71b25f2ef3b5398c333673cf7586d3cf138c5ffc76d998cb12303a83b38c97ded635f3f3dbf0b48473afd2bfd234551a191bd314344294c2d2c392a8342836a3d8c9f2ea51d7be629629f756b522731f744452b337e793067cabb481d810dca9d30011f9dd7bdd6873119365955b7635f2afb58f1ad5d5297
private def qTab11 : ℕ := 0xd03d813b41bd56758105474be45572d9538f8edb45bb4be52b55eb3f3ae5605f22752c41701fb1191fd3cb054243eedf3e293e4172d9c5755dfd21851f4b3a6d6b27521f5617a7e38425a0999ef928db3acd80655cc32fc329e99bb14b77b1b38ac7296930cb4de1202798837faf984137a9380b58d530df49e5204d3df36227e5757e71a4d15d6552ff56338bd9ff8b991747edece73925dc616011ed41a0e527b3b26d24bbef9f59752da9c2e33ca7be25269b422999ad41bf20273cd17e674db12a65676f95899725654d23dddf6724c55a9ddf4b35774eb351a780bd4e37ae711f39b37d1edd5e13732b23c5690bc5a13139464337ab32351f491fbbcd81946d5c39b9f93cd11df92b3dfbc545ef725557471e133cdf20c33f0d954ba153637f52152a8346d580d729ab40dbdc5147bfc38336b9819baa3b2605241923d5e6299ab741bd2bcd241998e34eaf69bb36d1c5776d0d3d7944db65e35707cac34f873e6527731f3946459bf91e71ba41e4c73b1b9ff531b1892dab7127ef1d3531d527a74735296f26ad69d3b65f310964f72531236b659389dbc72dceb746c720c5553d92d79f8939ef4159fdb71e4993e5f35b30d1ad53222b268f403fe1e58ff92ba33929fc95e77fe045a765336b1d993c71273721c1994130673c172add281fb8cd51e37991484724413707419323e32a978699725554c52fc371cbee192629552bb105428932b768d12335cb9f8c99264b39832c35354157a1566b79016b575713b7cb9e1750831e9530d7e22b21c77b7184139311f1376cf5548f3c01341920a1792b6df7534ba46336bb3983fe757b1d464538a7fa2164092ab9268124fb40216db188911e13b01b43a5b2ff1d71364f97b71f9d84cd268324a195ad364d90c1629538e1552b68ef3d0d2309285d2dd3683bc773ba2b41333f678d29742d564bcf5f2bfd7b5f739379a3a387275531032e6f56ff9319e0f9d531af752a973ee7683935413bf535517efbc7a53c1fcb0526b3402120b99bf9819be42bbdb377b921d75b498d0b819de869738d485b8861c07d326f52db3215ee638c39285bfef56439668bc7cf80cb27efc17ba2b38ab3bce11fbb2903b327cce932a73745f563238f4847c0b52239a49b64a3430f5e755c0be20391f124dd20fb9cfd3a67427351c139b39025374f2bcd217d6c8f551bf0716c2b335fa65158552da9745d6f83af5d4735253130fddb55a1ed2c393995315d47bf91f9beb1988774fb3aa54b131d63c49946012419ab9d811d972b3037fc792a898c7b4d335f999469260fcea541933afd85f9824358f1f563594ba141554f80d7b119f941692fdf735bb1215bbc23c8118e694f2d2a6556d58cc526812a6b84f1b7d3b7cbf1076065368f30d7e629c13349e73a633a15357b4f49b8135abb7b1d1e95202d668b1df929052f271ec560853daf4a7d855d2221774b292331194459db67741b72cb694720ef358dc0315c752fcfc1e799311e0b7b1952a5768531c39b5930c7549d39bfdd7d574d7895607379af3d1f32b31dd7d811df138e7f7b713b03204784771d7553ab7705c509a15392f33be3dc31e2fd1efd2e1981313c5b2e338d4173ab25bd341939412cdb1e0144c91cf9d3691c991db35c4797d94fa5ecad669b32cf3dc12f052e39c51b794bf0d38e7320b1260545f7259de327224b2dd3374f235924d7253da58b4f8567e5457d80bd758b243dad3f22bd45777c81578940b128bb39bf3e3387b36c8322b7b1bf1c8b9185a28bc437bfb97859ff8b594d5dc13d43425b227324b531731da52db395e39aeb20895e8b1f996db7240b2a2fb57346c9a0d97c0735992e071e2fc4cf2da1867d52152af12da9281fac574c01fae75633ba41fe95221b1f512ac585fde3511e71279ba52bb6e3baf11e9526f5f8f97a573f0b3b45483d7e6b1e8f8cf33b899fc73b9f2a8bee67b4b520ed5507d2a73eb944bff485f7811bf75b495f5d25f7b90394a56ccb830b9f3b968f1f9d40f760f521e52bcd3dab3fe9cb055f77336b35bdb71dadd192032c87a5e95e854aefa5d32e03ff0764db33471c193f5932ad8c8943e73bc343e1f529619d410b6f6172d72f83ec29f01f88932e6f5f95ae2b47a5403f32ed6c977b4f71cb3067349dcb9990371efd56397be96811e1ad2383f3fb78a1782bf3412d71b38120fbb3c5c42d23bf617927536b1129a76a918851c137629f469d486b4e17abd371ef4d41c4cf3a5b9da58245d21ffb75fe03b659d1871ef74f49824325ab3401341b3ff1594bda0928ed7dbf3e11909d5d1924d9258141b770792c5793b52f4d2d1d2d3b671f4d599203762146a9dcb7410b8bd51dd75383bc3b526d701f738da931299b2eebc32520e7bfa132cbe3d1f455c88ffc79ebed56232113a91389b9457d1ba754554a817a5f3fd326b333f188eddf73f88d2aeb64c72345d23588914cfd35bf361123956f8330675e5772e35a2fc49d380539eb2c232965d289d823800f747b2027e54b2ac57e7126cb8b211ca3c27d39a1226373039e17b0e176559ab72b99875b61133a4b5e1b27c54a0f24fbcca7840558f9c49d9bdd794b1ecb1c091da53481614b99af28211c811ebb7cdb21f1f2b127b9856fb3e14133e9a1287565932141bb6978ad1f4980e74a81249b1cb5204d9fb386ef1dd782d56023340fd88f58c77c1bba7d6d31f21d8245233362095179a3e5da1d1d7b9fb33b4545afaed18a4f7063dcd5452bb5ff21fb574d860f3d3f44bf2881b465ce21f07168455bc9591b546d1c8d63e929879635bd5f6f8ff96d54e9
private def qTab12 : ℕ := 0x2b31289fd91b483d568f79576899421f2c9f375d48b9399569172683759733eb50835723cf55e2aba897e3637361555b43e73299abc165ad51d3f241e7e9771b2a014b0d57612897474bf4af8ec73445644fd099526d6d0f3f3d746b364d2ec368b1264b2fdb363789cf25d93b1b6c977e0190435da3429d2ec15eafadcb97b17b77221b392fa87d6c8f73e5c1c381594b598ef74badded7429d7589220388192e3720a177d5430f6443f88154a9da5167e55b2b58a934af68d7e831501dbfe3a4237d1b25ab8945e9332b4fa7d12dc76d3fb8c1fa999bc538993ba572436209988758c7b1e5dcbd55392b999ef5e071337379072501629b4a1d3a51876b55972ea5d1875171d17774abd4dd3dabbde3446fb381b17f3bd1cd8148a1a81d25cfddab2c7752136ff138e124fb88372e373b2d26055dd74c21f3fbc6a12113680979cdbdb334452e1924c5d1693023909b939544f9e4af56b13899bdebb10538338bd5cd57201dd1ff867525b120ab2dc7611be1594243e91725f725ab68ff378ddbafac39f30b33474159d82b5a2fa6739739b4494c2d44d7305527af20e724d98ee732297e47b8b7f791568dd45f3c4f31d5a22f47391fb527d1700fb1b3bd9b844fbef9cbd127b3955724193121622139fb22733ea175d973c9933b92876e95b82b21e9af3383a7474d223125e130676949446f6bdba8a945af3b9f20a12b4f6c973c53f93b8cb1efb3a1ed5fe3902364098047e2fda4f3742dc51b54413cbf24cb357742f12395cff14483260f4c1baee9217d493d345723f36b5fb6593b9f50a1ff9de5752ed3d235bf4d57d1a2f7937360797aa5413b21f1a22fa759f155247f52a5fef35347b687312120e7e09fa00d928dc72d55637087213532cbe2c92d4d3bcb360724d7538169477d4d4423ed374fb73551d88f402b32ad248540f92afb5aa9cb9f58a32fb33833463ddf8553232c232b273db5a24779cfab9d357140f9d8f52a4f2fb3d69d5e492b6f74b7803f32cf283f3199f001f3412e576e7535e7277336e94459246732b7b6473235275533ad72718cf383a79509955fa99321dd35c3dbaf74fb2f8331432ec3df13cd49399146275639b1bf39bfe357aea7393d36f7727153ab2e1f817f259792adcac35b979f7d7efb42e32bcd377f4e0521dde4c7220f1fbbff2f31b1470fca4ba7d143696c357e47a0b58e752fb3ea5f9f914eb35e074e534339310923e323ef3f672dd3c3e92e6f351d2a8b40eb26cb9f6123f94bdf56ff2065f7bb206982b1259ffe413b233fad820922b7f3735281357bcbffe60993c7d235222b5215916786a7b62ffd0f4e3d6ae7a7d14bf736238fd58423a5dd2f094a8134bba0f31f8538d5d711a17de8333263a9bb6e45793949d324a161576bbf2c59a4ed2ed325f7b051bb6dbc8f2a01f9257bebe2573a6d53db808ffb7dac4524bb3f91a0c92bbd65217b4fcf6137f3e02db3a5877753f32fb324cd526dc8939bb18f53ec0b27351f975dd35491362362ad74152ba933f15a1736351ec558a98fabcb092fdbe7cdb00592575035286185a370c343ed3c4f236ba6514d2fdb9183dd35a1fc97594d1f4938e32065661df4a920b92185b23f2ae3788549d3f367bb4341cb73c925d9f2b9ff0db1f1683fe36925318ce31fe799413a5bf653307124799cf12a559ef9962fa10fdff127a7c5513bff7d1dc8dd52c72a97acab571333f13f37954b388f930b8413735b36376e9f2a73db256efba7b12327e8376f53aef596d35fe3988387a96221229d4c8d9a919b8d5f3b1f392d4db0695fa1e96946f9a88f263f4e374ac33e874a812983280d5f63cd3d3dc121fb77413079a86d3c6b1f85881b4d1b33358281b82dd933e96965ad925722b723e354352821fc01518ff223d9395567a729560f4339dc49ea35d5135135e2795c7dd873f02bb1a9467b712168691fbb3e658e8d3ed76781591b90e947174031f7b123f9912791d932297af9acf730bfeb81d7a15cc32149ab0b224b21fb22f7ed957741321d2b27763d9113a2bb4be35ea52b3d7441d387fd851f1bd6856c5548973c8520652b6db45ba0c959992c9f44092ec36065a3c74c0724057bfda3e7650b671353e9a97f2d1d91992333760f1ecb31ff7b3b7439a033232923ef3f5f412128bb5e2be5a3a79527772f099c111f0f440923d5340f399581b3a6992da936e349e72bf3be21263543332c57e81b24d7a7bf6dc1eac533ebe6817c193bf541b78be1d5c73f373bd12983800b37df73bdc6352fed214f5a0dded7268132155d4190c1cc91204d2443568f29a76d3f9d61a8d744ab26dd28977b17d099abf1a8293c2922f7351722919b278f8d341936114f2da7292e85d02159ff2b7b31c3539f3a035cf9394d27b973f32501970d22e52da922ed3bd1207d23513e1d586d3ba5580f28751ef7958f778158aba1052b7bdd23ed952e0120296c83280734a534e1bb4b22dbb2c31faf2f0b3565a2a9ba7956237e798bbb6c8fffefca73d23b20e3881b8f3f1f979cc133ad8aa39037605f836569b51fb5bed920c3b43dc2ff3ed7580fa26b4bd923a7349792159e3b50292069260f2a13560b8e7320b145adcac92345821f241949d3ebd5a1ab21d72a6d878f4d958b572b3d1f395b19b5012d433ec9d811637d73f33dc13cd199953383665b3001f751881f2a6d259d416557773c29ebb763ef43f9962f41bdf877266f1f7b7b17b27b61cda3af25b130014997ddbf8eabcea78509624151b9793f82f1636768112bf3bcb940f735c34135551b55074bd9349d3b89d51343ed3775
private def qTab13 : ℕ := 0xa5e9438d48199947636da10b35e72c87c031283d7a0f682d7dfb2c9f317352eb2329264b96d36b276f8f91672b31a91334a541593ba582f13d192f29e2fd5c39963b3d217439bd4f6fe3b3cb4b772f4dd11723c94205dc9d36f76fbfd77b4b258c899e0b28d57f337f13802362ddadf5c1dbfa979e2df8dde00531a927738fb9abc17303b9035567eaf55c2f7489774b51b931b132cb3c5b2b3330d73dabc07d7fc33edb393de68147ed26594739341359bd325d2bf39bf9f74f510b2f8139014369801d5dd3582db2014bf123c538574ded3b3936e934ff296fc371ce7bb1f189ff3e57ca737a59401b614bbeb5727f341b23f3fb3f4ee94c3322e1295dbb5b4dc9cad9e8334e5331278a5b3df32ce92e335f774d2749ab8f233b712b6d909b29832cff6c91844f3173353bbfcfc3d32ea5c99df79d230b4c67854f510d5a9583d524d924296ae74b595a3b6d617c199d3d24fb371b2a977bb36bff7d8d5afd3f672a5f2f759b2fefe936d157d33f65289f31dbb8a554fdee19bd0d3491d289566b4f7b244125f951d323a723ef7b3b715ff877534784914f252225c81d276b7655296f6e1556f3d283477d70f94b13ee4f2da9ba5f27b93b23a1054c672c8123454ee9492bba5f3c5b72d923f9586dbfd5ae495b8768d754fd9bb7a0752da98eeb5e13461388fd24cb9343285b3d7b72fd486d597b50d57aedc4eb220f3a1ff4132f1178e5293f93d73f7da31f902322e54417a56d74e1b281283f59ff27b358a99f7dc13733c16791dae739014963824fcc615f5dc1bd33256d93ea7196ef7f1937012c233925f4df86c3cf7d5cc3adf96ee32d07ff5b3d33947b582d54612867771b63413f8b4739406ddb31c86b5fc5d45fdb1165fb766f624b564de37d34553bf531615747c73932755e857e9d3b816bff2fb324fb8663d289b8f7676ffe03259f30ef80a573f35cbf4445e0f325e156b122db5e2d22a3903b375d28815399281f283d5d19275f2303b819b34538412beb335f8f836943f4633551d44b675165c558f19185392933253ebfce936a7b73e5a9ebbc99289f6ebf3cdfcf3bd23bc0bb5cbffad92335a469af6dc115457d8e798341fe8f3a7957772867571f417b24797853ca8d2ea5eef12e1f8015afd52831607944ab5f7b9ba7348b5cd7540daac968877f4b46c94fbb273765213f5925e1467b2e2d6719f79d7d332b4f29652a894bf1d32b66892fcf7b1d4283a4574e9532172f6f2f456109c99727af71153173c3652e1f518f224fd5c174dd9c65276bb3a5b5af6ac93c43f7bbf8ff7af9b3774ce7a88f6c5f3983a04f2acdaea7ab0df2a758b595395d0b4d0526276bdb420583a7885141bfb7d3e84fcdf16d0f4dc9afb7263b3c1fc763c685b4bf58ffe20349df4d6b599f5b2b570121c1358f4b0d9941834d771b5c6f3afdc6974d055fb33835557979f383b951a1eea399c78c272d495c7d3aeb4e5faca92ddf5a3bdd1592ad5cbfd891433774fb7faf47ed45773ffdbecf3481501b833f3e2930cbe4173d7b9b8d44adf4a383d55c1d521541f37edfd493d021755f3325b1f1289758d539292c355723d1692bcdde4f7e9d2231279d2b4f871772cb9b1d957534132d1dd015e593269b33d3a6f7496dae6b4f817f8d4d9521a16dc185d529e342537ded4ac3cb092149364d2333514943edf25fb4f746274067453146b12cb7337394e17907b6632f7dfaab34379497215952c32f454c55406729238cc597d32149f25f5701e33b3be369dfde0b33fdaddb24dd30df3bb9f48bbe6f3463b387b1a983355bfd6737467b4bcb2c59a5973af37dedc02f917b5315ea6d2a65de4d2ce3495572cb2681f5dbf043844f56893dc93139a88f747b43075f3b751f41f95f63b4bf3c01795d27e39bbdd9b55c0b3a6d3275c509c5dbc86b463dc93d397d45e35da9ed2f794b76c37c3798c3c46139a12ccbb8af9929c133eac76b9f20c54d9be9d79c2324c54091310375897b714553fde5d68788edfe4138c98cf3e6397c49328dc0d9cbb926816ccb2e1f73c125cd78832b1324f527a75dd3922fe3c5c14575fb4c0f51974bb3fb7559d121c1d745917b2735521524f7c5a7280335c3446f370131456f0dc3bf95b1a9316e89cc23d50d5471378d5125517958f9a3e17d3b840545552b4b83536781403f529727372ec17b3b2669a079ec7b20ed41bf2777e6b7cce524ddd2e347edc39d9bcb683ffaed999b5a11c9d94c6149b56b05217d211337dfd6c3a5612c0fdf2bc01352b19d019247666123bfd82966cddd69fa13711565e3832d83ed220f65fbdfb76d7bb4c778d34a875551d3eb368fe653654bb26954ebf95feb6390c139eb47352e0145116ca992ad96ef2861276dafb735814c0d20b12c1796c1ce4dc0ef75fbebedd261f9e936373ae589b992e7741bc17b43339931f02fe25b2c87e8933dab5c7d67cd21fbae4d3b392c81d9915a17864d62ff92f339bb5323830b30cb35e73e33356f33a12f756253513525f7783d8be14d59f13d219780dbaa4d81315e8b4bbb3173307dfccd20656b95dd352a835aefa31f8fb922ed8e2528212149249b3215f0d95fc5e995dc61580da29b2e1fb8754bcb8dd95171ef278c6f7f19aa17f04ffa3fce8f3d373d1fdf8726f563ef66b530cbf8f984917a9bf9cd6ac12513bc83792b364f22259a25a6f768ef9eb34dfbaabf2bf94739671f394d2aebfe693ad520ed75a152455cc9ffa9b201402573abbbcf8c892d4344513f59742d52612cadded17993975158a394b525013b5f605fe0d57fcd7969a52921f5819d8617
private def qTab14 : ℕ := 0x336b898146792975d98b69433c4399d78a412ec34b07f2932f836785b8d535e72e19c3d3d7cbd2c73091b9a7529764f9269bc4bb6f9bbcf353b95a1f735729653e77ac158f9f4bb37c3135775b0fa9eb97f73bad2d1dd2e3a7572d494b6d2cadd8d75a135d13413557a959e3da51ba0735b759b337a9bea9ecb92d43da5d66b9df67bbcf970ddb55af4f538f85d58eb1dae964152ae35f65bdd131213d1961c9db85ee09b9f9cc8b92d5b17355a96fcd6da55a1f57e5ad05bd6b30a358f16dc1580df18d43a5453133a3e0f345552ba9b39b48eff679ca37bac197cd44add6852e9dea71295d25133b03b2bdb52d38d52c8724f75b2b443bba29af13332b4cf3b39b8a4928d59e178ebd9a9d963ddc315a3b57e562093127701f7ef7571344452ec32fed7f5b78538ad7c8a138659d3d5a85e13161f134d33e3338d55a7f49636b2d36af296f2d3bf2db348bdc6f92bf2d9d4efb546d28498ddf3599ecc9c3cb335f7a9f5e4569837b77ef933f8b36af4091f60d30cbd463814365f33cf14e9bb03fe39f329f7e71ac0929c3f99d276d3e112da9dc3fa5533a03756ba03fce659eb3520981c737d53161c551569b2593e93341213a6d2a6d490dca8d7cf7e9a12f45280737d54db19c5f2e0dfe2f4cf1b249f535290372cd8ab52ce9abf5959f352d259fcd3184e36f7940bd51c1b82bda0fb4c18cc54717336767035f659acf4f854ad531a95bfd2875392f24cd58a344c937a3df0951f7be8bcdf7d84d92c58e258bfdabd7bdef7e9bbbf748f7629bb2492ab96d3fe09f5243504764493dcf3565570b326f450559e97f61c7e128bb534733cb2c772fe7d60f263f42293e2927954d1b468b60df93dd2d61385f5c51249bca093b9b3dc9881f39afbe5d48196f3d90e9399b986fdc274d952635cca3f22343c743e12e376037b647553d45135db9321730a9283d33b9878f329f6f1f417b33834db1b393f071b98da88f4109dd176e174609ff6535bdc509b579513570875917cdf75c4b51c1883de4ebecbfcd09916133a16cf53db586c3f6072b6fb345bd177e553e05f4bd7b8b67dfb747b6a541bf505340454c15997d817f2bfd57d3269f28ed8b2127ef454157e530b93109316d24179de7885165f361879b6f3bf5758b60bbd26182093419812f410b70c32813279bf9614d95f30b883751a333fdf1212d3b3e2fa2d724433c718c9929edacab73576f8fa4cbbce1305b2a6b48012bcd78074dc999f1a03f4d0f686b3c853ae1401b315d2987c979e423c2037cd53b5f378dd685d55f3191420579d562a5fa219737c31731c34c1b4e19e6834327b449750776b76fb5543b94e72f41534b80d753f58c39a43b41f32a6dffa7374f290574b16ef33df33eff2a89772d4555bcab62416817a9df7211f2ef9467860fea6d521f7faf4bb5e27589d1445937d52bcd99cdd0cd2719615b3a2b9b512cad671f3071260b930b795d644fc8b75d3da69969d32af1460353994d0fae8bb2c3819df87144173b9f4339d94563c546f9399bc6b9e61d39958cadd5972d4d28072737e4eb75f5363741bd602fa1ed27d16aa3457db08d395b98bfd89167df2c9fd62d8c4771cbec6980ad66312a652d4d5f33276b34ff585d90374be97d332f516f9b5227d55fe4315209ae614813562f3f4153ff2f83e39fc91135515f7b539f46e558d577e9560b2c6949696c8f5345637f6cf52afb27af28bddd6958552e975eaf7d6376c3dc9f577d3491e6b79a4f55a9c9cb60d9313953f3546dba256217692f42853e2f6a6765a5690b5111241794a53eef25f76d932e57ed2f4eb333fd37c9acf771ef5b87728fc9cb28df39919e0b7dcb64a34e199b2f6c3139294409630dcb87cd572a898a4962ad4dfb41e72e6f78bf4dc989517d4527af78d9963d4b6572ef7f619cd72d49d3a54d9569713079393d5723892373037255d28b42d372b39f6129753af3832d470f68bd9da94111385798b979f352ff53e92ec12851a27da3a5732bc17926d55e577ea756392b6dc4334325973369c145a33d7bdae95c29fd5525072cb72af1acaf671f427dd397aa5950d5351731279c119b957bef9e33f8638c1d279d274d2c8125e131735f3387472cadac8b7ce5d2b3d82f3cb530792a017087ac8b2527451340ebec6f603752c9496dcbffcd93a6cd303b2ff9d6c36c5547dd3cf7cc8b428579d56a67ae594b65c1bdeab988fd7a93393d85ff615541efdbf74f63c767399b624b25f9fa13bf71c3012e2d5171517980a57f432905b6ed2d61680333a32ea368e127538365478351c14d515eb7844f393d6b93b999673144233d73a83b6697906de79145bb2a8946273229da154e5f438d463392215b2b299b99e55ffb683938052a89501d24f5a3ff50d53ee185a97e71ae67460975eb40a326cb47178a49715958c182332903a535b9634e793c016d25a2a99c11269f8405b885335f92a19a61f5034717991796d371053eefd21fb1ddd2a363d95a4df7636f2f384142436f616f9b23bf250197873d73bd8b2d6535c3d2bf2e9d4c07f0a9aa47dd87bd4f29a727b3c8dbadcbfa974e677d772ce92be72e19455330715dad86ef6ccb5da3e593b53f279b85e1689f264b8acb397d5ddd22a3373f2e3f8285d405621d50b727d1394d90b932152983a691ec4d7fb59f6163c15551594b2851831bc0d38d41fd31238fa907d235e9514787f80b46c786d73f678df564c1ba554bb5438b8885847729473bcb33cbce4d5d475c87b3775197502966072329e0f9fd6f3a6328d5f01f39912b9725bd551b2c77af2bba17efdb
private def qTab15 : ℕ := 0x3a794b3bb08785a33b53823fa6df8c3baa718fad41ef3f37832d398b561779b7cd81771b621db6e18d852b97640372c7518f8f65574d4645db6bf88d6f7d2c8151e32987c979a529314b55a9b1055b01e80f371ba4e1952d8f452fed31092aeba2d734d3280d59e935c3308532632ff94cfd465d510d4223bd8b4cf12f11438b58abd0699d612c9f46c729d740b138c5368f2e5b9e5fd0992c0f43afecdda7157c49873540213e33782b64436983e5a3dac992712c77689992474b135f35acaba673675b541197435245f60d7859358f529d4423b999654b4937a3f17a59850d8ff932b7bbed416bcd935c477591d17da9bb8b93335b8c0b2a253805de41b0872d899efb39aff7557c496c9b5675d187ca7fb5996f177a9b4b31e68f3533b005ed8b30e53bcba1adc5dbea8590e9b4c79f2f363739958a19a9dfdfb726f579ff332f659372c72f573fdd2fcf55ed562f51f72753addb96a1af133bd1e74773e7f0bffbb77d4582c794099ebf5db9a63d664164033a036227dfa32b99431f6d5d630d5a1786758ed354f7359b3b23d6d9c95329bfbeb1802143cfd823bab5283d451134137fc34f812b3d90df346dd2e39d273d336a752b6dd9f12a6db7a92eb730c7bfdd5f6537f753abfa6d2a6dd0a32fd14f63c5955dd7308571952e393c35f36740316467489bbe757759426144838d0d4f193e33dfb76d99fca743275a13689f58c131c33dabed113055368bb5af7bb34d2f26ef53158ecfb7d3b93b67cd28d973e56401a057d187a83b303b78592897be2792833e1136ad77e1a9b17e61f42156832da970397a15cd3f477197a54d33f38bd661467faf579f057af5b903658d2d61843b29e9685990af6ee93acd597bf6377d9fe6953acd534b500341932d4371f52a4f4223821f892debb764ab26cb582b2d61aba7489b546d4de1565f56ff66738fd5754dc40157776b93317f5e3149552ba5c29fb2132f29dcb742e3273556b17a152a8b8edb9733daf5e135478751cb443f4b1f2b3f384b6217830bca758ba934558ab33847eaeb30cbc9d99023e831f02b33f14fbb6251275f2ddfd17d59db271932b32ccb66f5fc617895b5e73cf1c07d335b4f815125429d2c2fa80bcc43ed07e19750ef91bd78832f0b667dae6bfabd7d452ccf56719953ba412d6571c3922f9007d68780ff59f53229d3fd7eeb8ca7664d568f2a5f892d3d2138cfa3af3ec55eaf4847c881c1373fd37de95a173cf7c9dfdb6b5b255e753e65fd9f28d99f8f300de97b44172ab93b81508340db703954c5314ba97fce4d431fa4ed60bb316de8752897bc8f7087792b30592a6d35e72e253a1f906d2a89af575b253cf77ded3a79388f7ea7a1e38e254fcf39dd268f2dd37beb5d31c41fdac9e6758df750b727533a673f5f8d71954b7e0131d541f35ea55c7543254e3581df892d51a181bb57c52e5bc07f6c5f42cb90c5684b550728c1373f8bdbc24d78a12c41351daaab4d2fb9ef881b83e7a2293b0370cf29edf7b198c9832126ad4b6d2fb355d944adc51bece78bdbb46b719555b1585bdd57d17727b350ed3599a1ab30c7ba61c4f1864d4e9b8fb978bf315d4bdf2fcf56ff59ed8fefeb3f3be1443f4609ecf3a0db80ab91bbe0172ea3e095abbb97eb6ac1bd9dd4f5303750fb300da4c32a4f6f856c774a03e61ba0df2f293ed727e33f375395326f52b198a7c25d7bef319f70876c91468d95e336d19463413352612777c173f23b2b13b2c7ba0dba07cb716c7d722f3bb946cf8d37b8eb31214d2982b59cf1b8cd44c93d7b33fdcca771fba6df5fc5800f267bbb9d8ce92c41b449a9076f53c03b510d2fdb6c9b535d4d954e4fd99f5e39582b4937e6cb4e85b52d475d9c2b5f7737a3c277cc89a4b94d29eeab6d933b39e537443f3f8bb6d7e68fdc2759e325b137d53a1f3023d88f2f094be55dc138ff2add99c7281f2e035beb961f569b84777393a1e39e515dfdb41392ada2839b9fff71404349695701546dd549e3d173df63b3470fe447a6e7acf941f35b79961f8f2d413f429758f955e7c37feac54a5dd9a928db27ef2605394d42533ee747cb336b7bef2cb3b9472c9f2c57ef9b2f6f44fb631d69d37835bbf9c1372ce9a10f4e8b9991ae4f629b67133f7934a5491fe75559bd2a975071b07d5b87a5a9b53fece99ef966896e937e413a13de4d84473259a83b2a8bc119d7b1350964154067854fca5bab196553673f4bf1c40137df29473e41b8bd460370bb8a773631fcb55803bce18ab3c18dc3a7566b38d53aa92c396a7ba0db46c968034c216053665b2581e3e12ae372cb2a0147174dd77603303b6863f79d3a03d20da2d1433765adf3af3cbf3cdda2d77e61f743753d8a41832d4be3fa99a31fdecd43575453c6f18a4f4eb56c7392035395919d441785ff6b938cad41f9944f35a1ca7396a7438b29bfda1530fb2755743ffc954c0f32cfa2a9a231c3652beb6c05ff9d4c93332f2bfd2b3dbcb7c92fcb036439c54752812b335419d9eb40f75cbf4d9b2d1d34373941cff1aa7177b98f8d8369e32339ebc49938a7922f5d67e1cb6f6198fb595deee172717939e2c14b59328dbf87b2ff50b779c929f38ad14cfd68c561878cddb6834b49daf587c5670338e32a894c2d2ec32e8572258f4b9f53a07971335e2b75fb273534bb32cbacaf7a1bd7b15873b939420745135bf1618788435e57c895b03f5b4b98158e7f2eb18b0d854ba0ab730d5ca7a39f4ee92d072ea3413bc3e343696d27e8694111e8a95aa149e1b387c8294cfddef129e3f175b5a3325d405d85a93991b8cd
private def qTab16 : ℕ := 0xce9931455a954903348b7f153b9b3bd7a0fd425340ebc1095bf158f17039386f826f2db54a41383565395eb7d82334e17e71bee54a033c89399197434109f74f79cdc39ddbeb2f296ae762db42dda7b9d2597fcd2c3530ef47cb82b180ff3c0d5441521532cfcd6376334a416e339c5fa829856f6b412bfd305bb839403177a7b8c754618f1566e32c93fde5b4b56109af33a837fc01bc03dcd5769f329f33eb2f113af330bf7d035d31fd6d3299aa8d7b7763776b11c2a793d78e1556ff81192ccb8fe1421f98053b712f83e46df6ebe705574d4c0751793c6b7a5768edb2d3f8e7a8fd2d658e8db7359df1e6297277bb5b2e936cafd2bf521b2d43300d57b54a5d575ff5518ce9c6a971fb5c2f4223959b2f7db66fba258785485b6ee93067e8a54ea165ff43af54612b3dff0db069cea7321d2e93da294f63a10b470f2ea3fa13ba2558bd991f5efd46333659d247fa21fd9930852f4d30a9555b66c58945f67f341b51a7c029a561637d8fe13865569b6d3fc13390c134c9467be1294c795387c0b34919983bce933745c86b2f4d2dc777d5c853843bef2f67df55079b9fa129353342533aeb2fdb512357236a673bc39829d96f7151c8d56ff1b0877a93671986c55c7d706340a988edd991c1bd54c589096ee9375d43579bf948b97f8d824f4c07b0b18819775dfe9f9bcfabf1e423298f33ad40f92e3935ef51a3483d7e6734d33b5f41354a0f3d6f719570f93a519e5351f5385ffc73490da0b7f9b9413f3e3360bb7e912fb3c9bfea89742d577d76216641d4952be7d597e90b4bb358b5747b2ac53541609d2fd150039aeb59b39d27741ba5df529334d32bbd6265306782075c75e93b47ddad5351a1ba41bdb3e4197d1b355143af82153cd132c92dc790b976dfcce55c3980c9d1715ba38e637ef7b1f1a4ff51cbedf74a579b51462582f92a6577b3444b64f9429d62fb3effede597cd480b5e13b4b5353b72072e573a2b986b2bfd9c2fb5ed71ef871d3eef9bdd5d19ca93b1d328db4b07abbbab0569972ccf314b8f154751b2a962275a114c8d947b97a5f847eec1571f74b97ed32b9742c53119f72dda29a279b95172076b8938d53899b53f9a137faf644992c3aa1534e1cc8b85f9312d4e35ac09d973594d332b5deb3d1f328d9e23766f3217368b3ebfe6ef292181af46337d45e917f6ad410b7b4fe1c1b48b7885a351a9df37f195cf4c55443f32cf72f5e7e9833f6d998cdd7f3dc289ac1bfe634f2d343774a73d9d5827655780f52c9f6401931f39ebfef3588db3455ad34db1b3f9ae23b9d1358dfa214dcf2cdb762149e5f83579b7ae134e53f8f95957586d2be787852e9d4339556329a194977b192b6f58ff63efe1cb5aef2b6d83e7a29b2eb192a136f7c6cd5623c2532fabfd9fb45ba3afa0e5f20f47c3bb5b79d53c3537df7a939d9743afe219376135c39b63bf392e1f3059de4d55b7f871b573570b661d484743378675919d36b97cd5883d5aefe401563f937372c751353661fa9932b3ab5b4e1d5507684572774729bb432db35e1333f1a9c139ef5e498293753b69713cb572cbc02f39e548cdb1f5c8a14a6b911338b75341a021aa5d930b775d2db32c9341cbc4ebc575c56f869972e348554223bd35c8273fe9eee13373f03550b749e12c773ae1e4e9b14da6933a133d9d75b57bd383dd7f39292329a1817d95bdbd3540a9a65199adefdb9e3bf0a356ff3d6f35d56b5f5aa994a53cbf296550c968d7f821358d642b531ddca96409c99d9395917bb5a3f4995a1f4faf39dd285de1714369401b8621c30138b75e2db3eddcdf73934729c103c85360cd2ec136f731ff632f9ff5f8055c89364ddcbd6a932ec3402142cb9c9db0b1eb392d8965c569a3890b38e150e3aac980653d9190fdaa472f4536d128d9a6bba53b4b659ded6ac12d7171db58a3335b37ab5171296f3383e9a13853efe1c29f9da951c1568f4325307129216d994e95b1a951496a4b357db9517d9f52275d17bac143e78ec756ad9199bcb7a2c54dfb3e0fe219f2339aff6b1175a1a1532ec128dba8e5b7d342e3f35b91edc7ffbbc96c6564035c333edb3091c839c06df9e94ded8b21b9a746cf5abbdf5b29054e5f3b9bf863285b2e372d3b3b113109efb3e90f41bd43af5e73f8f941332b3d6ee34b3135098095c9e38eaff2bddfab5213281f31735b974f6d969d62ff65b932b796a74b1fab016697a06197b17fc958d5373feb61ff49e8e14505388f5b1f77e93c53768b9841430f474b5b2b2b99285d3d339f37f44b2ea32e19570732f93071406dc665c5fb68b172b331a93995e0d55f95b5bbf63528df38cf44fb2c3527e37e6b42cb6f65c2532c877fb531f759bd2e9dc1ff89fb3afd2c81582dc18135815347fabd57a947e1370348cdb91b749b6ca128db6809319145d95387d549b9ef616f3effcb056a3ddd2397d35d47ef4d8ec76cb328dfa039862f704f51a73aa5616fd9a932294031ba534ce7fb2f2f4534f1a39f78bfb165eb098d015da997936f0d4e1d29ed279552dbf7ebb8075d6d35097e41d9793a1f357728d976f14325af1395172a13ca39b7353437f1fd2897290353953dab970f3ae5a4efeae546a97393ffa989ef481d45ad3f659a7f77a7c1734ad5d52380aba5df7895836fe6534d65501b63053ec970197589cf0be09fbff32fc365c52f51541331b12e6f2a012a737a5f4e8b759d8dcbbd712e37c98f3c97bf8d5815a355815366cd7b17abc59d01538135dd6a8d2d9da9dfcf89863f66c595b132d158553aa57ea732f39bf9b8932af1d2c7
private def qTab17 : ℕ := 0x48e5548f6f612c59750738b786392faba6ffa3ff4d81a6f1b599c3c75a9d9fdf39eb86a574154459707960658e63dbaf49973c0d962ff5833eff3a1f49dfe8ed7133bbc9616f4f19b8c768edc3b583417ebb7aa1bf87335f2c59353ba83b8ee7f3fb6bdb3f37e13589576d31ae615e2bf071701fc3bfa715a8e57af936ad4bf7387183dd3fd3ddfb3e2fd5496c9b48556ceb4087a6cf2f276e95cd9faac939297b555a954025891bcbc3a04fa745cbdd38d72f0942c5bef330fd708d61874c07c8813ae573ab6a4b314588fd3c4f6f8f793fdd0f3001b31137f7560f96d378ad61ffa98b39bf92c538a7363788cfdc85403f97c33c5338d57b9b5b8777a76df77e7d3d9d5b3d3631c7635435c7d5838fed6b3dabfc4f4d055135a15393d72d4d6193bd6139fb489b30bff56b7dcbdaf544098f69ecf3e71798fb735b7b3565216db72e6f4ccd675b67853b23999550d5335b81313605387185d541358c4739ef4b25eeab30915e856a75de6dd0ab32592e2d88435a13306760df43af7063366d9fe5b8cdc77f2c398fd539a1645da10b4a6b321dc0112da1478949e179a34b074c4b6493d4f5e61b59d13fad7bb39e233215e9b9d495bb43d91b91f14eb3694f2ba9a795c43747ed89b341bd4423cbb3397d5219d9f15c775cbd2fb38cab5b3d40eb70392fa5dcb56ef3cd49944f538f5a776f9b7af592578eb1336b59b3665b4ab18003769f67192c9f4c79ea5f53ef7133ba2be4475293395ba5f78bafb5d5e48ffa21856fea43b983480bbcd1bf0bf03552a5d493f4853c2968d151973581397d3d974511dabd9ef9c133c1cd7b196ff554eb87dd7e47a37b4e17399ba98b3059a0df409130915e2b66019805460339794739715fe2d3bc7784114193a2795117b39b2d71610f69b36fe96a3dbe076f4d58d33e875fc55da9c47368ef2e7fefad637d62179c49ac612b55397dbd179f89385fe08fdd3536f72e7fa4ef3623959b2e07399b5e454fd9e73d531542e371c384e3391d4855fabd329f3ba58f8385873acd65939e878b91a56d38ff2c93e3e1d9738ba37879c3bf90c5b047f11579a32b4b87c573bd2e392c358d71560b38993bd73a1f2e39e10164c1cb093551856d4771341b326b3d33493d374945c74d6b42972e3344db481d6109b26d3d75a805ae4d877191c1a039ede5f47f3b5fca9f309575d1ef6bf45588eb3a67968f3e1d3fbfdbaf4d294efb5c89768b9da573e72f056b41815f7a23c2a77f3df6dfa37b3acd8bd5c30197d92eb72e976a9149dfd9815f57c8a15e073059963b31b19203636757b558c1518f8995365939a7c4d33cc74c8d8f597c67c9414e17438d3b71ca073215fe1dd7dba3f132a784237f3172439d972f054fd952ff3607bc99b40d4067635fedfb8477d29d3c358d853a6d44dbc221de3b9cbf39bf38ff399b4a394aed61574897d2a384e3357ddf334c1537ab491ff3413103887b582b502937452f579df1838fbbf746c7fb9355b1c691c55f8eaf33ad38d5ed95c5c3368f78976a69ba79bc8fe375317fdd5f5675a3db8c8f60112e979ca3a4572bebd44b5c51b8d5610f52c9521bafd5da7dc2bd993d36e348efa39fe3116d5d6439ede342973a5b457fc7a53e059883ce4da349883765a133cb44f9a061ecc9711592c3f5f959e98231926bb9932d49585b685751a1c011b999c71b6a3d2add7a573565a6918b57c5c3be6f72b3952155078e698ddfc59ba09df6cb2f05da29e94b5003586f4a0f895759f3413b468d595dd6e1d169df5595bd4409f47f2dc7a0792d4d694773df55fd5b2b4337d4f5df01440b4c1b40914a412da93b895945c96bfe2f62d5398b3d338bbbb99332592abb37759af32da98f9f7151aefda3a94561a8c73c0d2bf9d709650b758932b391f9856f6c5b477d4021b6295c892b133145b7d34d8dc4015293ae2336cd2dd33e0567373d9780e77f63328d31d5e4013c11671f89efffd94165b31d4c7936312c5984914e5f7621dac35b4b3f3baed143bd36d12b4b582da1c3c8e7359b4b133a5192472f412e3f9e5f9d97d0c1504535655d47a231a0216011b5df5f5d3805a5f7c9af3dc981bbaca972253143ced7661dee4f2f4d71636cfd7219755fa649a9bb669b474b2d8948e58d85e9178d23f3c1961f433746c771ad8aa3305b95b9616fad4537a98cc5ff714b3b59214ec16ef948193eef2d1d84834a0343a9b66f99ad752538cfaee954c5bc33b07bb21f3c71c839760fcd3f4ac3beb7ed1f30376b933c972c87481d36b95cbd4c01915145a3bb272db579b18df5b6b13ee7e84b54d13661e9699787bbb1bf7b364f2a976fbb510786a5d5fbd5c1640330952bf3a4e1329f979385516d27501df4bd397943373b394c55452b3d2d57e5e4a942734bcb4627397dd565c197cdc1cd5bbb696601ff8f65fb36e92e193fd3e70dced7356f4c993e5790532f6f30ef521553812ce358c17925e995da5de329b6394c735d174bf17f33448fc51d6aa384ef50a144db535d2ae3509f93e53d333b5970c73ec551794c0da457a52b2ff92aeb5d4f45c734af3ec9a6c13059c1ff3dab679185a532c9667d2ae390e9fb3f4c8d2fddfa51fe8fd96d2fab4679b647586d6037c6356bff3dbb32b75597df735f7b7a6945d931d53ca755f32b2778599e33b6598ef73bd7585d40dfae8b5dc16965ab013bd7d65d857beea3b2018e638639d56537df89115903571f3209546dc1bd49693c65c6dd72fd7ca3cd67d50d3059d06983b9585de3ff7e012f7d4223a4d577d592a140bd608588d3f377402148137fc97af56113
private def qTab18 : ℕ := 0x615be537b3c5dfc732b73b8147a574ab78d9a59d554f30c72ec15c4786c54511bd61acbd8fef81538759a1879cbb6b594adbe323999b6e894dc97051e831642744bd3001e71f4a8777f976dfafabe60974b77957cdd959db4b31332b3ff1768b70ed3491d559954b988331736fb5d6bd5d05cb65e753ff2f3f3b9d153841786d7a4b3c1f8b93e37751473ad5ada5aef54a5d8cb1904f67bdbf5dada1cd159eb3bf6b83d7581553812fab4eb546099cd737f732b3fc414159a6cd6e4537abfc977bef62a5690b5803335b4a81ede5e6d5bd17e1434bbfea4de131ebab62d5cf7da7c9be7f3afd4d277ca39221aa833299300d408781598233d535c4b7553d60bbabbb553d37035fbd86a5b80fe8a55a1f975b357b9ba78d798803562f8ddf332f4b6dbea98a23409197154955d6a546d5f293933da243535d553d8ddf3fad73df44656b953b215d31768b59b1ba53555ba985e4498d9b66b54eb364f73a4b510da65d3b9f51f5585da7d77a11f8052fc3cb71f7f18441349d2fdd61875675a283642b3ed78f596449ce21d69d7183aefd69e3e5753703328dc829cbc366eba993810d398340873d376bff892d4819d2b36f85d8bf4a4558a940bdc3e3314333f143af32f33119b9a73cb5477d81dfec5d64755683952746f99efbfabb77b95f11eab343f9decdeb09e1efeb3166b96ebff7e7652f94e7fd31c9d9bfe35e272e978225475158f13a513941386546a97d333599373fbecf36118a4969df2f41b11d4a87645d53f531a9e1bff38ffd31555b3119dc9d3b45d5b5b5ab630d3ec9476f72778015b8af35bf4fbb6fd3909d703971c96db7be935dad307d623b534b46b1995340bded373b89a3c78eebe3d136ad59f53fe95d55e575328d88856989463d47a5668b673fd34b457d37036073be21468baf75f3c14d277721a5115197f01d5873d0ff9cbb5afd5cc9e0355a7f53fb3a0341775a1facbda715460970ff6f0d592145bb6c599bcf30e5483db14150454faf994977c56ee94d2759e99efb77a734d36d61709145f7615b351d875b470f6e2958732fab373f7877a075986bb17f53db71ef440b6965c7e156d53f593ae180ab9e876d7f5b2b559755399829a6b5b791c3e93df3b53f9fc76a4b30a3d62d87c5b2153aeb65e34f2de035474d42f13173d9793b1b57b57edf30012ff9ba177e5550c982f18c5399cd3e238047dd87327bed37696b59e3771ba62544fb42f188a5392f413bebb1a8e5c149b1bf95e9b6839037510b50779bdd793f4e794e53481d35175bfde68d370730292e5b5e7354378923a32b3b5fbe07b2c34bb3cb59b8bd611b2e333367854b38c554a95c4d9fc159e95fcf3b9f982f7aa537453ec358272fd16113931fc10936114061be092fabeac5c6eb380543a5690d430f322940f7b839726748f77f393001a4593fbf694f753d7183ce8f47716c6585dba699f35b7b1962fb3a6339dd349d3551e6b73e57358d2e253a2b2f114e4f3ea1d4277439821f9917d15772cb40df818967818609861733475ba369299a8b3b71867db3e39557f3d747cb6d2b7d39d2c7e7fb65fb2f819b9ff0ad6ebfbbcf32b3687154354d272d6158df3029902586b77e71c461521b2e1fe43b9f533235ab0b6317831b3d73683bd2fb6ebfff1d4417b8c13cf132a797a5f1a55125927563c5616f489740b7f01f684b53ab729bf0773a137ead732b7baf57afd5314d8d99915dc7a42773e5492ba4d535c34801eb09e70549e55f3be791a88f6f83335f9cbf33792f4d341b98c94d2f4ecd2d4dbc41357152eb7e2b685d7a5f5b3d733d2eb12f6f9737856f6b9543afb5df9355f563745d94e7f8ddc81d7c1b3469f8473b9b90737d3f9e5f44c92e034997833fa7c9314534015ffbcc0d586f4561dccf8c6fcf3b5c7575f52cffc547f49934c94067bfe3c313ec5dd235422947e1580de1714e1739413df3b7915a29b57385a9619d690b2fe74c21ab0bbe9f64f9722592c568ff46d555b7da3fc93dac5b62213cf1ef9365e34c4b8939aa81c091349de621926be43b7a0f33a19b27fd7b8a197ef7e61d52e531ed98cf5abb675b368bc5db9e519c2be2cdf67f718786f5d1bd8a852f05b28b6553ca25a9eba9393145cb597af54b253857970f317f63778a5f501b42dd83213e413fd3391d49df658dabddc86b4a7d5dddd4953071f0f192d56cb35df1f8215f275aa934c92ed3badd6c9bf499e4b5360569e346252d65ea1195ad5a0d32355bb175e5411167bd950989c378fb2fd15ad3a26b747b6ffdbdbb673f7dad40a99c493071b76df7694fcf7fcd95b75c6f7d1bc0ef4bad686945553c718353772da07982f1c457871df6793bad5f474291483196355c472ecdc311610955b1736132b7363564f1f20fcae54b0d6c5b831b3d3f69bb69478e758c89f517624becbfcf4d445385a954198fb3835158a959173d0d8d71cbb93145686b6b5945af3ba5336b74e1507142b55d65454930fb71056e3b629fcbb33c71c09170572f11b249ed3d3f79d825577d337f7bb3ca73392f9b176e4591dbc88f5cbde6299f53fa97e915913d303bac2730cb4193770344bf7dad45612f838dcb6e7bd7b3655fd7a72ff9f1a55917843baa15e23d715d5c0f6745a3a52c3965b998c98fb732cb9397c3133be34193d96f9715774b8f69d2e960d9d535af095fbdfd6d326f4bf7467b4efbd171477d57e5543bc98f51e333cb46d5d5918015396bd93984f753dbbfb95d1750358cf333a13551bab55d3da2317663a2438ddf2c3983e7a6514f67bc33cea7d4a52c69a58b4e794409586f
private def qTab19 : ℕ := 0xdfab91db454170ffa153399577594c2da3db65934e4f5a3bcd81389959b13e09e6e96cb3d28b830b332bac27e6c5560f694983ff903b517144295bb158b5fef575a75567e61d8ba346c9754d72c7f04fa4ef4ec13e65c2bdcac99c6746a99299b27bafcf40318843587bc13764f7a26ba033f0e337f3e0f9b2d37d755b974a2369495cc3a04f6fbb955fa88fb477501d4c73871d462533eb5cd7503fefc36c83f779307d77ef3dcf7a233d6f4fdb6d0dff8b4f076a8d3059cb6536533f673f416f7d811d4723346dea11678183356d61403f32cf64013299c6a1f7d36a939e3b4409d211317f535d800bac098e737d8d43697b8ba5df7721823f6817b6396983b59981b3b7efa6034f7b364d30297d756073631771ef6fcb9c2f8cb1a6cfda5ff02fdfb779ff4091c7a5d1c332c946e5e65746cf43f9cdf1a1ad335f43e152619bdd45e330b94b6580775e218fc99a616b87337337f14a0f692f7685e07be8a9e29d660792c5553de63f4fa56467bde3b74747dd2f755bf1f3af54eb8b9134556a87496ddca938b7fe5751b93fbf7beb850d588d5803771d9d153bb9721158a333fd53873c353fad84e37f3d88918d417f33be2167c1d8ad41f3e07b58557b3bbd17a5e3c25385a3c9e38ba3c2a7748946813e41ec29668bbd5f6965b8af59e352ab881f8ba94a6b64c73c658ee753fb3e3336314be3f2bf3d375f3364a34bd972b3949f3a79dee3c63566b9352d834158bd7aa59d9784234e1df8d1b69fde41db6b4423d21163c5be25ea856bef3209cbc3378dc7c1e70d40453e33908b6b9544fb52a54f7b2ff95ae5c371439350d5477debd55da380e1a6ff83dd453171d15e27446f4c3387dd3ec94609443f855140b7899bcb598eebb0873a3136cd

private lemma hChunk0 : checkChunk sieveMask 1000 qTab0 65521 255 = some (732101, 855) := by
  decide +kernel
private lemma hChunk1 : checkChunk sieveMask 1000 qTab1 732101 855 = some (2139677, 1462) := by
  decide +kernel
private lemma hChunk2 : checkChunk sieveMask 1000 qTab2 2139677 1462 = some (4295761, 2072) := by
  decide +kernel
private lemma hChunk3 : checkChunk sieveMask 1000 qTab3 4295761 2072 = some (7202861, 2683) := by
  decide +kernel
private lemma hChunk4 : checkChunk sieveMask 1000 qTab4 7202861 2683 = some (10861549, 3295) := by
  decide +kernel
private lemma hChunk5 : checkChunk sieveMask 1000 qTab5 10861549 3295 = some (15273331, 3907) := by
  decide +kernel
private lemma hChunk6 : checkChunk sieveMask 1000 qTab6 15273331 3907 = some (20439329, 4520) := by
  decide +kernel
private lemma hChunk7 : checkChunk sieveMask 1000 qTab7 20439329 4520 = some (26355911, 5133) := by
  decide +kernel
private lemma hChunk8 : checkChunk sieveMask 1000 qTab8 26355911 5133 = some (33029281, 5746) := by
  decide +kernel
private lemma hChunk9 : checkChunk sieveMask 1000 qTab9 33029281 5746 = some (40459849, 6360) := by
  decide +kernel
private lemma hChunk10 : checkChunk sieveMask 1000 qTab10 40459849 6360 = some (48638791, 6973) := by
  decide +kernel
private lemma hChunk11 : checkChunk sieveMask 1000 qTab11 48638791 6973 = some (57573721, 7587) := by
  decide +kernel
private lemma hChunk12 : checkChunk sieveMask 1000 qTab12 57573721 7587 = some (67270789, 8201) := by
  decide +kernel
private lemma hChunk13 : checkChunk sieveMask 1000 qTab13 67270789 8201 = some (77725591, 8815) := by
  decide +kernel
private lemma hChunk14 : checkChunk sieveMask 1000 qTab14 77725591 8815 = some (88929229, 9429) := by
  decide +kernel
private lemma hChunk15 : checkChunk sieveMask 1000 qTab15 88929229 9429 = some (100891061, 10043) := by
  decide +kernel
private lemma hChunk16 : checkChunk sieveMask 1000 qTab16 100891061 10043 = some (113605573, 10657) := by
  decide +kernel
private lemma hChunk17 : checkChunk sieveMask 1000 qTab17 113605573 10657 = some (127081411, 11272) := by
  decide +kernel
private lemma hChunk18 : checkChunk sieveMask 1000 qTab18 127081411 11272 = some (141313411, 11886) := by
  decide +kernel
private lemma hChunk19 : checkChunk sieveMask 319 qTab19 141313411 11886 = some (146010451, 12082) := by
  decide +kernel

private lemma pock_chain_covers (x : ℕ) (hx_lo : 65521 ≤ x) (hx_hi : x < 146010451) :
    ∃ p s' : ℕ, p.Prime ∧ x < p ∧ s' * s' ≤ x ∧ p ≤ x + 124 * s' / 100 := by
  by_cases h0 : x < 732101
  · exact checkChunk_covers 1000 qTab0 65521 255 732101 855 (by decide) hChunk0 x (by omega) h0
  by_cases h1 : x < 2139677
  · exact checkChunk_covers 1000 qTab1 732101 855 2139677 1462 (by decide) hChunk1 x (by omega) h1
  by_cases h2 : x < 4295761
  · exact checkChunk_covers 1000 qTab2 2139677 1462 4295761 2072 (by decide) hChunk2 x (by omega) h2
  by_cases h3 : x < 7202861
  · exact checkChunk_covers 1000 qTab3 4295761 2072 7202861 2683 (by decide) hChunk3 x (by omega) h3
  by_cases h4 : x < 10861549
  · exact checkChunk_covers 1000 qTab4 7202861 2683 10861549 3295 (by decide) hChunk4 x (by omega) h4
  by_cases h5 : x < 15273331
  · exact checkChunk_covers 1000 qTab5 10861549 3295 15273331 3907 (by decide) hChunk5 x (by omega) h5
  by_cases h6 : x < 20439329
  · exact checkChunk_covers 1000 qTab6 15273331 3907 20439329 4520 (by decide) hChunk6 x (by omega) h6
  by_cases h7 : x < 26355911
  · exact checkChunk_covers 1000 qTab7 20439329 4520 26355911 5133 (by decide) hChunk7 x (by omega) h7
  by_cases h8 : x < 33029281
  · exact checkChunk_covers 1000 qTab8 26355911 5133 33029281 5746 (by decide) hChunk8 x (by omega) h8
  by_cases h9 : x < 40459849
  · exact checkChunk_covers 1000 qTab9 33029281 5746 40459849 6360 (by decide) hChunk9 x (by omega) h9
  by_cases h10 : x < 48638791
  · exact checkChunk_covers 1000 qTab10 40459849 6360 48638791 6973 (by decide) hChunk10 x (by omega) h10
  by_cases h11 : x < 57573721
  · exact checkChunk_covers 1000 qTab11 48638791 6973 57573721 7587 (by decide) hChunk11 x (by omega) h11
  by_cases h12 : x < 67270789
  · exact checkChunk_covers 1000 qTab12 57573721 7587 67270789 8201 (by decide) hChunk12 x (by omega) h12
  by_cases h13 : x < 77725591
  · exact checkChunk_covers 1000 qTab13 67270789 8201 77725591 8815 (by decide) hChunk13 x (by omega) h13
  by_cases h14 : x < 88929229
  · exact checkChunk_covers 1000 qTab14 77725591 8815 88929229 9429 (by decide) hChunk14 x (by omega) h14
  by_cases h15 : x < 100891061
  · exact checkChunk_covers 1000 qTab15 88929229 9429 100891061 10043 (by decide) hChunk15 x (by omega) h15
  by_cases h16 : x < 113605573
  · exact checkChunk_covers 1000 qTab16 100891061 10043 113605573 10657 (by decide) hChunk16 x (by omega) h16
  by_cases h17 : x < 127081411
  · exact checkChunk_covers 1000 qTab17 113605573 10657 127081411 11272 (by decide) hChunk17 x (by omega) h17
  by_cases h18 : x < 141313411
  · exact checkChunk_covers 1000 qTab18 127081411 11272 141313411 11886 (by decide) hChunk18 x (by omega) h18
  exact checkChunk_covers 319 qTab19 141313411 11886 146010451 12082 (by decide) hChunk19 x (by omega) hx_hi

-- Part 6: Exact small values a 1 .. a 14

private lemma a_step_eq (n u v : ℕ) (hu : a (n + 1) = u)
    (h1 : u < v ∧ ((Ioo u v).filter (fun k => 1 < k ∧ ¬ k.Prime)).card = n + 1)
    (h2 : ∀ m ∈ Ioo u v, ((Ioo u m).filter (fun k => 1 < k ∧ ¬ k.Prime)).card ≠ n + 1) :
    a (n + 2) = v := by
  change sInf {m : ℕ | a (n + 1) < m ∧
    ((Ioo (a (n + 1)) m).filter (fun k => 1 < k ∧ ¬ k.Prime)).card = n + 1} = v
  rw [hu]
  apply le_antisymm
  · exact Nat.sInf_le h1
  · apply le_csInf ⟨v, h1⟩
    intro m hm
    by_contra hlt
    exact h2 m (mem_Ioo.mpr ⟨hm.1, by omega⟩) hm.2

private lemma a_small_vals :
    a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 9 ∧ a 4 = 15 ∧ a 5 = 22 ∧ a 6 = 29 ∧ a 7 = 37 ∧
    a 8 = 47 ∧ a 9 = 57 ∧ a 10 = 70 ∧ a 11 = 85 ∧ a 12 = 99 ∧ a 13 = 117 ∧ a 14 = 133 := by
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 5 := a_step_eq 0 1 5 h1 (by decide) (by decide)
  have h3 : a 3 = 9 := a_step_eq 1 5 9 h2 (by decide) (by decide)
  have h4 : a 4 = 15 := a_step_eq 2 9 15 h3 (by decide) (by decide)
  have h5 : a 5 = 22 := a_step_eq 3 15 22 h4 (by decide) (by decide)
  have h6 : a 6 = 29 := a_step_eq 4 22 29 h5 (by decide) (by decide)
  have h7 : a 7 = 37 := a_step_eq 5 29 37 h6 (by decide) (by decide)
  have h8 : a 8 = 47 := a_step_eq 6 37 47 h7 (by decide) (by decide)
  have h9 : a 9 = 57 := a_step_eq 7 47 57 h8 (by decide) (by decide)
  have h10 : a 10 = 70 := a_step_eq 8 57 70 h9 (by decide) (by decide)
  have h11 : a 11 = 85 := a_step_eq 9 70 85 h10 (by decide) (by decide)
  have h12 : a 12 = 99 := a_step_eq 10 85 99 h11 (by decide) (by decide)
  have h13 : a 13 = 117 := a_step_eq 11 99 117 h12 (by decide) (by decide)
  have h14 : a 14 = 133 := a_step_eq 12 117 133 h13 (by decide) (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private lemma a_mono_ge14 : ∀ n : ℕ, 14 ≤ n → 133 ≤ a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact a_small_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.ge
  | succ k hk ih =>
    have hadv := advance (n := k) (by omega)
    omega

-- Part 7: Final assembly

private lemma gap_of_prime_in_interval {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hlo : a n < p) (hhi : p ≤ a n + n) :
    n + 1 < a (n + 1) - a n := by
  have hadv := advance hn
  by_contra hle
  have heq : a (n + 1) = a n + n + 1 := by omega
  have hcard := hadv.2.2
  rw [heq] at hcard
  have hsub : (Ioo (a n) (a n + n + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime) ⊆
      (Ioo (a n) (a n + n + 1)).erase p := by
    intro k hk
    obtain ⟨hmem, _, hnp⟩ := mem_filter.mp hk
    refine mem_erase.mpr ⟨?_, hmem⟩
    rintro rfl
    exact hnp hp
  have hp_mem : p ∈ Ioo (a n) (a n + n + 1) := mem_Ioo.mpr ⟨hlo, by omega⟩
  have hlt := card_le_card hsub
  rw [card_erase_of_mem hp_mem, Nat.card_Ioo] at hlt
  omega

private theorem h2_main : ∀ n : ℕ, 0 < n → n ≤ 15000 → n + 1 < a (n + 1) - a n := by
  intro n hn hn15000
  by_cases hsmall : n ≤ 13
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := a_small_vals
    interval_cases n <;>
      simp only [Nat.reduceAdd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;>
      omega
  · have hn14 : 14 ≤ n := by omega
    have ha_ge : 133 ≤ a n := a_mono_ge14 n hn14
    have hbound := a_bound_mod210 n (by omega)
    have ha_lt_fin : a n < 146010451 := by
      have hprod : n * (n + 1) ≤ 15000 * 15001 :=
        Nat.mul_le_mul hn15000 (by omega)
      omega
    by_cases hmid : a n < 65521
    · obtain ⟨p, s', hp, hlo, hs', hstep⟩ :=
        checkSmall_covers 534 smallTab 127 11 65521 255
          (by decide) hSmallChain (a n) (by omega) hmid
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hup : a n < (n + 1) ^ 2 := by
        simpa [hj, Nat.succ_eq_add_one] using (growth j).2.2
      have hs'_le : s' ≤ n := by
        by_contra hgt
        have h1 : n + 1 ≤ s' := by omega
        have h2 : (n + 1) ^ 2 ≤ s' * s' := by rw [pow_two]; exact Nat.mul_le_mul h1 h1
        omega
      exact gap_of_prime_in_interval hn hp hlo (by omega)
    · obtain ⟨p, s', hp, hlo, hs', hstep⟩ :=
        pock_chain_covers (a n) (by omega) ha_lt_fin
      have hs'_step : 124 * s' / 100 ≤ n := by
        by_cases hs255 : s' < 255
        · have hge255 : 255 * 255 ≤ a n := by omega
          have hn255 : 317 ≤ n := by
            by_contra hlt
            have hprod : n * (n + 1) ≤ 316 * 317 := Nat.mul_le_mul (by omega) (by omega)
            omega
          omega
        · have hstep1 : 540000 * (s' * s') ≤ 350000 * (n * (n + 1)) + 37800000 := by
            have h1 : 54 * (s' * s') ≤ 54 * a n := Nat.mul_le_mul_left 54 hs'
            omega
          have hgap : 37800000 < 1840 * (s' * s') := by
            have : 255 * 255 ≤ s' * s' := Nat.mul_le_mul (by omega) (by omega)
            omega
          have hstep2 : 538160 * (s' * s') < 350000 * (n * (n + 1)) := by omega
          have hstep3 : 15376 * (s' * s') < 10000 * ((n + 1) * (n + 1)) := by
            have : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
            omega
          have hsq1 : (124 * s') * (124 * s') < (100 * (n + 1)) * (100 * (n + 1)) := by
            nlinarith
          have hlin : 124 * s' < 100 * (n + 1) := by nlinarith
          omega
      exact gap_of_prime_in_interval hn hp hlo (by omega)

end OMA.A075343Finite

theorem OMA.solution : OMA.R_oeis_a075343_R1.H2 :=
  OMA.A075343Finite.h2_main
