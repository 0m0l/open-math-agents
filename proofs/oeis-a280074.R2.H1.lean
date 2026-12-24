import OMAReductions.R_oeis_a280074_R2
import Mathlib

-- Proof of oeis-a280074.R2.H1.
-- Method: a table `T` gives the prime factorization of N + i for i < 8, N = 15629706728408103441368.
-- Primes above 2 ^ 16 are proved by Lucas-Pratt certificates (`lucas_primality`); the list `C`
-- holds entries (p, a, factors of p - 1). Primes below 2 ^ 16 use trial division.
-- `sd` is the Dirichlet product ζ * σ₀, hence multiplicative, and sd (q ^ e) = 1 + 2 + ... + (e + 1).
-- The signatures differ in size: N has 4 distinct prime factors, N + 4 has 3.

namespace OMA.P_oeis_a280074_R2_H1
open OMA.S_oeis_a280074

/-- `nd p c`: no `m` with `2 ≤ m ≤ c` and `m < p` divides `p`. -/
private def nd (p : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => (decide (m + 1 < 2) || decide (p ≤ m + 1) || !(decide (p % (m + 1) = 0))) && nd p m

private theorem nd_sound (p : ℕ) : ∀ c : ℕ, nd p c = true →
    ∀ m, m ≤ c → 2 ≤ m → m < p → p % m ≠ 0
  | 0, _, m, hm, h2, _ => absurd h2 (by omega)
  | c + 1, h, m, hm, h2, hp => by
    have h' : ((decide (c + 1 < 2) || decide (p ≤ c + 1) || !(decide (p % (c + 1) = 0))) &&
        nd p c) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge m (c + 1) with hlt | hge
    · exact nd_sound p c h'.2 m (by omega) h2 hp
    · have hmc : m = c + 1 := by omega
      subst hmc
      have h1 := h'.1
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at h1
      rcases h1 with (h1 | h1) | h1
      · omega
      · omega
      · exact h1

private theorem nd_complete (p : ℕ) (hp : ∀ m, 2 ≤ m → m < p → p % m ≠ 0) :
    ∀ c : ℕ, nd p c = true
  | 0 => rfl
  | c + 1 => by
    have h' : nd p (c + 1) = ((decide (c + 1 < 2) || decide (p ≤ c + 1) ||
        !(decide (p % (c + 1) = 0))) && nd p c) := rfl
    rw [h', nd_complete p hp c, Bool.and_true]
    by_cases h2 : c + 1 < 2
    · simp [h2]
    · by_cases h3 : p ≤ c + 1
      · simp [h3]
      · have h4 := hp (c + 1) (by omega) (by omega)
        simp [h4]

/-- Trial division by all `m ≤ 255`. This decides primality for `p < 256 ^ 2`. -/
private def isP (p : ℕ) : Bool := decide (2 ≤ p) && nd p 255

private theorem isP_prime {p : ℕ} (hp : p < 65536) (h : isP p = true) : Nat.Prime p := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1, fun m h2 hm hd => ?_⟩
  have hs : Nat.sqrt p < 256 := Nat.sqrt_lt'.2 (by omega)
  have hs2 : Nat.sqrt p < p := Nat.sqrt_lt_self (by omega)
  exact nd_sound p 255 h.2 m (by omega) h2 (by omega) (Nat.mod_eq_zero_of_dvd hd)

private theorem prime_isP {p : ℕ} (h : Nat.Prime p) : isP p = true := by
  unfold isP
  have h' := Nat.prime_def_lt'.1 h
  rw [nd_complete p (fun m h2 hlt hmod => h'.2 m h2 hlt (Nat.dvd_of_mod_eq_zero hmod)) 255,
    Bool.and_true, decide_eq_true_eq]
  exact h'.1

private theorem isP_iff {p : ℕ} (hp : p < 65536) : isP p = true ↔ Nat.Prime p :=
  ⟨isP_prime hp, prime_isP⟩

/-- One squaring step of `pm`. -/
private def pmStep (r e b m : ℕ) : ℕ := if e % 2 = 0 then r ^ 2 % m else r ^ 2 % m * b % m

/-- `pm f b e m = b ^ e % m` for `e < 2 ^ f`. -/
private def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m => if e = 0 then 1 % m else pmStep (pm f b (e / 2) m) e b m

private theorem pm_eq : ∀ f b e m : ℕ, e < 2 ^ f → pm f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    subst he
    rw [pow_zero]
    rfl
  | f + 1, b, e, m, h => by
    have h2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    have ih := pm_eq f b (e / 2) m h2
    show (if e = 0 then 1 % m else pmStep (pm f b (e / 2) m) e b m) = b ^ e % m
    by_cases he : e = 0
    · rw [if_pos he, he, pow_zero]
    · rw [if_neg he, ih]
      unfold pmStep
      by_cases hp : e % 2 = 0
      · rw [if_pos hp, ← Nat.pow_mod, ← pow_mul]
        congr 2
        omega
      · rw [if_neg hp, ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_succ]
        congr 2
        omega

private theorem pow_eq_one_iff (g e p : ℕ) (hp : 1 < p) :
    ((g : ZMod p) ^ e = 1) ↔ g ^ e % p = 1 := by
  have h1 : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
  rw [← Nat.cast_pow, ← h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- The product of `q ^ e` over a factor list. -/
private def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | qe :: t => qe.1 ^ qe.2 * prodF t

private theorem prime_dvd_prodF {q : ℕ} (hq : q.Prime) : ∀ fs : List (ℕ × ℕ),
    (∀ qe ∈ fs, qe.1.Prime) → q ∣ prodF fs → ∃ qe ∈ fs, qe.1 = q
  | [], _, h => absurd h hq.not_dvd_one
  | qe :: t, hall, h => by
    have h' : q ∣ qe.1 ^ qe.2 * prodF t := h
    rcases (Nat.Prime.dvd_mul hq).1 h' with h1 | h1
    · have h2 := hq.dvd_of_dvd_pow h1
      have h3 := (Nat.prime_dvd_prime_iff_eq hq (hall qe (List.mem_cons.2 (Or.inl rfl)))).1 h2
      exact ⟨qe, List.mem_cons.2 (Or.inl rfl), h3.symm⟩
    · obtain ⟨r, hr, hr'⟩ :=
        prime_dvd_prodF hq t (fun r hr => hall r (List.mem_cons.2 (Or.inr hr))) h1
      exact ⟨r, List.mem_cons.2 (Or.inr hr), hr'⟩

/-- A factor is small and passes trial division, or it is already certified. -/
private def okQ (known : List ℕ) (q : ℕ) : Bool :=
  (decide (q < 65536) && isP q) || known.contains q

private theorem okQ_sound {known : List ℕ} {q : ℕ} (h : okQ known q = true)
    (hk : ∀ r ∈ known, r.Prime) : q.Prime := by
  unfold okQ at h
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · exact isP_prime h1 h2
  · exact hk q (List.contains_iff_mem.1 h)

/-- Each factor is certified and fails the Lucas power test. -/
private def facOk (known : List ℕ) (a p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | qe :: t => okQ known qe.1 && decide (pm 140 a ((p - 1) / qe.1) p ≠ 1) && facOk known a p t

private theorem facOk_sound (known : List ℕ) (a p : ℕ) : ∀ fs : List (ℕ × ℕ),
    facOk known a p fs = true → ∀ qe ∈ fs, okQ known qe.1 = true ∧ pm 140 a ((p - 1) / qe.1) p ≠ 1
  | [], _ => by
    intro qe hqe
    simp at hqe
  | qe :: t, h => by
    intro r hr
    have h' : (okQ known qe.1 && decide (pm 140 a ((p - 1) / qe.1) p ≠ 1) &&
        facOk known a p t) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
    rcases List.mem_cons.1 hr with hrq | hr'
    · subst hrq
      exact h'.1
    · exact facOk_sound known a p t h'.2 r hr'

/-- One certificate entry. -/
private def entryOk (known : List ℕ) (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p ∧ p < 2 ^ 140 ∧ prodF fs = p - 1 ∧ pm 140 a (p - 1) p = 1) && facOk known a p fs

private theorem entry_sound (known : List ℕ) (p a : ℕ) (fs : List (ℕ × ℕ))
    (h : entryOk known p a fs = true) (hk : ∀ r ∈ known, r.Prime) : p.Prime := by
  unfold entryOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt, hprod, hpow⟩, hfac⟩ := h
  have hp1 : 1 < p := by omega
  have hf := facOk_sound known a p fs hfac
  apply lucas_primality p (a : ZMod p)
  · rw [pow_eq_one_iff _ _ _ hp1, ← pm_eq 140 a (p - 1) p (by omega)]
    exact hpow
  · intro q hq hqd hcon
    rw [← hprod] at hqd
    obtain ⟨qe, hqe, hqe1⟩ :=
      prime_dvd_prodF hq fs (fun r hr => okQ_sound (hf r hr).1 hk) hqd
    have h5 := (hf qe hqe).2
    rw [hqe1] at h5
    have hle : (p - 1) / q < 2 ^ 140 := by
      have := Nat.div_le_self (p - 1) q
      omega
    rw [pow_eq_one_iff _ _ _ hp1, ← pm_eq 140 a ((p - 1) / q) p hle] at hcon
    exact h5 hcon

/-- A list of certificate entries, each using only earlier entries. -/
private def certOk : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | known, e :: rest => entryOk known e.1 e.2.1 e.2.2 && certOk (e.1 :: known) rest

private theorem cert_sound : ∀ (C : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ),
    certOk known C = true → (∀ r ∈ known, r.Prime) → ∀ e ∈ C, e.1.Prime
  | [], _, _, _ => by
    intro e he
    simp at he
  | e :: rest, known, h, hk => by
    have h' : (entryOk known e.1 e.2.1 e.2.2 && certOk (e.1 :: known) rest) = true := h
    rw [Bool.and_eq_true] at h'
    have hp := entry_sound known e.1 e.2.1 e.2.2 h'.1 hk
    have hk' : ∀ r ∈ e.1 :: known, r.Prime := by
      intro r hr
      rcases List.mem_cons.1 hr with hr1 | hr'
      · rw [hr1]
        exact hp
      · exact hk r hr'
    intro x hx
    rcases List.mem_cons.1 hx with hx1 | hx'
    · rw [hx1]
      exact hp
    · exact cert_sound rest (e.1 :: known) h'.2 hk' x hx'

/-- The certificate, in dependency order: entries (p, a, factorization of p - 1). -/
private def C : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (68711, 11, [(2, 1), (5, 1), (6871, 1)]),
    (245521, 14, [(2, 4), (3, 2), (5, 1), (11, 1), (31, 1)]),
    (35524529, 3, [(2, 4), (13, 1), (19, 1), (89, 1), (101, 1)]),
    (115809964541, 3, [(2, 2), (5, 1), (163, 1), (35524529, 1)]),
    (123007, 3, [(2, 1), (3, 1), (13, 1), (19, 1), (83, 1)]),
    (117679, 3, [(2, 1), (3, 1), (11, 1), (1783, 1)]),
    (527437279, 3, [(2, 1), (3, 3), (83, 1), (117679, 1)]),
    (123482560884923, 2, [(2, 1), (19, 1), (61, 1), (101, 1), (527437279, 1)]),
    (184271, 19, [(2, 1), (5, 1), (18427, 1)]), (97373, 2, [(2, 2), (11, 1), (2213, 1)]),
    (462911243, 2, [(2, 1), (2377, 1), (97373, 1)]),
    (711411321274834021, 2, [(2, 2), (3, 1), (5, 1), (139, 1), (184271, 1), (462911243, 1)]),
    (153059, 2, [(2, 1), (103, 1), (743, 1)]),
    (1216087, 3, [(2, 1), (3, 1), (29, 2), (241, 1)]),
    (2818657, 5, [(2, 5), (3, 2), (9787, 1)]),
    (134748144082420369, 11, [(2, 4), (3, 1), (53, 2), (73, 1), (89, 1), (2693, 1), (57119, 1)]),
    (48239835581506492103, 5, [(2, 1), (179, 1), (134748144082420369, 1)]),
    (1392629621, 2, [(2, 2), (5, 1), (163, 1), (631, 1), (677, 1)]),
    (403862590091, 2, [(2, 1), (5, 1), (29, 1), (1392629621, 1)]),
    (807725180183, 5, [(2, 1), (403862590091, 1)]),
    (1162067, 2, [(2, 1), (31, 1), (18743, 1)]),
    (1706946457, 7, [(2, 3), (3, 1), (37, 1), (647, 1), (2971, 1)]),
    (158686891875729521, 3, [(2, 4), (5, 1), (1162067, 1), (1706946457, 1)]),
    (153581513, 3, [(2, 3), (7, 1), (677, 1), (4051, 1)]),
    (1112731, 7, [(2, 1), (3, 1), (5, 1), (29, 1), (1279, 1)]),
    (271381738129, 7, [(2, 4), (3, 1), (5081, 1), (1112731, 1)])
  ]

set_option maxRecDepth 100000 in
private theorem C_ok : certOk [] C = true := by decide +kernel

private def known : List ℕ := C.map (·.1)

private theorem known_prime : ∀ r ∈ known, r.Prime := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  exact cert_sound C [] C_ok (by simp) e he

/-- Factorizations of N + i, i < 8, as (prime, exponent) lists. -/
private def T : List (List (ℕ × ℕ)) :=
  [
    [(2, 3), (68711, 1), (245521, 1), (115809964541, 1)],
    [(3, 1), (7, 3), (123007, 1), (123482560884923, 1)],
    [(2, 1), (5, 1), (13, 3), (711411321274834021, 1)],
    [(31, 3), (153059, 1), (1216087, 1), (2818657, 1)],
    [(2, 2), (3, 4), (48239835581506492103, 1)],
    [(17, 3), (61, 1), (64567, 1), (807725180183, 1)],
    [(2, 1), (11, 3), (37, 1), (158686891875729521, 1)],
    [(3, 1), (5, 3), (153581513, 1), (271381738129, 1)]
  ]

private def sdF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | qe :: t => (∑ i ∈ Finset.range (qe.2 + 1), (i + 1)) * sdF t

private def okF : List (ℕ × ℕ) → Bool
  | [] => true
  | qe :: t => okQ known qe.1 && decide (0 < qe.2) && !((t.map Prod.fst).contains qe.1) && okF t

private theorem sd_eq (k : ℕ) :
    sd k = (ArithmeticFunction.zeta * ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) k := by
  rw [ArithmeticFunction.zeta_mul_apply]
  unfold sd
  simp [ArithmeticFunction.sigma_zero_apply]

private theorem hmult :
    (ArithmeticFunction.zeta * ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_sigma

private theorem sd_pp {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sd (q ^ e) = ∑ i ∈ Finset.range (e + 1), (i + 1) := by
  unfold sd
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.Embedding.coeFn_mk]
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]

private theorem key : ∀ fs : List (ℕ × ℕ), okF fs = true →
    (∀ qe ∈ fs, qe.1.Prime) ∧ prodF fs ≠ 0 ∧ sd (prodF fs) = sdF fs ∧
      (prodF fs).primeFactors.card = fs.length
  | [], _ => by
    refine ⟨by simp, by simp [prodF], ?_, by simp [prodF]⟩
    simp [prodF, sdF, sd]
  | qe :: t, h => by
    have h' : (okQ known qe.1 && decide (0 < qe.2) && !((t.map Prod.fst).contains qe.1) &&
        okF t) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h'
    obtain ⟨⟨⟨hq, he⟩, hn⟩, ht⟩ := h'
    obtain ⟨hpr, hne, hsd, hcard⟩ := key t ht
    have hqp : qe.1.Prime := okQ_sound hq known_prime
    have hnd : ¬ qe.1 ∣ prodF t := by
      intro hd
      obtain ⟨r, hr, hr1⟩ := prime_dvd_prodF hqp t hpr hd
      have hc : (t.map Prod.fst).contains qe.1 = true :=
        List.contains_iff_mem.2 (List.mem_map.2 ⟨r, hr, hr1⟩)
      rw [hc] at hn
      cases hn
    have hcop : Nat.Coprime (qe.1 ^ qe.2) (prodF t) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hqp).2 hnd)
    have hpow : qe.1 ^ qe.2 ≠ 0 := pow_ne_zero _ hqp.ne_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with hr1 | hr'
      · rw [hr1]
        exact hqp
      · exact hpr r hr'
    · show qe.1 ^ qe.2 * prodF t ≠ 0
      exact mul_ne_zero hpow hne
    · show sd (qe.1 ^ qe.2 * prodF t) = (∑ i ∈ Finset.range (qe.2 + 1), (i + 1)) * sdF t
      rw [sd_eq, ArithmeticFunction.IsMultiplicative.map_mul_of_coprime hmult hcop, ← sd_eq,
        ← sd_eq, sd_pp hqp, hsd]
    · show (qe.1 ^ qe.2 * prodF t).primeFactors.card = t.length + 1
      rw [Nat.primeFactors_mul hpow hne, Nat.primeFactors_prime_pow (by omega) hqp]
      have hnm : qe.1 ∉ (prodF t).primeFactors := fun hm => hnd (Nat.dvd_of_mem_primeFactors hm)
      rw [← Finset.insert_eq, Finset.card_insert_of_notMem hnm, hcard]

private def N : ℕ := 15629706728408103441368

set_option maxRecDepth 100000 in
private theorem table_ok : ∀ i < 8, okF (T.getD i []) = true ∧ prodF (T.getD i []) = N + i ∧
    sdF (T.getD i []) = 270 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem len_ok : (T.getD 0 []).length = 4 ∧ (T.getD 4 []).length = 3 := by
  decide +kernel

private theorem card_sig (n : ℕ) : Multiset.card (sig n) = n.primeFactors.card := by
  unfold sig
  rw [Multiset.card_map]
  rfl

theorem leaf : OMA.R_oeis_a280074_R2.H1 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨hok, hprod, hsd⟩ := table_ok i hi
    have hk := key _ hok
    have hN : (15629706728408103441368 + i) = prodF (T.getD i []) := by rw [hprod]; rfl
    rw [hN, hk.2.2.1, hsd]
  · intro heq
    obtain ⟨hok0, hprod0, _⟩ := table_ok 0 (by norm_num)
    obtain ⟨hok4, hprod4, _⟩ := table_ok 4 (by norm_num)
    have c0 := (key _ hok0).2.2.2
    have c4 := (key _ hok4).2.2.2
    have h0 : (15629706728408103441368 : ℕ) = prodF (T.getD 0 []) := by rw [hprod0]; rfl
    have h4 : (15629706728408103441368 + 4 : ℕ) = prodF (T.getD 4 []) := by rw [hprod4]; rfl
    have hc := congrArg Multiset.card heq
    rw [card_sig, card_sig, h4, h0, c0, c4, len_ok.1, len_ok.2] at hc
    exact absurd hc (by norm_num)

end OMA.P_oeis_a280074_R2_H1

theorem OMA.solution : OMA.R_oeis_a280074_R2.H1 := OMA.P_oeis_a280074_R2_H1.leaf
