import OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of mse-4756846.R1.H2.R1.H2.R1.H1.

Credit: @bigdegenenergy

At `(p, n) = (29, 24)` the Fibonacci quotient is prime. Each quotient is
proved prime by a Lucas-Pratt certificate (`lucas_primality`): entries
`(N, a, factorization of N - 1)` in dependency order, checked by `decide +kernel`.
Primes below `2 ^ 16` use trial division.
-/

namespace OMA.P_mse_4756846_R1_H2_R1_H2_R1_H1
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
  | qe :: t => okQ known qe.1 && decide (pm 512 a ((p - 1) / qe.1) p ≠ 1) && facOk known a p t

private theorem facOk_sound (known : List ℕ) (a p : ℕ) : ∀ fs : List (ℕ × ℕ),
    facOk known a p fs = true → ∀ qe ∈ fs, okQ known qe.1 = true ∧ pm 512 a ((p - 1) / qe.1) p ≠ 1
  | [], _ => by
    intro qe hqe
    simp at hqe
  | qe :: t, h => by
    intro r hr
    have h' : (okQ known qe.1 && decide (pm 512 a ((p - 1) / qe.1) p ≠ 1) &&
        facOk known a p t) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
    rcases List.mem_cons.1 hr with hrq | hr'
    · subst hrq
      exact h'.1
    · exact facOk_sound known a p t h'.2 r hr'

/-- One certificate entry. -/
private def entryOk (known : List ℕ) (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p ∧ p < 2 ^ 512 ∧ prodF fs = p - 1 ∧ pm 512 a (p - 1) p = 1) && facOk known a p fs

private theorem entry_sound (known : List ℕ) (p a : ℕ) (fs : List (ℕ × ℕ))
    (h : entryOk known p a fs = true) (hk : ∀ r ∈ known, r.Prime) : p.Prime := by
  unfold entryOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt, hprod, hpow⟩, hfac⟩ := h
  have hp1 : 1 < p := by omega
  have hf := facOk_sound known a p fs hfac
  apply lucas_primality p (a : ZMod p)
  · rw [pow_eq_one_iff _ _ _ hp1, ← pm_eq 512 a (p - 1) p (by omega)]
    exact hpow
  · intro q hq hqd hcon
    rw [← hprod] at hqd
    obtain ⟨qe, hqe, hqe1⟩ :=
      prime_dvd_prodF hq fs (fun r hr => okQ_sound (hf r hr).1 hk) hqd
    have h5 := (hf qe hqe).2
    rw [hqe1] at h5
    have hle : (p - 1) / q < 2 ^ 512 := by
      have := Nat.div_le_self (p - 1) q
      omega
    rw [pow_eq_one_iff _ _ _ hp1, ← pm_eq 512 a ((p - 1) / q) p hle] at hcon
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


/-- A shard that is checked against the primes of the earlier shards. -/
private theorem shard_sound (S : List (ℕ × ℕ × List (ℕ × ℕ))) (K : List ℕ)
    (h : certOk K S = true) (hK : ∀ r ∈ K, r.Prime) : ∀ r ∈ S.map (·.1) ++ K, r.Prime := by
  intro r hr
  rcases List.mem_append.1 hr with h1 | h1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
    exact cert_sound S K h hK e he
  · exact hK r h1

private def K0 : List ℕ := []

private theorem P0 : ∀ r ∈ K0, r.Prime := by
  intro r hr
  simp [K0] at hr

private def S0 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (125114471, 11, [(2, 1), (5, 1), (13, 1), (47, 1), (20477, 1)]),
    (34031886798827, 2, [(2, 1), (7, 1), (19429, 1), (125114471, 1)]),
    (632669, 2, [(2, 2), (277, 1), (571, 1)]),
    (158037871, 3, [(2, 1), (3, 1), (5, 1), (223, 1), (23623, 1)]),
    (3199541177846369, 3, [(2, 5), (632669, 1), (158037871, 1)]),
    (468109, 2, [(2, 2), (3, 2), (13003, 1)]),
    (183168243047, 5, [(2, 1), (179, 1), (1093, 1), (468109, 1)]),
    (102967, 3, [(2, 1), (3, 1), (131, 2)]),
    (227011138967, 5, [(2, 1), (401, 1), (2749, 1), (102967, 1)]),
    (1164274481347144958348573, 2, [(2, 2), (7, 1), (183168243047, 1), (227011138967, 1)]),
    (1499699, 2, [(2, 1), (41, 1), (18289, 1)]),
    (17996389, 2, [(2, 2), (3, 1), (1499699, 1)]),
    (7356781849, 11, [(2, 3), (3, 1), (13, 1), (2143, 1), (11003, 1)]),
    (4522787631564523, 2, [(2, 1), (3, 1), (79, 1), (1297, 1), (7356781849, 1)]),
    (153774779473193783, 5, [(2, 1), (17, 1), (4522787631564523, 1)]),
    (15850981, 6, [(2, 2), (3, 2), (5, 1), (107, 1), (823, 1)]),
    (5325929617, 10, [(2, 4), (3, 1), (7, 1), (15850981, 1)]),
    (150377, 3, [(2, 3), (18797, 1)]),
    (262897, 5, [(2, 4), (3, 1), (5477, 1)]),
    (15143918789, 2, [(2, 2), (14401, 1), (262897, 1)]),
    (30287837579, 2, [(2, 1), (15143918789, 1)]),
    (157971543554693843573, 2, [(2, 2), (13, 1), (23, 1), (29, 1), (150377, 1), (30287837579, 1)]),
    (39965585507549518839319481584800583, 7, [(2, 1), (3, 2), (7, 1), (13, 1), (29, 1), (5325929617, 1), (157971543554693843573, 1)]),
    (10807584701190255529940244128044364951346105687009703096239562111379, 2, [(2, 1), (19, 1), (47, 1), (54713, 1), (17996389, 1), (153774779473193783, 1), (39965585507549518839319481584800583, 1)]),
    (19805273866163706682003993410563702306721975974535969932518407714153050312347422962191320758823311874032141994193872696333636377296548001, 17, [(2, 5), (3, 2), (5, 3), (7, 1), (23, 1), (29, 1), (3001, 1), (28657, 1), (34031886798827, 1), (3199541177846369, 1), (1164274481347144958348573, 1), (10807584701190255529940244128044364951346105687009703096239562111379, 1)])
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ok0 : {_u : Unit // certOk K0 S0 = true} := ⟨(), by decide +kernel⟩

private def K1 : List ℕ := S0.map (·.1) ++ K0

private theorem P1 : ∀ r ∈ K1, r.Prime := shard_sound S0 K0 ok0.2 P0

/-- Each witness `(p, n, q)`: `1 < n`, the quotient at `(p, n)` equals `q`, and `q` is certified. -/
private def wOk (K : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: t => decide (1 < w.2.1) &&
      decide ((Nat.fib w.2.1 ^ w.1 + Nat.fib (w.2.1 + 1) ^ w.1) /
        (Nat.fib w.2.1 + Nat.fib (w.2.1 + 1)) = w.2.2) && K.contains w.2.2 && wOk K t

private theorem wOk_sound (K : List ℕ) (hK : ∀ r ∈ K, r.Prime) : ∀ W : List (ℕ × ℕ × ℕ),
    wOk K W = true → ∀ p ∈ W.map (·.1), ∃ n : ℕ, 1 < n ∧
      ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime
  | [], _ => by
    intro p hp
    simp at hp
  | w :: t, h => by
    intro p hp
    have h' : (decide (1 < w.2.1) &&
        decide ((Nat.fib w.2.1 ^ w.1 + Nat.fib (w.2.1 + 1) ^ w.1) /
          (Nat.fib w.2.1 + Nat.fib (w.2.1 + 1)) = w.2.2) && K.contains w.2.2 &&
        wOk K t) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    rcases List.mem_cons.1 hp with hp1 | hp2
    · subst hp1
      refine ⟨w.2.1, h1, ?_⟩
      rw [h2]
      exact hK _ (List.contains_iff_mem.1 h3)
    · exact wOk_sound K hK t h4 p hp2

/-- The witnesses `(p, n, q)`. -/
private def W : List (ℕ × ℕ × ℕ) :=
  [
    (29, 24, 19805273866163706682003993410563702306721975974535969932518407714153050312347422962191320758823311874032141994193872696333636377296548001)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def w_ok : {_u : Unit // wOk K1 W = true ∧ W.map (·.1) = [29]} :=
  ⟨(), by decide +kernel⟩

end OMA.P_mse_4756846_R1_H2_R1_H2_R1_H1

open OMA.P_mse_4756846_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_4756846_R1_H2_R1_H2_R1.H1 := by
  intro p hp
  have h := wOk_sound K1 P1 W w_ok.2.1
  rw [w_ok.2.2] at h
  exact h p hp
