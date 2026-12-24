import OMAReductions.R_oeis_a099742_R1

-- Step oeis-a099742.R1.H1: hypothesis H1 of reduction oeis-a099742.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → ∃ B : ℕ, 0 < B ∧ IsLesserTwin ((((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat)
-- Method: the table `T` (chunks T0, ..., T9) has one row per n ≤ 1000: p = lesserTwin n (the largest is 79559),
-- a witness B (the B < 3000 making v = (p - B^2)^2 + B smallest; the largest v is 16083227954117, at n = 789) and Pratt
-- certificates for v and v + 2.
-- Pinning p: a sieve mask `CC` below NN = 79600 is computed in the kernel (bits 0, 1 and the multiples d*d + d*t of
-- each prime d < 283, each written in closed form as a shifted geometric sum); below NN its clear bits are exactly
-- the primes (`CC_prime`). Walking the rows, the lesser twin primes in each window of `CC` are counted (`pzt`),
-- giving `Nat.count IsLesserTwin p = n - 1`, then `Nat.nth_count`.
-- Primality of v and v + 2: recursive Lucas/Pratt certificates (`lucas_primality`) with binary modular
-- exponentiation; leaves below NN are checked against the sieve.
-- Rows are checked in 10 chunks under `decide +kernel` (pinning and certificates separately).
-- The sieve, the incremental counting and the certificate checker are adapted from @mkahugu's earlier proofs.

namespace OMA.A099742R1H1

open OMA.S_oeis_a099742

/-- The primes below 283. -/
def PL : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_complete {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

theorem PL_complete : ∀ m < 283, isPr m = true → m ∈ PL := by decide +kernel

theorem PL_two_le : ∀ d ∈ PL, 2 ≤ d := by decide +kernel

/-- `g d c = 2 ^ 0 + 2 ^ d + ... + 2 ^ (d * (c - 1))`: the bits at the first `c` multiples of `d`. -/
def g (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => g d c + 2 ^ (d * c)

theorem g_lt (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c < 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have := g_lt d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    have h3 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [g, h2]; nlinarith

theorem g_bit (d : ℕ) (hd : 1 ≤ d) : ∀ c k, (g d c).testBit k = true ↔ ∃ t < c, k = d * t
  | 0, k => by simp [g]
  | c + 1, k => by
    have hl := g_lt d hd c
    rw [g, Nat.add_comm]
    rcases lt_trichotomy k (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, g_bit d hd c k]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ?_, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
        · exact h'
        · subst h'; omega
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hl]
      simp only [Bool.not_false, true_iff]
      exact ⟨c, by omega, rfl⟩
    · have hb : 2 ^ (d * c) + g d c < 2 ^ k := by
        calc 2 ^ (d * c) + g d c < 2 ^ (d * c) * 2 := by omega
          _ = 2 ^ (d * c + 1) := by rw [pow_succ]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_eq_false_of_lt hb]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro t ht hk
      have : d * t ≤ d * c := Nat.mul_le_mul_left d (by omega)
      omega

theorem g_mul (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c * (2 ^ d - 1) + 1 = 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have ih := g_mul d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    obtain ⟨e, he1, he2⟩ : ∃ e, 2 ^ d - 1 = e ∧ 2 ^ d = e + 1 :=
      ⟨2 ^ d - 1, rfl, by have := Nat.one_le_two_pow (n := d); omega⟩
    rw [g, h2]
    rw [he1] at ih ⊢
    rw [he2, ← ih]; ring

theorem g_eq (d : ℕ) (hd : 1 ≤ d) (c : ℕ) : (2 ^ (d * c) - 1) / (2 ^ d - 1) = g d c := by
  have h := g_mul d hd c
  have hp : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  apply Nat.div_eq_of_eq_mul_left hp; omega

/-- The sieve range: every number below `NN` is classified. -/
def NN : ℕ := 79600

/-- Number of multiples of `d` marked from `d * d` on, enough to pass `NN`. -/
def cnt (d : ℕ) : ℕ := (NN - d * d) / d + 1

/-- Bit mask of the multiples `d * d + d * t` with `t < cnt d`, computed in closed form. -/
def mk (d : ℕ) : ℕ := ((2 ^ (d * cnt d) - 1) / (2 ^ d - 1)) <<< (d * d)

theorem mk_bit (d k : ℕ) (hd : 1 ≤ d) : (mk d).testBit k = true ↔ d * d ≤ k ∧ ∃ t < cnt d, k - d * d = d * t := by
  rw [mk, g_eq d hd, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, g_bit d hd]

/-- The composite mask: bits `0` and `1`, and the multiples of each `d` in `PL` from `d * d` on. -/
def CC : ℕ := PL.foldr (fun d acc => acc ||| mk d) 3

theorem CC_bit_aux (k : ℕ) : ∀ L : List ℕ, (L.foldr (fun d acc => acc ||| mk d) 3).testBit k = true ↔
    k < 2 ∨ ∃ d ∈ L, (mk d).testBit k = true
  | [] => by
    simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; by_contra h'
      rw [Nat.testBit_eq_false_of_lt (show 3 < 2 ^ k from by
        calc 3 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))] at h
      exact absurd h (by simp)
    · intro h; interval_cases k <;> decide
  | a :: L => by
    rw [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, CC_bit_aux k L]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- Below `NN`, the clear bits of `CC` are exactly the primes. -/
theorem CC_prime (k : ℕ) (hk : k < NN) : CC.testBit k = false ↔ k.Prime := by
  rw [← Bool.not_eq_true, CC, CC_bit_aux]
  constructor
  · intro h
    have h2 : 2 ≤ k := by by_contra h2; exact h (Or.inl (by omega))
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm := Nat.minFac_prime (show k ≠ 1 by omega)
    have hm2 := hm.two_le
    have hkk : k.minFac * k.minFac ≤ k := by nlinarith [hsq]
    have h283 : k.minFac < 283 := by
      by_contra h'; have : 283 * 283 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      simp only [NN] at hk; omega
    apply h; right
    refine ⟨k.minFac, PL_complete _ h283 (isPr_complete hm), (mk_bit _ _ (by omega)).2 ⟨hkk, ?_⟩⟩
    obtain ⟨q, hq⟩ := Nat.minFac_dvd k
    refine ⟨q - k.minFac, ?_, ?_⟩
    · simp only [cnt, NN] at hk ⊢
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
      have : k.minFac * (q - k.minFac) = k - k.minFac * k.minFac := by rw [Nat.mul_sub]; omega
      rw [Nat.mul_comm] at this; omega
    · rw [Nat.mul_sub]; omega
  · intro hp h
    rcases h with h | ⟨d, hd, hb⟩
    · have := hp.two_le; omega
    · have h2 := PL_two_le d hd
      obtain ⟨hdd, t, _, ht⟩ := (mk_bit d k (by omega)).1 hb
      have hdk : d ∣ k := ⟨d + t, by rw [Nat.mul_add]; omega⟩
      rcases hp.eq_one_or_self_of_dvd d hdk with h' | h'
      · omega
      · subst h'; nlinarith


theorem count_congr' {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ l, (∀ i < l, (p i ↔ q i)) → Nat.count p l = Nat.count q l
  | 0, _ => by simp
  | l + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, count_congr' l (fun i hi => h i (by omega))]
    by_cases hp : p l
    · simp [hp, (h l (by omega)).1 hp]
    · simp [hp, mt (h l (by omega)).2 hp]


def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, a, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * a) % m else acc
      modPowAux f ((a * a) % m) (e / 2) m acc'

lemma modPowAux_eq :
    ∀ (f a e m acc : ℕ), 0 < m → acc < m → e < 2 ^ f →
      modPowAux f a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, _, hacc, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | f + 1, a, e, m, acc, hm, hacc, he => by
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have he0b : (e == 0) = false := beq_false_of_ne he0
      rw [he0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he
        omega
      by_cases hodd : e % 2 = 1
      · have hoddb : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hoddb, ↓reduceIte]
        rw [modPowAux_eq f ((a * a) % m) (e / 2) m ((acc * a) % m) hm (Nat.mod_lt _ hm) hhalf]
        have hpow : a ^ e = a * (a * a) ^ (e / 2) := by
          conv_lhs => rw [show e = 2 * (e / 2) + 1 by omega]
          rw [pow_add, pow_one, mul_comm, pow_mul, pow_two]
        rw [hpow, ← mul_assoc, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      · have hoddb : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hoddb, Bool.false_eq_true, ↓reduceIte]
        rw [modPowAux_eq f ((a * a) % m) (e / 2) m acc hm hacc hhalf]
        have hpow : a ^ e = (a * a) ^ (e / 2) := by
          conv_lhs => rw [show e = 2 * (e / 2) by omega]
          rw [pow_mul, pow_two]
        rw [hpow, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

def modPow (a e m : ℕ) : ℕ :=
  modPowAux 64 (a % m) e m (1 % m)

lemma modPow_eq (a e m : ℕ) (hm : 2 ≤ m) (he : e < 2 ^ 64) :
    modPow a e m = a ^ e % m := by
  unfold modPow
  rw [modPowAux_eq 64 (a % m) e m (1 % m) (by omega) (Nat.mod_lt _ (by omega)) he]
  rw [Nat.mod_eq_of_lt (by omega : 1 < m), one_mul, ← Nat.pow_mod]

inductive PrattCert : Type
  | t (p : ℕ)
  | l (p a : ℕ) (fs : List (PrattCert × ℕ))

def PrattCert.val : PrattCert → ℕ
  | .t p => p
  | .l p _ _ => p

def prodCert : List (PrattCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * prodCert rest

lemma exists_mem_of_prime_dvd_prodCert :
    ∀ (fs : List (PrattCert × ℕ)),
      (∀ x ∈ fs, x.1.val.Prime) →
      ∀ q, q.Prime → q ∣ prodCert fs → ∃ x ∈ fs, x.1.val = q
  | [], _, q, hq, hdvd => absurd hdvd hq.not_dvd_one
  | (c, e) :: rest, hfs, q, hq, hdvd => by
    simp only [prodCert] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqr : q ∣ c.val := hq.dvd_of_dvd_pow h1
      have hc : c.val.Prime := hfs (c, e) (List.mem_cons_self ..)
      exact ⟨(c, e), List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hq hc).mp hqr).symm⟩
    · obtain ⟨x, hx, hxq⟩ := exists_mem_of_prime_dvd_prodCert rest
        (fun y hy => hfs y (List.mem_cons_of_mem _ hy)) q hq h2
      exact ⟨x, List.mem_cons_of_mem _ hx, hxq⟩

def checkCert : PrattCert → Bool
  | .t p => decide (p < NN) && !CC.testBit p
  | .l p a fs =>
    decide (2 ≤ p) &&
    decide (p - 1 < 2 ^ 64) &&
    (prodCert fs == p - 1) &&
    (modPow a (p - 1) p == 1) &&
    checkCertFactors p a fs
where
  checkCertFactors (p a : ℕ) : List (PrattCert × ℕ) → Bool
    | [] => true
    | (c, _) :: rest =>
      (modPow a ((p - 1) / c.val) p != 1) && checkCert c && checkCertFactors p a rest

lemma zmod_pow_eq_one_iff (p a e : ℕ) (hp : 2 ≤ p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ a ^ e % p = 1
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem checkCert_sound : ∀ c : PrattCert, checkCert c = true → c.val.Prime
  | .t p, h => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact (CC_prime p h.1).1 h.2
  | .l p a fs, h => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hp2, hlt⟩, hprod⟩, hpow1⟩, hfacs⟩
    have hmem := checkCertFactors_sound p a fs hfacs
    apply lucas_primality p (a : ZMod p)
    · rw [zmod_pow_eq_one_iff p a (p - 1) hp2, ← modPow_eq a (p - 1) p hp2 hlt]
      exact hpow1
    · intro q hq hqdvd
      rw [← hprod] at hqdvd
      obtain ⟨x, hx, hxq⟩ :=
        exists_mem_of_prime_dvd_prodCert fs (fun y hy => (hmem y hy).2) q hq hqdvd
      have hne := (hmem x hx).1
      rw [hxq] at hne
      rw [ne_eq, zmod_pow_eq_one_iff p a ((p - 1) / q) hp2]
      have hdivlt : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
      rwa [← modPow_eq a ((p - 1) / q) p hp2 hdivlt]
where
  checkCertFactors_sound (p a : ℕ) :
      ∀ (fs : List (PrattCert × ℕ)), checkCert.checkCertFactors p a fs = true →
        ∀ x ∈ fs, modPow a ((p - 1) / x.1.val) p ≠ 1 ∧ x.1.val.Prime
    | [], _, _, hx => nomatch hx
    | (c, e) :: rest, hfacs, x, hx => by
      simp only [checkCert.checkCertFactors, Bool.and_eq_true, bne_iff_ne] at hfacs
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨hfacs.1.1, checkCert_sound c hfacs.1.2⟩
      · exact checkCertFactors_sound p a rest hfacs.2 x htl

instance : DecidablePred IsLesserTwin := fun m => inferInstanceAs (Decidable (m.Prime ∧ (m + 2).Prime))

/-- Below `NN`, `k` is a lesser twin prime iff bits `k` and `k + 2` of `CC` are clear. -/
theorem twin_iff (k : ℕ) (hk : k + 2 < NN) : IsLesserTwin k ↔ CC.testBit k = false ∧ CC.testBit (k + 2) = false := by
  rw [CC_prime k (by omega), CC_prime (k + 2) hk]; rfl

/-- `pzt w l` counts the `i < l` with bits `i` and `i + 2` of `w` both clear. -/
def pzt (w l : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun _ r w => (if w % 2 = 0 ∧ w / 2 / 2 % 2 = 0 then 1 else 0) + r (w / 2)) l w

theorem pzt_eq : ∀ l w, pzt w l = Nat.count (fun i => w.testBit i = false ∧ w.testBit (i + 2) = false) l
  | 0, w => by simp [pzt]
  | l + 1, w => by
    have ih := pzt_eq l (w / 2)
    have e : pzt w (l + 1) = (if w % 2 = 0 ∧ w / 2 / 2 % 2 = 0 then 1 else 0) + pzt (w / 2) l := rfl
    rw [e, ih, Nat.count_succ']
    have h0 : (w.testBit 0 = false ∧ w.testBit (0 + 2) = false) ↔ (w % 2 = 0 ∧ w / 2 / 2 % 2 = 0) := by
      simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_false_iff_not]; omega
    have hs : Nat.count (fun i => w.testBit (i + 1) = false ∧ w.testBit (i + 1 + 2) = false) l =
        Nat.count (fun i => (w / 2).testBit i = false ∧ (w / 2).testBit (i + 2) = false) l :=
      count_congr' l (fun i _ => by simp only [show i + 1 + 2 = (i + 2) + 1 by omega, Nat.testBit_succ])
    rw [hs]
    by_cases hc : w % 2 = 0 ∧ w / 2 / 2 % 2 = 0
    · rw [if_pos hc, if_pos (h0.2 hc)]; omega
    · rw [if_neg hc, if_neg (mt h0.1 hc)]; omega

/-- The window of `CC` at bits `a, ..., a + l + 1`. -/
def win (a l : ℕ) : ℕ := (CC >>> a) % 2 ^ (l + 2)

theorem count_step (a l : ℕ) (h : a + l + 2 ≤ NN) :
    Nat.count IsLesserTwin (a + l) = Nat.count IsLesserTwin a + pzt (win a l) l := by
  rw [Nat.count_add, pzt_eq]
  congr 1
  apply count_congr' l
  intro i hi
  rw [twin_iff (a + i) (by omega), win, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, show a + (i + 2) = a + i + 2 by omega]
  simp [show i < l + 2 by omega, show i + 2 < l + 2 by omega]

/-- `vN p B` is `((p - B ^ 2) ^ 2 + B)` computed in `ℕ`. -/
def vN (p B : ℕ) : ℕ := (if B * B ≤ p then p - B * B else B * B - p) ^ 2 + B

theorem vN_eq (p B : ℕ) : ((((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat) = vN p B := by
  unfold vN
  split_ifs with h
  · have e : ((p : ℤ) - (B : ℤ) ^ 2) = ((p - B * B : ℕ) : ℤ) := by rw [Nat.cast_sub h]; push_cast; ring
    rw [e, ← Nat.cast_pow, ← Nat.cast_add, Int.toNat_natCast]
  · have e : ((p : ℤ) - (B : ℤ) ^ 2) ^ 2 = ((B * B - p : ℕ) : ℤ) ^ 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, ← Nat.cast_pow, ← Nat.cast_add, Int.toNat_natCast]

/-- One row per `n`: the lesser twin prime `p = lesserTwin n`, the witness `B`, and Pratt certificates for
`vN p B` and `vN p B + 2`. -/
structure Row where
  n : ℕ
  p : ℕ
  B : ℕ
  c1 : PrattCert
  c2 : PrattCert

/-- `Good x`: `x.p` is a lesser twin prime with exactly `x.n - 1` lesser twin primes below it. -/
def Good (x : Row) : Prop := Nat.count IsLesserTwin x.p = x.n - 1 ∧ IsLesserTwin x.p

/-- `ck L p i pe ie`: walking `L` from the start `(p, i)`, each row `x` has `p < x.p`, `x.p` and `x.p + 2` clear
in `CC` and exactly `x.n - 1 - i` lesser twin primes in `[p, x.p)`; the walk ends at `(pe, ie)`. -/
def ck (L : List Row) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun p i pe ie => p == pe && i == ie)
    (fun x _ r p i pe ie => p < x.p && x.p + 2 < NN && !CC.testBit x.p && !CC.testBit (x.p + 2) && i + 1 ≤ x.n &&
      pzt (win p (x.p - p)) (x.p - p) == x.n - 1 - i && r x.p (x.n - 1) pe ie) L

theorem ck_sound : ∀ (L : List Row) (p i pe ie : ℕ), Nat.count IsLesserTwin p = i → ck L p i pe ie = true →
    (∀ x ∈ L, Good x) ∧ Nat.count IsLesserTwin pe = ie
  | [], p, i, pe, ie, hc, h => by
    have e : ck [] p i pe ie = (p == pe && i == ie) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, hc⟩
  | y :: L, p, i, pe, ie, hc, h => by
    have e : ck (y :: L) p i pe ie = (p < y.p && y.p + 2 < NN && !CC.testBit y.p && !CC.testBit (y.p + 2) &&
        i + 1 ≤ y.n && pzt (win p (y.p - p)) (y.p - p) == y.n - 1 - i && ck L y.p (y.n - 1) pe ie) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have hy : Good y := by
      refine ⟨?_, (twin_iff y.p h2).2 ⟨h3, h4⟩⟩
      have := count_step p (y.p - p) (by omega)
      rw [Nat.add_sub_cancel' (by omega), hc, h6] at this; omega
    obtain ⟨hL, hend⟩ := ck_sound L y.p (y.n - 1) pe ie hy.1 h7
    refine ⟨fun x hx => ?_, hend⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hy
    · exact hL x hx

/-- The certificate check of one row. -/
def ok (x : Row) : Bool :=
  0 < x.B && x.c1.val == vN x.p x.B && x.c2.val == vN x.p x.B + 2 && checkCert x.c1 && checkCert x.c2


/-- Rows 1 to 100. -/
def T0 : List Row := [
  ⟨1, 3, 2, .t 3, .t 5⟩,
  ⟨2, 5, 2, .t 3, .t 5⟩,
  ⟨3, 11, 4, .t 29, .t 31⟩,
  ⟨4, 17, 4, .t 5, .t 7⟩,
  ⟨5, 29, 412, .l 28803181637 3 [(.t 2, 2), (.t 73, 1), (.t 5077, 1), (.t 19429, 1)], .l 28803181639 13 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.l 62344549 6 [(.t 2, 2), (.t 3, 2), (.t 7,
    1), (.t 19, 1), (.t 29, 1), (.t 449, 1)], 1)]⟩,
  ⟨6, 41, 7, .t 71, .t 73⟩,
  ⟨7, 59, 7, .t 107, .t 109⟩,
  ⟨8, 71, 133, .l 310394057 3 [(.t 2, 3), (.t 7, 1), (.t 547, 1), (.t 10133, 1)], .l 310394059 10 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 17, 1), (.l 234083 2 [(.t 2, 1), (.l 117041 3 [(.t 2, 4),
    (.t 5, 1), (.t 7, 1), (.t 11, 1), (.t 19, 1)], 1)], 1)]⟩,
  ⟨9, 101, 10, .t 11, .t 13⟩,
  ⟨10, 107, 10, .t 59, .t 61⟩,
  ⟨11, 137, 316, .l 9943879277 2 [(.t 2, 2), (.l 2485969819 2 [(.t 2, 1), (.t 3, 1), (.t 15193, 1), (.t 27271, 1)], 1)], .l 9943879279 3 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.t 569, 1), (.t 78721,
    1)]⟩,
  ⟨12, 149, 7, .t 10007, .t 10009⟩,
  ⟨13, 179, 25, .l 198941 3 [(.t 2, 2), (.t 5, 1), (.t 7, 3), (.t 29, 1)], .l 198943 3 [(.t 2, 1), (.t 3, 1), (.t 71, 1), (.t 467, 1)]⟩,
  ⟨14, 191, 16, .t 4241, .t 4243⟩,
  ⟨15, 197, 10, .t 9419, .t 9421⟩,
  ⟨16, 227, 16, .t 857, .t 859⟩,
  ⟨17, 239, 7, .t 36107, .t 36109⟩,
  ⟨18, 269, 10, .t 28571, .t 28573⟩,
  ⟨19, 281, 16, .t 641, .t 643⟩,
  ⟨20, 311, 10, .t 44531, .t 44533⟩,
  ⟨21, 347, 7, .l 88811 2 [(.t 2, 1), (.t 5, 1), (.t 83, 1), (.t 107, 1)], .l 88813 5 [(.t 2, 2), (.t 3, 2), (.t 2467, 1)]⟩,
  ⟨22, 419, 25, .t 42461, .t 42463⟩,
  ⟨23, 431, 7, .l 145931 2 [(.t 2, 1), (.t 5, 1), (.t 14593, 1)], .l 145933 2 [(.t 2, 2), (.t 3, 1), (.t 12161, 1)]⟩,
  ⟨24, 461, 7, .l 169751 17 [(.t 2, 1), (.t 5, 3), (.t 7, 1), (.t 97, 1)], .l 169753 5 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 643, 1)]⟩,
  ⟨25, 521, 7, .l 222791 7 [(.t 2, 1), (.t 5, 1), (.t 22279, 1)], .l 222793 10 [(.t 2, 3), (.t 3, 1), (.t 9283, 1)]⟩,
  ⟨26, 569, 100, .l 88943861 3 [(.t 2, 2), (.t 5, 1), (.t 317, 1), (.t 14029, 1)], .l 88943863 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 2117711 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 30253, 1)],
    1)]⟩,
  ⟨27, 599, 55, .l 5885531 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 83, 1), (.t 1013, 1)], .l 5885533 2 [(.t 2, 2), (.t 3, 2), (.l 163487 5 [(.t 2, 1), (.t 43, 1), (.t 1901, 1)], 1)]⟩,
  ⟨28, 617, 28, .t 27917, .t 27919⟩,
  ⟨29, 641, 25, .t 281, .t 283⟩,
  ⟨30, 659, 940, .l 779584810421 3 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 47, 1), (.t 4003, 1), (.t 15937, 1)], .l 779584810423 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.l 11811891067 2 [(.t 2, 1),
    (.t 3, 1), (.t 17317, 1), (.l 113683 2 [(.t 2, 1), (.t 3, 1), (.t 18947, 1)], 1)], 1)]⟩,
  ⟨31, 809, 37, .l 313637 2 [(.t 2, 2), (.t 89, 1), (.t 881, 1)], .l 313639 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 4021, 1)]⟩,
  ⟨32, 821, 148, .l 444493037 2 [(.t 2, 2), (.t 13, 1), (.t 277, 1), (.t 30859, 1)], .l 444493039 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 1091, 1), (.t 6173, 1)]⟩,
  ⟨33, 827, 28, .t 1877, .t 1879⟩,
  ⟨34, 857, 16, .l 361217 5 [(.t 2, 8), (.t 17, 1), (.t 83, 1)], .l 361219 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 13, 1), (.t 421, 1)]⟩,
  ⟨35, 881, 28, .t 9437, .t 9439⟩,
  ⟨36, 1019, 67, .l 12040967 10 [(.t 2, 1), (.t 7, 2), (.l 122867 2 [(.t 2, 1), (.t 23, 1), (.t 2671, 1)], 1)], .l 12040969 7 [(.t 2, 3), (.t 3, 1), (.l 501707 2 [(.t 2, 1), (.l 250853 2 [(.t 2,
    2), (.t 7, 1), (.t 17, 2), (.t 31, 1)], 1)], 1)]⟩,
  ⟨37, 1031, 31, .t 4931, .t 4933⟩,
  ⟨38, 1049, 82, .l 32205707 5 [(.t 2, 1), (.t 13, 1), (.l 1238681 3 [(.t 2, 3), (.t 5, 1), (.t 173, 1), (.t 179, 1)], 1)], .l 32205709 10 [(.t 2, 2), (.t 3, 3), (.l 298201 11 [(.t 2, 3), (.t 3,
    1), (.t 5, 2), (.t 7, 1), (.t 71, 1)], 1)]⟩,
  ⟨39, 1061, 64, .l 9211289 3 [(.t 2, 3), (.t 43, 1), (.t 26777, 1)], .l 9211291 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 103, 1), (.t 271, 1)]⟩,
  ⟨40, 1091, 34, .t 4259, .t 4261⟩,
  ⟨41, 1151, 34, .t 59, .t 61⟩,
  ⟨42, 1229, 445, .l 38728666061 2 [(.t 2, 2), (.t 5, 1), (.t 7, 2), (.t 167, 1), (.l 236641 13 [(.t 2, 5), (.t 3, 1), (.t 5, 1), (.t 17, 1), (.t 29, 1)], 1)], .l 38728666063 3 [(.t 2, 1), (.t 3,
    2), (.t 4229, 1), (.l 508771 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 5653, 1)], 1)]⟩,
  ⟨43, 1277, 292, .l 7053816461 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.l 20746519 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 19, 1), (.t 13999, 1)], 1)], .l 7053816463 12 [(.t 2, 1), (.t 3, 1), (.t 7,
    2), (.t 11, 1), (.t 19, 1), (.l 114797 2 [(.t 2, 2), (.t 11, 1), (.t 2609, 1)], 1)]⟩,
  ⟨44, 1289, 310, .l 8989126031 13 [(.t 2, 1), (.t 5, 1), (.l 898912603 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 67, 1), (.t 233, 1), (.t 457, 1)], 1)], .l 8989126033 7 [(.t 2, 4), (.t 3, 1),
    (.l 187273459 3 [(.t 2, 1), (.t 3, 4), (.l 1156009 11 [(.t 2, 3), (.t 3, 1), (.t 7, 2), (.t 983, 1)], 1)], 1)]⟩,
  ⟨45, 1301, 34, .t 21059, .t 21061⟩,
  ⟨46, 1319, 1687, .l 8092033624187 2 [(.t 2, 1), (.t 71, 1), (.l 56986152283 2 [(.t 2, 1), (.t 3, 2), (.t 97, 1), (.t 2999, 1), (.t 10883, 1)], 1)], .l 8092033624189 10 [(.t 2, 2), (.t 3, 3),
    (.t 229, 1), (.l 327188809 7 [(.t 2, 3), (.t 3, 5), (.t 47, 1), (.t 3581, 1)], 1)]⟩,
  ⟨47, 1427, 13, .l 1582577 3 [(.t 2, 4), (.l 98911 12 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 157, 1)], 1)], .l 1582579 2 [(.t 2, 1), (.t 3, 4), (.t 9769, 1)]⟩,
  ⟨48, 1451, 37, .t 6761, .t 6763⟩,
  ⟨49, 1481, 43, .l 135467 2 [(.t 2, 1), (.t 67733, 1)], .l 135469 2 [(.t 2, 2), (.t 3, 2), (.t 53, 1), (.t 71, 1)]⟩,
  ⟨50, 1487, 7, .l 2067851 2 [(.t 2, 1), (.t 5, 2), (.t 41357, 1)], .l 2067853 2 [(.t 2, 2), (.t 3, 1), (.l 172321 13 [(.t 2, 5), (.t 3, 1), (.t 5, 1), (.t 359, 1)], 1)]⟩,
  ⟨51, 1607, 58, .l 3087107 2 [(.t 2, 1), (.t 11, 1), (.t 23, 1), (.t 6101, 1)], .l 3087109 2 [(.t 2, 2), (.t 3, 2), (.t 29, 1), (.t 2957, 1)]⟩,
  ⟨52, 1619, 22, .l 1288247 5 [(.t 2, 1), (.l 644123 2 [(.t 2, 1), (.t 443, 1), (.t 727, 1)], 1)], .l 1288249 17 [(.t 2, 3), (.t 3, 1), (.t 13, 1), (.t 4129, 1)]⟩,
  ⟨53, 1667, 31, .l 498467 2 [(.t 2, 1), (.l 249233 3 [(.t 2, 4), (.t 37, 1), (.t 421, 1)], 1)], .l 498469 2 [(.t 2, 2), (.t 3, 1), (.t 41539, 1)]⟩,
  ⟨54, 1697, 97, .l 59475041 3 [(.t 2, 5), (.t 5, 1), (.l 371719 15 [(.t 2, 1), (.t 3, 2), (.t 107, 1), (.t 193, 1)], 1)], .l 59475043 2 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 139, 1), (.t 2161,
    1)]⟩,
  ⟨55, 1721, 70, .l 10106111 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 59, 1), (.t 2447, 1)], .l 10106113 5 [(.t 2, 8), (.t 3, 1), (.t 13159, 1)]⟩,
  ⟨56, 1787, 46, .l 108287 5 [(.t 2, 1), (.t 29, 1), (.t 1867, 1)], .l 108289 7 [(.t 2, 8), (.t 3, 2), (.t 47, 1)]⟩,
  ⟨57, 1871, 31, .l 828131 2 [(.t 2, 1), (.t 5, 1), (.l 82813 2 [(.t 2, 2), (.t 3, 1), (.t 67, 1), (.t 103, 1)], 1)], .l 828133 2 [(.t 2, 2), (.t 3, 1), (.t 69011, 1)]⟩,
  ⟨58, 1877, 43, .t 827, .t 829⟩,
  ⟨59, 1931, 37, .l 315881 3 [(.t 2, 3), (.t 5, 1), (.t 53, 1), (.t 149, 1)], .l 315883 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 23, 1), (.t 109, 1)]⟩,
  ⟨60, 1949, 52, .l 570077 2 [(.t 2, 2), (.t 13, 1), (.t 19, 1), (.t 577, 1)], .l 570079 3 [(.t 2, 1), (.t 3, 6), (.t 17, 1), (.t 23, 1)]⟩,
  ⟨61, 1997, 58, .l 1868747 2 [(.t 2, 1), (.t 11, 1), (.t 173, 1), (.t 491, 1)], .l 1868749 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 22247, 1)]⟩,
  ⟨62, 2027, 43, .t 31727, .t 31729⟩,
  ⟨63, 2081, 52, .l 388181 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 1493, 1)], .l 388183 3 [(.t 2, 1), (.t 3, 1), (.t 31, 1), (.t 2087, 1)]⟩,
  ⟨64, 2087, 367, .l 17583290771 2 [(.t 2, 1), (.t 5, 1), (.l 1758329077 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.l 20932489 11 [(.t 2, 3), (.t 3, 2), (.t 307, 1), (.t 947, 1)], 1)], 1)],
    .l 17583290773 2 [(.t 2, 2), (.t 3, 1), (.l 1465274231 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 20932489 11 [(.t 2, 3), (.t 3, 2), (.t 307, 1), (.t 947, 1)], 1)], 1)]⟩,
  ⟨65, 2111, 46, .t 71, .t 73⟩,
  ⟨66, 2129, 37, .l 577637 2 [(.t 2, 2), (.l 144409 13 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 547, 1)], 1)], .l 577639 6 [(.t 2, 1), (.t 3, 3), (.t 19, 1), (.t 563, 1)]⟩,
  ⟨67, 2141, 55, .l 781511 11 [(.t 2, 1), (.t 5, 1), (.t 31, 1), (.t 2521, 1)], .l 781513 7 [(.t 2, 3), (.t 3, 1), (.t 32563, 1)]⟩,
  ⟨68, 2237, 43, .l 150587 2 [(.t 2, 1), (.t 17, 1), (.t 43, 1), (.t 103, 1)], .l 150589 2 [(.t 2, 2), (.t 3, 2), (.t 47, 1), (.t 89, 1)]⟩,
  ⟨69, 2267, 55, .l 574619 6 [(.t 2, 1), (.t 11, 1), (.t 26119, 1)], .l 574621 7 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 61, 1), (.t 157, 1)]⟩,
  ⟨70, 2309, 55, .l 512711 11 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 59, 1), (.t 79, 1)], .l 512713 5 [(.t 2, 3), (.t 3, 2), (.t 7121, 1)]⟩,
  ⟨71, 2339, 52, .l 133277 2 [(.t 2, 2), (.t 11, 1), (.t 13, 1), (.t 233, 1)], .l 133279 3 [(.t 2, 1), (.t 3, 1), (.t 97, 1), (.t 229, 1)]⟩,
  ⟨72, 2381, 52, .l 104381 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 307, 1)], .l 104383 5 [(.t 2, 1), (.t 3, 3), (.t 1933, 1)]⟩,
  ⟨73, 2549, 10, .l 5997611 2 [(.t 2, 1), (.t 5, 1), (.t 461, 1), (.t 1301, 1)], .l 5997613 2 [(.t 2, 2), (.t 3, 1), (.l 499801 23 [(.t 2, 3), (.t 3, 1), (.t 5, 2), (.t 7, 2), (.t 17, 1)], 1)]⟩,
  ⟨74, 2591, 52, .t 12821, .t 12823⟩,
  ⟨75, 2657, 106, .l 73599347 2 [(.t 2, 1), (.t 41, 1), (.l 897553 5 [(.t 2, 4), (.t 3, 2), (.t 23, 1), (.t 271, 1)], 1)], .l 73599349 6 [(.t 2, 2), (.t 3, 1), (.l 6133279 3 [(.t 2, 1), (.t 3, 1),
    (.t 487, 1), (.t 2099, 1)], 1)]⟩,
  ⟨76, 2687, 61, .l 1069217 3 [(.t 2, 5), (.t 33413, 1)], .l 1069219 3 [(.t 2, 1), (.t 3, 2), (.t 191, 1), (.t 311, 1)]⟩,
  ⟨77, 2711, 52, .t 101, .t 103⟩,
  ⟨78, 2729, 97, .l 44622497 3 [(.t 2, 5), (.l 1394453 2 [(.t 2, 2), (.t 89, 1), (.t 3917, 1)], 1)], .l 44622499 2 [(.t 2, 1), (.t 3, 1), (.l 7437083 2 [(.t 2, 1), (.t 1879, 1), (.t 1979, 1)], 1)]⟩,
  ⟨79, 2789, 250, .l 3565403771 2 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.t 1187, 1), (.t 15809, 1)], .l 3565403773 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 3803, 1), (.t 11161, 1)]⟩,
  ⟨80, 2801, 52, .t 9461, .t 9463⟩,
  ⟨81, 2969, 637, .l 162247840637 3 [(.t 2, 2), (.t 7, 1), (.t 53, 1), (.l 109331429 2 [(.t 2, 2), (.t 311, 1), (.l 87887 5 [(.t 2, 1), (.t 43943, 1)], 1)], 1)], .l 162247840639 11 [(.t 2, 1),
    (.t 3, 1), (.t 13, 1), (.t 37, 1), (.t 373, 1), (.l 150721 31 [(.t 2, 6), (.t 3, 1), (.t 5, 1), (.t 157, 1)], 1)]⟩,
  ⟨82, 2999, 460, .l 43514377661 7 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 8317, 1), (.t 20123, 1)], .l 43514377663 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 31, 1), (.l 33421181 2 [(.t 2, 2), (.t 5,
    1), (.t 13, 1), (.t 191, 1), (.t 673, 1)], 1)]⟩,
  ⟨83, 3119, 25, .l 6220061 3 [(.t 2, 2), (.t 5, 1), (.t 7, 2), (.t 11, 1), (.t 577, 1)], .l 6220063 3 [(.t 2, 1), (.t 3, 2), (.t 17, 1), (.t 20327, 1)]⟩,
  ⟨84, 3167, 82, .l 12652331 2 [(.t 2, 1), (.t 5, 1), (.l 1265233 5 [(.t 2, 4), (.t 3, 1), (.t 43, 1), (.t 613, 1)], 1)], .l 12652333 22 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 13693, 1)]⟩,
  ⟨85, 3251, 55, .t 51131, .t 51133⟩,
  ⟨86, 3257, 193, .l 1155456257 3 [(.t 2, 8), (.t 211, 1), (.t 21391, 1)], .l 1155456259 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 157, 1), (.l 111509 2 [(.t 2, 2), (.t 61, 1), (.t 457, 1)], 1)]⟩,
  ⟨87, 3299, 37, .l 3724937 3 [(.t 2, 3), (.t 281, 1), (.t 1657, 1)], .l 3724939 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 17, 1), (.t 37, 1), (.t 47, 1)]⟩,
  ⟨88, 3329, 130, .l 184172171 10 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.l 202387 3 [(.t 2, 1), (.t 3, 1), (.t 89, 1), (.t 379, 1)], 1)], .l 184172173 2 [(.t 2, 2), (.t 3, 1), (.t 613, 1),
    (.t 25037, 1)]⟩,
  ⟨89, 3359, 67, .l 1276967 5 [(.t 2, 1), (.t 311, 1), (.t 2053, 1)], .l 1276969 26 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 691, 1)]⟩,
  ⟨90, 3371, 58, .t 107, .t 109⟩,
  ⟨91, 3389, 127, .l 162307727 5 [(.t 2, 1), (.t 7, 1), (.l 11593409 3 [(.t 2, 6), (.t 79, 1), (.t 2293, 1)], 1)], .l 162307729 7 [(.t 2, 4), (.t 3, 2), (.t 11, 1), (.t 19, 1), (.t 5393, 1)]⟩,
  ⟨92, 3461, 10, .l 11296331 7 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.t 66449, 1)], .l 11296333 2 [(.t 2, 2), (.t 3, 2), (.t 179, 1), (.t 1753, 1)]⟩,
  ⟨93, 3467, 61, .t 64577, .t 64579⟩,
  ⟨94, 3527, 91, .l 22600607 5 [(.t 2, 1), (.t 7, 1), (.l 1614329 3 [(.t 2, 3), (.l 201791 7 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.t 1187, 1)], 1)], 1)], .l 22600609 13 [(.t 2, 5), (.t 3, 1),
    (.t 47, 1), (.t 5009, 1)]⟩,
  ⟨95, 3539, 97, .l 34456997 2 [(.t 2, 2), (.t 7, 2), (.t 31, 1), (.t 53, 1), (.t 107, 1)], .l 34456999 3 [(.t 2, 1), (.t 3, 1), (.l 5742833 3 [(.t 2, 4), (.t 151, 1), (.t 2377, 1)], 1)]⟩,
  ⟨96, 3557, 58, .t 37307, .t 37309⟩,
  ⟨97, 3581, 58, .t 47147, .t 47149⟩,
  ⟨98, 3671, 58, .l 94307 2 [(.t 2, 1), (.t 61, 1), (.t 773, 1)], .l 94309 6 [(.t 2, 2), (.t 3, 1), (.t 29, 1), (.t 271, 1)]⟩,
  ⟨99, 3767, 37, .l 5750441 3 [(.t 2, 3), (.t 5, 1), (.t 233, 1), (.t 617, 1)], .l 5750443 2 [(.t 2, 1), (.t 3, 2), (.l 319469 2 [(.t 2, 2), (.l 79867 2 [(.t 2, 1), (.t 3, 4), (.t 17, 1), (.t 29,
    1)], 1)], 1)]⟩,
  ⟨100, 3821, 40, .l 4932881 3 [(.t 2, 4), (.t 5, 1), (.t 197, 1), (.t 313, 1)], .l 4932883 3 [(.t 2, 1), (.t 3, 2), (.t 179, 1), (.t 1531, 1)]⟩]

/-- Rows 101 to 200. -/
def T1 : List Row := [
  ⟨101, 3851, 64, .t 60089, .t 60091⟩,
  ⟨102, 3917, 133, .l 189668117 2 [(.t 2, 2), (.t 11, 1), (.t 17, 1), (.l 253567 5 [(.t 2, 1), (.t 3, 2), (.t 14087, 1)], 1)], .l 189668119 7 [(.t 2, 1), (.t 3, 1), (.t 347, 1), (.l 91099 2 [(.t 2,
    1), (.t 3, 3), (.t 7, 1), (.t 241, 1)], 1)]⟩,
  ⟨103, 3929, 130, .l 168246971 2 [(.t 2, 1), (.t 5, 1), (.t 163, 1), (.t 233, 1), (.t 443, 1)], .l 168246973 6 [(.t 2, 2), (.t 3, 2), (.l 4673527 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 13, 2),
    (.t 419, 1)], 1)]⟩,
  ⟨104, 4001, 58, .l 405827 2 [(.t 2, 1), (.t 29, 1), (.t 6997, 1)], .l 405829 6 [(.t 2, 2), (.t 3, 2), (.t 11273, 1)]⟩,
  ⟨105, 4019, 22, .l 12496247 5 [(.t 2, 1), (.t 7, 1), (.t 373, 1), (.t 2393, 1)], .l 12496249 7 [(.t 2, 3), (.t 3, 3), (.t 57853, 1)]⟩,
  ⟨106, 4049, 427, .l 31783758827 2 [(.t 2, 1), (.t 43, 1), (.t 113, 1), (.l 3270607 3 [(.t 2, 1), (.t 3, 1), (.t 59, 1), (.t 9239, 1)], 1)], .l 31783758829 6 [(.t 2, 2), (.t 3, 1), (.t 19, 1),
    (.l 139402451 2 [(.t 2, 1), (.t 5, 2), (.t 11, 1), (.t 113, 1), (.t 2243, 1)], 1)]⟩,
  ⟨107, 4091, 13, .l 15382097 3 [(.t 2, 4), (.t 19, 1), (.t 50599, 1)], .l 15382099 2 [(.t 2, 1), (.t 3, 2), (.t 101, 1), (.t 8461, 1)]⟩,
  ⟨108, 4127, 67, .l 131111 13 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 1873, 1)], .l 131113 5 [(.t 2, 3), (.t 3, 3), (.t 607, 1)]⟩,
  ⟨109, 4157, 487, .l 54294592631 11 [(.t 2, 1), (.t 5, 1), (.t 1571, 1), (.l 3456053 2 [(.t 2, 2), (.l 864013 5 [(.t 2, 2), (.t 3, 1), (.t 89, 1), (.t 809, 1)], 1)], 1)], .l 54294592633 10 [(.t 2,
    3), (.t 3, 1), (.t 7, 1), (.t 31, 1), (.l 10425229 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 78979, 1)], 1)]⟩,
  ⟨110, 4217, 55, .l 1420919 11 [(.t 2, 1), (.l 710459 2 [(.t 2, 1), (.t 7, 1), (.t 31, 1), (.t 1637, 1)], 1)], .l 1420921 7 [(.t 2, 3), (.t 3, 2), (.t 5, 1), (.t 3947, 1)]⟩,
  ⟨111, 4229, 55, .l 1449671 11 [(.t 2, 1), (.t 5, 1), (.l 144967 3 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.t 653, 1)], 1)], .l 1449673 10 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 8629, 1)]⟩,
  ⟨112, 4241, 61, .l 270461 2 [(.t 2, 2), (.t 5, 1), (.t 13523, 1)], .l 270463 3 [(.t 2, 1), (.t 3, 1), (.t 45077, 1)]⟩,
  ⟨113, 4259, 52, .l 2418077 2 [(.t 2, 2), (.t 317, 1), (.t 1907, 1)], .l 2418079 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 29, 1), (.t 1069, 1)]⟩,
  ⟨114, 4271, 31, .l 10956131 2 [(.t 2, 1), (.t 5, 1), (.l 1095613 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 13043, 1)], 1)], .l 10956133 2 [(.t 2, 2), (.t 3, 2), (.t 11, 1), (.t 73, 1), (.t 379, 1)]⟩,
  ⟨115, 4337, 76, .l 2070797 2 [(.t 2, 2), (.t 7, 1), (.t 13, 1), (.t 5689, 1)], .l 2070799 3 [(.t 2, 1), (.t 3, 1), (.l 345133 2 [(.t 2, 2), (.t 3, 2), (.t 9587, 1)], 1)]⟩,
  ⟨116, 4421, 58, .l 1117307 2 [(.t 2, 1), (.t 89, 1), (.t 6277, 1)], .l 1117309 2 [(.t 2, 2), (.t 3, 1), (.t 17, 1), (.t 5477, 1)]⟩,
  ⟨117, 4481, 70, .l 175631 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 193, 1)], .l 175633 5 [(.t 2, 4), (.t 3, 1), (.t 3659, 1)]⟩,
  ⟨118, 4517, 16, .l 18156137 3 [(.t 2, 3), (.t 17, 2), (.t 7853, 1)], .l 18156139 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 13, 1), (.t 3023, 1)]⟩,
  ⟨119, 4547, 58, .l 1399547 2 [(.t 2, 1), (.t 83, 1), (.t 8431, 1)], .l 1399549 11 [(.t 2, 2), (.t 3, 1), (.t 223, 1), (.t 523, 1)]⟩,
  ⟨120, 4637, 76, .l 1297397 2 [(.t 2, 2), (.t 19, 1), (.t 43, 1), (.t 397, 1)], .l 1297399 3 [(.t 2, 1), (.t 3, 1), (.l 216233 3 [(.t 2, 3), (.t 151, 1), (.t 179, 1)], 1)]⟩,
  ⟨121, 4649, 217, .l 1801153817 3 [(.t 2, 3), (.t 7, 1), (.t 11, 1), (.t 31, 1), (.l 94321 7 [(.t 2, 4), (.t 3, 2), (.t 5, 1), (.t 131, 1)], 1)], .l 1801153819 2 [(.t 2, 1), (.t 3, 2), (.t 1601, 1),
    (.t 62501, 1)]⟩,
  ⟨122, 4721, 79, .l 2310479 13 [(.t 2, 1), (.l 1155239 7 [(.t 2, 1), (.t 7, 1), (.t 19, 1), (.t 43, 1), (.t 101, 1)], 1)], .l 2310481 11 [(.t 2, 4), (.t 3, 2), (.t 5, 1), (.t 3209, 1)]⟩,
  ⟨123, 4787, 226, .l 2142671747 2 [(.t 2, 1), (.l 1071335873 3 [(.t 2, 6), (.t 3701, 1), (.t 4523, 1)], 1)], .l 2142671749 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.l 25507997 2 [(.t 2, 2),
    (.l 6376999 6 [(.t 2, 1), (.t 3, 1), (.t 239, 1), (.t 4447, 1)], 1)], 1)]⟩,
  ⟨124, 4799, 70, .t 10271, .t 10273⟩,
  ⟨125, 4931, 70, .t 1031, .t 1033⟩,
  ⟨126, 4967, 88, .l 7711817 3 [(.t 2, 3), (.t 7, 2), (.t 103, 1), (.t 191, 1)], .l 7711819 2 [(.t 2, 1), (.t 3, 1), (.t 53, 1), (.t 24251, 1)]⟩,
  ⟨127, 5009, 112, .l 56776337 3 [(.t 2, 4), (.t 67, 1), (.t 52963, 1)], .l 56776339 2 [(.t 2, 1), (.t 3, 2), (.l 3154241 7 [(.t 2, 6), (.t 5, 1), (.t 9857, 1)], 1)]⟩,
  ⟨128, 5021, 88, .l 7414817 3 [(.t 2, 5), (.t 139, 1), (.t 1667, 1)], .l 7414819 2 [(.t 2, 1), (.t 3, 1), (.l 1235803 2 [(.t 2, 1), (.t 3, 1), (.l 205967 5 [(.t 2, 1), (.l 102983 5 [(.t 2, 1),
    (.t 11, 1), (.t 31, 1), (.t 151, 1)], 1)], 1)], 1)]⟩,
  ⟨129, 5099, 82, .l 2640707 2 [(.t 2, 1), (.l 1320353 5 [(.t 2, 5), (.t 11, 3), (.t 31, 1)], 1)], .l 2640709 10 [(.t 2, 2), (.t 3, 3), (.t 7, 2), (.t 499, 1)]⟩,
  ⟨130, 5231, 73, .t 9677, .t 9679⟩,
  ⟨131, 5279, 430, .l 32263704071 7 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.l 248182339 3 [(.t 2, 1), (.t 3, 1), (.t 67, 1), (.l 617369 3 [(.t 2, 3), (.t 77171, 1)], 1)], 1)], .l 32263704073 5 [(.t 2,
    3), (.t 3, 2), (.t 19, 1), (.t 397, 1), (.t 59407, 1)]⟩,
  ⟨132, 5417, 46, .l 10896647 5 [(.t 2, 1), (.l 5448323 2 [(.t 2, 1), (.t 11, 1), (.l 247651 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 13, 1), (.t 127, 1)], 1)], 1)], .l 10896649 17 [(.t 2, 3), (.t 3,
    1), (.t 7, 1), (.t 37, 1), (.t 1753, 1)]⟩,
  ⟨133, 5441, 82, .l 1646171 2 [(.t 2, 1), (.t 5, 1), (.l 164617 5 [(.t 2, 3), (.t 3, 1), (.t 19, 3)], 1)], .l 1646173 5 [(.t 2, 2), (.t 3, 2), (.t 11, 1), (.t 4157, 1)]⟩,
  ⟨134, 5477, 103, .l 26337527 5 [(.t 2, 1), (.l 13168763 2 [(.t 2, 1), (.t 73, 1), (.l 90197 2 [(.t 2, 2), (.t 22549, 1)], 1)], 1)], .l 26337529 23 [(.t 2, 3), (.t 3, 3), (.t 7, 1), (.t 17419, 1)]⟩,
  ⟨135, 5501, 226, .l 2077080851 2 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.t 557, 1), (.t 5737, 1)], .l 2077080853 14 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.l 2247923 2 [(.t 2, 1),
    (.l 1123961 3 [(.t 2, 3), (.t 5, 1), (.t 28099, 1)], 1)], 1)]⟩,
  ⟨136, 5519, 670, .l 196586711831 17 [(.t 2, 1), (.t 5, 1), (.t 181, 1), (.l 108611443 5 [(.t 2, 1), (.t 3, 4), (.t 761, 1), (.t 881, 1)], 1)], .l 196586711833 5 [(.t 2, 3), (.t 3, 1), (.t 7, 1),
    (.l 1170158999 7 [(.t 2, 1), (.t 4451, 1), (.l 131449 14 [(.t 2, 3), (.t 3, 1), (.t 5477, 1)], 1)], 1)]⟩,
  ⟨137, 5639, 37, .l 18232937 3 [(.t 2, 3), (.l 2279117 14 [(.t 2, 2), (.t 7, 1), (.t 23, 1), (.t 3539, 1)], 1)], .l 18232939 2 [(.t 2, 1), (.t 3, 4), (.t 29, 1), (.t 3881, 1)]⟩,
  ⟨138, 5651, 58, .l 5230427 2 [(.t 2, 1), (.t 1103, 1), (.t 2371, 1)], .l 5230429 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 71, 1), (.t 877, 1)]⟩,
  ⟨139, 5657, 157, .l 360696221 2 [(.t 2, 2), (.t 5, 1), (.t 149, 1), (.l 121039 3 [(.t 2, 1), (.t 3, 1), (.t 20173, 1)], 1)], .l 360696223 5 [(.t 2, 1), (.t 3, 2), (.t 31, 1), (.t 373, 1), (.t 1733,
    1)]⟩,
  ⟨140, 5741, 76, .t 1301, .t 1303⟩,
  ⟨141, 5849, 70, .l 900671 7 [(.t 2, 1), (.t 5, 1), (.l 90067 2 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 883, 1)], 1)], .l 900673 5 [(.t 2, 6), (.t 3, 1), (.t 4691, 1)]⟩,
  ⟨142, 5867, 358, .l 14956556567 5 [(.t 2, 1), (.t 7, 1), (.l 1068325469 2 [(.t 2, 2), (.t 7, 1), (.l 38154481 33 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 1747, 1)], 1)], 1)],
    .l 14956556569 23 [(.t 2, 3), (.t 3, 1), (.t 2083, 1), (.l 299179 2 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 1511, 1)], 1)]⟩,
  ⟨143, 5879, 142, .l 204061367 5 [(.t 2, 1), (.t 199, 1), (.l 512717 2 [(.t 2, 2), (.t 23, 1), (.t 5573, 1)], 1)], .l 204061369 11 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 19, 1), (.t 63929, 1)]⟩,
  ⟨144, 6089, 37, .l 22278437 2 [(.t 2, 2), (.l 5569609 7 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 17, 2), (.t 73, 1)], 1)], .l 22278439 3 [(.t 2, 1), (.t 3, 2), (.t 7, 2), (.t 13, 1), (.t 29, 1),
    (.t 67, 1)]⟩,
  ⟨145, 6131, 82, .l 351731 2 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.t 2069, 1)], .l 351733 5 [(.t 2, 2), (.t 3, 1), (.t 29311, 1)]⟩,
  ⟨146, 6197, 73, .l 753497 3 [(.t 2, 3), (.t 97, 1), (.t 971, 1)], .l 753499 2 [(.t 2, 1), (.t 3, 2), (.t 41, 1), (.t 1021, 1)]⟩,
  ⟨147, 6269, 175, .l 593214911 7 [(.t 2, 1), (.t 5, 1), (.t 59, 1), (.t 263, 1), (.t 3823, 1)], .l 593214913 5 [(.t 2, 6), (.t 3, 2), (.t 383, 1), (.t 2689, 1)]⟩,
  ⟨148, 6299, 175, .l 591754451 2 [(.t 2, 1), (.t 5, 2), (.t 7, 1), (.l 1690727 5 [(.t 2, 1), (.l 845363 2 [(.t 2, 1), (.t 7, 1), (.t 60383, 1)], 1)], 1)], .l 591754453 6 [(.t 2, 2), (.t 3, 1),
    (.t 67, 1), (.l 736013 2 [(.t 2, 2), (.l 184003 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 13, 1), (.t 337, 1)], 1)], 1)]⟩,
  ⟨149, 6359, 160, .l 370216241 3 [(.t 2, 4), (.t 5, 1), (.t 43, 1), (.l 107621 2 [(.t 2, 2), (.t 5, 1), (.t 5381, 1)], 1)], .l 370216243 3 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 17, 1),
    (.l 109987 3 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 797, 1)], 1)]⟩,
  ⟨150, 6449, 82, .t 75707, .t 75709⟩,
  ⟨151, 6551, 82, .t 30011, .t 30013⟩,
  ⟨152, 6569, 82, .t 24107, .t 24109⟩,
  ⟨153, 6659, 235, .l 2358656591 7 [(.t 2, 1), (.t 5, 1), (.t 149, 1), (.l 1582991 13 [(.t 2, 1), (.t 5, 1), (.t 311, 1), (.t 509, 1)], 1)], .l 2358656593 7 [(.t 2, 4), (.t 3, 1),
    (.l 49138679 7 [(.t 2, 1), (.l 24569339 2 [(.t 2, 1), (.l 12284669 2 [(.t 2, 2), (.t 11, 1), (.t 23, 1), (.t 61, 1), (.t 199, 1)], 1)], 1)], 1)]⟩,
  ⟨154, 6689, 130, .l 104264651 2 [(.t 2, 1), (.t 5, 2), (.t 7, 2), (.t 42557, 1)], .l 104264653 2 [(.t 2, 2), (.t 3, 1), (.t 107, 1), (.l 81203 2 [(.t 2, 1), (.t 11, 1), (.t 3691, 1)], 1)]⟩,
  ⟨155, 6701, 73, .l 1882457 3 [(.t 2, 3), (.l 235307 2 [(.t 2, 1), (.t 29, 1), (.t 4057, 1)], 1)], .l 1882459 2 [(.t 2, 1), (.t 3, 2), (.t 23, 1), (.t 4547, 1)]⟩,
  ⟨156, 6761, 82, .t 1451, .t 1453⟩,
  ⟨157, 6779, 10, .l 44609051 2 [(.t 2, 1), (.t 5, 2), (.t 37, 1), (.t 24113, 1)], .l 44609053 2 [(.t 2, 2), (.t 3, 1), (.t 23, 1), (.l 161627 2 [(.t 2, 1), (.t 211, 1), (.t 383, 1)], 1)]⟩,
  ⟨158, 6791, 79, .l 302579 2 [(.t 2, 1), (.l 151289 3 [(.t 2, 3), (.t 18911, 1)], 1)], .l 302581 6 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 41, 2)]⟩,
  ⟨159, 6827, 148, .l 227316077 2 [(.t 2, 2), (.t 13, 1), (.t 19, 1), (.l 230077 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 11, 1), (.t 83, 1)], 1)], .l 227316079 3 [(.t 2, 1), (.t 3, 3), (.t 11, 1),
    (.t 17, 1), (.t 22511, 1)]⟩,
  ⟨160, 6869, 112, .l 32205737 3 [(.t 2, 3), (.l 4025717 2 [(.t 2, 2), (.t 239, 1), (.t 4211, 1)], 1)], .l 32205739 2 [(.t 2, 1), (.t 3, 1), (.l 5367623 5 [(.t 2, 1), (.t 13, 1), (.l 206447 5 [(.t 2,
    1), (.t 109, 1), (.t 947, 1)], 1)], 1)]⟩,
  ⟨161, 6947, 91, .l 1779647 5 [(.t 2, 1), (.t 11, 1), (.t 41, 1), (.t 1973, 1)], .l 1779649 19 [(.t 2, 6), (.t 3, 1), (.t 13, 1), (.t 23, 1), (.t 31, 1)]⟩,
  ⟨162, 6959, 85, .t 70841, .t 70843⟩,
  ⟨163, 7127, 115, .l 37185719 7 [(.t 2, 1), (.l 18592859 2 [(.t 2, 1), (.t 2083, 1), (.t 4463, 1)], 1)], .l 37185721 14 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 11, 2), (.t 13, 1), (.t 197, 1)]⟩,
  ⟨164, 7211, 85, .t 281, .t 283⟩,
  ⟨165, 7307, 58, .l 15547307 2 [(.t 2, 1), (.t 29, 1), (.t 31, 1), (.t 8647, 1)], .l 15547309 2 [(.t 2, 2), (.t 3, 1), (.t 7, 2), (.t 137, 1), (.t 193, 1)]⟩,
  ⟨166, 7331, 103, .l 10745387 2 [(.t 2, 1), (.t 211, 1), (.t 25463, 1)], .l 10745389 6 [(.t 2, 2), (.t 3, 2), (.l 298483 5 [(.t 2, 1), (.t 3, 1), (.t 49747, 1)], 1)]⟩,
  ⟨167, 7349, 160, .l 333099161 7 [(.t 2, 3), (.t 5, 1), (.t 37, 1), (.l 225067 2 [(.t 2, 1), (.t 3, 1), (.t 37511, 1)], 1)], .l 333099163 11 [(.t 2, 1), (.t 3, 3), (.t 11, 1), (.t 29, 1), (.t 61,
    1), (.t 317, 1)]⟩,
  ⟨168, 7457, 58, .l 16752707 2 [(.t 2, 1), (.t 457, 1), (.t 18329, 1)], .l 16752709 2 [(.t 2, 2), (.t 3, 2), (.t 7, 2), (.t 9497, 1)]⟩,
  ⟨169, 7487, 76, .l 2927597 2 [(.t 2, 2), (.t 7, 1), (.t 19, 1), (.t 5503, 1)], .l 2927599 3 [(.t 2, 1), (.t 3, 1), (.l 487933 11 [(.t 2, 2), (.t 3, 1), (.t 73, 1), (.t 557, 1)], 1)]⟩,
  ⟨170, 7547, 22, .l 49885991 11 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 11, 1), (.t 17, 1), (.t 37, 1), (.t 103, 1)], .l 49885993 5 [(.t 2, 3), (.t 3, 2), (.t 13, 1), (.t 223, 1), (.t 239, 1)]⟩,
  ⟨171, 7559, 55, .l 20557211 2 [(.t 2, 1), (.t 5, 1), (.t 97, 1), (.t 21193, 1)], .l 20557213 2 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.l 131777 3 [(.t 2, 6), (.t 29, 1), (.t 71, 1)], 1)]⟩,
  ⟨172, 7589, 577, .l 105846116177 3 [(.t 2, 4), (.t 17, 1), (.l 389140133 2 [(.t 2, 2), (.t 17, 1), (.l 5722649 3 [(.t 2, 3), (.t 19, 1), (.t 37649, 1)], 1)], 1)], .l 105846116179 2 [(.t 2, 1),
    (.t 3, 1), (.t 11, 1), (.t 97, 1), (.t 1049, 1), (.t 15761, 1)]⟩,
  ⟨173, 7757, 247, .l 2835775751 7 [(.t 2, 1), (.t 5, 3), (.t 311, 1), (.t 36473, 1)], .l 2835775753 5 [(.t 2, 3), (.t 3, 1), (.l 118157323 3 [(.t 2, 1), (.t 3, 1), (.l 19692887 5 [(.t 2, 1),
    (.l 9846443 2 [(.t 2, 1), (.l 4923221 2 [(.t 2, 2), (.t 5, 1), (.t 37, 1), (.t 6653, 1)], 1)], 1)], 1)], 1)]⟩,
  ⟨174, 7877, 91, .l 163307 2 [(.t 2, 1), (.t 11, 1), (.t 13, 1), (.t 571, 1)], .l 163309 2 [(.t 2, 2), (.t 3, 1), (.t 31, 1), (.t 439, 1)]⟩,
  ⟨175, 7949, 67, .l 11971667 2 [(.t 2, 1), (.t 7, 1), (.l 855119 11 [(.t 2, 1), (.t 11, 1), (.t 47, 1), (.t 827, 1)], 1)], .l 11971669 2 [(.t 2, 2), (.t 3, 1), (.t 419, 1), (.t 2381, 1)]⟩,
  ⟨176, 8009, 85, .l 614741 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 4391, 1)], .l 614743 3 [(.t 2, 1), (.t 3, 1), (.t 29, 1), (.t 3533, 1)]⟩,
  ⟨177, 8087, 85, .l 743129 3 [(.t 2, 3), (.t 19, 1), (.t 4889, 1)], .l 743131 10 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 23, 1), (.t 359, 1)]⟩,
  ⟨178, 8219, 97, .l 1416197 2 [(.t 2, 2), (.t 487, 1), (.t 727, 1)], .l 1416199 3 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.t 4817, 1)]⟩,
  ⟨179, 8231, 91, .t 2591, .t 2593⟩,
  ⟨180, 8291, 91, .t 191, .t 193⟩,
  ⟨181, 8387, 31, .l 55145507 2 [(.t 2, 1), (.t 13, 1), (.l 2120981 2 [(.t 2, 2), (.t 5, 1), (.t 173, 1), (.t 613, 1)], 1)], .l 55145509 6 [(.t 2, 2), (.t 3, 1), (.t 11, 2), (.t 163, 1), (.t 233,
    1)]⟩,
  ⟨182, 8429, 97, .l 960497 3 [(.t 2, 4), (.t 173, 1), (.t 347, 1)], .l 960499 2 [(.t 2, 1), (.t 3, 4), (.t 7, 2), (.t 11, 2)]⟩,
  ⟨183, 8537, 88, .l 628937 3 [(.t 2, 3), (.t 7, 1), (.t 11, 1), (.t 1021, 1)], .l 628939 3 [(.t 2, 1), (.t 3, 3), (.t 19, 1), (.t 613, 1)]⟩,
  ⟨184, 8597, 85, .l 1882469 2 [(.t 2, 2), (.t 7, 1), (.t 67231, 1)], .l 1882471 12 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 131, 1), (.t 479, 1)]⟩,
  ⟨185, 8627, 61, .l 24068897 3 [(.t 2, 5), (.t 19, 1), (.t 31, 1), (.t 1277, 1)], .l 24068899 7 [(.t 2, 1), (.t 3, 2), (.t 7, 2), (.t 29, 1), (.t 941, 1)]⟩,
  ⟨186, 8819, 277, .l 4611768377 3 [(.t 2, 3), (.l 576471047 10 [(.t 2, 1), (.t 257, 1), (.l 1121539 23 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 16993, 1)], 1)], 1)], .l 4611768379 2 [(.t 2, 1), (.t 3,
    1), (.t 7, 2), (.t 239, 1), (.t 65633, 1)]⟩,
  ⟨187, 8837, 73, .l 12306137 3 [(.t 2, 3), (.l 1538267 2 [(.t 2, 1), (.t 233, 1), (.t 3301, 1)], 1)], .l 12306139 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.l 157771 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1),
    (.t 1753, 1)], 1)]⟩,
  ⟨188, 8861, 25, .l 67831721 3 [(.t 2, 3), (.t 5, 1), (.t 11, 1), (.t 31, 1), (.t 4973, 1)], .l 67831723 3 [(.t 2, 1), (.t 3, 3), (.t 7, 1), (.t 139, 1), (.t 1291, 1)]⟩,
  ⟨189, 8969, 40, .l 54302201 3 [(.t 2, 3), (.t 5, 2), (.t 61, 1), (.t 4451, 1)], .l 54302203 2 [(.t 2, 1), (.t 3, 2), (.t 47, 1), (.t 64187, 1)]⟩,
  ⟨190, 8999, 427, .l 30043289327 5 [(.t 2, 1), (.t 19, 1), (.t 29, 1), (.l 27262513 5 [(.t 2, 4), (.t 3, 2), (.t 83, 1), (.t 2281, 1)], 1)], .l 30043289329 19 [(.t 2, 4), (.t 3, 1), (.t 13, 1),
    (.l 48146297 3 [(.t 2, 3), (.t 11, 1), (.t 101, 1), (.t 5417, 1)], 1)]⟩,
  ⟨191, 9011, 112, .l 12482201 3 [(.t 2, 3), (.t 5, 2), (.t 139, 1), (.t 449, 1)], .l 12482203 3 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 223, 1), (.t 491, 1)]⟩,
  ⟨192, 9041, 133, .l 74788037 2 [(.t 2, 2), (.t 79, 1), (.t 311, 1), (.t 761, 1)], .l 74788039 3 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.l 319607 5 [(.t 2, 1), (.t 7, 1), (.t 37, 1), (.t 617, 1)], 1)]⟩,
  ⟨193, 9239, 355, .l 13638970151 7 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.l 20983031 11 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.l 110437 2 [(.t 2, 2), (.t 3, 1), (.t 9203, 1)], 1)], 1)],
    .l 13638970153 5 [(.t 2, 3), (.t 3, 2), (.l 189430141 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 1303, 1), (.t 2423, 1)], 1)]⟩,
  ⟨194, 9281, 58, .l 35010947 2 [(.t 2, 1), (.t 29, 1), (.t 73, 1), (.t 8269, 1)], .l 35010949 6 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.l 416797 2 [(.t 2, 2), (.t 3, 1), (.t 47, 1), (.t 739, 1)], 1)]⟩,
  ⟨195, 9341, 97, .t 4721, .t 4723⟩,
  ⟨196, 9419, 97, .t 197, .t 199⟩,
  ⟨197, 9431, 91, .l 1322591 14 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.t 6961, 1)], .l 1322593 5 [(.t 2, 5), (.t 3, 1), (.t 23, 1), (.t 599, 1)]⟩,
  ⟨198, 9437, 97, .t 881, .t 883⟩,
  ⟨199, 9461, 97, .t 2801, .t 2803⟩,
  ⟨200, 9629, 112, .l 8497337 3 [(.t 2, 3), (.t 347, 1), (.t 3061, 1)], .l 8497339 2 [(.t 2, 1), (.t 3, 1), (.l 1416223 3 [(.t 2, 1), (.t 3, 2), (.t 19, 1), (.t 41, 1), (.t 101, 1)], 1)]⟩]

/-- Rows 201 to 300. -/
def T2 : List Row := [
  ⟨201, 9677, 91, .l 1948907 2 [(.t 2, 1), (.t 19, 1), (.t 51287, 1)], .l 1948909 2 [(.t 2, 2), (.t 3, 1), (.t 13, 2), (.t 31, 2)]⟩,
  ⟨202, 9719, 175, .l 437061011 2 [(.t 2, 1), (.t 5, 1), (.t 1627, 1), (.t 26863, 1)], .l 437061013 2 [(.t 2, 2), (.t 3, 1), (.l 36421751 7 [(.t 2, 1), (.t 5, 3), (.l 145687 3 [(.t 2, 1), (.t 3, 1),
    (.t 24281, 1)], 1)], 1)]⟩,
  ⟨203, 9767, 112, .l 7711841 3 [(.t 2, 5), (.t 5, 1), (.t 157, 1), (.t 307, 1)], .l 7711843 2 [(.t 2, 1), (.t 3, 1), (.t 521, 1), (.t 2467, 1)]⟩,
  ⟨204, 9857, 100, .t 20549, .t 20551⟩,
  ⟨205, 9929, 52, .l 52200677 2 [(.t 2, 2), (.t 11, 1), (.t 17, 1), (.t 19, 1), (.t 3673, 1)], .l 52200679 3 [(.t 2, 1), (.t 3, 1), (.l 8700113 3 [(.t 2, 4), (.t 79, 1), (.t 6883, 1)], 1)]⟩,
  ⟨206, 10007, 100, .t 149, .t 151⟩,
  ⟨207, 10037, 118, .l 15108887 5 [(.t 2, 1), (.t 13, 1), (.t 17, 1), (.t 34183, 1)], .l 15108889 7 [(.t 2, 3), (.t 3, 1), (.l 629537 3 [(.t 2, 5), (.t 103, 1), (.t 191, 1)], 1)]⟩,
  ⟨208, 10067, 301, .l 6485725457 3 [(.t 2, 4), (.t 7, 2), (.l 8272609 13 [(.t 2, 5), (.t 3, 1), (.t 17, 1), (.t 37, 1), (.t 137, 1)], 1)], .l 6485725459 3 [(.t 2, 1), (.t 3, 3), (.t 877, 1),
    (.l 136951 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 11, 1), (.t 83, 1)], 1)]⟩,
  ⟨209, 10091, 46, .l 63600671 21 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 908581 6 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 19, 1), (.t 797, 1)], 1)], .l 63600673 5 [(.t 2, 5), (.t 3, 1), (.t 17, 1),
    (.t 38971, 1)]⟩,
  ⟨210, 10139, 100, .t 19421, .t 19423⟩,
  ⟨211, 10271, 73, .l 24423437 2 [(.t 2, 2), (.t 19, 1), (.t 97, 1), (.t 3313, 1)], .l 24423439 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 521, 1), (.t 601, 1)]⟩,
  ⟨212, 10301, 97, .l 795761 3 [(.t 2, 4), (.t 5, 1), (.t 7, 3), (.t 29, 1)], .l 795763 3 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 4019, 1)]⟩,
  ⟨213, 10331, 100, .l 109661 3 [(.t 2, 2), (.t 5, 1), (.t 5483, 1)], .l 109663 11 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.t 373, 1)]⟩,
  ⟨214, 10427, 121, .l 17757917 2 [(.t 2, 2), (.t 11, 1), (.t 31, 1), (.t 47, 1), (.t 277, 1)], .l 17757919 7 [(.t 2, 1), (.t 3, 2), (.t 29, 1), (.t 34019, 1)]⟩,
  ⟨215, 10457, 76, .l 21911837 2 [(.t 2, 2), (.l 5477959 3 [(.t 2, 1), (.t 3, 2), (.l 304331 2 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 2341, 1)], 1)], 1)], .l 21911839 3 [(.t 2, 1), (.t 3, 1), (.t 13,
    1), (.l 280921 29 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 2341, 1)], 1)]⟩,
  ⟨216, 10499, 37, .l 83356937 5 [(.t 2, 3), (.t 13, 1), (.t 41, 1), (.t 113, 1), (.t 173, 1)], .l 83356939 7 [(.t 2, 1), (.t 3, 4), (.t 7, 2), (.t 10501, 1)]⟩,
  ⟨217, 10529, 112, .l 4060337 3 [(.t 2, 4), (.t 7, 2), (.t 5179, 1)], .l 4060339 2 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 35617, 1)]⟩,
  ⟨218, 10709, 97, .l 1690097 3 [(.t 2, 4), (.t 73, 1), (.t 1447, 1)], .l 1690099 2 [(.t 2, 1), (.t 3, 1), (.l 281683 2 [(.t 2, 1), (.t 3, 2), (.t 15649, 1)], 1)]⟩,
  ⟨219, 10859, 85, .l 13206041 6 [(.t 2, 3), (.t 5, 1), (.t 37, 1), (.t 8923, 1)], .l 13206043 2 [(.t 2, 1), (.t 3, 2), (.t 17, 1), (.t 103, 1), (.t 419, 1)]⟩,
  ⟨220, 10889, 310, .l 7260914831 7 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 179, 1), (.l 312029 2 [(.t 2, 2), (.t 78007, 1)], 1)], .l 7260914833 5 [(.t 2, 4), (.t 3, 1), (.t 409, 1),
    (.l 369851 2 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.t 569, 1)], 1)]⟩,
  ⟨221, 10937, 28, .l 103083437 2 [(.t 2, 2), (.t 19, 1), (.t 859, 1), (.t 1579, 1)], .l 103083439 3 [(.t 2, 1), (.t 3, 1), (.t 311, 1), (.t 55243, 1)]⟩,
  ⟨222, 11057, 247, .l 2495202551 7 [(.t 2, 1), (.t 5, 2), (.t 19, 1), (.t 107, 1), (.t 24547, 1)], .l 2495202553 5 [(.t 2, 3), (.t 3, 2), (.t 47, 1), (.l 737353 20 [(.t 2, 3), (.t 3, 2), (.t 7, 2),
    (.t 11, 1), (.t 19, 1)], 1)]⟩,
  ⟨223, 11069, 70, .l 38056631 7 [(.t 2, 1), (.t 5, 1), (.l 3805663 10 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 19, 2), (.t 251, 1)], 1)], .l 38056633 10 [(.t 2, 3), (.t 3, 1), (.t 409, 1), (.t 3877,
    1)]⟩,
  ⟨224, 11117, 385, .l 18798604049 3 [(.t 2, 4), (.t 7, 1), (.t 991, 1), (.l 169369 11 [(.t 2, 3), (.t 3, 1), (.t 7057, 1)], 1)], .l 18798604051 2 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 593, 1),
    (.l 211339 2 [(.t 2, 1), (.t 3, 2), (.t 59, 1), (.t 199, 1)], 1)]⟩,
  ⟨225, 11159, 70, .l 39175151 7 [(.t 2, 1), (.t 5, 2), (.t 7, 1), (.t 19, 1), (.t 43, 1), (.t 137, 1)], .l 39175153 5 [(.t 2, 4), (.t 3, 1), (.t 79, 1), (.t 10331, 1)]⟩,
  ⟨226, 11171, 151, .l 135257051 6 [(.t 2, 1), (.t 5, 2), (.l 2705141 2 [(.t 2, 2), (.t 5, 1), (.l 135257 5 [(.t 2, 3), (.t 11, 1), (.t 29, 1), (.t 53, 1)], 1)], 1)], .l 135257053 2 [(.t 2, 2), (.t 3,
    1), (.t 7, 2), (.t 37, 1), (.t 6217, 1)]⟩,
  ⟨227, 11351, 1, .l 128822501 3 [(.t 2, 2), (.t 5, 4), (.t 227, 2)], .l 128822503 5 [(.t 2, 1), (.t 3, 1), (.l 21470417 5 [(.t 2, 4), (.t 11, 1), (.t 43, 1), (.t 2837, 1)], 1)]⟩,
  ⟨228, 11489, 37, .l 102414437 2 [(.t 2, 2), (.t 89, 1), (.l 287681 3 [(.t 2, 6), (.t 5, 1), (.t 29, 1), (.t 31, 1)], 1)], .l 102414439 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 109, 1), (.t 7457, 1)]⟩,
  ⟨229, 11549, 70, .l 44209271 7 [(.t 2, 1), (.t 5, 1), (.t 7, 3), (.t 12889, 1)], .l 44209273 5 [(.t 2, 3), (.t 3, 1), (.t 311, 1), (.t 5923, 1)]⟩,
  ⟨230, 11699, 127, .l 19625027 5 [(.t 2, 1), (.t 23, 1), (.l 426631 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 14221, 1)], 1)], .l 19625029 2 [(.t 2, 2), (.t 3, 1), (.t 43, 1), (.t 73, 1), (.t 521, 1)]⟩,
  ⟨231, 11717, 7, .l 136142231 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 509, 1), (.t 3821, 1)], .l 136142233 5 [(.t 2, 3), (.t 3, 1), (.t 89, 1), (.t 63737, 1)]⟩,
  ⟨232, 11777, 103, .l 1364327 5 [(.t 2, 1), (.t 53, 1), (.t 61, 1), (.t 211, 1)], .l 1364329 13 [(.t 2, 3), (.t 3, 2), (.t 7, 1), (.t 2707, 1)]⟩,
  ⟨233, 11831, 94, .l 8970119 7 [(.t 2, 1), (.t 17, 1), (.l 263827 7 [(.t 2, 1), (.t 3, 2), (.t 14657, 1)], 1)], .l 8970121 7 [(.t 2, 3), (.t 3, 2), (.t 5, 1), (.t 24917, 1)]⟩,
  ⟨234, 11939, 70, .l 49547591 7 [(.t 2, 1), (.t 5, 1), (.t 1721, 1), (.t 2879, 1)], .l 49547593 5 [(.t 2, 3), (.t 3, 3), (.t 19, 1), (.t 12073, 1)]⟩,
  ⟨235, 11969, 100, .l 3877061 2 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 17623, 1)], .l 3877063 10 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 92311 7 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 17, 1), (.t 181,
    1)], 1)]⟩,
  ⟨236, 12041, 97, .l 6927521 6 [(.t 2, 5), (.t 5, 1), (.t 29, 1), (.t 1493, 1)], .l 6927523 2 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.t 23563, 1)]⟩,
  ⟨237, 12071, 112, .l 223841 3 [(.t 2, 5), (.t 5, 1), (.t 1399, 1)], .l 223843 3 [(.t 2, 1), (.t 3, 1), (.t 37307, 1)]⟩,
  ⟨238, 12107, 88, .l 19035857 3 [(.t 2, 4), (.t 7, 1), (.t 349, 1), (.t 487, 1)], .l 19035859 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.l 137941 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 11, 2), (.t 19,
    1)], 1)]⟩,
  ⟨239, 12161, 109, .t 78509, .t 78511⟩,
  ⟨240, 12239, 52, .l 90916277 2 [(.t 2, 2), (.t 11, 1), (.t 29, 1), (.t 43, 1), (.t 1657, 1)], .l 90916279 3 [(.t 2, 1), (.t 3, 1), (.l 15152713 23 [(.t 2, 3), (.t 3, 1), (.t 17, 1), (.t 37139, 1)],
    1)]⟩,
  ⟨241, 12251, 265, .l 3360984941 3 [(.t 2, 2), (.t 5, 1), (.t 23, 1), (.l 7306489 23 [(.t 2, 3), (.t 3, 2), (.t 7, 2), (.t 19, 1), (.t 109, 1)], 1)], .l 3360984943 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1),
    (.l 80023451 2 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.l 123113 3 [(.t 2, 3), (.t 11, 1), (.t 1399, 1)], 1)], 1)]⟩,
  ⟨242, 12377, 97, .l 8809121 3 [(.t 2, 5), (.t 5, 1), (.t 55057, 1)], .l 8809123 2 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.t 19, 2), (.t 83, 1)]⟩,
  ⟨243, 12539, 112, .t 137, .t 139⟩,
  ⟨244, 12611, 109, .l 533009 3 [(.t 2, 4), (.t 7, 1), (.t 4759, 1)], .l 533011 14 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 109, 1), (.t 163, 1)]⟩,
  ⟨245, 12821, 91, .l 20611691 2 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.l 187379 2 [(.t 2, 1), (.t 19, 1), (.t 4931, 1)], 1)], .l 20611693 2 [(.t 2, 2), (.t 3, 3), (.t 29, 1), (.t 6581, 1)]⟩,
  ⟨246, 12917, 82, .l 38353331 2 [(.t 2, 1), (.t 5, 1), (.t 113, 1), (.t 33941, 1)], .l 38353333 2 [(.t 2, 2), (.t 3, 1), (.l 3196111 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.l 106537 5 [(.t 2, 3),
    (.t 3, 1), (.t 23, 1), (.t 193, 1)], 1)], 1)]⟩,
  ⟨247, 13001, 112, .l 208961 3 [(.t 2, 6), (.t 5, 1), (.t 653, 1)], .l 208963 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 19, 1), (.t 47, 1)]⟩,
  ⟨248, 13007, 112, .l 214481 3 [(.t 2, 4), (.t 5, 1), (.t 7, 1), (.t 383, 1)], .l 214483 2 [(.t 2, 1), (.t 3, 1), (.t 35747, 1)]⟩,
  ⟨249, 13217, 115, .t 179, .t 181⟩,
  ⟨250, 13337, 73, .l 64128137 3 [(.t 2, 3), (.t 43, 1), (.l 186419 2 [(.t 2, 1), (.t 83, 1), (.t 1123, 1)], 1)], .l 64128139 2 [(.t 2, 1), (.t 3, 1), (.l 10688023 5 [(.t 2, 1), (.t 3, 2), (.t 101,
    1), (.t 5879, 1)], 1)]⟩,
  ⟨251, 13397, 121, .l 1547657 5 [(.t 2, 3), (.t 11, 1), (.t 43, 1), (.t 409, 1)], .l 1547659 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 71, 1), (.t 173, 1)]⟩,
  ⟨252, 13679, 127, .l 6002627 2 [(.t 2, 1), (.t 7, 1), (.l 428759 7 [(.t 2, 1), (.t 11, 1), (.t 19489, 1)], 1)], .l 6002629 2 [(.t 2, 2), (.t 3, 1), (.t 43, 1), (.t 11633, 1)]⟩,
  ⟨253, 13691, 82, .l 48539171 2 [(.t 2, 1), (.t 5, 1), (.l 4853917 15 [(.t 2, 2), (.t 3, 2), (.t 73, 1), (.t 1847, 1)], 1)], .l 48539173 5 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.l 367721 3 [(.t 2, 3),
    (.t 5, 1), (.t 29, 1), (.t 317, 1)], 1)]⟩,
  ⟨254, 13709, 175, .l 286151231 7 [(.t 2, 1), (.t 5, 1), (.l 28615123 2 [(.t 2, 1), (.t 3, 2), (.t 761, 1), (.t 2089, 1)], 1)], .l 286151233 5 [(.t 2, 6), (.t 3, 1), (.l 1490371 2 [(.t 2, 1), (.t 3,
    1), (.t 5, 1), (.t 7, 1), (.t 47, 1), (.t 151, 1)], 1)]⟩,
  ⟨255, 13721, 115, .l 246131 2 [(.t 2, 1), (.t 5, 1), (.t 151, 1), (.t 163, 1)], .l 246133 2 [(.t 2, 2), (.t 3, 3), (.t 43, 1), (.t 53, 1)]⟩,
  ⟨256, 13757, 103, .l 9910007 5 [(.t 2, 1), (.t 37, 1), (.l 133919 7 [(.t 2, 1), (.t 66959, 1)], 1)], .l 9910009 11 [(.t 2, 3), (.t 3, 2), (.l 137639 13 [(.t 2, 1), (.t 68819, 1)], 1)]⟩,
  ⟨257, 13829, 370, .l 15146471411 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 61, 1), (.t 113, 1), (.t 31391, 1)], .l 15146471413 2 [(.t 2, 2), (.t 3, 2), (.t 31, 1), (.t 41, 1), (.l 331027 3 [(.t 2, 1),
    (.t 3, 1), (.t 55171, 1)], 1)]⟩,
  ⟨258, 13877, 145, .l 51094049 3 [(.t 2, 5), (.t 193, 1), (.t 8273, 1)], .l 51094051 2 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 7, 1), (.t 48661, 1)]⟩,
  ⟨259, 13901, 109, .l 4080509 2 [(.t 2, 2), (.t 37, 1), (.t 79, 1), (.t 349, 1)], .l 4080511 12 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.t 7, 1), (.t 17, 1), (.t 127, 1)]⟩,
  ⟨260, 13931, 97, .l 20448581 2 [(.t 2, 2), (.t 5, 1), (.l 1022429 2 [(.t 2, 2), (.t 11, 1), (.t 19, 1), (.t 1223, 1)], 1)], .l 20448583 6 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.t 11, 1), (.t 6323, 1)]⟩,
  ⟨261, 13997, 106, .l 7623227 2 [(.t 2, 1), (.t 13, 1), (.l 293201 3 [(.t 2, 4), (.t 5, 2), (.t 733, 1)], 1)], .l 7623229 6 [(.t 2, 2), (.t 3, 1), (.t 137, 1), (.t 4637, 1)]⟩,
  ⟨262, 14009, 25, .l 179131481 6 [(.t 2, 3), (.t 5, 1), (.t 11, 1), (.t 443, 1), (.t 919, 1)], .l 179131483 5 [(.t 2, 1), (.t 3, 2), (.t 17, 1), (.t 107, 1), (.t 5471, 1)]⟩,
  ⟨263, 14081, 427, .l 28307389931 2 [(.t 2, 1), (.t 5, 1), (.t 59, 1), (.t 191, 1), (.l 251197 2 [(.t 2, 2), (.t 3, 1), (.t 11, 2), (.t 173, 1)], 1)], .l 28307389933 14 [(.t 2, 2), (.t 3, 2), (.t 19,
    1), (.t 23, 1), (.t 467, 1), (.t 3853, 1)]⟩,
  ⟨264, 14249, 70, .l 87403871 7 [(.t 2, 1), (.t 5, 1), (.l 8740387 2 [(.t 2, 1), (.t 3, 4), (.t 163, 1), (.t 331, 1)], 1)], .l 87403873 5 [(.t 2, 5), (.t 3, 1), (.l 910457 3 [(.t 2, 3), (.t 73, 1),
    (.t 1559, 1)], 1)]⟩,
  ⟨265, 14321, 139, .l 25000139 2 [(.t 2, 1), (.l 12500069 10 [(.t 2, 2), (.t 7, 1), (.t 31, 1), (.t 14401, 1)], 1)], .l 25000141 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 37879, 1)]⟩,
  ⟨266, 14387, 133, .l 10903337 5 [(.t 2, 3), (.t 157, 1), (.t 8681, 1)], .l 10903339 2 [(.t 2, 1), (.t 3, 2), (.t 43, 1), (.t 14087, 1)]⟩,
  ⟨267, 14447, 175, .l 261727859 2 [(.t 2, 1), (.t 7, 1), (.t 941, 1), (.t 19867, 1)], .l 261727861 6 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 1087, 1), (.t 4013, 1)]⟩,
  ⟨268, 14549, 10, .l 208773611 6 [(.t 2, 1), (.t 5, 1), (.t 29, 1), (.t 37, 1), (.t 19457, 1)], .l 208773613 2 [(.t 2, 2), (.t 3, 4), (.l 644363 2 [(.t 2, 1), (.t 199, 1), (.t 1619, 1)], 1)]⟩,
  ⟨269, 14561, 49, .l 147865649 3 [(.t 2, 4), (.t 7, 1), (.t 43, 1), (.t 30703, 1)], .l 147865651 2 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 67, 1), (.t 14713, 1)]⟩,
  ⟨270, 14591, 79, .l 69722579 6 [(.t 2, 1), (.t 37, 1), (.t 839, 1), (.t 1123, 1)], .l 69722581 7 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.l 1162043 5 [(.t 2, 1), (.t 7, 1), (.l 83003 2 [(.t 2, 1),
    (.t 47, 1), (.t 883, 1)], 1)], 1)]⟩,
  ⟨271, 14627, 247, .l 2151290171 6 [(.t 2, 1), (.t 5, 1), (.t 3499, 1), (.t 61483, 1)], .l 2151290173 11 [(.t 2, 2), (.t 3, 1), (.t 41, 1), (.t 43, 1), (.t 61, 1), (.t 1667, 1)]⟩,
  ⟨272, 14867, 121, .t 51197, .t 51199⟩,
  ⟨273, 15137, 163, .l 130690787 2 [(.t 2, 1), (.t 857, 1), (.t 76249, 1)], .l 130690789 2 [(.t 2, 2), (.t 3, 1), (.t 677, 1), (.t 16087, 1)]⟩,
  ⟨274, 15269, 100, .l 27762461 2 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 53, 1), (.t 2381, 1)], .l 27762463 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 13, 1), (.t 17, 1), (.t 997, 1)]⟩,
  ⟨275, 15287, 97, .l 34550981 2 [(.t 2, 2), (.t 5, 1), (.t 389, 1), (.t 4441, 1)], .l 34550983 3 [(.t 2, 1), (.t 3, 3), (.l 639833 3 [(.t 2, 3), (.l 79979 2 [(.t 2, 1), (.t 39989, 1)], 1)], 1)]⟩,
  ⟨276, 15329, 67, .l 117505667 2 [(.t 2, 1), (.t 17, 2), (.t 23, 1), (.t 8839, 1)], .l 117505669 10 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 457, 1), (.t 3061, 1)]⟩,
  ⟨277, 15359, 730, .l 267848687411 2 [(.t 2, 1), (.t 5, 1), (.l 26784868741 14 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.l 63773497 13 [(.t 2, 3), (.t 3, 2), (.t 37, 2), (.t 647, 1)], 1)], 1)],
    .l 267848687413 2 [(.t 2, 2), (.t 3, 3), (.l 2480080439 7 [(.t 2, 1), (.t 11, 1), (.t 397, 1), (.l 283957 5 [(.t 2, 2), (.t 3, 1), (.t 23663, 1)], 1)], 1)]⟩,
  ⟨278, 15581, 103, .l 24720887 5 [(.t 2, 1), (.t 83, 1), (.l 148921 13 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 17, 1), (.t 73, 1)], 1)], .l 24720889 13 [(.t 2, 3), (.t 3, 1), (.t 31, 1), (.t 149, 1),
    (.t 223, 1)]⟩,
  ⟨279, 15641, 79, .l 88360079 11 [(.t 2, 1), (.t 79, 2), (.t 7079, 1)], .l 88360081 11 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.t 347, 1), (.t 1061, 1)]⟩,
  ⟨280, 15647, 22, .l 229916591 7 [(.t 2, 1), (.t 5, 1), (.l 22991659 2 [(.t 2, 1), (.t 3, 1), (.t 113, 1), (.t 33911, 1)], 1)], .l 229916593 10 [(.t 2, 4), (.t 3, 2), (.t 439, 1), (.t 3637, 1)]⟩,
  ⟨281, 15731, 133, .l 3833897 3 [(.t 2, 3), (.t 11, 1), (.t 19, 1), (.t 2293, 1)], .l 3833899 2 [(.t 2, 1), (.t 3, 1), (.t 139, 1), (.t 4597, 1)]⟩,
  ⟨282, 15737, 100, .l 32913269 2 [(.t 2, 2), (.t 59, 1), (.t 89, 1), (.t 1567, 1)], .l 32913271 3 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.t 13, 1), (.t 9377, 1)]⟩,
  ⟨283, 15887, 133, .l 3247337 3 [(.t 2, 3), (.l 405917 2 [(.t 2, 2), (.t 7, 2), (.t 19, 1), (.t 109, 1)], 1)], .l 3247339 3 [(.t 2, 1), (.t 3, 1), (.t 373, 1), (.t 1451, 1)]⟩,
  ⟨284, 15971, 22, .l 239847191 17 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 431, 1), (.t 5059, 1)], .l 239847193 5 [(.t 2, 3), (.t 3, 2), (.t 13, 1), (.t 151, 1), (.t 1697, 1)]⟩,
  ⟨285, 16061, 97, .l 44249201 6 [(.t 2, 4), (.t 5, 2), (.l 110623 3 [(.t 2, 1), (.t 3, 1), (.t 103, 1), (.t 179, 1)], 1)], .l 44249203 2 [(.t 2, 1), (.t 3, 2), (.t 1051, 1), (.t 2339, 1)]⟩,
  ⟨286, 16067, 52, .l 178569821 3 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 13, 1), (.t 29, 1), (.t 2153, 1)], .l 178569823 3 [(.t 2, 1), (.t 3, 1), (.t 97, 1), (.l 306821 2 [(.t 2, 2), (.t 5, 1),
    (.t 23, 2), (.t 29, 1)], 1)]⟩,
  ⟨287, 16139, 127, .t 227, .t 229⟩,
  ⟨288, 16187, 118, .l 5121287 5 [(.t 2, 1), (.t 1213, 1), (.t 2111, 1)], .l 5121289 7 [(.t 2, 3), (.t 3, 2), (.t 71129, 1)]⟩,
  ⟨289, 16229, 292, .l 4765831517 2 [(.t 2, 2), (.l 1191457879 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.l 15275101 11 [(.t 2, 2), (.t 3, 1), (.t 5, 2), (.t 59, 1), (.t 863, 1)], 1)], 1)],
    .l 4765831519 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 23, 1), (.l 4933573 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 58733, 1)], 1)]⟩,
  ⟨290, 16361, 133, .l 1763717 2 [(.t 2, 2), (.t 17, 1), (.t 37, 1), (.t 701, 1)], .l 1763719 11 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 26723, 1)]⟩,
  ⟨291, 16451, 127, .l 103811 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 1483, 1)], .l 103813 6 [(.t 2, 2), (.t 3, 1), (.t 41, 1), (.t 211, 1)]⟩,
  ⟨292, 16631, 100, .l 43970261 2 [(.t 2, 2), (.t 5, 1), (.l 2198513 3 [(.t 2, 4), (.t 313, 1), (.t 439, 1)], 1)], .l 43970263 7 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 17, 1), (.t 61583, 1)]⟩,
  ⟨293, 16649, 97, .l 52417697 3 [(.t 2, 5), (.l 1638053 2 [(.t 2, 2), (.t 13, 1), (.t 17, 2), (.t 109, 1)], 1)], .l 52417699 2 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.l 513899 2 [(.t 2, 1), (.t 7, 1),
    (.t 11, 1), (.t 47, 1), (.t 71, 1)], 1)]⟩,
  ⟨294, 16691, 136, .l 3258161 3 [(.t 2, 4), (.t 5, 1), (.t 139, 1), (.t 293, 1)], .l 3258163 2 [(.t 2, 1), (.t 3, 2), (.t 31, 1), (.t 5839, 1)]⟩,
  ⟨295, 16829, 472, .l 42417462497 5 [(.t 2, 5), (.t 41, 1), (.t 1663, 1), (.t 19441, 1)], .l 42417462499 3 [(.t 2, 1), (.t 3, 1), (.l 7069577083 2 [(.t 2, 1), (.t 3, 1), (.l 1178262847 3 [(.t 2, 1),
    (.t 3, 2), (.t 19, 2), (.t 179, 1), (.t 1013, 1)], 1)], 1)]⟩,
  ⟨296, 16901, 136, .l 2544161 6 [(.t 2, 5), (.t 5, 1), (.t 15901, 1)], .l 2544163 2 [(.t 2, 1), (.t 3, 1), (.l 424027 2 [(.t 2, 1), (.t 3, 2), (.t 23557, 1)], 1)]⟩,
  ⟨297, 16979, 205, .l 627302321 3 [(.t 2, 4), (.t 5, 1), (.t 151, 1), (.t 51929, 1)], .l 627302323 3 [(.t 2, 1), (.t 3, 2), (.t 23, 1), (.t 1181, 1), (.t 1283, 1)]⟩,
  ⟨298, 17027, 97, .l 58034021 3 [(.t 2, 2), (.t 5, 1), (.t 11, 2), (.t 23981, 1)], .l 58034023 5 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 137, 1), (.t 4153, 1)]⟩,
  ⟨299, 17189, 280, .l 3746786801 3 [(.t 2, 4), (.t 5, 2), (.l 9366967 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 17, 1), (.t 4373, 1)], 1)], .l 3746786803 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 23,
    1), (.l 2468239 3 [(.t 2, 1), (.t 3, 1), (.t 101, 1), (.t 4073, 1)], 1)]⟩,
  ⟨300, 17207, 133, .l 232457 3 [(.t 2, 3), (.t 7, 2), (.t 593, 1)], .l 232459 2 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 43, 1), (.t 53, 1)]⟩]

/-- Rows 301 to 400. -/
def T3 : List Row := [
  ⟨301, 17291, 76, .l 132595301 3 [(.t 2, 2), (.t 5, 2), (.t 19, 2), (.t 3673, 1)], .l 132595303 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 59, 1), (.t 73, 1), (.t 733, 1)]⟩,
  ⟨302, 17387, 100, .l 54567869 2 [(.t 2, 2), (.t 23, 1), (.t 449, 1), (.t 1321, 1)], .l 54567871 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 3), (.t 5303, 1)]⟩,
  ⟨303, 17417, 142, .l 7546151 7 [(.t 2, 1), (.t 5, 2), (.t 37, 1), (.t 4079, 1)], .l 7546153 5 [(.t 2, 3), (.t 3, 1), (.l 314423 5 [(.t 2, 1), (.l 157211 2 [(.t 2, 1), (.t 5, 1), (.t 79, 1), (.t 199,
    1)], 1)], 1)]⟩,
  ⟨304, 17489, 112, .l 24453137 3 [(.t 2, 4), (.l 1528321 13 [(.t 2, 9), (.t 3, 1), (.t 5, 1), (.t 199, 1)], 1)], .l 24453139 2 [(.t 2, 1), (.t 3, 1), (.t 41, 1), (.t 107, 1), (.t 929, 1)]⟩,
  ⟨305, 17579, 157, .l 49985057 5 [(.t 2, 5), (.t 11, 1), (.t 211, 1), (.t 673, 1)], .l 49985059 2 [(.t 2, 1), (.t 3, 1), (.t 751, 1), (.t 11093, 1)]⟩,
  ⟨306, 17597, 133, .t 8597, .t 8599⟩,
  ⟨307, 17657, 100, .l 58629749 2 [(.t 2, 2), (.l 14657437 2 [(.t 2, 2), (.t 3, 4), (.t 19, 1), (.t 2381, 1)], 1)], .l 58629751 3 [(.t 2, 1), (.t 3, 1), (.t 5, 3), (.t 78173, 1)]⟩,
  ⟨308, 17681, 133, .t 197, .t 199⟩,
  ⟨309, 17747, 565, .l 90888985049 3 [(.t 2, 3), (.t 19, 1), (.t 59, 1), (.l 10134811 3 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 16087, 1)], 1)], .l 90888985051 2 [(.t 2, 1), (.t 3, 1), (.t 5,
    2), (.t 71, 1), (.l 8534177 3 [(.t 2, 5), (.t 7, 1), (.t 31, 1), (.t 1229, 1)], 1)]⟩,
  ⟨310, 17789, 40, .l 262083761 3 [(.t 2, 4), (.t 5, 1), (.t 587, 1), (.t 5581, 1)], .l 262083763 2 [(.t 2, 1), (.t 3, 5), (.l 539267 2 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.t 2963, 1)], 1)]⟩,
  ⟨311, 17837, 133, .t 22037, .t 22039⟩,
  ⟨312, 17909, 685, .l 203686132541 2 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 139, 1), (.l 6660763 13 [(.t 2, 1), (.t 3, 1), (.l 1110127 3 [(.t 2, 1), (.t 3, 1), (.l 185021 2 [(.t 2, 2), (.t 5, 1),
    (.t 11, 1), (.t 29, 2)], 1)], 1)], 1)], .l 203686132543 3 [(.t 2, 1), (.t 3, 1), (.l 33947688757 2 [(.t 2, 2), (.t 3, 1), (.t 17, 1), (.t 251, 1), (.t 409, 1), (.t 1621, 1)], 1)]⟩,
  ⟨313, 17921, 22, .l 304048991 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 257, 1), (.t 16901, 1)], .l 304048993 5 [(.t 2, 5), (.t 3, 1), (.t 13, 1), (.t 29, 1), (.t 31, 1), (.t 271, 1)]⟩,
  ⟨314, 17957, 136, .l 290657 3 [(.t 2, 5), (.t 31, 1), (.t 293, 1)], .l 290659 2 [(.t 2, 1), (.t 3, 1), (.t 193, 1), (.t 251, 1)]⟩,
  ⟨315, 17987, 130, .l 1181699 2 [(.t 2, 1), (.t 7, 1), (.l 84407 5 [(.t 2, 1), (.t 7, 1), (.t 6029, 1)], 1)], .l 1181701 2 [(.t 2, 2), (.t 3, 2), (.t 5, 2), (.t 13, 1), (.t 101, 1)]⟩,
  ⟨316, 18041, 184, .l 250114409 3 [(.t 2, 3), (.t 1409, 1), (.t 22189, 1)], .l 250114411 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 30539, 1)]⟩,
  ⟨317, 18047, 91, .l 95374847 5 [(.t 2, 1), (.t 7, 1), (.t 263, 1), (.t 25903, 1)], .l 95374849 7 [(.t 2, 9), (.t 3, 1), (.t 31, 1), (.t 2003, 1)]⟩,
  ⟨318, 18059, 112, .l 30415337 3 [(.t 2, 3), (.t 7, 1), (.l 543131 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 7759, 1)], 1)], .l 30415339 2 [(.t 2, 1), (.t 3, 6), (.t 23, 1), (.t 907, 1)]⟩,
  ⟨319, 18119, 145, .l 8444981 2 [(.t 2, 2), (.t 5, 1), (.l 422249 3 [(.t 2, 3), (.t 47, 1), (.t 1123, 1)], 1)], .l 8444983 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 13, 1), (.t 15467, 1)]⟩,
  ⟨320, 18131, 127, .l 4008131 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 57259, 1)], .l 4008133 2 [(.t 2, 2), (.t 3, 2), (.l 111337 5 [(.t 2, 3), (.t 3, 1), (.t 4639, 1)], 1)]⟩,
  ⟨321, 18251, 130, .l 1825331 2 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 19, 1), (.t 739, 1)], .l 1825333 5 [(.t 2, 2), (.t 3, 1), (.l 152111 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 41, 1), (.t 53,
    1)], 1)]⟩,
  ⟨322, 18287, 133, .l 357737 3 [(.t 2, 3), (.t 97, 1), (.t 461, 1)], .l 357739 2 [(.t 2, 1), (.t 3, 1), (.t 109, 1), (.t 547, 1)]⟩,
  ⟨323, 18311, 151, .l 20160251 2 [(.t 2, 1), (.t 5, 3), (.t 11, 1), (.t 7331, 1)], .l 20160253 5 [(.t 2, 2), (.t 3, 5), (.t 7, 1), (.t 2963, 1)]⟩,
  ⟨324, 18521, 124, .l 9891149 2 [(.t 2, 2), (.t 977, 1), (.t 2531, 1)], .l 9891151 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 23, 1), (.t 47, 1), (.t 61, 1)]⟩,
  ⟨325, 18539, 112, .l 35940137 3 [(.t 2, 3), (.t 1033, 1), (.t 4349, 1)], .l 35940139 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.l 460771 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 15359, 1)], 1)]⟩,
  ⟨326, 18911, 151, .l 15132251 2 [(.t 2, 1), (.t 5, 3), (.t 7, 1), (.t 8647, 1)], .l 15132253 2 [(.t 2, 2), (.t 3, 1), (.t 23, 1), (.t 109, 1), (.t 503, 1)]⟩,
  ⟨327, 18917, 91, .l 113124587 2 [(.t 2, 1), (.t 797, 1), (.t 70969, 1)], .l 113124589 6 [(.t 2, 2), (.t 3, 1), (.t 307, 1), (.t 30707, 1)]⟩,
  ⟨328, 19079, 175, .l 133310291 2 [(.t 2, 1), (.t 5, 1), (.t 227, 1), (.t 58727, 1)], .l 133310293 6 [(.t 2, 2), (.t 3, 1), (.t 31, 1), (.t 223, 1), (.t 1607, 1)]⟩,
  ⟨329, 19139, 967, .l 838964403467 2 [(.t 2, 1), (.t 7, 1), (.t 41, 1), (.l 1461610459 7 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 11, 1), (.t 739, 1), (.t 1427, 1)], 1)], .l 838964403469 6 [(.t 2, 2),
    (.t 3, 4), (.t 59, 1), (.l 43888073 3 [(.t 2, 3), (.l 5486009 3 [(.t 2, 3), (.t 11, 1), (.t 31, 1), (.t 2011, 1)], 1)], 1)]⟩,
  ⟨330, 19181, 133, .l 2226197 2 [(.t 2, 2), (.t 7, 1), (.t 43, 3)], .l 2226199 23 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 28541, 1)]⟩,
  ⟨331, 19211, 139, .t 12239, .t 12241⟩,
  ⟨332, 19379, 112, .l 46717337 3 [(.t 2, 3), (.l 5839667 2 [(.t 2, 1), (.t 7, 1), (.l 417119 17 [(.t 2, 1), (.t 13, 1), (.t 61, 1), (.t 263, 1)], 1)], 1)], .l 46717339 2 [(.t 2, 1), (.t 3, 1),
    (.t 61, 1), (.l 127643 2 [(.t 2, 1), (.t 19, 1), (.t 3359, 1)], 1)]⟩,
  ⟨333, 19421, 139, .t 10139, .t 10141⟩,
  ⟨334, 19427, 142, .l 543311 13 [(.t 2, 1), (.t 5, 1), (.t 54331, 1)], .l 543313 5 [(.t 2, 4), (.t 3, 2), (.t 7, 3), (.t 11, 1)]⟩,
  ⟨335, 19469, 145, .l 2421281 3 [(.t 2, 5), (.t 5, 1), (.t 37, 1), (.t 409, 1)], .l 2421283 2 [(.t 2, 1), (.t 3, 1), (.l 403547 2 [(.t 2, 1), (.t 11, 1), (.t 13, 1), (.t 17, 1), (.t 83, 1)], 1)]⟩,
  ⟨336, 19541, 139, .t 48539, .t 48541⟩,
  ⟨337, 19697, 97, .l 105843041 3 [(.t 2, 5), (.t 5, 1), (.t 29, 1), (.t 22811, 1)], .l 105843043 2 [(.t 2, 1), (.t 3, 2), (.l 5880169 17 [(.t 2, 3), (.t 3, 3), (.t 7, 1), (.t 3889, 1)], 1)]⟩,
  ⟨338, 19751, 175, .l 118244051 6 [(.t 2, 1), (.t 5, 2), (.l 2364881 3 [(.t 2, 4), (.t 5, 1), (.t 7, 1), (.t 41, 1), (.t 103, 1)], 1)], .l 118244053 6 [(.t 2, 2), (.t 3, 2), (.t 1021, 1), (.t 3217,
    1)]⟩,
  ⟨339, 19841, 142, .l 104471 11 [(.t 2, 1), (.t 5, 1), (.t 31, 1), (.t 337, 1)], .l 104473 5 [(.t 2, 3), (.t 3, 2), (.t 1451, 1)]⟩,
  ⟨340, 19889, 340, .l 9160595861 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 17, 1), (.t 113, 1), (.t 18341, 1)], .l 9160595863 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 1499, 1), (.l 92593 5 [(.t 2, 4),
    (.t 3, 2), (.t 643, 1)], 1)]⟩,
  ⟨341, 19961, 88, .l 149255177 3 [(.t 2, 3), (.t 7, 2), (.l 380753 3 [(.t 2, 4), (.t 53, 1), (.t 449, 1)], 1)], .l 149255179 3 [(.t 2, 1), (.t 3, 1), (.l 24875863 10 [(.t 2, 1), (.t 3, 1), (.t 11,
    1), (.t 17, 1), (.t 22171, 1)], 1)]⟩,
  ⟨342, 19991, 133, .l 5299337 5 [(.t 2, 3), (.t 7, 1), (.t 173, 1), (.t 547, 1)], .l 5299339 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 23, 1), (.t 3491, 1)]⟩,
  ⟨343, 20021, 133, .l 5438357 3 [(.t 2, 2), (.t 7, 1), (.t 11, 1), (.t 17657, 1)], .l 5438359 3 [(.t 2, 1), (.t 3, 2), (.t 431, 1), (.t 701, 1)]⟩,
  ⟨344, 20147, 142, .t 431, .t 433⟩,
  ⟨345, 20231, 169, .l 69389069 3 [(.t 2, 2), (.t 7, 1), (.t 23, 1), (.l 107747 2 [(.t 2, 1), (.t 17, 1), (.t 3169, 1)], 1)], .l 69389071 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 17, 1),
    (.l 136057 5 [(.t 2, 3), (.t 3, 1), (.t 5669, 1)], 1)]⟩,
  ⟨346, 20357, 220, .l 786410069 2 [(.t 2, 2), (.t 1291, 1), (.l 152287 6 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 1493, 1)], 1)], .l 786410071 6 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 383, 1),
    (.t 68443, 1)]⟩,
  ⟨347, 20441, 142, .t 76871, .t 76873⟩,
  ⟨348, 20477, 136, .l 3924497 3 [(.t 2, 4), (.t 61, 1), (.t 4021, 1)], .l 3924499 2 [(.t 2, 1), (.t 3, 1), (.t 131, 1), (.t 4993, 1)]⟩,
  ⟨349, 20507, 202, .l 411968411 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 23, 1), (.t 41, 1), (.t 79, 2)], .l 411968413 2 [(.t 2, 2), (.t 3, 2), (.t 17, 1), (.t 19, 1), (.t 71, 1), (.t 499, 1)]⟩,
  ⟨350, 20549, 190, .l 241833791 11 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 31, 1), (.t 70919, 1)], .l 241833793 10 [(.t 2, 6), (.t 3, 1), (.l 1259551 3 [(.t 2, 1), (.t 3, 4), (.t 5, 2), (.t 311, 1)],
    1)]⟩,
  ⟨351, 20639, 142, .l 225767 5 [(.t 2, 1), (.t 157, 1), (.t 719, 1)], .l 225769 7 [(.t 2, 3), (.t 3, 1), (.t 23, 1), (.t 409, 1)]⟩,
  ⟨352, 20717, 100, .l 114854189 2 [(.t 2, 2), (.l 28713547 2 [(.t 2, 1), (.t 3, 2), (.l 1595197 2 [(.t 2, 2), (.t 3, 2), (.t 73, 1), (.t 607, 1)], 1)], 1)], .l 114854191 3 [(.t 2, 1), (.t 3, 1),
    (.t 5, 1), (.t 11, 1), (.l 348043 5 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 43, 1), (.t 71, 1)], 1)]⟩,
  ⟨353, 20747, 166, .l 46362647 7 [(.t 2, 1), (.t 11, 1), (.l 2107393 5 [(.t 2, 11), (.t 3, 1), (.t 7, 3)], 1)], .l 46362649 13 [(.t 2, 3), (.t 3, 1), (.t 29, 2), (.t 2297, 1)]⟩,
  ⟨354, 20771, 145, .t 64661, .t 64663⟩,
  ⟨355, 20807, 121, .l 38019677 2 [(.t 2, 2), (.l 9504919 6 [(.t 2, 1), (.t 3, 3), (.l 176017 5 [(.t 2, 4), (.t 3, 1), (.t 19, 1), (.t 193, 1)], 1)], 1)], .l 38019679 3 [(.t 2, 1), (.t 3, 1), (.t 241,
    1), (.t 26293, 1)]⟩,
  ⟨356, 20897, 148, .l 1014197 2 [(.t 2, 2), (.t 31, 1), (.t 8179, 1)], .l 1014199 3 [(.t 2, 1), (.t 3, 1), (.t 43, 1), (.t 3931, 1)]⟩,
  ⟨357, 20981, 145, .t 2081, .t 2083⟩,
  ⟨358, 21011, 88, .l 176013377 3 [(.t 2, 6), (.t 7, 1), (.t 11, 2), (.t 17, 1), (.t 191, 1)], .l 176013379 2 [(.t 2, 1), (.t 3, 3), (.t 19, 1), (.l 171553 5 [(.t 2, 5), (.t 3, 1), (.t 1787, 1)], 1)]⟩,
  ⟨359, 21017, 163, .l 30824867 2 [(.t 2, 1), (.t 41, 1), (.t 313, 1), (.t 1201, 1)], .l 30824869 2 [(.t 2, 2), (.t 3, 1), (.l 2568739 2 [(.t 2, 1), (.t 3, 1), (.t 47, 1), (.t 9109, 1)], 1)]⟩,
  ⟨360, 21059, 145, .t 1301, .t 1303⟩,
  ⟨361, 21191, 136, .l 7263161 3 [(.t 2, 3), (.t 5, 1), (.t 107, 1), (.t 1697, 1)], .l 7263163 2 [(.t 2, 1), (.t 3, 3), (.l 134503 6 [(.t 2, 1), (.t 3, 1), (.t 29, 1), (.t 773, 1)], 1)]⟩,
  ⟨362, 21317, 73, .l 255616217 3 [(.t 2, 3), (.t 17, 1), (.t 73, 1), (.t 25747, 1)], .l 255616219 2 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 13, 2), (.t 7639, 1)]⟩,
  ⟨363, 21377, 142, .l 1471511 26 [(.t 2, 1), (.t 5, 1), (.l 147151 3 [(.t 2, 1), (.t 3, 3), (.t 5, 2), (.t 109, 1)], 1)], .l 1471513 5 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 19, 1), (.t 461, 1)]⟩,
  ⟨364, 21491, 157, .l 9973121 3 [(.t 2, 7), (.t 5, 1), (.t 15583, 1)], .l 9973123 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 72269, 1)]⟩,
  ⟨365, 21521, 52, .l 354079541 2 [(.t 2, 2), (.t 5, 1), (.l 17703977 3 [(.t 2, 3), (.t 31, 1), (.t 71387, 1)], 1)], .l 354079543 3 [(.t 2, 1), (.t 3, 1), (.t 179, 1), (.l 329683 2 [(.t 2, 1), (.t 3,
    1), (.t 23, 1), (.t 2389, 1)], 1)]⟩,
  ⟨366, 21557, 67, .l 291316691 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 4161667 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 53, 1), (.t 569, 1)], 1)], .l 291316693 5 [(.t 2, 2), (.t 3, 1), (.t 17, 1),
    (.t 71, 1), (.t 20113, 1)]⟩,
  ⟨367, 21587, 160, .l 16104329 3 [(.t 2, 3), (.t 97, 1), (.t 20753, 1)], .l 16104331 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 11, 1), (.t 16267, 1)]⟩,
  ⟨368, 21599, 97, .l 148596197 2 [(.t 2, 2), (.t 7, 1), (.l 5307007 3 [(.t 2, 1), (.t 3, 1), (.l 884501 2 [(.t 2, 2), (.t 5, 3), (.t 29, 1), (.t 61, 1)], 1)], 1)], .l 148596199 3 [(.t 2, 1), (.t 3,
    1), (.t 1787, 1), (.t 13859, 1)]⟩,
  ⟨369, 21611, 109, .l 94673009 3 [(.t 2, 4), (.t 31, 1), (.t 163, 1), (.t 1171, 1)], .l 94673011 12 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 19, 1), (.t 37, 1), (.t 67, 2)]⟩,
  ⟨370, 21647, 121, .l 49084157 2 [(.t 2, 2), (.t 11, 1), (.t 43, 1), (.t 25943, 1)], .l 49084159 6 [(.t 2, 1), (.t 3, 1), (.l 8180693 2 [(.t 2, 2), (.t 13, 1), (.l 157321 7 [(.t 2, 3), (.t 3, 2),
    (.t 5, 1), (.t 19, 1), (.t 23, 1)], 1)], 1)]⟩,
  ⟨371, 21737, 187, .l 175086011 6 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 83, 1), (.t 127, 1), (.t 151, 1)], .l 175086013 2 [(.t 2, 2), (.t 3, 1), (.l 14590501 6 [(.t 2, 2), (.t 3, 1), (.t 5, 3),
    (.t 71, 1), (.t 137, 1)], 1)]⟩,
  ⟨372, 21839, 25, .l 450033821 2 [(.t 2, 2), (.t 5, 1), (.t 31, 1), (.l 725861 2 [(.t 2, 2), (.t 5, 1), (.t 36293, 1)], 1)], .l 450033823 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 431, 1), (.t 8287,
    1)]⟩,
  ⟨373, 22037, 148, .t 17837, .t 17839⟩,
  ⟨374, 22091, 130, .l 26946611 6 [(.t 2, 1), (.t 5, 1), (.l 2694661 10 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 97, 1), (.t 463, 1)], 1)], .l 26946613 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 11, 1),
    (.t 9721, 1)]⟩,
  ⟨375, 22109, 100, .l 146627981 2 [(.t 2, 2), (.t 5, 1), (.t 59, 1), (.t 313, 1), (.t 397, 1)], .l 146627983 3 [(.t 2, 1), (.t 3, 4), (.l 905111 14 [(.t 2, 1), (.t 5, 1), (.l 90511 3 [(.t 2, 1),
    (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 431, 1)], 1)], 1)]⟩,
  ⟨376, 22157, 157, .l 6210221 2 [(.t 2, 2), (.t 5, 1), (.l 310511 11 [(.t 2, 1), (.t 5, 1), (.t 31051, 1)], 1)], .l 6210223 6 [(.t 2, 1), (.t 3, 1), (.t 53, 1), (.t 59, 1), (.t 331, 1)]⟩,
  ⟨377, 22271, 148, .l 134837 2 [(.t 2, 2), (.t 13, 1), (.t 2593, 1)], .l 134839 3 [(.t 2, 1), (.t 3, 3), (.t 11, 1), (.t 227, 1)]⟩,
  ⟨378, 22277, 91, .l 195888107 2 [(.t 2, 1), (.t 53, 1), (.t 223, 1), (.t 8287, 1)], .l 195888109 6 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.l 1255693 2 [(.t 2, 2), (.t 3, 1), (.t 269, 1), (.t 389, 1)],
    1)]⟩,
  ⟨379, 22367, 148, .l 214517 2 [(.t 2, 2), (.t 53629, 1)], .l 214519 3 [(.t 2, 1), (.t 3, 1), (.t 35753, 1)]⟩,
  ⟨380, 22481, 100, .l 155775461 2 [(.t 2, 2), (.t 5, 1), (.t 757, 1), (.t 10289, 1)], .l 155775463 3 [(.t 2, 1), (.t 3, 1), (.l 25962577 5 [(.t 2, 4), (.t 3, 1), (.t 61, 1), (.t 8867, 1)], 1)]⟩,
  ⟨381, 22541, 154, .l 1380779 2 [(.t 2, 1), (.t 7, 1), (.l 98627 2 [(.t 2, 1), (.t 11, 1), (.t 4483, 1)], 1)], .l 1380781 2 [(.t 2, 2), (.t 3, 3), (.t 5, 1), (.t 2557, 1)]⟩,
  ⟨382, 22571, 187, .l 153710591 11 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 347, 1), (.t 4027, 1)], .l 153710593 5 [(.t 2, 12), (.t 3, 1), (.t 7, 1), (.t 1787, 1)]⟩,
  ⟨383, 22619, 145, .l 2540981 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 29, 1), (.t 337, 1)], .l 2540983 3 [(.t 2, 1), (.t 3, 1), (.l 423497 3 [(.t 2, 3), (.t 52937, 1)], 1)]⟩,
  ⟨384, 22637, 142, .l 6115871 11 [(.t 2, 1), (.t 5, 1), (.l 611587 2 [(.t 2, 1), (.t 3, 2), (.t 61, 1), (.t 557, 1)], 1)], .l 6115873 5 [(.t 2, 5), (.t 3, 1), (.t 7, 1), (.t 19, 1), (.t 479, 1)]⟩,
  ⟨385, 22697, 157, .l 3810461 2 [(.t 2, 2), (.t 5, 1), (.l 190523 2 [(.t 2, 1), (.l 95261 2 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 433, 1)], 1)], 1)], .l 3810463 3 [(.t 2, 1), (.t 3, 1), (.t 313, 1),
    (.t 2029, 1)]⟩,
  ⟨386, 22739, 427, .l 25468968527 5 [(.t 2, 1), (.t 29, 1), (.t 113, 1), (.t 661, 1), (.t 5879, 1)], .l 25468968529 17 [(.t 2, 4), (.t 3, 2), (.t 53, 1), (.l 3337129 14 [(.t 2, 3), (.t 3, 2),
    (.t 46349, 1)], 1)]⟩,
  ⟨387, 22859, 307, .l 5096532407 7 [(.t 2, 1), (.t 7, 1), (.t 281, 1), (.t 587, 1), (.t 2207, 1)], .l 5096532409 7 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 17, 1), (.t 107, 1), (.t 10613, 1)]⟩,
  ⟨388, 22961, 100, .l 167987621 2 [(.t 2, 2), (.t 5, 1), (.l 8399381 2 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 73, 1), (.t 523, 1)], 1)], .l 167987623 5 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 37, 1),
    (.t 68791, 1)]⟩,
  ⟨389, 23027, 133, .l 28494377 3 [(.t 2, 3), (.t 19, 1), (.l 187463 5 [(.t 2, 1), (.t 11, 1), (.t 8521, 1)], 1)], .l 28494379 3 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 23, 1), (.t 6257, 1)]⟩,
  ⟨390, 23039, 217, .l 578402717 2 [(.t 2, 2), (.t 313, 1), (.l 461983 6 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.t 2081, 1)], 1)], .l 578402719 6 [(.t 2, 1), (.t 3, 1), (.t 43, 1), (.t 503, 1), (.t 4457,
    1)]⟩,
  ⟨391, 23057, 100, .l 170485349 2 [(.t 2, 2), (.t 11, 1), (.t 181, 1), (.t 21407, 1)], .l 170485351 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 7, 1), (.t 17, 1), (.t 9551, 1)]⟩,
  ⟨392, 23201, 61, .l 379470461 2 [(.t 2, 2), (.t 5, 1), (.t 53, 1), (.t 271, 1), (.t 1321, 1)], .l 379470463 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 197, 1), (.t 45863, 1)]⟩,
  ⟨393, 23291, 25, .l 513747581 2 [(.t 2, 2), (.t 5, 1), (.t 631, 1), (.t 40709, 1)], .l 513747583 3 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.l 5036741 2 [(.t 2, 2), (.t 5, 1), (.t 71, 1), (.t 3547, 1)],
    1)]⟩,
  ⟨394, 23369, 145, .l 5494481 3 [(.t 2, 4), (.t 5, 1), (.t 173, 1), (.t 397, 1)], .l 5494483 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 43607, 1)]⟩,
  ⟨395, 23537, 73, .l 331531337 3 [(.t 2, 3), (.t 1777, 1), (.t 23321, 1)], .l 331531339 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.l 2402401 19 [(.t 2, 5), (.t 3, 1), (.t 5, 2), (.t 7, 1), (.t 11, 1),
    (.t 13, 1)], 1)]⟩,
  ⟨396, 23561, 154, .t 24179, .t 24181⟩,
  ⟨397, 23627, 37, .l 495418601 6 [(.t 2, 3), (.t 5, 2), (.t 29, 1), (.t 229, 1), (.t 373, 1)], .l 495418603 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 11795681 3 [(.t 2, 5), (.t 5, 1), (.t 13, 1),
    (.t 53, 1), (.t 107, 1)], 1)]⟩,
  ⟨398, 23669, 37, .l 497290037 2 [(.t 2, 2), (.t 233, 1), (.l 533573 2 [(.t 2, 2), (.t 13, 1), (.t 31, 1), (.t 331, 1)], 1)], .l 497290039 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 23, 1),
    (.l 514793 3 [(.t 2, 3), (.t 229, 1), (.t 281, 1)], 1)]⟩,
  ⟨399, 23687, 13, .l 553096337 3 [(.t 2, 4), (.t 13, 1), (.t 373, 1), (.t 7129, 1)], .l 553096339 10 [(.t 2, 1), (.t 3, 1), (.l 92182723 3 [(.t 2, 1), (.t 3, 1), (.t 233, 2), (.t 283, 1)], 1)]⟩,
  ⟨400, 23741, 175, .l 47389631 7 [(.t 2, 1), (.t 5, 1), (.t 47, 1), (.l 100829 2 [(.t 2, 2), (.t 7, 1), (.t 13, 1), (.t 277, 1)], 1)], .l 47389633 5 [(.t 2, 6), (.t 3, 1), (.t 53, 1), (.t 4657, 1)]⟩]

/-- Rows 401 to 500. -/
def T4 : List Row := [
  ⟨401, 23831, 160, .l 3129521 6 [(.t 2, 4), (.t 5, 1), (.t 39119, 1)], .l 3129523 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 47417, 1)]⟩,
  ⟨402, 23909, 205, .l 328189661 2 [(.t 2, 2), (.t 5, 1), (.t 19, 1), (.t 157, 1), (.t 5501, 1)], .l 328189663 3 [(.t 2, 1), (.t 3, 2), (.l 18232759 6 [(.t 2, 1), (.t 3, 2), (.l 1012931 10 [(.t 2, 1),
    (.t 5, 1), (.l 101293 2 [(.t 2, 2), (.t 3, 1), (.t 23, 1), (.t 367, 1)], 1)], 1)], 1)]⟩,
  ⟨403, 24107, 208, .l 366990857 3 [(.t 2, 3), (.t 59, 1), (.t 73, 1), (.t 10651, 1)], .l 366990859 2 [(.t 2, 1), (.t 3, 3), (.t 13, 1), (.t 139, 1), (.t 3761, 1)]⟩,
  ⟨404, 24179, 160, .l 2019401 3 [(.t 2, 3), (.t 5, 2), (.t 23, 1), (.t 439, 1)], .l 2019403 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 11, 1), (.t 31, 1), (.t 47, 1)]⟩,
  ⟨405, 24371, 634, .l 142570432859 2 [(.t 2, 1), (.t 7, 1), (.t 193, 1), (.l 52764779 2 [(.t 2, 1), (.t 11, 1), (.t 67, 1), (.t 35797, 1)], 1)], .l 142570432861 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1),
    (.l 2376173881 17 [(.t 2, 3), (.t 3, 4), (.t 5, 1), (.l 733387 3 [(.t 2, 1), (.t 3, 1), (.l 122231 7 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.t 719, 1)], 1)], 1)], 1)]⟩,
  ⟨406, 24419, 70, .l 380991431 7 [(.t 2, 1), (.t 5, 1), (.t 2531, 1), (.t 15053, 1)], .l 380991433 5 [(.t 2, 3), (.t 3, 1), (.l 15874643 2 [(.t 2, 1), (.t 7, 1), (.l 1133903 7 [(.t 2, 1), (.t 7, 1),
    (.t 11, 1), (.t 37, 1), (.t 199, 1)], 1)], 1)]⟩,
  ⟨407, 24917, 160, .l 466649 3 [(.t 2, 3), (.t 7, 1), (.t 13, 1), (.t 641, 1)], .l 466651 2 [(.t 2, 1), (.t 3, 2), (.t 5, 2), (.t 17, 1), (.t 61, 1)]⟩,
  ⟨408, 24977, 262, .l 1906807151 13 [(.t 2, 1), (.t 5, 2), (.l 38136143 5 [(.t 2, 1), (.t 11, 1), (.t 137, 1), (.t 12653, 1)], 1)], .l 1906807153 5 [(.t 2, 4), (.t 3, 1), (.l 39725149 2 [(.t 2, 2),
    (.t 3, 1), (.l 3310429 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 31, 1), (.t 809, 1)], 1)], 1)]⟩,
  ⟨409, 25031, 139, .l 32604239 13 [(.t 2, 1), (.t 103, 1), (.t 163, 1), (.t 971, 1)], .l 32604241 7 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.l 135851 2 [(.t 2, 1), (.t 5, 2), (.t 11, 1), (.t 13, 1),
    (.t 19, 1)], 1)]⟩,
  ⟨410, 25169, 97, .l 248377697 3 [(.t 2, 5), (.t 7, 1), (.t 443, 1), (.t 2503, 1)], .l 248377699 2 [(.t 2, 1), (.t 3, 3), (.l 4599587 2 [(.t 2, 1), (.t 23, 1), (.l 99991 6 [(.t 2, 1), (.t 3, 2),
    (.t 5, 1), (.t 11, 1), (.t 101, 1)], 1)], 1)]⟩,
  ⟨411, 25301, 160, .l 89561 3 [(.t 2, 3), (.t 5, 1), (.t 2239, 1)], .l 89563 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 23, 1), (.t 59, 1)]⟩,
  ⟨412, 25307, 82, .l 345327971 2 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 17, 1), (.l 156257 3 [(.t 2, 5), (.t 19, 1), (.t 257, 1)], 1)], .l 345327973 6 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 31, 1),
    (.l 84391 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 29, 1), (.t 97, 1)], 1)]⟩,
  ⟨413, 25409, 202, .l 237006227 2 [(.t 2, 1), (.t 9187, 1), (.t 12899, 1)], .l 237006229 2 [(.t 2, 2), (.t 3, 1), (.t 19, 1), (.t 61, 1), (.t 17041, 1)]⟩,
  ⟨414, 25469, 280, .l 2801691041 3 [(.t 2, 5), (.t 5, 1), (.l 17510569 7 [(.t 2, 3), (.t 3, 1), (.l 729607 3 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 23, 1), (.t 311, 1)], 1)], 1)],
    .l 2801691043 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 1723, 1), (.t 11783, 1)]⟩,
  ⟨415, 25577, 151, .l 7706327 5 [(.t 2, 1), (.l 3853163 2 [(.t 2, 1), (.t 19, 1), (.l 101399 7 [(.t 2, 1), (.t 11, 2), (.t 419, 1)], 1)], 1)], .l 7706329 26 [(.t 2, 3), (.t 3, 1), (.t 7, 2),
    (.t 6553, 1)]⟩,
  ⟨416, 25601, 106, .l 206353331 2 [(.t 2, 1), (.t 5, 1), (.t 691, 1), (.t 29863, 1)], .l 206353333 6 [(.t 2, 2), (.t 3, 4), (.t 23, 1), (.t 27691, 1)]⟩,
  ⟨417, 25799, 667, .l 175636428767 5 [(.t 2, 1), (.l 87818214383 5 [(.t 2, 1), (.t 23, 1), (.t 3329, 1), (.l 573473 3 [(.t 2, 5), (.t 17921, 1)], 1)], 1)], .l 175636428769 22 [(.t 2, 5), (.t 3, 2),
    (.l 609848711 19 [(.t 2, 1), (.t 5, 1), (.t 2803, 1), (.t 21757, 1)], 1)]⟩,
  ⟨418, 25847, 175, .l 22829459 2 [(.t 2, 1), (.l 11414729 3 [(.t 2, 3), (.t 13, 1), (.t 41, 1), (.t 2677, 1)], 1)], .l 22829461 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 59, 1), (.t 6449, 1)]⟩,
  ⟨419, 25931, 178, .l 33097187 2 [(.t 2, 1), (.t 43, 1), (.l 384851 2 [(.t 2, 1), (.t 5, 2), (.t 43, 1), (.t 179, 1)], 1)], .l 33097189 6 [(.t 2, 2), (.t 3, 1), (.l 2758099 2 [(.t 2, 1), (.t 3, 1),
    (.t 7, 1), (.t 97, 1), (.t 677, 1)], 1)]⟩,
  ⟨420, 25997, 160, .l 157769 3 [(.t 2, 3), (.t 13, 1), (.t 37, 1), (.t 41, 1)], .l 157771 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 1753, 1)]⟩,
  ⟨421, 26111, 163, .l 209927 5 [(.t 2, 1), (.t 43, 1), (.t 2441, 1)], .l 209929 7 [(.t 2, 3), (.t 3, 1), (.t 8747, 1)]⟩,
  ⟨422, 26249, 70, .l 455779871 7 [(.t 2, 1), (.t 5, 1), (.t 7, 2), (.t 13, 1), (.t 71551, 1)], .l 455779873 5 [(.t 2, 5), (.t 3, 4), (.t 101, 1), (.t 1741, 1)]⟩,
  ⟨423, 26261, 175, .l 19044671 7 [(.t 2, 1), (.t 5, 1), (.l 1904467 2 [(.t 2, 1), (.t 3, 1), (.l 317411 2 [(.t 2, 1), (.t 5, 1), (.t 31741, 1)], 1)], 1)], .l 19044673 5 [(.t 2, 6), (.t 3, 1),
    (.l 99191 11 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 109, 1)], 1)]⟩,
  ⟨424, 26681, 382, .l 14218893431 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 29, 1), (.t 67, 1), (.l 104543 5 [(.t 2, 1), (.t 167, 1), (.t 313, 1)], 1)], .l 14218893433 5 [(.t 2, 3), (.t 3, 2), (.t 17,
    1), (.t 431, 1), (.t 26953, 1)]⟩,
  ⟨425, 26699, 85, .l 379236761 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 173, 1), (.t 7829, 1)], .l 379236763 3 [(.t 2, 1), (.t 3, 3), (.t 2551, 1), (.t 2753, 1)]⟩,
  ⟨426, 26711, 175, .l 15319571 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 89, 1), (.t 2459, 1)], .l 15319573 2 [(.t 2, 2), (.t 3, 1), (.l 1276631 13 [(.t 2, 1), (.t 5, 1), (.l 127663 3 [(.t 2, 1),
    (.t 3, 1), (.t 21277, 1)], 1)], 1)]⟩,
  ⟨427, 26729, 1375, .l 3474108300191 7 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.l 31582802729 3 [(.t 2, 3), (.t 23, 1), (.t 31, 1), (.t 89, 1), (.t 62213, 1)], 1)], .l 3474108300193 10 [(.t 2, 5), (.t 3,
    1), (.t 17, 1), (.l 2128742831 13 [(.t 2, 1), (.t 5, 1), (.t 37, 1), (.t 2099, 1), (.t 2741, 1)], 1)]⟩,
  ⟨428, 26861, 163, .l 85427 2 [(.t 2, 1), (.t 11, 2), (.t 353, 1)], .l 85429 6 [(.t 2, 2), (.t 3, 3), (.t 7, 1), (.t 113, 1)]⟩,
  ⟨429, 26879, 145, .l 34269461 2 [(.t 2, 2), (.t 5, 1), (.t 401, 1), (.t 4273, 1)], .l 34269463 3 [(.t 2, 1), (.t 3, 2), (.l 1903859 2 [(.t 2, 1), (.t 11, 1), (.l 86539 3 [(.t 2, 1), (.t 3, 1),
    (.t 14423, 1)], 1)], 1)]⟩,
  ⟨430, 26891, 148, .l 24870317 2 [(.t 2, 2), (.t 19, 1), (.t 229, 1), (.t 1429, 1)], .l 24870319 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.l 376823 5 [(.t 2, 1), (.t 17, 1), (.t 11083, 1)], 1)]⟩,
  ⟨431, 26951, 76, .l 448380701 3 [(.t 2, 2), (.t 5, 2), (.l 4483807 3 [(.t 2, 1), (.t 3, 1), (.t 29, 1), (.t 73, 1), (.t 353, 1)], 1)], .l 448380703 5 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 11, 1),
    (.l 323507 2 [(.t 2, 1), (.l 161753 3 [(.t 2, 3), (.t 20219, 1)], 1)], 1)]⟩,
  ⟨432, 27059, 205, .l 223981361 3 [(.t 2, 4), (.t 5, 1), (.t 23, 1), (.t 41, 1), (.t 2969, 1)], .l 223981363 2 [(.t 2, 1), (.t 3, 5), (.t 11, 1), (.t 41897, 1)]⟩,
  ⟨433, 27107, 166, .l 201767 5 [(.t 2, 1), (.t 79, 1), (.t 1277, 1)], .l 201769 37 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 1201, 1)]⟩,
  ⟨434, 27239, 10, .l 736525331 10 [(.t 2, 1), (.t 5, 1), (.t 37, 1), (.t 101, 1), (.t 19709, 1)], .l 736525333 2 [(.t 2, 2), (.t 3, 3), (.l 6819679 3 [(.t 2, 1), (.t 3, 2), (.t 61, 1), (.t 6211,
    1)], 1)]⟩,
  ⟨435, 27281, 85, .l 402243221 2 [(.t 2, 2), (.t 5, 1), (.t 2459, 1), (.t 8179, 1)], .l 402243223 5 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 103, 1), (.t 38287, 1)]⟩,
  ⟨436, 27407, 166, .t 22367, .t 22369⟩,
  ⟨437, 27479, 142, .l 53509367 5 [(.t 2, 1), (.t 857, 1), (.t 31219, 1)], .l 53509369 29 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 157, 1), (.t 1291, 1)]⟩,
  ⟨438, 27527, 145, .l 42276149 2 [(.t 2, 2), (.t 229, 1), (.t 46153, 1)], .l 42276151 3 [(.t 2, 1), (.t 3, 2), (.t 5, 2), (.t 7, 1), (.t 13421, 1)]⟩,
  ⟨439, 27539, 160, .l 3759881 3 [(.t 2, 3), (.t 5, 1), (.l 93997 11 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 373, 1)], 1)], .l 3759883 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 89521 14 [(.t 2, 4), (.t 3,
    1), (.t 5, 1), (.t 373, 1)], 1)]⟩,
  ⟨440, 27581, 154, .l 14938379 2 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.t 211, 1), (.t 389, 1)], .l 14938381 2 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 37, 1), (.t 2243, 1)]⟩,
  ⟨441, 27689, 277, .l 2404921877 2 [(.t 2, 2), (.t 7, 1), (.t 1223, 1), (.t 70229, 1)], .l 2404921879 3 [(.t 2, 1), (.t 3, 2), (.l 133606771 7 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 23,
    1), (.t 29, 1), (.t 607, 1)], 1)]⟩,
  ⟨442, 27737, 292, .l 3309356021 2 [(.t 2, 2), (.t 5, 1), (.t 31, 1), (.t 59, 1), (.l 90469 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 359, 1)], 1)], .l 3309356023 29 [(.t 2, 1), (.t 3, 1), (.t 7, 2),
    (.t 1787, 1), (.t 6299, 1)]⟩,
  ⟨443, 27749, 85, .l 421234661 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 11, 1), (.t 523, 2)], .l 421234663 3 [(.t 2, 1), (.t 3, 1), (.l 70205777 3 [(.t 2, 4), (.t 41, 1), (.l 107021 7 [(.t 2, 2),
    (.t 5, 1), (.t 5351, 1)], 1)], 1)]⟩,
  ⟨444, 27791, 163, .l 1493447 5 [(.t 2, 1), (.l 746723 2 [(.t 2, 1), (.l 373361 3 [(.t 2, 4), (.t 5, 1), (.t 13, 1), (.t 359, 1)], 1)], 1)], .l 1493449 7 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 5657,
    1)]⟩,
  ⟨445, 27917, 163, .l 1817267 2 [(.t 2, 1), (.t 11, 1), (.t 17, 1), (.t 43, 1), (.t 113, 1)], .l 1817269 6 [(.t 2, 2), (.t 3, 1), (.t 199, 1), (.t 761, 1)]⟩,
  ⟨446, 27941, 172, .l 2699621 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 11, 1), (.t 1753, 1)], .l 2699623 5 [(.t 2, 1), (.t 3, 3), (.t 49993, 1)]⟩,
  ⟨447, 28097, 163, .l 2334947 2 [(.t 2, 1), (.l 1167473 3 [(.t 2, 4), (.t 131, 1), (.t 557, 1)], 1)], .l 2334949 2 [(.t 2, 2), (.t 3, 1), (.t 7, 2), (.t 11, 1), (.t 19, 2)]⟩,
  ⟨448, 28109, 7, .l 787363607 5 [(.t 2, 1), (.t 31, 1), (.l 12699413 2 [(.t 2, 2), (.t 11, 1), (.t 349, 1), (.t 827, 1)], 1)], .l 787363609 11 [(.t 2, 3), (.t 3, 1), (.t 857, 1), (.t 38281, 1)]⟩,
  ⟨449, 28181, 175, .l 5973311 11 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 85333 5 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.t 547, 1)], 1)], .l 5973313 5 [(.t 2, 6), (.t 3, 1), (.t 53, 1), (.t 587, 1)]⟩,
  ⟨450, 28277, 190, .l 61199519 17 [(.t 2, 1), (.t 31, 1), (.l 987089 3 [(.t 2, 4), (.t 17, 1), (.t 19, 1), (.t 191, 1)], 1)], .l 61199521 14 [(.t 2, 5), (.t 3, 1), (.t 5, 1), (.t 59, 1), (.t 2161,
    1)]⟩,
  ⟨451, 28307, 502, .l 50040348311 13 [(.t 2, 1), (.t 5, 1), (.t 12011, 1), (.l 416621 2 [(.t 2, 2), (.t 5, 1), (.t 37, 1), (.t 563, 1)], 1)], .l 50040348313 5 [(.t 2, 3), (.t 3, 1), (.t 5471, 1),
    (.l 381103 3 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 3343, 1)], 1)]⟩,
  ⟨452, 28349, 205, .l 187033181 3 [(.t 2, 2), (.t 5, 1), (.t 29, 1), (.t 67, 1), (.t 4813, 1)], .l 187033183 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 4453171 7 [(.t 2, 1), (.t 3, 1), (.t 5, 1),
    (.l 148439 7 [(.t 2, 1), (.t 74219, 1)], 1)], 1)]⟩,
  ⟨453, 28409, 355, .l 9528883811 2 [(.t 2, 1), (.t 5, 1), (.t 61, 1), (.t 577, 1), (.t 27073, 1)], .l 9528883813 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.l 37813031 7 [(.t 2, 1), (.t 5, 1),
    (.l 3781303 5 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 90031 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 3001, 1)], 1)], 1)], 1)]⟩,
  ⟨454, 28547, 55, .l 651372539 2 [(.t 2, 1), (.t 29, 1), (.t 79, 1), (.l 142159 6 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 29, 1), (.t 43, 1)], 1)], .l 651372541 10 [(.t 2, 2), (.t 3, 1), (.t 5, 1),
    (.t 7, 1), (.t 13, 1), (.l 119299 2 [(.t 2, 1), (.t 3, 1), (.t 59, 1), (.t 337, 1)], 1)]⟩,
  ⟨455, 28571, 169, .t 269, .t 271⟩,
  ⟨456, 28619, 817, .l 408154877717 2 [(.t 2, 2), (.t 1087, 1), (.l 93871867 11 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 587, 1), (.t 2423, 1)], 1)], .l 408154877719 6 [(.t 2, 1), (.t 3, 1), (.t 7, 2),
    (.t 17, 1), (.t 31, 1), (.t 89, 1), (.t 29599, 1)]⟩,
  ⟨457, 28661, 145, .l 58308641 6 [(.t 2, 5), (.t 5, 1), (.t 13, 1), (.t 17, 2), (.t 97, 1)], .l 58308643 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 41, 1), (.t 11287, 1)]⟩,
  ⟨458, 28751, 175, .l 3512051 2 [(.t 2, 1), (.t 5, 2), (.t 70241, 1)], .l 3512053 11 [(.t 2, 2), (.t 3, 3), (.t 31, 1), (.t 1049, 1)]⟩,
  ⟨459, 29021, 160, .l 11703401 3 [(.t 2, 3), (.t 5, 2), (.t 163, 1), (.t 359, 1)], .l 11703403 2 [(.t 2, 1), (.t 3, 2), (.l 650189 3 [(.t 2, 2), (.t 7, 1), (.t 11, 1), (.t 2111, 1)], 1)]⟩,
  ⟨460, 29129, 172, .l 207197 2 [(.t 2, 2), (.t 11, 1), (.t 17, 1), (.t 277, 1)], .l 207199 3 [(.t 2, 1), (.t 3, 4), (.t 1279, 1)]⟩,
  ⟨461, 29207, 136, .l 114725657 3 [(.t 2, 3), (.t 17, 1), (.t 23, 1), (.t 36677, 1)], .l 114725659 2 [(.t 2, 1), (.t 3, 1), (.l 19120943 5 [(.t 2, 1), (.t 1093, 1), (.t 8747, 1)], 1)]⟩,
  ⟨462, 29387, 127, .l 175774691 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 419, 1), (.t 461, 1)], .l 175774693 2 [(.t 2, 2), (.t 3, 1), (.t 307, 1), (.t 47713, 1)]⟩,
  ⟨463, 29399, 250, .l 1095676451 2 [(.t 2, 1), (.t 5, 2), (.t 11, 1), (.l 1992139 2 [(.t 2, 1), (.t 3, 1), (.t 61, 1), (.t 5443, 1)], 1)], .l 1095676453 2 [(.t 2, 2), (.t 3, 2), (.t 13, 1), (.t 17,
    2), (.t 8101, 1)]⟩,
  ⟨464, 29567, 172, .t 461, .t 463⟩,
  ⟨465, 29669, 292, .l 3090804317 2 [(.t 2, 2), (.l 772701079 3 [(.t 2, 1), (.t 3, 1), (.t 1063, 1), (.l 121151 7 [(.t 2, 1), (.t 5, 2), (.t 2423, 1)], 1)], 1)], .l 3090804319 3 [(.t 2, 1), (.t 3, 4),
    (.t 7, 1), (.t 47, 1), (.t 57991, 1)]⟩,
  ⟨466, 29759, 175, .l 750131 2 [(.t 2, 1), (.t 5, 1), (.t 75013, 1)], .l 750133 7 [(.t 2, 2), (.t 3, 2), (.t 67, 1), (.t 311, 1)]⟩,
  ⟨467, 29879, 175, .l 556691 2 [(.t 2, 1), (.t 5, 1), (.t 179, 1), (.t 311, 1)], .l 556693 2 [(.t 2, 2), (.t 3, 1), (.t 23, 1), (.t 2017, 1)]⟩,
  ⟨468, 30011, 175, .l 377171 6 [(.t 2, 1), (.t 5, 1), (.t 37717, 1)], .l 377173 6 [(.t 2, 2), (.t 3, 2), (.t 10477, 1)]⟩,
  ⟨469, 30089, 37, .l 824838437 3 [(.t 2, 2), (.t 17, 1), (.t 157, 1), (.t 77261, 1)], .l 824838439 15 [(.t 2, 1), (.t 3, 1), (.t 47, 1), (.t 317, 1), (.t 9227, 1)]⟩,
  ⟨470, 30137, 142, .l 99460871 11 [(.t 2, 1), (.t 5, 1), (.t 727, 1), (.t 13681, 1)], .l 99460873 5 [(.t 2, 3), (.t 3, 5), (.t 7, 1), (.t 7309, 1)]⟩,
  ⟨471, 30269, 115, .l 290498051 2 [(.t 2, 1), (.t 5, 2), (.t 23, 1), (.l 252607 3 [(.t 2, 1), (.t 3, 1), (.t 42101, 1)], 1)], .l 290498053 5 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.t 761, 1), (.t 2447,
    1)]⟩,
  ⟨472, 30389, 562, .l 81484557587 2 [(.t 2, 1), (.t 4583, 1), (.l 8889871 6 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 11, 2), (.t 31, 1), (.t 79, 1)], 1)], .l 81484557589 6 [(.t 2, 2), (.t 3, 2), (.t 7,
    1), (.l 323351419 3 [(.t 2, 1), (.t 3, 1), (.t 13, 2), (.t 89, 1), (.t 3583, 1)], 1)]⟩,
  ⟨473, 30467, 181, .l 5262617 3 [(.t 2, 3), (.l 657827 2 [(.t 2, 1), (.t 13, 1), (.t 25301, 1)], 1)], .l 5262619 2 [(.t 2, 1), (.t 3, 1), (.t 163, 1), (.t 5381, 1)]⟩,
  ⟨474, 30491, 175, .t 18131, .t 18133⟩,
  ⟨475, 30557, 175, .t 4799, .t 4801⟩,
  ⟨476, 30839, 127, .l 216384227 2 [(.t 2, 1), (.t 1423, 1), (.t 76031, 1)], .l 216384229 2 [(.t 2, 2), (.t 3, 2), (.t 17, 1), (.t 131, 1), (.t 2699, 1)]⟩,
  ⟨477, 30851, 166, .l 10857191 7 [(.t 2, 1), (.t 5, 1), (.l 1085719 3 [(.t 2, 1), (.t 3, 1), (.t 59, 1), (.t 3067, 1)], 1)], .l 10857193 5 [(.t 2, 3), (.t 3, 1), (.t 31, 1), (.t 14593, 1)]⟩,
  ⟨478, 30869, 112, .l 335805737 3 [(.t 2, 3), (.t 7, 1), (.t 1453, 1), (.t 4127, 1)], .l 335805739 3 [(.t 2, 1), (.t 3, 1), (.t 4177, 1), (.t 13399, 1)]⟩,
  ⟨479, 31079, 145, .l 101083061 3 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.l 388781 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 2777, 1)], 1)], .l 101083063 3 [(.t 2, 1), (.t 3, 1), (.t 1171, 1), (.t 14387,
    1)]⟩,
  ⟨480, 31121, 151, .l 69222551 13 [(.t 2, 1), (.t 5, 2), (.t 389, 1), (.t 3559, 1)], .l 69222553 5 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.l 412039 15 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 2081, 1)],
    1)]⟩,
  ⟨481, 31151, 178, .l 284267 2 [(.t 2, 1), (.t 89, 1), (.t 1597, 1)], .l 284269 2 [(.t 2, 2), (.t 3, 1), (.t 23689, 1)]⟩,
  ⟨482, 31181, 175, .l 309311 7 [(.t 2, 1), (.t 5, 1), (.t 30931, 1)], .l 309313 5 [(.t 2, 6), (.t 3, 3), (.t 179, 1)]⟩,
  ⟨483, 31247, 55, .l 796481339 2 [(.t 2, 1), (.t 1831, 1), (.l 217499 2 [(.t 2, 1), (.t 17, 1), (.t 6397, 1)], 1)], .l 796481341 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.l 13274689 11 [(.t 2, 6),
    (.t 3, 1), (.t 7, 2), (.t 17, 1), (.t 83, 1)], 1)]⟩,
  ⟨484, 31319, 385, .l 13667013221 3 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 193, 1), (.l 505811 2 [(.t 2, 1), (.t 5, 1), (.t 50581, 1)], 1)], .l 13667013223 3 [(.t 2, 1), (.t 3, 1), (.t 29, 1), (.t 53,
    1), (.t 397, 1), (.t 3733, 1)]⟩,
  ⟨485, 31391, 178, .l 86027 2 [(.t 2, 1), (.t 43013, 1)], .l 86029 2 [(.t 2, 2), (.t 3, 1), (.t 67, 1), (.t 107, 1)]⟩,
  ⟨486, 31511, 55, .l 811452251 2 [(.t 2, 1), (.t 5, 3), (.t 7, 3), (.t 9463, 1)], .l 811452253 2 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.t 59, 1), (.t 131, 1), (.t 673, 1)]⟩,
  ⟨487, 31541, 154, .l 61230779 2 [(.t 2, 1), (.t 7, 1), (.t 1381, 1), (.t 3167, 1)], .l 61230781 2 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 13, 1), (.t 137, 1), (.t 191, 1)]⟩,
  ⟨488, 31721, 133, .l 196897157 2 [(.t 2, 2), (.l 49224289 23 [(.t 2, 5), (.t 3, 1), (.t 19, 1), (.t 26987, 1)], 1)], .l 196897159 3 [(.t 2, 1), (.t 3, 2), (.t 23, 1), (.l 475597 6 [(.t 2, 2), (.t 3,
    2), (.t 11, 1), (.t 1201, 1)], 1)]⟩,
  ⟨489, 31727, 178, .t 2027, .t 2029⟩,
  ⟨490, 31769, 157, .l 50694557 2 [(.t 2, 2), (.t 11, 1), (.l 1152149 2 [(.t 2, 2), (.t 113, 1), (.t 2549, 1)], 1)], .l 50694559 3 [(.t 2, 1), (.t 3, 1), (.t 73, 1), (.l 115741 6 [(.t 2, 2), (.t 3,
    2), (.t 5, 1), (.t 643, 1)], 1)]⟩,
  ⟨491, 31847, 163, .l 27857447 5 [(.t 2, 1), (.l 13928723 2 [(.t 2, 1), (.l 6964361 6 [(.t 2, 3), (.t 5, 1), (.t 13, 1), (.t 59, 1), (.t 227, 1)], 1)], 1)], .l 27857449 19 [(.t 2, 3), (.t 3, 2),
    (.t 37, 1), (.t 10457, 1)]⟩,
  ⟨492, 32027, 250, .l 928603979 2 [(.t 2, 1), (.t 23, 1), (.l 20187043 3 [(.t 2, 1), (.t 3, 1), (.l 3364507 3 [(.t 2, 1), (.t 3, 2), (.l 186917 2 [(.t 2, 2), (.t 83, 1), (.t 563, 1)], 1)], 1)], 1)],
    .l 928603981 2 [(.t 2, 2), (.t 3, 3), (.t 5, 1), (.t 131, 1), (.t 13127, 1)]⟩,
  ⟨493, 32057, 181, .l 495797 2 [(.t 2, 2), (.t 7, 1), (.t 17707, 1)], .l 495799 3 [(.t 2, 1), (.t 3, 1), (.l 82633 5 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 313, 1)], 1)]⟩,
  ⟨494, 32117, 10, .l 1025088299 2 [(.t 2, 1), (.t 13, 1), (.t 373, 1), (.l 105701 3 [(.t 2, 2), (.t 5, 2), (.t 7, 1), (.t 151, 1)], 1)], .l 1025088301 10 [(.t 2, 2), (.t 3, 2), (.t 5, 2),
    (.l 1138987 5 [(.t 2, 1), (.t 3, 2), (.t 63277, 1)], 1)]⟩,
  ⟨495, 32141, 7, .l 1029896471 7 [(.t 2, 1), (.t 5, 1), (.t 4129, 1), (.t 24943, 1)], .l 1029896473 5 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 281, 1), (.t 13883, 1)]⟩,
  ⟨496, 32189, 160, .l 43415081 3 [(.t 2, 3), (.t 5, 1), (.t 71, 1), (.t 15287, 1)], .l 43415083 2 [(.t 2, 1), (.t 3, 3), (.t 79, 1), (.t 10177, 1)]⟩,
  ⟨497, 32297, 142, .l 147209831 13 [(.t 2, 1), (.t 5, 1), (.l 14720983 3 [(.t 2, 1), (.t 3, 1), (.l 2453497 10 [(.t 2, 3), (.t 3, 1), (.l 102229 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 1217, 1)],
    1)], 1)], 1)], .l 147209833 5 [(.t 2, 3), (.t 3, 3), (.t 7, 1), (.t 11, 1), (.t 53, 1), (.t 167, 1)]⟩,
  ⟨498, 32321, 178, .l 405947 2 [(.t 2, 1), (.l 202973 2 [(.t 2, 2), (.t 7, 1), (.t 11, 1), (.t 659, 1)], 1)], .l 405949 2 [(.t 2, 2), (.t 3, 1), (.t 33829, 1)]⟩,
  ⟨499, 32369, 55, .l 861070391 11 [(.t 2, 1), (.t 5, 1), (.l 86107039 6 [(.t 2, 1), (.t 3, 1), (.l 14351173 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 23, 1), (.t 29, 1), (.t 163, 1)], 1)], 1)],
    .l 861070393 10 [(.t 2, 3), (.t 3, 3), (.t 7, 1), (.t 13, 1), (.t 71, 1), (.t 617, 1)]⟩,
  ⟨500, 32411, 178, .l 528707 2 [(.t 2, 1), (.l 264353 3 [(.t 2, 5), (.t 11, 1), (.t 751, 1)], 1)], .l 528709 2 [(.t 2, 2), (.t 3, 1), (.t 44059, 1)]⟩]

/-- Rows 501 to 600. -/
def T5 : List Row := [
  ⟨501, 32441, 31, .l 990990431 7 [(.t 2, 1), (.t 5, 1), (.l 99099043 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 23, 1), (.l 102587 2 [(.t 2, 1), (.t 11, 1), (.t 4663, 1)], 1)], 1)],
    .l 990990433 5 [(.t 2, 5), (.t 3, 2), (.t 59, 1), (.t 58321, 1)]⟩,
  ⟨502, 32531, 172, .l 8684981 2 [(.t 2, 2), (.t 5, 1), (.l 434249 3 [(.t 2, 3), (.t 17, 1), (.t 31, 1), (.t 103, 1)], 1)], .l 8684983 3 [(.t 2, 1), (.t 3, 4), (.t 53611, 1)]⟩,
  ⟨503, 32561, 139, .l 175297739 2 [(.t 2, 1), (.t 7, 1), (.t 11, 1), (.t 863, 1), (.t 1319, 1)], .l 175297741 7 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.l 2921629 2 [(.t 2, 2), (.t 3, 1),
    (.l 243469 2 [(.t 2, 2), (.t 3, 2), (.t 6763, 1)], 1)], 1)]⟩,
  ⟨504, 32609, 142, .l 154878167 5 [(.t 2, 1), (.t 83, 1), (.l 933001 7 [(.t 2, 3), (.t 3, 1), (.t 5, 3), (.t 311, 1)], 1)], .l 154878169 7 [(.t 2, 3), (.t 3, 1), (.t 241, 1), (.t 26777, 1)]⟩,
  ⟨505, 32717, 145, .l 136703009 3 [(.t 2, 5), (.t 13, 1), (.t 373, 1), (.t 881, 1)], .l 136703011 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.l 4556767 5 [(.t 2, 1), (.t 3, 1), (.t 397, 1), (.t 1913, 1)],
    1)]⟩,
  ⟨506, 32801, 175, .l 4735151 11 [(.t 2, 1), (.t 5, 2), (.t 7, 1), (.t 83, 1), (.t 163, 1)], .l 4735153 5 [(.t 2, 4), (.t 3, 3), (.t 97, 1), (.t 113, 1)]⟩,
  ⟨507, 32831, 223, .l 285542627 2 [(.t 2, 1), (.t 1213, 1), (.l 117701 2 [(.t 2, 2), (.t 5, 2), (.t 11, 1), (.t 107, 1)], 1)], .l 285542629 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 587, 1), (.t 5791,
    1)]⟩,
  ⟨508, 32909, 595, .l 103115486051 2 [(.t 2, 1), (.t 5, 2), (.l 2062309721 3 [(.t 2, 3), (.t 5, 1), (.t 23, 1), (.t 31, 1), (.t 167, 1), (.t 433, 1)], 1)], .l 103115486053 2 [(.t 2, 2), (.t 3, 5),
    (.l 106085891 2 [(.t 2, 1), (.t 5, 1), (.t 23, 1), (.t 379, 1), (.t 1217, 1)], 1)]⟩,
  ⟨509, 32939, 142, .l 163200767 5 [(.t 2, 1), (.t 19, 1), (.t 223, 1), (.t 19259, 1)], .l 163200769 11 [(.t 2, 8), (.t 3, 1), (.l 212501 2 [(.t 2, 2), (.t 5, 5), (.t 17, 1)], 1)]⟩,
  ⟨510, 32969, 40, .l 984014201 3 [(.t 2, 3), (.t 5, 2), (.t 13, 1), (.l 378467 2 [(.t 2, 1), (.t 11, 1), (.t 17203, 1)], 1)], .l 984014203 3 [(.t 2, 1), (.t 3, 1), (.l 164002367 5 [(.t 2, 1),
    (.t 11, 1), (.t 17, 1), (.t 29, 1), (.t 15121, 1)], 1)]⟩,
  ⟨511, 33071, 184, .l 616409 3 [(.t 2, 3), (.t 13, 1), (.t 5927, 1)], .l 616411 3 [(.t 2, 1), (.t 3, 4), (.t 5, 1), (.t 761, 1)]⟩,
  ⟨512, 33149, 205, .l 78783581 2 [(.t 2, 2), (.t 5, 1), (.t 577, 1), (.t 6827, 1)], .l 78783583 3 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.l 354881 3 [(.t 2, 6), (.t 5, 1), (.t 1109, 1)], 1)]⟩,
  ⟨513, 33179, 145, .l 147719861 3 [(.t 2, 2), (.t 5, 1), (.t 1933, 1), (.t 3821, 1)], .l 147719863 3 [(.t 2, 1), (.t 3, 4), (.l 911851 10 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 6079, 1)], 1)]⟩,
  ⟨514, 33287, 163, .l 45131687 5 [(.t 2, 1), (.t 227, 1), (.l 99409 11 [(.t 2, 4), (.t 3, 1), (.t 19, 1), (.t 109, 1)], 1)], .l 45131689 13 [(.t 2, 3), (.t 3, 3), (.t 7, 1), (.t 19, 1), (.t 1571, 1)]⟩,
  ⟨515, 33329, 190, .l 7678631 11 [(.t 2, 1), (.t 5, 1), (.l 767863 3 [(.t 2, 1), (.t 3, 2), (.t 29, 1), (.t 1471, 1)], 1)], .l 7678633 10 [(.t 2, 3), (.t 3, 1), (.t 13, 1), (.t 24611, 1)]⟩,
  ⟨516, 33347, 616, .l 119791440497 3 [(.t 2, 4), (.t 7, 1), (.t 13, 1), (.t 31, 1), (.l 2654011 3 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 37, 1), (.t 797, 1)], 1)], .l 119791440499 2 [(.t 2, 1), (.t 3,
    1), (.t 151, 1), (.t 277, 1), (.l 477329 3 [(.t 2, 4), (.t 29833, 1)], 1)]⟩,
  ⟨517, 33587, 142, .l 180177071 7 [(.t 2, 1), (.t 5, 1), (.t 67, 1), (.l 268921 19 [(.t 2, 3), (.t 3, 4), (.t 5, 1), (.t 83, 1)], 1)], .l 180177073 7 [(.t 2, 4), (.t 3, 1), (.t 307, 1), (.t 12227,
    1)]⟩,
  ⟨518, 33599, 100, .l 556912901 2 [(.t 2, 2), (.t 5, 2), (.t 37, 1), (.l 150517 2 [(.t 2, 2), (.t 3, 2), (.t 37, 1), (.t 113, 1)], 1)], .l 556912903 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 13, 1),
    (.t 83, 1), (.t 12289, 1)]⟩,
  ⟨519, 33617, 175, .l 8952239 7 [(.t 2, 1), (.t 61, 1), (.t 73379, 1)], .l 8952241 23 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 3391, 1)]⟩,
  ⟨520, 33749, 175, .l 9759551 7 [(.t 2, 1), (.t 5, 2), (.t 47, 1), (.t 4153, 1)], .l 9759553 7 [(.t 2, 6), (.t 3, 1), (.t 11, 1), (.t 4621, 1)]⟩,
  ⟨521, 33767, 175, .l 9872339 2 [(.t 2, 1), (.t 7, 1), (.l 705167 5 [(.t 2, 1), (.t 7, 1), (.t 11, 1), (.t 19, 1), (.t 241, 1)], 1)], .l 9872341 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 37, 1),
    (.t 4447, 1)]⟩,
  ⟨522, 33809, 250, .l 823173731 2 [(.t 2, 1), (.t 5, 1), (.l 82317373 2 [(.t 2, 2), (.t 3, 1), (.l 6859781 3 [(.t 2, 2), (.t 5, 1), (.l 342989 2 [(.t 2, 2), (.t 19, 1), (.t 4513, 1)], 1)], 1)], 1)],
    .l 823173733 2 [(.t 2, 2), (.t 3, 3), (.t 227, 1), (.t 33577, 1)]⟩,
  ⟨523, 33827, 160, .l 67683689 3 [(.t 2, 3), (.t 569, 1), (.t 14869, 1)], .l 67683691 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 97, 1), (.t 7753, 1)]⟩,
  ⟨524, 34031, 7, .l 1154776331 2 [(.t 2, 1), (.t 5, 1), (.t 439, 1), (.l 263047 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 6263, 1)], 1)], .l 1154776333 2 [(.t 2, 2), (.t 3, 1), (.t 337, 1),
    (.l 285553 5 [(.t 2, 4), (.t 3, 3), (.t 661, 1)], 1)]⟩,
  ⟨525, 34127, 187, .l 709151 14 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.t 1091, 1)], .l 709153 5 [(.t 2, 5), (.t 3, 1), (.t 83, 1), (.t 89, 1)]⟩,
  ⟨526, 34157, 190, .l 3775439 13 [(.t 2, 1), (.l 1887719 7 [(.t 2, 1), (.t 7, 1), (.l 134837 2 [(.t 2, 2), (.t 13, 1), (.t 2593, 1)], 1)], 1)], .l 3775441 11 [(.t 2, 4), (.t 3, 1), (.t 5, 1),
    (.t 15731, 1)]⟩,
  ⟨527, 34211, 154, .l 110145179 2 [(.t 2, 1), (.t 11, 1), (.t 13, 1), (.t 353, 1), (.t 1091, 1)], .l 110145181 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.l 1835753 3 [(.t 2, 3), (.l 229469 2 [(.t 2, 2),
    (.t 57367, 1)], 1)], 1)]⟩,
  ⟨528, 34259, 160, .l 74978441 3 [(.t 2, 3), (.t 5, 1), (.l 1874461 6 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 4463, 1)], 1)], .l 74978443 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 11, 1),
    (.t 47, 1), (.t 1151, 1)]⟩,
  ⟨529, 34301, 178, .l 6848867 2 [(.t 2, 1), (.l 3424433 3 [(.t 2, 4), (.t 11, 1), (.t 19457, 1)], 1)], .l 6848869 2 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.t 43, 1), (.t 1021, 1)]⟩,
  ⟨530, 34367, 193, .l 8306117 3 [(.t 2, 2), (.t 7, 1), (.t 13, 1), (.t 19, 1), (.t 1201, 1)], .l 8306119 3 [(.t 2, 1), (.t 3, 3), (.l 153817 5 [(.t 2, 3), (.t 3, 1), (.t 13, 1), (.t 17, 1), (.t 29,
    1)], 1)]⟩,
  ⟨531, 34469, 190, .l 2660351 7 [(.t 2, 1), (.t 5, 2), (.t 7, 1), (.t 11, 1), (.t 691, 1)], .l 2660353 7 [(.t 2, 11), (.t 3, 1), (.t 433, 1)]⟩,
  ⟨532, 34499, 157, .l 97022657 3 [(.t 2, 6), (.l 1515979 3 [(.t 2, 1), (.t 3, 2), (.l 84221 2 [(.t 2, 2), (.t 5, 1), (.t 4211, 1)], 1)], 1)], .l 97022659 2 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.t 167,
    1), (.t 2617, 1)]⟩,
  ⟨533, 34511, 139, .l 230736239 13 [(.t 2, 1), (.t 29, 1), (.t 89, 1), (.t 44699, 1)], .l 230736241 11 [(.t 2, 4), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 17, 1), (.t 2693, 1)]⟩,
  ⟨534, 34589, 250, .l 779024171 2 [(.t 2, 1), (.t 5, 1), (.l 77902417 13 [(.t 2, 4), (.t 3, 2), (.l 540989 3 [(.t 2, 2), (.t 7, 1), (.t 139, 2)], 1)], 1)], .l 779024173 2 [(.t 2, 2), (.t 3, 1),
    (.t 31, 1), (.t 73, 1), (.t 28687, 1)]⟩,
  ⟨535, 34649, 142, .l 209815367 5 [(.t 2, 1), (.t 19, 2), (.t 71, 1), (.t 4093, 1)], .l 209815369 31 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 41, 1), (.t 83, 1), (.t 367, 1)]⟩,
  ⟨536, 34757, 178, .l 9443507 2 [(.t 2, 1), (.l 4721753 3 [(.t 2, 3), (.t 7, 1), (.l 84317 2 [(.t 2, 2), (.t 107, 1), (.t 197, 1)], 1)], 1)], .l 9443509 2 [(.t 2, 2), (.t 3, 1), (.l 786959 17 [(.t 2,
    1), (.l 393479 7 [(.t 2, 1), (.l 196739 2 [(.t 2, 1), (.l 98369 3 [(.t 2, 6), (.t 29, 1), (.t 53, 1)], 1)], 1)], 1)], 1)]⟩,
  ⟨537, 34841, 169, .l 39438569 6 [(.t 2, 3), (.t 13, 1), (.t 43, 1), (.t 8819, 1)], .l 39438571 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 89, 1), (.t 14771, 1)]⟩,
  ⟨538, 34847, 517, .l 54029283881 6 [(.t 2, 3), (.t 5, 1), (.t 11, 1), (.t 13, 1), (.t 19, 1), (.l 497141 3 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 53, 1), (.t 67, 1)], 1)], .l 54029283883 2 [(.t 2,
    1), (.t 3, 1), (.t 7, 1), (.t 43, 1), (.t 167, 1), (.t 359, 1), (.t 499, 1)]⟩,
  ⟨539, 34961, 208, .l 68940017 3 [(.t 2, 4), (.t 23, 1), (.l 187337 3 [(.t 2, 3), (.t 23417, 1)], 1)], .l 68940019 2 [(.t 2, 1), (.t 3, 3), (.t 7, 1), (.t 19, 1), (.t 29, 1), (.t 331, 1)]⟩,
  ⟨540, 35051, 163, .l 71944487 5 [(.t 2, 1), (.l 35972243 2 [(.t 2, 1), (.t 127, 1), (.l 141623 5 [(.t 2, 1), (.t 13, 2), (.t 419, 1)], 1)], 1)], .l 71944489 13 [(.t 2, 3), (.t 3, 2), (.t 7, 1),
    (.t 11, 1), (.t 19, 1), (.t 683, 1)]⟩,
  ⟨541, 35081, 193, .l 4700417 3 [(.t 2, 8), (.t 7, 1), (.t 43, 1), (.t 61, 1)], .l 4700419 3 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 34061, 1)]⟩,
  ⟨542, 35279, 475, .l 36231600191 13 [(.t 2, 1), (.t 5, 1), (.t 113, 1), (.t 233, 1), (.t 241, 1), (.t 571, 1)], .l 36231600193 5 [(.t 2, 6), (.t 3, 1), (.l 188706251 13 [(.t 2, 1), (.t 5, 5),
    (.t 109, 1), (.t 277, 1)], 1)]⟩,
  ⟨543, 35447, 202, .l 28697651 2 [(.t 2, 1), (.t 5, 2), (.l 573953 3 [(.t 2, 9), (.t 19, 1), (.t 59, 1)], 1)], .l 28697653 2 [(.t 2, 2), (.t 3, 4), (.t 23, 1), (.t 3851, 1)]⟩,
  ⟨544, 35507, 196, .l 8462477 2 [(.t 2, 2), (.t 11, 1), (.t 89, 1), (.t 2161, 1)], .l 8462479 6 [(.t 2, 1), (.t 3, 1), (.l 1410413 2 [(.t 2, 2), (.t 503, 1), (.t 701, 1)], 1)]⟩,
  ⟨545, 35531, 187, .l 316031 14 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 13, 2), (.t 17, 1)], .l 316033 5 [(.t 2, 7), (.t 3, 1), (.t 823, 1)]⟩,
  ⟨546, 35591, 175, .l 24661331 2 [(.t 2, 1), (.t 5, 1), (.t 907, 1), (.t 2719, 1)], .l 24661333 2 [(.t 2, 2), (.t 3, 2), (.t 317, 1), (.t 2161, 1)]⟩,
  ⟨547, 35729, 667, .l 167411906267 2 [(.t 2, 1), (.t 11, 1), (.t 29, 1), (.t 41, 1), (.t 79, 1), (.l 81013 6 [(.t 2, 2), (.t 3, 1), (.t 43, 1), (.t 157, 1)], 1)], .l 167411906269 6 [(.t 2, 2), (.t 3,
    1), (.l 13950992189 2 [(.t 2, 2), (.t 7, 1), (.t 67, 1), (.t 1097, 1), (.t 6779, 1)], 1)]⟩,
  ⟨548, 35801, 199, .l 14440199 7 [(.t 2, 1), (.t 2039, 1), (.t 3541, 1)], .l 14440201 7 [(.t 2, 3), (.t 3, 1), (.t 5, 2), (.t 41, 1), (.t 587, 1)]⟩,
  ⟨549, 35837, 223, .l 192987887 5 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.l 1060373 2 [(.t 2, 2), (.l 265093 2 [(.t 2, 2), (.t 3, 1), (.t 22091, 1)], 1)], 1)], .l 192987889 7 [(.t 2, 4), (.t 3, 1),
    (.t 283, 1), (.t 14207, 1)]⟩,
  ⟨550, 35897, 220, .l 156325229 2 [(.t 2, 2), (.l 39081307 2 [(.t 2, 1), (.t 3, 1), (.t 11, 2), (.t 53831, 1)], 1)], .l 156325231 3 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 223, 1), (.t 7789, 1)]⟩,
  ⟨551, 36011, 196, .l 5784221 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 22247, 1)], .l 5784223 3 [(.t 2, 1), (.t 3, 1), (.t 79, 1), (.t 12203, 1)]⟩,
  ⟨552, 36107, 190, .t 239, .t 241⟩,
  ⟨553, 36341, 175, .l 32672831 11 [(.t 2, 1), (.t 5, 1), (.t 487, 1), (.t 6709, 1)], .l 32672833 5 [(.t 2, 6), (.t 3, 1), (.t 379, 1), (.t 449, 1)]⟩,
  ⟨554, 36467, 205, .l 30891569 3 [(.t 2, 4), (.t 19, 1), (.t 307, 1), (.t 331, 1)], .l 30891571 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 197, 1), (.t 5227, 1)]⟩,
  ⟨555, 36527, 253, .l 755260577 5 [(.t 2, 5), (.t 7, 1), (.t 37, 1), (.l 91127 5 [(.t 2, 1), (.t 7, 1), (.t 23, 1), (.t 283, 1)], 1)], .l 755260579 2 [(.t 2, 1), (.t 3, 3), (.t 47, 1),
    (.l 297581 2 [(.t 2, 2), (.t 5, 1), (.t 14879, 1)], 1)]⟩,
  ⟨556, 36779, 70, .l 1016270711 21 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 17, 1), (.t 179, 1), (.t 367, 1)], .l 1016270713 7 [(.t 2, 3), (.t 3, 5), (.t 37, 1), (.t 71, 1), (.t 199, 1)]⟩,
  ⟨557, 36791, 196, .l 2640821 3 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 13, 1), (.t 1451, 1)], .l 2640823 3 [(.t 2, 1), (.t 3, 1), (.t 233, 1), (.t 1889, 1)]⟩,
  ⟨558, 36899, 172, .l 53509397 2 [(.t 2, 2), (.t 19, 1), (.t 101, 1), (.t 6971, 1)], .l 53509399 3 [(.t 2, 1), (.t 3, 1), (.t 641, 1), (.t 13913, 1)]⟩,
  ⟨559, 36929, 190, .l 687431 19 [(.t 2, 1), (.t 5, 1), (.t 68743, 1)], .l 687433 10 [(.t 2, 3), (.t 3, 1), (.t 28643, 1)]⟩,
  ⟨560, 37019, 220, .l 129527381 2 [(.t 2, 2), (.t 5, 1), (.t 37, 1), (.t 113, 1), (.t 1549, 1)], .l 129527383 5 [(.t 2, 1), (.t 3, 1), (.t 2749, 1), (.t 7853, 1)]⟩,
  ⟨561, 37199, 247, .l 566916347 2 [(.t 2, 1), (.t 67, 1), (.l 4230719 11 [(.t 2, 1), (.t 151, 1), (.t 14009, 1)], 1)], .l 566916349 2 [(.t 2, 2), (.t 3, 1), (.t 41, 1), (.t 577, 1), (.t 1997, 1)]⟩,
  ⟨562, 37307, 193, .t 3557, .t 3559⟩,
  ⟨563, 37337, 706, .l 212612288507 2 [(.t 2, 1), (.t 241, 1), (.t 1039, 1), (.l 424547 2 [(.t 2, 1), (.t 79, 1), (.t 2687, 1)], 1)], .l 212612288509 2 [(.t 2, 2), (.t 3, 4), (.t 5051, 1),
    (.l 129917 2 [(.t 2, 2), (.t 32479, 1)], 1)]⟩,
  ⟨564, 37361, 187, .l 5721851 2 [(.t 2, 1), (.t 5, 2), (.t 19, 2), (.t 317, 1)], .l 5721853 2 [(.t 2, 2), (.t 3, 1), (.t 101, 1), (.t 4721, 1)]⟩,
  ⟨565, 37547, 181, .l 22905977 3 [(.t 2, 3), (.t 23, 1), (.l 124489 11 [(.t 2, 3), (.t 3, 2), (.t 7, 1), (.t 13, 1), (.t 19, 1)], 1)], .l 22905979 3 [(.t 2, 1), (.t 3, 1), (.t 197, 1), (.t 19379, 1)]⟩,
  ⟨566, 37571, 79, .l 981568979 2 [(.t 2, 1), (.t 13, 1), (.t 1723, 1), (.t 21911, 1)], .l 981568981 2 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 7, 2), (.t 109, 1), (.t 1021, 1)]⟩,
  ⟨567, 37589, 445, .l 25739710541 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 131, 1), (.l 577901 2 [(.t 2, 2), (.t 5, 2), (.t 5779, 1)], 1)], .l 25739710543 5 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 13,
    1), (.t 173, 1), (.l 90833 3 [(.t 2, 4), (.t 7, 1), (.t 811, 1)], 1)]⟩,
  ⟨568, 37691, 178, .l 36084227 2 [(.t 2, 1), (.l 18042113 6 [(.t 2, 8), (.t 11, 1), (.t 43, 1), (.t 149, 1)], 1)], .l 36084229 2 [(.t 2, 2), (.t 3, 1), (.l 3007019 2 [(.t 2, 1), (.t 7, 1),
    (.l 214787 6 [(.t 2, 1), (.t 11, 1), (.t 13, 1), (.t 751, 1)], 1)], 1)]⟩,
  ⟨569, 37781, 199, .l 3312599 11 [(.t 2, 1), (.t 23, 2), (.t 31, 1), (.t 101, 1)], .l 3312601 7 [(.t 2, 3), (.t 3, 1), (.t 5, 2), (.t 5521, 1)]⟩,
  ⟨570, 37811, 190, .l 2927711 13 [(.t 2, 1), (.t 5, 1), (.t 19, 2), (.t 811, 1)], .l 2927713 5 [(.t 2, 5), (.t 3, 1), (.t 30497, 1)]⟩,
  ⟨571, 37991, 169, .l 88925069 2 [(.t 2, 2), (.t 61, 1), (.l 364447 3 [(.t 2, 1), (.t 3, 3), (.t 17, 1), (.t 397, 1)], 1)], .l 88925071 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 13, 1),
    (.l 228013 2 [(.t 2, 2), (.t 3, 1), (.t 19001, 1)], 1)]⟩,
  ⟨572, 38237, 205, .l 14349149 3 [(.t 2, 2), (.t 11, 2), (.t 23, 1), (.t 1289, 1)], .l 14349151 3 [(.t 2, 1), (.t 3, 5), (.t 5, 2), (.t 1181, 1)]⟩,
  ⟨573, 38327, 193, .l 1162277 2 [(.t 2, 2), (.t 223, 1), (.t 1303, 1)], .l 1162279 12 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 4967, 1)]⟩,
  ⟨574, 38447, 265, .l 1009841549 2 [(.t 2, 2), (.t 17, 1), (.t 2539, 1), (.t 5849, 1)], .l 1009841551 6 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 373, 1), (.t 18049, 1)]⟩,
  ⟨575, 38459, 160, .l 165354041 3 [(.t 2, 3), (.t 5, 1), (.t 433, 1), (.t 9547, 1)], .l 165354043 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 61, 1), (.t 233, 1), (.t 277, 1)]⟩,
  ⟨576, 38567, 190, .l 6086279 11 [(.t 2, 1), (.t 11, 1), (.t 37, 1), (.t 7477, 1)], .l 6086281 13 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 67, 1), (.t 757, 1)]⟩,
  ⟨577, 38609, 130, .l 471280811 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 11, 1), (.t 13, 1), (.t 23, 2), (.t 89, 1)], .l 471280813 6 [(.t 2, 2), (.t 3, 1), (.t 3187, 1), (.t 12323, 1)]⟩,
  ⟨578, 38651, 130, .l 473106131 6 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 6758659 2 [(.t 2, 1), (.t 3, 2), (.l 375481 11 [(.t 2, 3), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 149, 1)], 1)], 1)],
    .l 473106133 6 [(.t 2, 2), (.t 3, 2), (.t 59, 1), (.t 353, 1), (.t 631, 1)]⟩,
  ⟨579, 38669, 202, .l 4558427 2 [(.t 2, 1), (.t 31, 1), (.t 73523, 1)], .l 4558429 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 18089, 1)]⟩,
  ⟨580, 38711, 196, .l 87221 10 [(.t 2, 2), (.t 5, 1), (.t 7, 2), (.t 89, 1)], .l 87223 3 [(.t 2, 1), (.t 3, 1), (.t 14537, 1)]⟩,
  ⟨581, 38747, 136, .l 410103137 3 [(.t 2, 5), (.l 12815723 2 [(.t 2, 1), (.t 17, 1), (.l 376933 5 [(.t 2, 2), (.t 3, 1), (.t 101, 1), (.t 311, 1)], 1)], 1)], .l 410103139 2 [(.t 2, 1), (.t 3, 1),
    (.t 17, 2), (.l 236507 2 [(.t 2, 1), (.l 118253 3 [(.t 2, 2), (.t 17, 1), (.t 37, 1), (.t 47, 1)], 1)], 1)]⟩,
  ⟨582, 38921, 178, .l 52374347 2 [(.t 2, 1), (.t 263, 1), (.l 99571 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 3319, 1)], 1)], .l 52374349 7 [(.t 2, 2), (.t 3, 2), (.t 13, 1), (.t 17, 1), (.t 29, 1),
    (.t 227, 1)]⟩,
  ⟨583, 39041, 193, .l 3211457 3 [(.t 2, 6), (.t 19, 2), (.t 139, 1)], .l 3211459 2 [(.t 2, 1), (.t 3, 1), (.l 535243 2 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.t 2411, 1)], 1)]⟩,
  ⟨584, 39161, 154, .l 238548179 6 [(.t 2, 1), (.t 11, 1), (.l 10843099 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 431, 1), (.t 599, 1)], 1)], .l 238548181 22 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 13,
    1), (.t 23, 1), (.t 13297, 1)]⟩,
  ⟨585, 39227, 256, .l 692163737 3 [(.t 2, 3), (.t 11, 1), (.t 37, 1), (.t 47, 1), (.t 4523, 1)], .l 692163739 7 [(.t 2, 1), (.t 3, 3), (.t 7, 1), (.t 17, 1), (.l 107713 10 [(.t 2, 6), (.t 3, 2),
    (.t 11, 1), (.t 17, 1)], 1)]⟩,
  ⟨586, 39239, 97, .l 889828997 2 [(.t 2, 2), (.t 7, 1), (.l 31779607 3 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 421, 1), (.t 547, 1)], 1)], .l 889828999 6 [(.t 2, 1), (.t 3, 1),
    (.l 148304833 5 [(.t 2, 6), (.t 3, 1), (.t 13, 1), (.t 59417, 1)], 1)]⟩,
  ⟨587, 39341, 118, .l 646024007 5 [(.t 2, 1), (.t 487, 1), (.l 663269 2 [(.t 2, 2), (.l 165817 15 [(.t 2, 3), (.t 3, 2), (.t 7, 2), (.t 47, 1)], 1)], 1)], .l 646024009 37 [(.t 2, 3), (.t 3, 1),
    (.t 7, 1), (.l 3845381 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 11, 2), (.t 227, 1)], 1)]⟩,
  ⟨588, 39371, 160, .l 189640601 3 [(.t 2, 3), (.t 5, 2), (.t 887, 1), (.t 1069, 1)], .l 189640603 2 [(.t 2, 1), (.t 3, 6), (.l 130069 2 [(.t 2, 2), (.t 3, 2), (.t 3613, 1)], 1)]⟩,
  ⟨589, 39509, 310, .l 3202541591 7 [(.t 2, 1), (.t 5, 1), (.t 8849, 1), (.t 36191, 1)], .l 3202541593 7 [(.t 2, 3), (.t 3, 1), (.t 137, 1), (.l 974009 3 [(.t 2, 3), (.t 7, 1), (.t 17393, 1)], 1)]⟩,
  ⟨590, 39827, 22, .l 1547871671 11 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.t 373, 1), (.t 21841, 1)], .l 1547871673 7 [(.t 2, 3), (.t 3, 1), (.l 64494653 2 [(.t 2, 2), (.t 79, 1), (.t 83, 1), (.t 2459,
    1)], 1)]⟩,
  ⟨591, 39839, 505, .l 46305015101 2 [(.t 2, 2), (.t 5, 2), (.l 463050151 6 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 1597, 1), (.t 1933, 1)], 1)], .l 46305015103 5 [(.t 2, 1), (.t 3, 2), (.t 19, 1),
    (.t 577, 1), (.l 234653 2 [(.t 2, 2), (.t 11, 1), (.t 5333, 1)], 1)]⟩,
  ⟨592, 40037, 238, .l 275792687 5 [(.t 2, 1), (.t 13, 1), (.t 73, 1), (.l 145307 2 [(.t 2, 1), (.t 7, 1), (.t 97, 1), (.t 107, 1)], 1)], .l 275792689 11 [(.t 2, 4), (.t 3, 4), (.t 241, 1), (.t 883,
    1)]⟩,
  ⟨593, 40127, 202, .l 458531 2 [(.t 2, 1), (.t 5, 1), (.t 45853, 1)], .l 458533 5 [(.t 2, 2), (.t 3, 2), (.t 47, 1), (.t 271, 1)]⟩,
  ⟨594, 40151, 289, .l 1880957189 2 [(.t 2, 2), (.t 11, 1), (.l 42749027 2 [(.t 2, 1), (.l 21374513 3 [(.t 2, 4), (.l 1335907 2 [(.t 2, 1), (.t 3, 3), (.t 11, 1), (.t 13, 1), (.t 173, 1)], 1)], 1)],
    1)], .l 1880957191 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.l 8956939 2 [(.t 2, 1), (.t 3, 1), (.l 1492823 5 [(.t 2, 1), (.l 746411 26 [(.t 2, 1), (.t 5, 1), (.t 7, 1),
    (.t 10663, 1)], 1)], 1)], 1)]⟩,
  ⟨595, 40427, 187, .l 29789951 21 [(.t 2, 1), (.t 5, 2), (.t 17, 1), (.t 101, 1), (.t 347, 1)], .l 29789953 13 [(.t 2, 8), (.t 3, 1), (.t 79, 1), (.t 491, 1)]⟩,
  ⟨596, 40529, 175, .l 98089391 11 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 509, 1), (.t 2753, 1)], .l 98089393 7 [(.t 2, 4), (.t 3, 1), (.t 89, 1), (.t 22961, 1)]⟩,
  ⟨597, 40637, 235, .l 212809979 2 [(.t 2, 1), (.t 17, 1), (.t 31, 1), (.l 201907 2 [(.t 2, 1), (.t 3, 3), (.t 3739, 1)], 1)], .l 212809981 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.l 3546833 3 [(.t 2,
    4), (.l 221677 2 [(.t 2, 2), (.t 3, 1), (.t 7, 2), (.t 13, 1), (.t 29, 1)], 1)], 1)]⟩,
  ⟨598, 40697, 238, .l 254307047 5 [(.t 2, 1), (.t 7, 1), (.t 17, 1), (.l 1068517 2 [(.t 2, 2), (.t 3, 2), (.t 67, 1), (.t 443, 1)], 1)], .l 254307049 7 [(.t 2, 3), (.t 3, 1), (.t 61, 1),
    (.l 173707 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 17, 1), (.t 131, 1)], 1)]⟩,
  ⟨599, 40847, 208, .l 5842097 3 [(.t 2, 4), (.t 13, 1), (.t 28087, 1)], .l 5842099 2 [(.t 2, 1), (.t 3, 3), (.l 108187 5 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 19, 1), (.t 73, 1)], 1)]⟩,
  ⟨600, 41141, 208, .l 4507337 3 [(.t 2, 3), (.l 563417 3 [(.t 2, 3), (.t 7, 1), (.t 10061, 1)], 1)], .l 4507339 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 31, 1), (.t 2203, 1)]⟩]

/-- Rows 601 to 700. -/
def T6 : List Row := [
  ⟨601, 41177, 178, .l 90117227 2 [(.t 2, 1), (.t 311, 1), (.l 144883 2 [(.t 2, 1), (.t 3, 3), (.t 2683, 1)], 1)], .l 90117229 2 [(.t 2, 2), (.t 3, 1), (.t 19, 1), (.l 395251 2 [(.t 2, 1), (.t 3, 1),
    (.t 5, 3), (.t 17, 1), (.t 31, 1)], 1)]⟩,
  ⟨602, 41201, 226, .l 97515851 6 [(.t 2, 1), (.t 5, 2), (.l 1950317 2 [(.t 2, 2), (.t 151, 1), (.t 3229, 1)], 1)], .l 97515853 5 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.l 1160903 5 [(.t 2, 1), (.t 23,
    1), (.t 25237, 1)], 1)]⟩,
  ⟨603, 41231, 181, .l 71741081 3 [(.t 2, 3), (.t 5, 1), (.t 227, 1), (.t 7901, 1)], .l 71741083 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 47, 1), (.t 36343, 1)]⟩,
  ⟨604, 41387, 208, .l 3523337 3 [(.t 2, 3), (.t 31, 1), (.t 14207, 1)], .l 3523339 3 [(.t 2, 1), (.t 3, 4), (.t 7, 1), (.t 13, 1), (.t 239, 1)]⟩,
  ⟨605, 41411, 202, .l 368651 2 [(.t 2, 1), (.t 5, 2), (.t 73, 1), (.t 101, 1)], .l 368653 7 [(.t 2, 2), (.t 3, 1), (.t 31, 1), (.t 991, 1)]⟩,
  ⟨606, 41519, 232, .l 151413257 3 [(.t 2, 3), (.t 139, 1), (.l 136163 2 [(.t 2, 1), (.t 13, 1), (.t 5237, 1)], 1)], .l 151413259 2 [(.t 2, 1), (.t 3, 1), (.l 25235543 5 [(.t 2, 1),
    (.l 12617771 2 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 251, 1), (.t 457, 1)], 1)], 1)]⟩,
  ⟨607, 41609, 1165, .l 1730845460621 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.l 5090721943 5 [(.t 2, 1), (.t 3, 1), (.t 13877, 1), (.t 61141, 1)], 1)], .l 1730845460623 3 [(.t 2, 1), (.t 3, 1), (.t 41,
    1), (.t 8011, 1), (.l 878287 6 [(.t 2, 1), (.t 3, 1), (.l 146381 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 563, 1)], 1)], 1)]⟩,
  ⟨608, 41759, 127, .l 656897027 2 [(.t 2, 1), (.t 83, 1), (.t 1303, 1), (.t 3037, 1)], .l 656897029 2 [(.t 2, 2), (.t 3, 1), (.l 54741419 2 [(.t 2, 1), (.t 211, 1), (.l 129719 7 [(.t 2, 1), (.t 79,
    1), (.t 821, 1)], 1)], 1)]⟩,
  ⟨609, 41849, 205, .t 31181, .t 31183⟩,
  ⟨610, 41957, 226, .l 83156387 2 [(.t 2, 1), (.l 41578193 3 [(.t 2, 4), (.t 17, 1), (.t 31, 1), (.t 4931, 1)], 1)], .l 83156389 11 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 19, 1), (.t 52103, 1)]⟩,
  ⟨611, 41981, 205, .t 2141, .t 2143⟩,
  ⟨612, 42017, 205, .t 269, .t 271⟩,
  ⟨613, 42071, 37, .l 1656652841 3 [(.t 2, 3), (.t 5, 1), (.t 29, 1), (.t 257, 1), (.t 5557, 1)], .l 1656652843 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.l 7079713 5 [(.t 2, 5), (.t 3, 1), (.t 29, 1),
    (.t 2543, 1)], 1)]⟩,
  ⟨614, 42179, 232, .l 135606257 3 [(.t 2, 4), (.l 8475391 6 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 11, 1), (.t 1223, 1)], 1)], .l 135606259 10 [(.t 2, 1), (.t 3, 3), (.t 37, 1), (.t 67, 1),
    (.t 1013, 1)]⟩,
  ⟨615, 42221, 193, .l 24720977 3 [(.t 2, 4), (.t 7, 1), (.t 19, 1), (.t 11617, 1)], .l 24720979 2 [(.t 2, 1), (.t 3, 1), (.l 4120163 2 [(.t 2, 1), (.t 337, 1), (.t 6113, 1)], 1)]⟩,
  ⟨616, 42281, 175, .l 135862511 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 1940893 2 [(.t 2, 2), (.t 3, 1), (.l 161741 2 [(.t 2, 2), (.t 5, 1), (.t 8087, 1)], 1)], 1)], .l 135862513 7 [(.t 2, 4), (.t 3,
    1), (.l 2830469 2 [(.t 2, 2), (.t 19, 1), (.t 37243, 1)], 1)]⟩,
  ⟨617, 42407, 115, .l 851589239 7 [(.t 2, 1), (.t 73, 1), (.l 5832803 2 [(.t 2, 1), (.t 17, 1), (.l 171553 5 [(.t 2, 5), (.t 3, 1), (.t 1787, 1)], 1)], 1)], .l 851589241 7 [(.t 2, 3), (.t 3, 1),
    (.t 5, 1), (.t 47, 1), (.l 150991 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 719, 1)], 1)]⟩,
  ⟨618, 42461, 97, .l 1092434801 7 [(.t 2, 4), (.t 5, 2), (.l 2731087 3 [(.t 2, 1), (.t 3, 2), (.t 71, 1), (.t 2137, 1)], 1)], .l 1092434803 2 [(.t 2, 1), (.t 3, 1), (.t 163, 1),
    (.l 1117009 7 [(.t 2, 4), (.t 3, 2), (.t 7757, 1)], 1)]⟩,
  ⟨619, 42569, 25, .l 1759299161 3 [(.t 2, 3), (.t 5, 1), (.t 251, 1), (.l 175229 2 [(.t 2, 2), (.t 71, 1), (.t 617, 1)], 1)], .l 1759299163 3 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 37, 2), (.t 43,
    1), (.t 293, 1)]⟩,
  ⟨620, 42641, 211, .l 3534611 2 [(.t 2, 1), (.t 5, 1), (.t 37, 1), (.t 41, 1), (.t 233, 1)], .l 3534613 5 [(.t 2, 2), (.t 3, 1), (.l 294551 11 [(.t 2, 1), (.t 5, 2), (.t 43, 1), (.t 137, 1)], 1)]⟩,
  ⟨621, 42701, 97, .l 1108357361 3 [(.t 2, 4), (.t 5, 1), (.t 11, 1), (.t 79, 1), (.t 107, 1), (.t 149, 1)], .l 1108357363 3 [(.t 2, 1), (.t 3, 2), (.t 7, 2), (.t 19, 2), (.t 59, 2)]⟩,
  ⟨622, 42839, 415, .l 16740737411 6 [(.t 2, 1), (.t 5, 1), (.t 53, 1), (.t 73, 1), (.t 127, 1), (.t 3407, 1)], .l 16740737413 15 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 857, 1), (.l 232549 2 [(.t 2,
    2), (.t 3, 1), (.t 19379, 1)], 1)]⟩,
  ⟨623, 42899, 175, .l 150651251 2 [(.t 2, 1), (.t 5, 4), (.t 191, 1), (.t 631, 1)], .l 150651253 2 [(.t 2, 2), (.t 3, 5), (.l 154991 11 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 1409, 1)], 1)]⟩,
  ⟨624, 43049, 622, .l 118222507847 5 [(.t 2, 1), (.t 199, 1), (.t 829, 1), (.l 358313 3 [(.t 2, 3), (.t 44789, 1)], 1)], .l 118222507849 7 [(.t 2, 3), (.t 3, 1), (.l 4925937827 2 [(.t 2, 1), (.t 71,
    1), (.l 34689703 3 [(.t 2, 1), (.t 3, 1), (.t 269, 1), (.t 21493, 1)], 1)], 1)]⟩,
  ⟨625, 43319, 157, .l 348569057 3 [(.t 2, 5), (.t 11, 2), (.l 90023 5 [(.t 2, 1), (.t 19, 1), (.t 23, 1), (.t 103, 1)], 1)], .l 348569059 2 [(.t 2, 1), (.t 3, 1), (.t 1307, 1), (.t 44449, 1)]⟩,
  ⟨626, 43397, 163, .l 283181747 2 [(.t 2, 1), (.t 43, 2), (.t 73, 1), (.t 1049, 1)], .l 283181749 2 [(.t 2, 2), (.t 3, 1), (.t 241, 1), (.l 97919 23 [(.t 2, 1), (.t 173, 1), (.t 283, 1)], 1)]⟩,
  ⟨627, 43541, 190, .l 55368671 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 223, 1), (.t 3547, 1)], .l 55368673 5 [(.t 2, 5), (.t 3, 1), (.l 576757 6 [(.t 2, 2), (.t 3, 2), (.t 37, 1), (.t 433, 1)], 1)]⟩,
  ⟨628, 43577, 148, .l 469719077 2 [(.t 2, 2), (.t 5653, 1), (.t 20773, 1)], .l 469719079 7 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 83, 1), (.t 113, 1), (.t 491, 1)]⟩,
  ⟨629, 43607, 211, .l 835607 5 [(.t 2, 1), (.t 29, 1), (.t 14407, 1)], .l 835609 13 [(.t 2, 3), (.t 3, 1), (.t 37, 1), (.t 941, 1)]⟩,
  ⟨630, 43649, 142, .l 551545367 5 [(.t 2, 1), (.t 31, 1), (.t 41, 1), (.l 216973 6 [(.t 2, 2), (.t 3, 3), (.t 7, 2), (.t 41, 1)], 1)], .l 551545369 13 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 73, 1),
    (.t 28619, 1)]⟩,
  ⟨631, 43781, 226, .l 53217251 2 [(.t 2, 1), (.t 5, 3), (.l 212869 2 [(.t 2, 2), (.t 3, 6), (.t 73, 1)], 1)], .l 53217253 2 [(.t 2, 2), (.t 3, 2), (.t 11, 2), (.t 19, 1), (.t 643, 1)]⟩,
  ⟨632, 43787, 241, .l 204318677 2 [(.t 2, 2), (.t 887, 1), (.t 57587, 1)], .l 204318679 11 [(.t 2, 1), (.t 3, 1), (.t 73, 1), (.t 193, 1), (.t 2417, 1)]⟩,
  ⟨633, 43889, 142, .l 562875767 5 [(.t 2, 1), (.t 647, 1), (.l 434989 2 [(.t 2, 2), (.t 3, 2), (.t 43, 1), (.t 281, 1)], 1)], .l 562875769 31 [(.t 2, 3), (.t 3, 2), (.t 7, 1), (.t 13, 1),
    (.l 85909 2 [(.t 2, 2), (.t 3, 1), (.t 7159, 1)], 1)]⟩,
  ⟨634, 43961, 238, .l 160858727 5 [(.t 2, 1), (.t 7, 1), (.t 17, 1), (.l 675877 5 [(.t 2, 2), (.t 3, 1), (.t 151, 1), (.t 373, 1)], 1)], .l 160858729 13 [(.t 2, 3), (.t 3, 2), (.l 2234149 14 [(.t 2,
    2), (.t 3, 1), (.t 7, 1), (.t 26597, 1)], 1)]⟩,
  ⟨635, 44027, 163, .l 304781927 5 [(.t 2, 1), (.t 19, 1), (.l 8020577 3 [(.t 2, 5), (.l 250643 2 [(.t 2, 1), (.t 7, 1), (.t 17903, 1)], 1)], 1)], .l 304781929 19 [(.t 2, 3), (.t 3, 1), (.t 11, 1),
    (.t 67, 1), (.t 17231, 1)]⟩,
  ⟨636, 44087, 220, .l 18602189 2 [(.t 2, 2), (.t 11, 1), (.t 619, 1), (.t 683, 1)], .l 18602191 6 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.t 68897, 1)]⟩,
  ⟨637, 44129, 202, .l 11055827 2 [(.t 2, 1), (.l 5527913 3 [(.t 2, 3), (.t 13, 1), (.t 23, 1), (.t 2311, 1)], 1)], .l 11055829 6 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.l 131617 7 [(.t 2, 5), (.t 3, 2),
    (.t 457, 1)], 1)]⟩,
  ⟨638, 44201, 241, .l 192654641 3 [(.t 2, 4), (.t 5, 1), (.t 1321, 1), (.t 1823, 1)], .l 192654643 14 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 19, 1), (.l 99409 11 [(.t 2, 4), (.t 3, 1), (.t 19, 1),
    (.t 109, 1)], 1)]⟩,
  ⟨639, 44267, 208, .l 1006217 3 [(.t 2, 3), (.l 125777 3 [(.t 2, 4), (.t 7, 1), (.t 1123, 1)], 1)], .l 1006219 2 [(.t 2, 1), (.t 3, 2), (.t 55901, 1)]⟩,
  ⟨640, 44279, 202, .l 12075827 2 [(.t 2, 1), (.t 7, 1), (.l 862559 11 [(.t 2, 1), (.t 41, 1), (.t 67, 1), (.t 157, 1)], 1)], .l 12075829 2 [(.t 2, 2), (.t 3, 1), (.t 23, 1), (.t 43753, 1)]⟩,
  ⟨641, 44381, 133, .l 712462997 2 [(.t 2, 2), (.t 7, 1), (.t 17, 1), (.t 23, 1), (.t 59, 1), (.t 1103, 1)], .l 712462999 15 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 151, 1), (.t 241, 1), (.t 251, 1)]⟩,
  ⟨642, 44531, 211, .t 311, .t 313⟩,
  ⟨643, 44621, 208, .l 1841657 3 [(.t 2, 3), (.t 23, 1), (.t 10009, 1)], .l 1841659 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 13, 1), (.t 3373, 1)]⟩,
  ⟨644, 44699, 202, .l 15171227 6 [(.t 2, 1), (.t 7, 1), (.l 1083659 2 [(.t 2, 1), (.t 67, 1), (.t 8087, 1)], 1)], .l 15171229 2 [(.t 2, 2), (.t 3, 2), (.l 421423 3 [(.t 2, 1), (.t 3, 1), (.t 70237,
    1)], 1)]⟩,
  ⟨645, 44771, 193, .l 56580677 2 [(.t 2, 2), (.t 2833, 1), (.t 4993, 1)], .l 56580679 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 11, 1), (.t 40823, 1)]⟩,
  ⟨646, 45119, 202, .l 18619427 7 [(.t 2, 1), (.t 7, 1), (.t 47, 1), (.t 28297, 1)], .l 18619429 6 [(.t 2, 2), (.t 3, 1), (.l 1551619 3 [(.t 2, 1), (.t 3, 2), (.l 86201 3 [(.t 2, 3), (.t 5, 2),
    (.t 431, 1)], 1)], 1)]⟩,
  ⟨647, 45137, 238, .l 132411287 5 [(.t 2, 1), (.t 7, 1), (.t 1051, 1), (.t 8999, 1)], .l 132411289 7 [(.t 2, 3), (.t 3, 1), (.t 157, 1), (.t 35141, 1)]⟩,
  ⟨648, 45179, 190, .l 82428431 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 1177549 2 [(.t 2, 2), (.t 3, 1), (.l 98129 3 [(.t 2, 4), (.t 6133, 1)], 1)], 1)], .l 82428433 7 [(.t 2, 4), (.t 3, 1), (.t 421,
    1), (.t 4079, 1)]⟩,
  ⟨649, 45317, 205, .l 10837469 2 [(.t 2, 2), (.t 947, 1), (.t 2861, 1)], .l 10837471 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 51607, 1)]⟩,
  ⟨650, 45341, 214, .l 207239 7 [(.t 2, 1), (.l 103619 2 [(.t 2, 1), (.t 103, 1), (.t 503, 1)], 1)], .l 207241 13 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 157, 1)]⟩,
  ⟨651, 45587, 145, .l 603291989 2 [(.t 2, 2), (.t 13, 1), (.t 17, 1), (.t 29, 1), (.t 101, 1), (.t 233, 1)], .l 603291991 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 19, 1),
    (.l 151201 17 [(.t 2, 5), (.t 3, 3), (.t 5, 2), (.t 7, 1)], 1)]⟩,
  ⟨652, 45821, 208, .l 6538457 3 [(.t 2, 3), (.t 29, 1), (.t 28183, 1)], .l 6538459 10 [(.t 2, 1), (.t 3, 1), (.t 31, 1), (.t 35153, 1)]⟩,
  ⟨653, 46049, 727, .l 232786951127 5 [(.t 2, 1), (.t 199, 1), (.l 584891837 3 [(.t 2, 2), (.t 29, 1), (.l 5042171 6 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 72031, 1)], 1)], 1)],
    .l 232786951129 13 [(.t 2, 3), (.t 3, 2), (.t 31, 1), (.l 104295229 2 [(.t 2, 2), (.t 3, 1), (.l 8691269 2 [(.t 2, 2), (.l 2172817 7 [(.t 2, 4), (.t 3, 2), (.t 79, 1), (.t 191,
    1)], 1)], 1)], 1)]⟩,
  ⟨654, 46091, 250, .l 269255531 2 [(.t 2, 1), (.t 5, 1), (.l 26925553 10 [(.t 2, 4), (.t 3, 2), (.t 17, 2), (.t 647, 1)], 1)], .l 269255533 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 13, 3), (.t 1459,
    1)]⟩,
  ⟨655, 46181, 112, .l 1131447881 6 [(.t 2, 3), (.t 5, 1), (.l 28286197 2 [(.t 2, 2), (.t 3, 1), (.l 2357183 5 [(.t 2, 1), (.l 1178591 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 113, 1), (.t 149, 1)],
    1)], 1)], 1)], .l 1131447883 2 [(.t 2, 1), (.t 3, 1), (.t 8377, 1), (.t 22511, 1)]⟩,
  ⟨656, 46271, 259, .l 433056359 7 [(.t 2, 1), (.t 7, 1), (.l 30932597 2 [(.t 2, 2), (.t 293, 1), (.t 26393, 1)], 1)], .l 433056361 17 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 19, 1), (.t 31,
    1), (.t 557, 1)]⟩,
  ⟨657, 46307, 136, .l 773451857 3 [(.t 2, 4), (.t 17, 2), (.l 167269 6 [(.t 2, 2), (.t 3, 1), (.t 53, 1), (.t 263, 1)], 1)], .l 773451859 2 [(.t 2, 1), (.t 3, 1), (.t 137, 1), (.t 359, 1), (.t 2621,
    1)]⟩,
  ⟨658, 46349, 217, .l 547817 3 [(.t 2, 3), (.t 68477, 1)], .l 547819 2 [(.t 2, 1), (.t 3, 1), (.l 91303 3 [(.t 2, 1), (.t 3, 1), (.t 15217, 1)], 1)]⟩,
  ⟨659, 46439, 727, .l 232410768827 2 [(.t 2, 1), (.t 73, 1), (.l 1591854581 3 [(.t 2, 2), (.t 5, 1), (.t 19, 1), (.l 4189091 2 [(.t 2, 1), (.t 5, 1), (.l 418909 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1),
    (.t 4987, 1)], 1)], 1)], 1)], .l 232410768829 6 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 23, 1), (.t 191, 1), (.l 629819 2 [(.t 2, 1), (.t 7, 1), (.t 44987, 1)], 1)]⟩,
  ⟨660, 46589, 235, .l 74580731 11 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 31, 1), (.t 34369, 1)], .l 74580733 2 [(.t 2, 2), (.t 3, 2), (.l 2071687 3 [(.t 2, 1), (.t 3, 1), (.t 449, 1), (.t 769, 1)],
    1)]⟩,
  ⟨661, 46679, 37, .l 2052996137 3 [(.t 2, 3), (.l 256624517 2 [(.t 2, 2), (.t 43, 1), (.t 53, 1), (.t 28151, 1)], 1)], .l 2052996139 10 [(.t 2, 1), (.t 3, 3), (.t 239, 1), (.l 159073 7 [(.t 2, 5),
    (.t 3, 1), (.t 1657, 1)], 1)]⟩,
  ⟨662, 46769, 805, .l 361508778341 2 [(.t 2, 2), (.t 5, 1), (.t 487, 1), (.l 37115891 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 530227 5 [(.t 2, 1), (.t 3, 5), (.t 1091, 1)], 1)], 1)],
    .l 361508778343 3 [(.t 2, 1), (.t 3, 2), (.t 139, 1), (.l 144487921 11 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.l 602033 3 [(.t 2, 4), (.t 191, 1), (.t 197, 1)], 1)], 1)]⟩,
  ⟨663, 46817, 217, .t 74201, .t 74203⟩,
  ⟨664, 46829, 280, .l 996728321 3 [(.t 2, 9), (.t 5, 1), (.t 7, 1), (.t 55621, 1)], .l 996728323 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 103, 1), (.t 70123, 1)]⟩,
  ⟨665, 47057, 376, .l 8896074137 3 [(.t 2, 3), (.t 23, 1), (.t 4817, 1), (.t 10037, 1)], .l 8896074139 10 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 41, 1), (.t 751, 1), (.t 2293, 1)]⟩,
  ⟨666, 47147, 217, .t 3581, .t 3583⟩,
  ⟨667, 47351, 223, .l 5655107 2 [(.t 2, 1), (.l 2827553 3 [(.t 2, 5), (.t 7, 1), (.t 13, 1), (.t 971, 1)], 1)], .l 5655109 2 [(.t 2, 2), (.t 3, 1), (.l 471259 3 [(.t 2, 1), (.t 3, 4), (.t 2909, 1)],
    1)]⟩,
  ⟨668, 47387, 223, .l 5485187 5 [(.t 2, 1), (.t 7, 1), (.t 17, 1), (.t 19, 1), (.t 1213, 1)], .l 5485189 11 [(.t 2, 2), (.t 3, 1), (.l 457099 10 [(.t 2, 1), (.t 3, 1), (.t 29, 1), (.t 37, 1), (.t 71,
    1)], 1)]⟩,
  ⟨669, 47417, 223, .l 5345567 5 [(.t 2, 1), (.l 2672783 5 [(.t 2, 1), (.t 7, 1), (.l 190913 3 [(.t 2, 6), (.t 19, 1), (.t 157, 1)], 1)], 1)], .l 5345569 7 [(.t 2, 5), (.t 3, 3), (.t 23, 1), (.t 269,
    1)]⟩,
  ⟨670, 47657, 175, .l 290089199 7 [(.t 2, 1), (.t 7, 1), (.t 107, 1), (.t 197, 1), (.t 983, 1)], .l 290089201 11 [(.t 2, 4), (.t 3, 1), (.t 5, 2), (.t 103, 1), (.t 2347, 1)]⟩,
  ⟨671, 47699, 37, .l 2146468937 3 [(.t 2, 3), (.l 268308617 3 [(.t 2, 3), (.t 23, 1), (.t 337, 1), (.t 4327, 1)], 1)], .l 2146468939 2 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.l 9668779 2 [(.t 2, 1),
    (.t 3, 1), (.t 7, 2), (.t 32887, 1)], 1)]⟩,
  ⟨672, 47711, 226, .l 11323451 2 [(.t 2, 1), (.t 5, 2), (.t 53, 1), (.t 4273, 1)], .l 11323453 5 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 23, 1), (.t 5861, 1)]⟩,
  ⟨673, 47741, 196, .l 86955821 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.l 621113 3 [(.t 2, 3), (.t 17, 1), (.t 4567, 1)], 1)], .l 86955823 6 [(.t 2, 1), (.t 3, 3), (.l 1610293 2 [(.t 2, 2), (.t 3, 1),
    (.l 134191 3 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.t 7, 1), (.t 71, 1)], 1)], 1)]⟩,
  ⟨674, 47777, 175, .l 294191279 7 [(.t 2, 1), (.t 103, 1), (.l 1428113 3 [(.t 2, 4), (.t 7, 1), (.t 41, 1), (.t 311, 1)], 1)], .l 294191281 7 [(.t 2, 4), (.t 3, 2), (.t 5, 1), (.t 89, 1), (.t 4591,
    1)]⟩,
  ⟨675, 47807, 190, .l 137054039 11 [(.t 2, 1), (.t 11, 2), (.t 31, 1), (.t 18269, 1)], .l 137054041 13 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 727, 1), (.t 1571, 1)]⟩,
  ⟨676, 48119, 190, .l 144456551 7 [(.t 2, 1), (.t 5, 2), (.t 7, 1), (.t 271, 1), (.t 1523, 1)], .l 144456553 7 [(.t 2, 3), (.t 3, 2), (.l 2006341 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 7, 1),
    (.t 17, 1), (.t 281, 1)], 1)]⟩,
  ⟨677, 48311, 202, .l 56355251 6 [(.t 2, 1), (.t 5, 3), (.t 7, 1), (.t 32203, 1)], .l 56355253 2 [(.t 2, 2), (.t 3, 1), (.l 4696271 23 [(.t 2, 1), (.t 5, 1), (.l 469627 3 [(.t 2, 1), (.t 3, 1),
    (.t 29, 1), (.t 2699, 1)], 1)], 1)]⟩,
  ⟨678, 48407, 220, .t 269, .t 271⟩,
  ⟨679, 48479, 127, .l 1046522627 2 [(.t 2, 1), (.t 1327, 1), (.l 394319 7 [(.t 2, 1), (.l 197159 7 [(.t 2, 1), (.t 13, 1), (.t 7583, 1)], 1)], 1)], .l 1046522629 10 [(.t 2, 2), (.t 3, 2),
    (.l 29070073 10 [(.t 2, 3), (.t 3, 2), (.t 163, 1), (.t 2477, 1)], 1)]⟩,
  ⟨680, 48539, 220, .t 19541, .t 19543⟩,
  ⟨681, 48647, 172, .l 363398141 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 479, 1), (.t 5419, 1)], .l 363398143 6 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.l 3187703 5 [(.t 2, 1), (.t 7, 1),
    (.l 227693 2 [(.t 2, 2), (.t 56923, 1)], 1)], 1)]⟩,
  ⟨682, 48677, 82, .l 1760054291 2 [(.t 2, 1), (.t 5, 1), (.l 176005429 2 [(.t 2, 2), (.t 3, 1), (.t 101, 1), (.l 145219 2 [(.t 2, 1), (.t 3, 1), (.t 24203, 1)], 1)], 1)], .l 1760054293 2 [(.t 2, 2),
    (.t 3, 3), (.l 16296799 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 37, 1), (.t 10487, 1)], 1)]⟩,
  ⟨683, 48731, 232, .l 25938881 3 [(.t 2, 6), (.t 5, 1), (.t 11, 1), (.t 7369, 1)], .l 25938883 2 [(.t 2, 1), (.t 3, 2), (.l 1441049 3 [(.t 2, 3), (.t 7, 1), (.t 25733, 1)], 1)]⟩,
  ⟨684, 48779, 142, .l 818818367 5 [(.t 2, 1), (.t 7523, 1), (.t 54421, 1)], .l 818818369 7 [(.t 2, 6), (.t 3, 1), (.t 167, 1), (.t 25537, 1)]⟩,
  ⟨685, 48821, 265, .l 458131481 6 [(.t 2, 3), (.t 5, 1), (.t 23, 1), (.l 497969 3 [(.t 2, 4), (.t 31123, 1)], 1)], .l 458131483 2 [(.t 2, 1), (.t 3, 2), (.t 601, 1), (.t 42349, 1)]⟩,
  ⟨686, 48857, 232, .l 24671321 6 [(.t 2, 3), (.t 5, 1), (.l 616783 3 [(.t 2, 1), (.t 3, 1), (.l 102797 2 [(.t 2, 2), (.t 31, 1), (.t 829, 1)], 1)], 1)], .l 24671323 2 [(.t 2, 1), (.t 3, 2), (.t 13,
    1), (.t 59, 1), (.t 1787, 1)]⟩,
  ⟨687, 48869, 217, .l 3168617 3 [(.t 2, 3), (.t 11, 1), (.t 36007, 1)], .l 3168619 2 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.t 22961, 1)]⟩,
  ⟨688, 48989, 220, .l 347141 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 1021, 1)], .l 347143 3 [(.t 2, 1), (.t 3, 1), (.t 47, 1), (.t 1231, 1)]⟩,
  ⟨689, 49031, 223, .l 487427 2 [(.t 2, 1), (.t 19, 1), (.t 101, 1), (.t 127, 1)], .l 487429 2 [(.t 2, 2), (.t 3, 1), (.t 151, 1), (.t 269, 1)]⟩,
  ⟨690, 49121, 226, .l 3822251 2 [(.t 2, 1), (.t 5, 3), (.t 15289, 1)], .l 3822253 11 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 45503, 1)]⟩,
  ⟨691, 49169, 232, .l 21669257 3 [(.t 2, 3), (.t 7, 1), (.t 47, 1), (.t 8233, 1)], .l 21669259 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 353, 1), (.t 787, 1)]⟩,
  ⟨692, 49199, 202, .l 70476227 2 [(.t 2, 1), (.t 43, 1), (.l 819491 21 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 23, 1), (.t 509, 1)], 1)], .l 70476229 6 [(.t 2, 2), (.t 3, 2), (.t 61, 1), (.t 67, 1),
    (.t 479, 1)]⟩,
  ⟨693, 49277, 100, .l 1542682829 2 [(.t 2, 2), (.t 1439, 1), (.l 268013 2 [(.t 2, 2), (.t 67003, 1)], 1)], .l 1542682831 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 13, 1), (.l 3955597 2 [(.t 2, 2),
    (.t 3, 1), (.t 37, 1), (.t 59, 1), (.t 151, 1)], 1)]⟩,
  ⟨694, 49331, 229, .l 9672329 3 [(.t 2, 3), (.t 23, 1), (.t 52567, 1)], .l 9672331 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 19, 1), (.t 71, 1), (.t 239, 1)]⟩,
  ⟨695, 49367, 247, .l 135536411 2 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.l 797273 3 [(.t 2, 3), (.t 7, 1), (.t 23, 1), (.t 619, 1)], 1)], .l 135536413 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1),
    (.l 1026791 23 [(.t 2, 1), (.t 5, 1), (.l 102679 3 [(.t 2, 1), (.t 3, 1), (.t 109, 1), (.t 157, 1)], 1)], 1)]⟩,
  ⟨696, 49391, 184, .l 241336409 3 [(.t 2, 3), (.t 1847, 1), (.t 16333, 1)], .l 241336411 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.l 1149221 2 [(.t 2, 2), (.t 5, 1), (.t 37, 1), (.t 1553, 1)],
    1)]⟩,
  ⟨697, 49409, 202, .l 74046227 2 [(.t 2, 1), (.t 79, 1), (.l 468647 5 [(.t 2, 1), (.l 234323 2 [(.t 2, 1), (.t 11, 1), (.t 10651, 1)], 1)], 1)], .l 74046229 2 [(.t 2, 2), (.t 3, 1), (.t 31, 1),
    (.l 199049 3 [(.t 2, 3), (.t 139, 1), (.t 179, 1)], 1)]⟩,
  ⟨698, 49529, 25, .l 2391601241 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 1373, 1), (.t 6221, 1)], .l 2391601243 3 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.l 23447071 6 [(.t 2, 1), (.t 3, 5), (.t 5, 1),
    (.t 9649, 1)], 1)]⟩,
  ⟨699, 49547, 223, .t 33347, .t 33349⟩,
  ⟨700, 49667, 220, .l 1605509 2 [(.t 2, 2), (.t 59, 1), (.t 6803, 1)], .l 1605511 15 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 17839, 1)]⟩]

/-- Rows 701 to 800. -/
def T7 : List Row := [
  ⟨701, 49739, 505, .l 42142342301 3 [(.t 2, 2), (.t 5, 2), (.l 421423423 3 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.l 1433413 2 [(.t 2, 2), (.t 3, 2), (.t 29, 1), (.t 1373, 1)], 1)], 1)],
    .l 42142342303 5 [(.t 2, 1), (.t 3, 2), (.t 53, 1), (.l 44174363 2 [(.t 2, 1), (.t 59, 1), (.l 374359 3 [(.t 2, 1), (.t 3, 1), (.t 43, 1), (.t 1451, 1)], 1)], 1)]⟩,
  ⟨702, 49787, 220, .l 1923989 3 [(.t 2, 2), (.t 11, 1), (.t 73, 1), (.t 599, 1)], .l 1923991 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 59, 1), (.t 1087, 1)]⟩,
  ⟨703, 49919, 457, .l 25258745357 2 [(.t 2, 2), (.t 13, 1), (.t 13789, 1), (.t 35227, 1)], .l 25258745359 6 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 11, 1), (.t 47, 1), (.l 387749 2 [(.t 2, 2), (.t 31,
    1), (.t 53, 1), (.t 59, 1)], 1)]⟩,
  ⟨704, 49937, 103, .l 1546691687 5 [(.t 2, 1), (.t 37, 1), (.t 53, 1), (.l 394363 2 [(.t 2, 1), (.t 3, 3), (.t 67, 1), (.t 109, 1)], 1)], .l 1546691689 19 [(.t 2, 3), (.t 3, 2), (.t 17, 1), (.t 109,
    1), (.t 11593, 1)]⟩,
  ⟨705, 49991, 217, .l 8421821 2 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 38281, 1)], .l 8421823 3 [(.t 2, 1), (.t 3, 2), (.l 467879 11 [(.t 2, 1), (.l 233939 2 [(.t 2, 1), (.l 116969 3 [(.t 2, 3),
    (.t 14621, 1)], 1)], 1)], 1)]⟩,
  ⟨706, 50021, 256, .l 240715481 3 [(.t 2, 3), (.t 5, 1), (.l 6017887 5 [(.t 2, 1), (.t 3, 2), (.t 7, 2), (.t 6823, 1)], 1)], .l 240715483 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 47, 1), (.t 197, 1),
    (.t 619, 1)]⟩,
  ⟨707, 50051, 226, .l 1050851 2 [(.t 2, 1), (.t 5, 2), (.t 21017, 1)], .l 1050853 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 19, 1), (.t 419, 1)]⟩,
  ⟨708, 50129, 190, .l 196813031 7 [(.t 2, 1), (.t 5, 1), (.l 19681303 3 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.l 172643 2 [(.t 2, 1), (.t 37, 1), (.t 2333, 1)], 1)], 1)], .l 196813033 10 [(.t 2, 3),
    (.t 3, 1), (.t 13, 1), (.t 353, 1), (.t 1787, 1)]⟩,
  ⟨709, 50261, 232, .l 12695201 6 [(.t 2, 5), (.t 5, 2), (.t 7, 1), (.t 2267, 1)], .l 12695203 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 227, 1), (.t 239, 1)]⟩,
  ⟨710, 50459, 370, .l 7472046851 2 [(.t 2, 1), (.t 5, 2), (.l 149440937 3 [(.t 2, 3), (.t 23, 1), (.l 812179 3 [(.t 2, 1), (.t 3, 2), (.t 45121, 1)], 1)], 1)], .l 7472046853 5 [(.t 2, 2), (.t 3, 5),
    (.t 29, 1), (.l 265079 11 [(.t 2, 1), (.t 11, 1), (.t 12049, 1)], 1)]⟩,
  ⟨711, 50549, 187, .l 242736587 2 [(.t 2, 1), (.l 121368293 2 [(.t 2, 2), (.t 449, 1), (.t 67577, 1)], 1)], .l 242736589 2 [(.t 2, 2), (.t 3, 6), (.l 83243 2 [(.t 2, 1), (.t 41621, 1)], 1)]⟩,
  ⟨712, 50591, 187, .l 244047071 7 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.l 1435571 2 [(.t 2, 1), (.t 5, 1), (.t 89, 1), (.t 1613, 1)], 1)], .l 244047073 5 [(.t 2, 5), (.t 3, 1), (.t 883, 1), (.t 2879,
    1)]⟩,
  ⟨713, 50891, 223, .l 1350467 2 [(.t 2, 1), (.t 13, 1), (.t 51941, 1)], .l 1350469 6 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 23, 1), (.t 233, 1)]⟩,
  ⟨714, 50969, 22, .l 2548735247 5 [(.t 2, 1), (.t 31, 1), (.l 41108633 3 [(.t 2, 3), (.t 61, 1), (.l 84239 11 [(.t 2, 1), (.t 7, 1), (.t 11, 1), (.t 547, 1)], 1)], 1)], .l 2548735249 13 [(.t 2, 4),
    (.t 3, 1), (.t 23, 1), (.l 2308637 2 [(.t 2, 2), (.t 11, 1), (.t 71, 1), (.t 739, 1)], 1)]⟩,
  ⟨715, 51059, 262, .l 309232487 5 [(.t 2, 1), (.t 19, 1), (.l 8137697 6 [(.t 2, 5), (.t 7, 1), (.t 17, 1), (.t 2137, 1)], 1)], .l 309232489 14 [(.t 2, 3), (.t 3, 1), (.t 937, 1), (.t 13751, 1)]⟩,
  ⟨716, 51131, 226, .t 3251, .t 3253⟩,
  ⟨717, 51197, 226, .t 14867, .t 14869⟩,
  ⟨718, 51239, 130, .l 1179167051 2 [(.t 2, 1), (.t 5, 2), (.t 4057, 1), (.t 5813, 1)], .l 1179167053 5 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 41, 1), (.t 89, 1), (.t 3847, 1)]⟩,
  ⟨719, 51341, 181, .l 345216581 2 [(.t 2, 2), (.t 5, 1), (.t 29, 1), (.l 595201 7 [(.t 2, 8), (.t 3, 1), (.t 5, 2), (.t 31, 1)], 1)], .l 345216583 3 [(.t 2, 1), (.t 3, 2), (.t 89, 1), (.t 113, 1),
    (.t 1907, 1)]⟩,
  ⟨720, 51347, 241, .l 45346997 2 [(.t 2, 2), (.t 19, 1), (.l 596671 6 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 19889, 1)], 1)], .l 45346999 11 [(.t 2, 1), (.t 3, 1), (.l 7557833 3 [(.t 2, 3),
    (.l 944729 3 [(.t 2, 3), (.t 269, 1), (.t 439, 1)], 1)], 1)]⟩,
  ⟨721, 51419, 175, .l 432390611 2 [(.t 2, 1), (.t 5, 1), (.t 179, 1), (.l 241559 13 [(.t 2, 1), (.l 120779 2 [(.t 2, 1), (.t 7, 1), (.t 8627, 1)], 1)], 1)], .l 432390613 2 [(.t 2, 2), (.t 3, 1),
    (.l 36032551 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 19, 1), (.t 47, 1), (.t 269, 1)], 1)]⟩,
  ⟨722, 51437, 43, .l 2458969787 2 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.t 31, 1), (.t 59, 1), (.t 83, 1), (.t 89, 1)], .l 2458969789 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 97, 1),
    (.l 192047 5 [(.t 2, 1), (.t 131, 1), (.t 733, 1)], 1)]⟩,
  ⟨723, 51479, 157, .l 719849057 3 [(.t 2, 5), (.l 22495283 2 [(.t 2, 1), (.t 919, 1), (.t 12239, 1)], 1)], .l 719849059 3 [(.t 2, 1), (.t 3, 1), (.t 73, 1), (.l 1643491 10 [(.t 2, 1), (.t 3, 4),
    (.t 5, 1), (.t 2029, 1)], 1)]⟩,
  ⟨724, 51719, 82, .l 2024550107 2 [(.t 2, 1), (.t 61, 1), (.t 89, 1), (.t 137, 1), (.t 1361, 1)], .l 2024550109 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 31, 1), (.l 259159 6 [(.t 2, 1), (.t 3, 1),
    (.t 47, 1), (.t 919, 1)], 1)]⟩,
  ⟨725, 51767, 127, .l 1270067171 6 [(.t 2, 1), (.t 5, 1), (.t 71, 1), (.l 1788827 2 [(.t 2, 1), (.t 13, 1), (.t 107, 1), (.t 643, 1)], 1)], .l 1270067173 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 97,
    1), (.t 281, 1), (.t 353, 1)]⟩,
  ⟨726, 51827, 226, .l 564227 2 [(.t 2, 1), (.t 13, 1), (.t 21701, 1)], .l 564229 2 [(.t 2, 2), (.t 3, 2), (.t 7, 1), (.t 2239, 1)]⟩,
  ⟨727, 51869, 235, .l 11262971 2 [(.t 2, 1), (.t 5, 1), (.t 109, 1), (.t 10333, 1)], .l 11262973 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 19, 1), (.t 7057, 1)]⟩,
  ⟨728, 51971, 262, .l 277989191 7 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.t 257, 1), (.t 5693, 1)], .l 277989193 15 [(.t 2, 3), (.t 3, 3), (.t 13, 1), (.l 98999 19 [(.t 2, 1), (.t 49499, 1)], 1)]⟩,
  ⟨729, 52067, 232, .l 3087281 11 [(.t 2, 4), (.t 5, 1), (.t 7, 1), (.t 37, 1), (.t 149, 1)], .l 3087283 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 29, 1), (.t 1613, 1)]⟩,
  ⟨730, 52181, 205, .l 103144541 2 [(.t 2, 2), (.t 5, 1), (.t 19, 1), (.t 71, 1), (.t 3823, 1)], .l 103144543 3 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.l 1011221 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1),
    (.t 31, 1), (.t 233, 1)], 1)]⟩,
  ⟨731, 52289, 247, .l 76038647 5 [(.t 2, 1), (.t 19, 1), (.t 1307, 1), (.t 1531, 1)], .l 76038649 13 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.l 452611 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 47, 1),
    (.t 107, 1)], 1)]⟩,
  ⟨732, 52361, 232, .l 2140601 3 [(.t 2, 3), (.t 5, 2), (.t 7, 1), (.t 11, 1), (.t 139, 1)], .l 2140603 2 [(.t 2, 1), (.t 3, 1), (.t 197, 1), (.t 1811, 1)]⟩,
  ⟨733, 52541, 154, .l 830880779 2 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.t 167, 1), (.t 27337, 1)], .l 830880781 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 17, 2), (.t 47917, 1)]⟩,
  ⟨734, 52709, 172, .l 534765797 2 [(.t 2, 2), (.t 6271, 1), (.t 21319, 1)], .l 534765799 6 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 547, 1), (.t 7759, 1)]⟩,
  ⟨735, 52859, 190, .l 280864271 7 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.t 23, 1), (.t 64271, 1)], .l 280864273 10 [(.t 2, 4), (.t 3, 1), (.t 13, 1), (.l 450103 5 [(.t 2, 1), (.t 3, 1), (.t 75017, 1)],
    1)]⟩,
  ⟨736, 52901, 235, .l 5401211 2 [(.t 2, 1), (.t 5, 1), (.l 540121 17 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 643, 1)], 1)], .l 5401213 2 [(.t 2, 2), (.t 3, 1), (.l 450101 2 [(.t 2, 2),
    (.t 5, 2), (.t 7, 1), (.t 643, 1)], 1)]⟩,
  ⟨737, 53087, 208, .l 96491537 3 [(.t 2, 4), (.l 6030721 17 [(.t 2, 7), (.t 3, 3), (.t 5, 1), (.t 349, 1)], 1)], .l 96491539 2 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 13, 1), (.t 19, 1), (.t 1973, 1)]⟩,
  ⟨738, 53147, 178, .l 460660547 2 [(.t 2, 1), (.t 113, 1), (.t 1259, 1), (.t 1619, 1)], .l 460660549 2 [(.t 2, 2), (.t 3, 1), (.t 19, 2), (.t 43, 1), (.t 2473, 1)]⟩,
  ⟨739, 53171, 49, .l 2577592949 2 [(.t 2, 2), (.t 7, 1), (.t 523, 1), (.l 176017 5 [(.t 2, 4), (.t 3, 1), (.t 19, 1), (.t 193, 1)], 1)], .l 2577592951 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 1297,
    1), (.t 13249, 1)]⟩,
  ⟨740, 53231, 229, .l 624329 3 [(.t 2, 3), (.t 78041, 1)], .l 624331 10 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 991, 1)]⟩,
  ⟨741, 53267, 226, .l 4800707 2 [(.t 2, 1), (.l 2400353 3 [(.t 2, 5), (.t 75011, 1)], 1)], .l 4800709 22 [(.t 2, 2), (.t 3, 5), (.t 11, 1), (.t 449, 1)]⟩,
  ⟨742, 53279, 175, .l 513203891 2 [(.t 2, 1), (.t 5, 1), (.t 2789, 1), (.t 18401, 1)], .l 513203893 5 [(.t 2, 2), (.t 3, 1), (.l 42766991 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 610957 5 [(.t 2, 2),
    (.t 3, 3), (.t 5657, 1)], 1)], 1)]⟩,
  ⟨743, 53549, 160, .l 781146761 3 [(.t 2, 3), (.t 5, 1), (.t 41, 1), (.t 331, 1), (.t 1439, 1)], .l 781146763 3 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 521, 1), (.t 22717, 1)]⟩,
  ⟨744, 53591, 202, .l 163507571 2 [(.t 2, 1), (.t 5, 1), (.l 16350757 2 [(.t 2, 2), (.t 3, 1), (.t 277, 1), (.t 4919, 1)], 1)], .l 163507573 2 [(.t 2, 2), (.t 3, 4), (.t 61, 1), (.t 8273, 1)]⟩,
  ⟨745, 53609, 262, .l 226051487 5 [(.t 2, 1), (.t 6883, 1), (.t 16421, 1)], .l 226051489 23 [(.t 2, 5), (.t 3, 2), (.t 13, 1), (.t 173, 1), (.t 349, 1)]⟩,
  ⟨746, 53717, 247, .l 53173511 17 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.l 409027 13 [(.t 2, 1), (.t 3, 1), (.t 68171, 1)], 1)], .l 53173513 5 [(.t 2, 3), (.t 3, 2), (.t 7, 1), (.l 105503 10 [(.t 2,
    1), (.t 17, 1), (.t 29, 1), (.t 107, 1)], 1)]⟩,
  ⟨747, 53897, 223, .l 17372447 5 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.t 53, 1), (.t 1801, 1)], .l 17372449 7 [(.t 2, 5), (.t 3, 3), (.t 20107, 1)]⟩,
  ⟨748, 54011, 223, .l 18335747 2 [(.t 2, 1), (.t 11, 1), (.t 13, 1), (.t 61, 1), (.t 1051, 1)], .l 18335749 2 [(.t 2, 2), (.t 3, 1), (.l 1527979 2 [(.t 2, 1), (.t 3, 1), (.l 254663 5 [(.t 2, 1),
    (.l 127331 6 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 17, 1), (.t 107, 1)], 1)], 1)], 1)]⟩,
  ⟨749, 54401, 316, .l 2066157341 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 103, 1), (.t 77153, 1)], .l 2066157343 3 [(.t 2, 1), (.t 3, 3), (.l 38262173 2 [(.t 2, 2), (.t 13, 1), (.t 17, 1), (.t 43283,
    1)], 1)]⟩,
  ⟨750, 54419, 232, .l 354257 5 [(.t 2, 4), (.t 7, 1), (.t 3163, 1)], .l 354259 2 [(.t 2, 1), (.t 3, 2), (.t 19681, 1)]⟩,
  ⟨751, 54497, 37, .l 2822584421 2 [(.t 2, 2), (.t 5, 1), (.t 73, 1), (.l 1933277 2 [(.t 2, 2), (.t 107, 1), (.t 4517, 1)], 1)], .l 2822584423 5 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 137, 1),
    (.l 490543 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 19, 1), (.t 331, 1)], 1)]⟩,
  ⟨752, 54539, 550, .l 61484658071 7 [(.t 2, 1), (.t 5, 1), (.t 11, 2), (.t 73, 1), (.l 696079 6 [(.t 2, 1), (.t 3, 2), (.t 38671, 1)], 1)], .l 61484658073 7 [(.t 2, 3), (.t 3, 1),
    (.l 2561860753 10 [(.t 2, 4), (.t 3, 1), (.t 11, 1), (.t 827, 1), (.t 5867, 1)], 1)]⟩,
  ⟨753, 54581, 256, .l 120012281 3 [(.t 2, 3), (.t 5, 1), (.t 97, 1), (.t 30931, 1)], .l 120012283 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 17, 1), (.t 30169, 1)]⟩,
  ⟨754, 54629, 232, .l 648257 5 [(.t 2, 6), (.t 7, 1), (.t 1447, 1)], .l 648259 10 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 8311, 1)]⟩,
  ⟨755, 54917, 253, .l 82664717 2 [(.t 2, 2), (.l 20666179 7 [(.t 2, 1), (.t 3, 5), (.t 13, 1), (.t 3271, 1)], 1)], .l 82664719 3 [(.t 2, 1), (.t 3, 1), (.l 13777453 2 [(.t 2, 2), (.t 3, 4), (.t 13,
    1), (.t 3271, 1)], 1)]⟩,
  ⟨756, 55049, 232, .l 1500857 3 [(.t 2, 3), (.t 7, 1), (.t 26801, 1)], .l 1500859 2 [(.t 2, 1), (.t 3, 2), (.t 199, 1), (.t 419, 1)]⟩,
  ⟨757, 55217, 175, .l 604766639 7 [(.t 2, 1), (.t 7, 1), (.t 29, 1), (.t 59, 1), (.t 25247, 1)], .l 604766641 7 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.t 71, 1), (.t 35491, 1)]⟩,
  ⟨758, 55331, 175, .l 610386611 2 [(.t 2, 1), (.t 5, 1), (.t 307, 1), (.l 198823 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 2549, 1)], 1)], .l 610386613 2 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 977,
    1), (.t 4733, 1)]⟩,
  ⟨759, 55337, 130, .l 1477403099 2 [(.t 2, 1), (.t 223, 1), (.l 3312563 2 [(.t 2, 1), (.t 11, 1), (.l 150571 7 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 239, 1)], 1)], 1)],
    .l 1477403101 2 [(.t 2, 2), (.t 3, 2), (.t 5, 2), (.l 1641559 6 [(.t 2, 1), (.t 3, 1), (.t 41, 1), (.t 6673, 1)], 1)]⟩,
  ⟨760, 55439, 55, .l 2747227451 2 [(.t 2, 1), (.t 5, 2), (.t 11, 1), (.t 1201, 1), (.t 4159, 1)], .l 2747227453 2 [(.t 2, 2), (.t 3, 1), (.l 228935621 2 [(.t 2, 2), (.t 5, 1), (.t 31, 1), (.t 53,
    1), (.t 6967, 1)], 1)]⟩,
  ⟨761, 55619, 265, .l 213335501 3 [(.t 2, 2), (.t 5, 3), (.t 7, 1), (.t 60953, 1)], .l 213335503 3 [(.t 2, 1), (.t 3, 1), (.l 35555917 5 [(.t 2, 2), (.t 3, 1), (.t 11, 1), (.t 19, 1), (.t 14177, 1)],
    1)]⟩,
  ⟨762, 55631, 280, .l 518427641 3 [(.t 2, 3), (.t 5, 1), (.l 12960691 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.l 432023 5 [(.t 2, 1), (.t 19, 1), (.t 11369, 1)], 1)], 1)], .l 518427643 2 [(.t 2, 1),
    (.t 3, 1), (.t 67, 1), (.l 1289621 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 3793, 1)], 1)]⟩,
  ⟨763, 55661, 133, .l 1441872917 2 [(.t 2, 2), (.t 11, 1), (.t 59, 1), (.l 555421 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 9257, 1)], 1)], .l 1441872919 3 [(.t 2, 1), (.t 3, 2), (.t 17, 1),
    (.l 4712003 2 [(.t 2, 1), (.l 2356001 3 [(.t 2, 5), (.t 5, 3), (.t 19, 1), (.t 31, 1)], 1)], 1)]⟩,
  ⟨764, 55817, 292, .l 867126101 2 [(.t 2, 2), (.t 5, 2), (.t 29, 1), (.t 103, 1), (.t 2903, 1)], .l 867126103 3 [(.t 2, 1), (.t 3, 1), (.t 61, 1), (.l 2369197 2 [(.t 2, 2), (.t 3, 3), (.t 21937, 1)],
    1)]⟩,
  ⟨765, 55901, 130, .l 1521078131 6 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 13, 1), (.t 29, 1), (.t 43, 1), (.t 853, 1)], .l 1521078133 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 2099, 1), (.t 8627, 1)]⟩,
  ⟨766, 55931, 253, .l 65254337 3 [(.t 2, 6), (.t 7, 1), (.t 113, 1), (.t 1289, 1)], .l 65254339 2 [(.t 2, 1), (.t 3, 2), (.t 541, 1), (.t 6701, 1)]⟩,
  ⟨767, 56039, 97, .l 2174356997 2 [(.t 2, 2), (.t 7, 1), (.l 77655607 6 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.l 1848943 3 [(.t 2, 1), (.t 3, 2), (.t 59, 1), (.t 1741, 1)], 1)], 1)],
    .l 2174356999 11 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 19, 1), (.l 577979 2 [(.t 2, 1), (.l 288989 3 [(.t 2, 2), (.t 7, 1), (.t 10321, 1)], 1)], 1)]⟩,
  ⟨768, 56099, 307, .l 1455422807 5 [(.t 2, 1), (.t 43, 1), (.l 16923521 3 [(.t 2, 7), (.t 5, 1), (.t 31, 1), (.t 853, 1)], 1)], .l 1455422809 51 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 719, 1),
    (.t 12049, 1)]⟩,
  ⟨769, 56207, 610, .l 99788388059 2 [(.t 2, 1), (.t 3011, 1), (.l 16570639 6 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 347, 1), (.t 379, 1)], 1)], .l 99788388061 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1),
    (.t 17, 2), (.t 31, 1), (.t 73, 1), (.t 2543, 1)]⟩,
  ⟨770, 56237, 76, .l 2546312597 2 [(.t 2, 2), (.t 31, 1), (.t 43, 1), (.l 477553 5 [(.t 2, 4), (.t 3, 1), (.t 9949, 1)], 1)], .l 2546312599 6 [(.t 2, 1), (.t 3, 4), (.t 17, 1), (.t 107, 1),
    (.t 8641, 1)]⟩,
  ⟨771, 56267, 280, .l 489869969 3 [(.t 2, 4), (.t 7, 1), (.t 41, 1), (.t 107, 1), (.t 997, 1)], .l 489869971 10 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 19, 1), (.t 673, 1), (.t 1277, 1)]⟩,
  ⟨772, 56477, 241, .l 2573057 3 [(.t 2, 8), (.t 19, 1), (.t 23, 2)], .l 2573059 10 [(.t 2, 1), (.t 3, 1), (.l 428843 2 [(.t 2, 1), (.t 17, 1), (.t 12613, 1)], 1)]⟩,
  ⟨773, 56501, 232, .l 7166561 6 [(.t 2, 5), (.t 5, 1), (.t 47, 1), (.t 953, 1)], .l 7166563 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 139, 1), (.t 661, 1)]⟩,
  ⟨774, 56531, 238, .t 13007, .t 13009⟩,
  ⟨775, 56597, 121, .l 1760306057 3 [(.t 2, 3), (.t 151, 1), (.l 1457207 5 [(.t 2, 1), (.t 17, 1), (.t 42859, 1)], 1)], .l 1760306059 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 23, 1),
    (.l 607421 2 [(.t 2, 2), (.t 5, 1), (.t 11, 2), (.t 251, 1)], 1)]⟩,
  ⟨776, 56711, 247, .l 18473051 10 [(.t 2, 1), (.t 5, 2), (.t 17, 1), (.t 103, 1), (.t 211, 1)], .l 18473053 6 [(.t 2, 2), (.t 3, 1), (.t 13, 2), (.t 9109, 1)]⟩,
  ⟨777, 56807, 232, .l 8898521 3 [(.t 2, 3), (.t 5, 1), (.t 269, 1), (.t 827, 1)], .l 8898523 2 [(.t 2, 1), (.t 3, 1), (.l 1483087 5 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 23, 1), (.t 977, 1)], 1)]⟩,
  ⟨778, 56891, 208, .l 185695337 3 [(.t 2, 3), (.t 127, 1), (.t 193, 1), (.t 947, 1)], .l 185695339 2 [(.t 2, 1), (.t 3, 1), (.l 30949223 5 [(.t 2, 1), (.t 31, 1), (.l 499181 3 [(.t 2, 2), (.t 5, 1),
    (.t 11, 1), (.t 2269, 1)], 1)], 1)]⟩,
  ⟨779, 56909, 250, .l 31259531 2 [(.t 2, 1), (.t 5, 1), (.t 23, 1), (.l 135911 23 [(.t 2, 1), (.t 5, 1), (.t 13591, 1)], 1)], .l 31259533 6 [(.t 2, 2), (.t 3, 1), (.t 17, 1), (.t 31, 1), (.t 4943,
    1)]⟩,
  ⟨780, 56921, 163, .l 921244067 2 [(.t 2, 1), (.t 1123, 1), (.l 410171 2 [(.t 2, 1), (.t 5, 1), (.t 41017, 1)], 1)], .l 921244069 2 [(.t 2, 2), (.t 3, 2), (.l 25590113 3 [(.t 2, 5), (.t 19, 1),
    (.t 42089, 1)], 1)]⟩,
  ⟨781, 57191, 253, .l 46485377 3 [(.t 2, 7), (.t 7, 1), (.t 29, 1), (.t 1789, 1)], .l 46485379 2 [(.t 2, 1), (.t 3, 2), (.t 17, 1), (.t 73, 1), (.t 2081, 1)]⟩,
  ⟨782, 57221, 247, .l 14349191 19 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.l 84407 5 [(.t 2, 1), (.t 7, 1), (.t 6029, 1)], 1)], .l 14349193 10 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 13, 1), (.t 37, 1),
    (.t 113, 1)]⟩,
  ⟨783, 57269, 175, .l 709902911 11 [(.t 2, 1), (.t 5, 1), (.t 43, 1), (.l 1650937 5 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 31, 1), (.t 317, 1)], 1)], .l 709902913 5 [(.t 2, 6), (.t 3, 1), (.t 23, 1),
    (.l 160757 2 [(.t 2, 2), (.t 40189, 1)], 1)]⟩,
  ⟨784, 57329, 25, .l 3215343641 6 [(.t 2, 3), (.t 5, 1), (.t 83, 1), (.t 347, 1), (.t 2791, 1)], .l 3215343643 3 [(.t 2, 1), (.t 3, 1), (.t 7, 2), (.l 10936543 3 [(.t 2, 1), (.t 3, 1), (.t 17, 1),
    (.t 179, 1), (.t 599, 1)], 1)]⟩,
  ⟨785, 57347, 247, .l 13410491 2 [(.t 2, 1), (.t 5, 1), (.t 461, 1), (.t 2909, 1)], .l 13410493 5 [(.t 2, 2), (.t 3, 1), (.t 191, 1), (.t 5851, 1)]⟩,
  ⟨786, 57527, 268, .l 204404477 2 [(.t 2, 2), (.t 223, 1), (.l 229153 15 [(.t 2, 5), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 31, 1)], 1)], .l 204404479 13 [(.t 2, 1), (.t 3, 1), (.l 34067413 2 [(.t 2,
    2), (.t 3, 3), (.t 151, 1), (.t 2089, 1)], 1)]⟩,
  ⟨787, 57557, 310, .l 1485563159 11 [(.t 2, 1), (.t 9941, 1), (.t 74719, 1)], .l 1485563161 14 [(.t 2, 3), (.t 3, 1), (.t 5, 1), (.l 12379693 5 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.t 79357, 1)], 1)]⟩,
  ⟨788, 57791, 322, .l 2106167771 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 1627, 1), (.t 18493, 1)], .l 2106167773 2 [(.t 2, 2), (.t 3, 1), (.t 337, 1), (.l 520813 5 [(.t 2, 2), (.t 3, 2), (.t 17, 1),
    (.t 23, 1), (.t 37, 1)], 1)]⟩,
  ⟨789, 57899, 2017, .l 16083227954117 2 [(.t 2, 2), (.t 743, 1), (.l 5411584103 5 [(.t 2, 1), (.l 2705792051 2 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.l 4162757 2 [(.t 2, 2), (.t 13, 1), (.t 17, 2),
    (.t 277, 1)], 1)], 1)], 1)], .l 16083227954119 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 311, 1), (.l 663007171 17 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 61, 1), (.t 73,
    1), (.t 709, 1)], 1)]⟩,
  ⟨790, 58109, 427, .l 15430608827 2 [(.t 2, 1), (.t 7159, 1), (.l 1077707 2 [(.t 2, 1), (.t 7, 3), (.t 1571, 1)], 1)], .l 15430608829 2 [(.t 2, 2), (.t 3, 2), (.t 23, 1), (.l 18636001 7 [(.t 2, 5),
    (.t 3, 1), (.t 5, 3), (.t 1553, 1)], 1)]⟩,
  ⟨791, 58151, 163, .l 997422887 5 [(.t 2, 1), (.t 643, 1), (.l 775601 6 [(.t 2, 4), (.t 5, 2), (.t 7, 1), (.t 277, 1)], 1)], .l 997422889 13 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 373, 1),
    (.t 1447, 1)]⟩,
  ⟨792, 58169, 100, .l 2320252661 3 [(.t 2, 2), (.t 5, 1), (.t 11, 1), (.t 31, 1), (.t 521, 1), (.t 653, 1)], .l 2320252663 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 13, 1), (.t 127, 1), (.t 33461, 1)]⟩,
  ⟨793, 58229, 265, .l 143904281 6 [(.t 2, 3), (.t 5, 1), (.t 13, 1), (.l 276739 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 599, 1)], 1)], .l 143904283 2 [(.t 2, 1), (.t 3, 1),
    (.l 23984047 6 [(.t 2, 1), (.t 3, 3), (.t 503, 1), (.t 883, 1)], 1)]⟩,
  ⟨794, 58367, 241, .l 82037 2 [(.t 2, 2), (.t 20509, 1)], .l 82039 15 [(.t 2, 1), (.t 3, 1), (.t 11, 2), (.t 113, 1)]⟩,
  ⟨795, 58391, 247, .l 6854171 2 [(.t 2, 1), (.t 5, 1), (.l 685417 5 [(.t 2, 3), (.t 3, 1), (.t 28559, 1)], 1)], .l 6854173 2 [(.t 2, 2), (.t 3, 1), (.t 13, 1), (.t 53, 1), (.t 829, 1)]⟩,
  ⟨796, 58439, 265, .l 138910061 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 127, 1), (.t 3217, 1)], .l 138910063 3 [(.t 2, 1), (.t 3, 1), (.t 37, 1), (.t 521, 1), (.t 1201, 1)]⟩,
  ⟨797, 58451, 157, .l 1142575361 6 [(.t 2, 8), (.t 5, 1), (.t 43, 1), (.t 20759, 1)], .l 1142575363 5 [(.t 2, 1), (.t 3, 3), (.l 21158803 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 31, 1), (.t 5417,
    1)], 1)]⟩,
  ⟨798, 58601, 268, .l 174847997 2 [(.t 2, 2), (.t 823, 1), (.t 53113, 1)], .l 174847999 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 31, 1), (.t 167, 1), (.t 433, 1)]⟩,
  ⟨799, 58787, 211, .l 203518967 5 [(.t 2, 1), (.t 7, 1), (.t 59, 1), (.l 246391 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 43, 1), (.t 191, 1)], 1)], .l 203518969 14 [(.t 2, 3), (.t 3, 1), (.t 17, 1),
    (.t 31, 1), (.t 16091, 1)]⟩,
  ⟨800, 58907, 280, .l 379977329 3 [(.t 2, 4), (.t 47, 1), (.t 439, 1), (.t 1151, 1)], .l 379977331 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 107, 1), (.l 118373 2 [(.t 2, 2), (.t 101, 1), (.t 293, 1)],
    1)]⟩]

/-- Rows 801 to 900. -/
def T8 : List Row := [
  ⟨801, 59009, 70, .l 2927783951 11 [(.t 2, 1), (.t 5, 2), (.t 7, 1), (.t 13, 1), (.l 643469 2 [(.t 2, 2), (.t 7, 4), (.t 67, 1)], 1)], .l 2927783953 5 [(.t 2, 4), (.t 3, 2), (.t 37, 1),
    (.l 549509 2 [(.t 2, 2), (.t 17, 1), (.t 8081, 1)], 1)]⟩,
  ⟨802, 59021, 247, .l 3952391 7 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 30403, 1)], .l 3952393 5 [(.t 2, 3), (.t 3, 1), (.l 164683 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 1307, 1)], 1)]⟩,
  ⟨803, 59051, 103, .l 2346627467 2 [(.t 2, 1), (.l 1173313733 2 [(.t 2, 2), (.t 2309, 1), (.l 127037 2 [(.t 2, 2), (.t 7, 1), (.t 13, 1), (.t 349, 1)], 1)], 1)], .l 2346627469 2 [(.t 2, 2), (.t 3,
    1), (.t 37, 1), (.t 47, 1), (.t 139, 1), (.t 809, 1)]⟩,
  ⟨804, 59207, 232, .l 28976921 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 37, 1), (.t 2797, 1)], .l 28976923 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.l 123833 3 [(.t 2, 3), (.t 23, 1), (.t 673, 1)], 1)]⟩,
  ⟨805, 59219, 142, .l 1525293167 5 [(.t 2, 1), (.t 61, 1), (.l 12502403 2 [(.t 2, 1), (.t 11, 1), (.t 739, 1), (.t 769, 1)], 1)], .l 1525293169 23 [(.t 2, 4), (.t 3, 1), (.t 7, 2),
    (.l 648509 2 [(.t 2, 2), (.t 7, 1), (.t 19, 1), (.t 23, 1), (.t 53, 1)], 1)]⟩,
  ⟨806, 59357, 307, .l 1217451971 2 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 17392171 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 29, 1), (.t 19991, 1)], 1)], .l 1217451973 6 [(.t 2, 2), (.t 3, 1), (.t 11,
    1), (.t 127, 1), (.t 72623, 1)]⟩,
  ⟨807, 59417, 85, .l 2724004949 2 [(.t 2, 2), (.t 7, 1), (.l 97285891 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 13, 1), (.t 19, 2), (.t 691, 1)], 1)], .l 2724004951 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2),
    (.t 103, 1), (.t 157, 1), (.t 1123, 1)]⟩,
  ⟨808, 59441, 232, .l 31550921 7 [(.t 2, 3), (.t 5, 1), (.t 331, 1), (.t 2383, 1)], .l 31550923 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 109, 1), (.t 1237, 1)]⟩,
  ⟨809, 59471, 289, .l 578402789 2 [(.t 2, 2), (.t 19, 1), (.l 7610563 2 [(.t 2, 1), (.t 3, 2), (.t 23, 1), (.t 31, 1), (.t 593, 1)], 1)], .l 578402791 12 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1),
    (.l 2754299 2 [(.t 2, 1), (.t 41, 1), (.t 33589, 1)], 1)]⟩,
  ⟨810, 59627, 265, .l 112317869 2 [(.t 2, 2), (.t 13, 1), (.l 2159959 3 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 18947, 1)], 1)], .l 112317871 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 29, 1),
    (.t 18443, 1)]⟩,
  ⟨811, 59669, 232, .l 34164257 3 [(.t 2, 5), (.t 7, 1), (.l 152519 11 [(.t 2, 1), (.t 76259, 1)], 1)], .l 34164259 2 [(.t 2, 1), (.t 3, 1), (.l 5694043 17 [(.t 2, 1), (.t 3, 1), (.t 89, 1),
    (.t 10663, 1)], 1)]⟩,
  ⟨812, 60089, 232, .l 39250457 3 [(.t 2, 3), (.t 7, 1), (.t 29, 1), (.t 24169, 1)], .l 39250459 2 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 59, 1), (.t 2843, 1)]⟩,
  ⟨813, 60101, 163, .l 1124395187 2 [(.t 2, 1), (.t 19, 1), (.t 139, 1), (.l 212873 3 [(.t 2, 3), (.t 11, 1), (.t 41, 1), (.t 59, 1)], 1)], .l 1124395189 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 61,
    1), (.l 219437 2 [(.t 2, 2), (.t 7, 1), (.t 17, 1), (.t 461, 1)], 1)]⟩,
  ⟨814, 60167, 142, .l 1600240151 11 [(.t 2, 1), (.t 5, 2), (.t 31, 1), (.t 593, 1), (.t 1741, 1)], .l 1600240153 5 [(.t 2, 3), (.t 3, 1), (.t 7, 1), (.t 1013, 1), (.t 9403, 1)]⟩,
  ⟨815, 60257, 223, .l 110839007 5 [(.t 2, 1), (.t 53, 1), (.l 1045651 3 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 6971, 1)], 1)], .l 110839009 11 [(.t 2, 5), (.t 3, 1), (.t 7, 1), (.t 19, 1), (.t 8681,
    1)]⟩,
  ⟨816, 60647, 160, .l 1228292369 3 [(.t 2, 4), (.t 23, 1), (.t 163, 1), (.t 20477, 1)], .l 1228292371 2 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.t 1319, 1), (.t 3449, 1)]⟩,
  ⟨817, 60659, 175, .l 902041331 2 [(.t 2, 1), (.t 5, 1), (.t 197, 1), (.l 457889 3 [(.t 2, 5), (.t 41, 1), (.t 349, 1)], 1)], .l 902041333 2 [(.t 2, 2), (.t 3, 1), (.t 6163, 1), (.t 12197, 1)]⟩,
  ⟨818, 60761, 238, .l 16949927 5 [(.t 2, 1), (.t 7, 1), (.t 181, 1), (.t 6689, 1)], .l 16949929 7 [(.t 2, 3), (.t 3, 1), (.t 67, 1), (.t 83, 1), (.t 127, 1)]⟩,
  ⟨819, 60887, 226, .l 96255947 2 [(.t 2, 1), (.t 41, 1), (.l 1173853 5 [(.t 2, 2), (.t 3, 4), (.t 3623, 1)], 1)], .l 96255949 2 [(.t 2, 2), (.t 3, 1), (.t 271, 1), (.t 29599, 1)]⟩,
  ⟨820, 60899, 802, .l 339079113827 2 [(.t 2, 1), (.t 13901, 1), (.l 12196213 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.l 145193 3 [(.t 2, 3), (.t 18149, 1)], 1)], 1)], .l 339079113829 2 [(.t 2, 2),
    (.t 3, 2), (.t 7, 1), (.t 13, 1), (.l 103504003 5 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 23, 1), (.t 109, 1), (.t 983, 1)], 1)]⟩,
  ⟨821, 60917, 133, .l 1868660117 2 [(.t 2, 2), (.t 23, 1), (.t 41, 2), (.t 43, 1), (.t 281, 1)], .l 1868660119 6 [(.t 2, 1), (.t 3, 4), (.t 13, 1), (.t 179, 1), (.t 4957, 1)]⟩,
  ⟨822, 61151, 229, .l 75864329 3 [(.t 2, 3), (.l 9483041 3 [(.t 2, 5), (.t 5, 1), (.t 7, 1), (.t 8467, 1)], 1)], .l 75864331 3 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.l 280979 2 [(.t 2, 1), (.t 37, 1),
    (.t 3797, 1)], 1)]⟩,
  ⟨823, 61331, 253, .l 7171937 3 [(.t 2, 5), (.t 79, 1), (.t 2837, 1)], .l 7171939 10 [(.t 2, 1), (.t 3, 2), (.l 398441 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 1423, 1)], 1)]⟩,
  ⟨824, 61379, 367, .l 5374356467 2 [(.t 2, 1), (.l 2687178233 3 [(.t 2, 3), (.l 335897279 7 [(.t 2, 1), (.t 3529, 1), (.t 47591, 1)], 1)], 1)], .l 5374356469 2 [(.t 2, 2), (.t 3, 1), (.t 13, 1),
    (.l 34451003 2 [(.t 2, 1), (.l 17225501 2 [(.t 2, 2), (.t 5, 3), (.t 47, 1), (.t 733, 1)], 1)], 1)]⟩,
  ⟨825, 61469, 505, .l 37463925641 3 [(.t 2, 3), (.t 5, 1), (.t 19, 1), (.t 227, 1), (.l 217157 2 [(.t 2, 2), (.t 233, 2)], 1)], .l 37463925643 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 13, 1),
    (.l 43664249 3 [(.t 2, 3), (.t 59, 1), (.t 79, 1), (.t 1171, 1)], 1)]⟩,
  ⟨826, 61559, 442, .l 17903778467 2 [(.t 2, 1), (.t 7, 2), (.t 5953, 1), (.t 30689, 1)], .l 17903778469 19 [(.t 2, 2), (.t 3, 1), (.t 953, 1), (.l 1565563 2 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 31,
    1), (.t 443, 1)], 1)]⟩,
  ⟨827, 61979, 262, .l 44422487 5 [(.t 2, 1), (.t 1213, 1), (.t 18311, 1)], .l 44422489 7 [(.t 2, 3), (.t 3, 2), (.t 11, 2), (.t 5099, 1)]⟩,
  ⟨828, 62129, 232, .l 68973257 3 [(.t 2, 3), (.t 11, 1), (.l 783787 2 [(.t 2, 1), (.t 3, 1), (.l 130631 7 [(.t 2, 1), (.t 5, 1), (.t 13063, 1)], 1)], 1)], .l 68973259 2 [(.t 2, 1), (.t 3, 1),
    (.l 11495543 5 [(.t 2, 1), (.t 29, 1), (.t 47, 1), (.t 4217, 1)], 1)]⟩,
  ⟨829, 62141, 238, .l 30217247 5 [(.t 2, 1), (.t 29, 1), (.t 41, 1), (.t 97, 1), (.t 131, 1)], .l 30217249 7 [(.t 2, 5), (.t 3, 2), (.t 239, 1), (.t 439, 1)]⟩,
  ⟨830, 62189, 52, .l 3538465277 2 [(.t 2, 2), (.t 29, 1), (.t 113, 1), (.l 269947 3 [(.t 2, 1), (.t 3, 3), (.t 4999, 1)], 1)], .l 3538465279 3 [(.t 2, 1), (.t 3, 1), (.l 589744213 2 [(.t 2, 2),
    (.t 3, 1), (.t 17, 1), (.t 1019, 1), (.t 2837, 1)], 1)]⟩,
  ⟨831, 62297, 235, .l 50013419 2 [(.t 2, 1), (.t 7, 2), (.t 13, 1), (.t 37, 1), (.t 1061, 1)], .l 50013421 10 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.l 833557 2 [(.t 2, 2), (.t 3, 1), (.t 69463, 1)], 1)]⟩,
  ⟨832, 62927, 256, .l 6807137 3 [(.t 2, 5), (.t 7, 1), (.t 30389, 1)], .l 6807139 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 197, 1), (.t 443, 1)]⟩,
  ⟨833, 62969, 190, .l 721943351 19 [(.t 2, 1), (.t 5, 2), (.t 773, 1), (.t 18679, 1)], .l 721943353 14 [(.t 2, 3), (.t 3, 2), (.t 13, 1), (.t 17, 1), (.t 59, 1), (.t 769, 1)]⟩,
  ⟨834, 62981, 250, .l 231611 6 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.t 23, 1), (.t 53, 1)], .l 231613 5 [(.t 2, 2), (.t 3, 1), (.t 19301, 1)]⟩,
  ⟨835, 62987, 253, .l 1044737 5 [(.t 2, 8), (.t 7, 1), (.t 11, 1), (.t 53, 1)], .l 1044739 2 [(.t 2, 1), (.t 3, 4), (.t 6449, 1)]⟩,
  ⟨836, 63029, 157, .l 1473024557 2 [(.t 2, 2), (.t 47, 1), (.t 601, 1), (.t 13037, 1)], .l 1473024559 13 [(.t 2, 1), (.t 3, 1), (.t 23, 1), (.l 10674091 2 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 7, 1),
    (.t 16943, 1)], 1)]⟩,
  ⟨837, 63197, 211, .l 348793187 5 [(.t 2, 1), (.t 7, 1), (.t 881, 1), (.t 28279, 1)], .l 348793189 2 [(.t 2, 2), (.t 3, 1), (.t 2437, 1), (.t 11927, 1)]⟩,
  ⟨838, 63311, 280, .l 227678201 21 [(.t 2, 3), (.t 5, 2), (.l 1138391 7 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 79, 1), (.t 131, 1)], 1)], .l 227678203 2 [(.t 2, 1), (.t 3, 4), (.l 1405421 2 [(.t 2,
    2), (.t 5, 1), (.t 70271, 1)], 1)]⟩,
  ⟨839, 63389, 265, .l 46731161 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 47, 1), (.t 53, 1), (.t 67, 1)], .l 46731163 2 [(.t 2, 1), (.t 3, 1), (.l 7788527 5 [(.t 2, 1), (.t 293, 1), (.t 13291, 1)], 1)]⟩,
  ⟨840, 63419, 7, .l 4015756907 5 [(.t 2, 1), (.t 7, 1), (.l 286839779 2 [(.t 2, 1), (.t 47, 1), (.l 3051487 5 [(.t 2, 1), (.t 3, 3), (.t 56509, 1)], 1)], 1)], .l 4015756909 6 [(.t 2, 2), (.t 3, 2),
    (.l 111548803 2 [(.t 2, 1), (.t 3, 1), (.l 18591467 2 [(.t 2, 1), (.t 379, 1), (.t 24527, 1)], 1)], 1)]⟩,
  ⟨841, 63587, 256, .l 3798857 3 [(.t 2, 3), (.l 474857 3 [(.t 2, 3), (.t 59357, 1)], 1)], .l 3798859 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 151, 1), (.t 599, 1)]⟩,
  ⟨842, 63599, 265, .l 43904141 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 53, 1), (.t 61, 1), (.t 97, 1)], .l 43904143 3 [(.t 2, 1), (.t 3, 2), (.t 59, 1), (.t 41341, 1)]⟩,
  ⟨843, 63647, 583, .l 76309643147 2 [(.t 2, 1), (.t 11, 1), (.t 17, 1), (.t 2719, 1), (.t 75041, 1)], .l 76309643149 10 [(.t 2, 2), (.t 3, 1), (.l 6359136929 3 [(.t 2, 5), (.t 193, 1),
    (.l 1029653 2 [(.t 2, 2), (.t 13, 1), (.t 19801, 1)], 1)], 1)]⟩,
  ⟨844, 63689, 262, .l 24552287 5 [(.t 2, 1), (.t 11, 1), (.t 191, 1), (.t 5843, 1)], .l 24552289 7 [(.t 2, 5), (.t 3, 3), (.t 157, 1), (.t 181, 1)]⟩,
  ⟨845, 63839, 250, .l 1793171 2 [(.t 2, 1), (.t 5, 1), (.l 179317 13 [(.t 2, 2), (.t 3, 2), (.t 17, 1), (.t 293, 1)], 1)], .l 1793173 2 [(.t 2, 2), (.t 3, 1), (.t 23, 1), (.t 73, 1), (.t 89, 1)]⟩,
  ⟨846, 64151, 307, .l 905889911 11 [(.t 2, 1), (.t 5, 1), (.t 8663, 1), (.t 10457, 1)], .l 905889913 5 [(.t 2, 3), (.t 3, 1), (.t 1187, 1), (.t 31799, 1)]⟩,
  ⟨847, 64187, 232, .l 107392001 3 [(.t 2, 10), (.t 5, 3), (.t 839, 1)], .l 107392003 2 [(.t 2, 1), (.t 3, 1), (.l 17898667 2 [(.t 2, 1), (.t 3, 1), (.l 2983111 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1),
    (.t 13, 1), (.t 7649, 1)], 1)], 1)]⟩,
  ⟨848, 64301, 298, .l 600397307 2 [(.t 2, 1), (.l 300198653 2 [(.t 2, 2), (.t 13, 1), (.t 43, 1), (.l 134257 5 [(.t 2, 4), (.t 3, 1), (.t 2797, 1)], 1)], 1)], .l 600397309 2 [(.t 2, 2), (.t 3, 2),
    (.t 7, 1), (.l 2382529 11 [(.t 2, 6), (.t 3, 1), (.t 12409, 1)], 1)]⟩,
  ⟨849, 64451, 280, .l 194574881 3 [(.t 2, 5), (.t 5, 1), (.t 193, 1), (.t 6301, 1)], .l 194574883 2 [(.t 2, 1), (.t 3, 1), (.t 1657, 1), (.t 19571, 1)]⟩,
  ⟨850, 64577, 256, .l 919937 3 [(.t 2, 7), (.t 7187, 1)], .l 919939 2 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 29, 1), (.t 311, 1)]⟩,
  ⟨851, 64661, 292, .l 424483901 10 [(.t 2, 2), (.t 5, 2), (.t 311, 1), (.t 13649, 1)], .l 424483903 5 [(.t 2, 1), (.t 3, 4), (.t 19, 1), (.l 137909 2 [(.t 2, 2), (.t 23, 1), (.t 1499, 1)], 1)]⟩,
  ⟨852, 64781, 226, .l 187827251 2 [(.t 2, 1), (.t 5, 3), (.t 13, 1), (.t 57793, 1)], .l 187827253 2 [(.t 2, 2), (.t 3, 1), (.l 15652271 13 [(.t 2, 1), (.t 5, 1), (.t 79, 1), (.t 19813, 1)], 1)]⟩,
  ⟨853, 64877, 253, .l 753677 2 [(.t 2, 2), (.t 7, 1), (.t 11, 1), (.t 2447, 1)], .l 753679 3 [(.t 2, 1), (.t 3, 3), (.t 17, 1), (.t 821, 1)]⟩,
  ⟨854, 64919, 265, .l 28153901 2 [(.t 2, 2), (.t 5, 2), (.l 281539 2 [(.t 2, 1), (.t 3, 2), (.t 15641, 1)], 1)], .l 28153903 5 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 227, 1), (.t 2953, 1)]⟩,
  ⟨855, 65027, 280, .l 178837409 3 [(.t 2, 5), (.t 41, 1), (.l 136309 2 [(.t 2, 2), (.t 3, 1), (.t 37, 1), (.t 307, 1)], 1)], .l 178837411 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 227, 1), (.t 26261,
    1)]⟩,
  ⟨856, 65099, 217, .l 324360317 2 [(.t 2, 2), (.t 7, 1), (.t 31, 1), (.t 73, 1), (.t 5119, 1)], .l 324360319 6 [(.t 2, 1), (.t 3, 1), (.t 53, 1), (.l 1020001 7 [(.t 2, 5), (.t 3, 1), (.t 5, 4),
    (.t 17, 1)], 1)]⟩,
  ⟨857, 65171, 241, .l 50268341 2 [(.t 2, 2), (.t 5, 1), (.t 23, 1), (.l 109279 11 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 467, 1)], 1)], .l 50268343 11 [(.t 2, 1), (.t 3, 1), (.l 8378057 3 [(.t 2, 3),
    (.t 167, 1), (.t 6271, 1)], 1)]⟩,
  ⟨858, 65267, 292, .l 399880301 2 [(.t 2, 2), (.t 5, 2), (.t 23, 1), (.l 173861 2 [(.t 2, 2), (.t 5, 1), (.t 8693, 1)], 1)], .l 399880303 5 [(.t 2, 1), (.t 3, 1), (.l 66646717 2 [(.t 2, 2), (.t 3,
    1), (.l 5553893 2 [(.t 2, 2), (.l 1388473 10 [(.t 2, 3), (.t 3, 1), (.t 57853, 1)], 1)], 1)], 1)]⟩,
  ⟨859, 65447, 247, .l 19696091 2 [(.t 2, 1), (.t 5, 1), (.l 1969609 14 [(.t 2, 3), (.t 3, 1), (.l 82067 2 [(.t 2, 1), (.t 37, 1), (.t 1109, 1)], 1)], 1)], .l 19696093 5 [(.t 2, 2), (.t 3, 1), (.t 13,
    1), (.l 126257 3 [(.t 2, 4), (.t 13, 1), (.t 607, 1)], 1)]⟩,
  ⟨860, 65519, 277, .l 125664377 3 [(.t 2, 3), (.l 15708047 5 [(.t 2, 1), (.l 7854023 5 [(.t 2, 1), (.t 11, 1), (.t 79, 1), (.t 4519, 1)], 1)], 1)], .l 125664379 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1),
    (.t 53, 1), (.t 56453, 1)]⟩,
  ⟨861, 65537, 286, .l 264355367 5 [(.t 2, 1), (.t 11, 1), (.l 12016153 10 [(.t 2, 3), (.t 3, 2), (.t 157, 1), (.t 1063, 1)], 1)], .l 264355369 7 [(.t 2, 3), (.t 3, 1), (.l 11014807 3 [(.t 2, 1),
    (.t 3, 1), (.t 11, 1), (.t 157, 1), (.t 1063, 1)], 1)]⟩,
  ⟨862, 65579, 37, .l 4122924137 3 [(.t 2, 3), (.l 515365517 3 [(.t 2, 2), (.t 109, 1), (.l 1182031 11 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 31, 2), (.t 41, 1)], 1)], 1)], .l 4122924139 10 [(.t 2,
    1), (.t 3, 5), (.l 8483383 3 [(.t 2, 1), (.t 3, 2), (.l 471299 2 [(.t 2, 1), (.t 71, 1), (.t 3319, 1)], 1)], 1)]⟩,
  ⟨863, 65699, 445, .l 17510170721 3 [(.t 2, 5), (.t 5, 1), (.t 7, 1), (.t 127, 1), (.t 257, 1), (.t 479, 1)], .l 17510170723 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 2389, 1), (.l 111053 2 [(.t 2,
    2), (.t 27763, 1)], 1)]⟩,
  ⟨864, 65717, 262, .l 8567591 7 [(.t 2, 1), (.t 5, 1), (.l 856759 6 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 20399, 1)], 1)], .l 8567593 5 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 17, 1), (.t 23, 1),
    (.t 83, 1)]⟩,
  ⟨865, 65729, 175, .l 1232290991 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 43, 1), (.t 113, 1), (.t 3623, 1)], .l 1232290993 5 [(.t 2, 4), (.t 3, 1), (.t 59, 1), (.l 435131 2 [(.t 2, 1), (.t 5, 1),
    (.t 53, 1), (.t 821, 1)], 1)]⟩,
  ⟨866, 65837, 262, .l 7879511 17 [(.t 2, 1), (.t 5, 1), (.t 53, 1), (.t 14867, 1)], .l 7879513 5 [(.t 2, 3), (.t 3, 1), (.t 569, 1), (.t 577, 1)]⟩,
  ⟨867, 65927, 253, .l 3678977 3 [(.t 2, 8), (.t 7, 1), (.t 2053, 1)], .l 3678979 2 [(.t 2, 1), (.t 3, 1), (.l 613163 2 [(.t 2, 1), (.t 11, 1), (.t 47, 1), (.t 593, 1)], 1)]⟩,
  ⟨868, 65981, 289, .l 307651889 3 [(.t 2, 4), (.t 3041, 1), (.t 6323, 1)], .l 307651891 7 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 2), (.t 13, 1), (.t 17, 1), (.t 947, 1)]⟩,
  ⟨869, 66107, 265, .l 16958189 2 [(.t 2, 2), (.t 13, 1), (.l 326119 3 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 37, 1), (.t 113, 1)], 1)], .l 16958191 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1),
    (.l 565273 5 [(.t 2, 3), (.t 3, 3), (.t 2617, 1)], 1)]⟩,
  ⟨870, 66359, 355, .l 3560031911 7 [(.t 2, 1), (.t 5, 1), (.l 356003191 6 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 19, 1), (.l 208189 2 [(.t 2, 2), (.t 3, 2), (.t 5783, 1)], 1)], 1)],
    .l 3560031913 5 [(.t 2, 3), (.t 3, 1), (.l 148334663 5 [(.t 2, 1), (.t 7, 2), (.l 1513619 2 [(.t 2, 1), (.t 163, 1), (.t 4643, 1)], 1)], 1)]⟩,
  ⟨871, 66569, 310, .l 872080271 23 [(.t 2, 1), (.t 5, 1), (.l 87208027 2 [(.t 2, 1), (.t 3, 1), (.t 1733, 1), (.t 8387, 1)], 1)], .l 872080273 5 [(.t 2, 4), (.t 3, 2), (.t 7, 1), (.l 865159 6 [(.t 2,
    1), (.t 3, 1), (.t 7, 1), (.t 20599, 1)], 1)]⟩,
  ⟨872, 66749, 307, .l 756250307 5 [(.t 2, 1), (.t 7, 1), (.t 61, 1), (.t 67, 1), (.t 13217, 1)], .l 756250309 17 [(.t 2, 2), (.t 3, 2), (.t 11, 1), (.t 103, 1), (.t 18541, 1)]⟩,
  ⟨873, 66851, 274, .l 67650899 2 [(.t 2, 1), (.t 7, 1), (.l 4832207 5 [(.t 2, 1), (.l 2416103 5 [(.t 2, 1), (.t 13, 1), (.l 92927 5 [(.t 2, 1), (.t 97, 1), (.t 479, 1)], 1)], 1)], 1)],
    .l 67650901 6 [(.t 2, 2), (.t 3, 1), (.t 5, 2), (.l 225503 5 [(.t 2, 1), (.t 137, 1), (.t 823, 1)], 1)]⟩,
  ⟨874, 66947, 811, .l 349013919887 5 [(.t 2, 1), (.t 157, 1), (.t 3677, 1), (.l 302287 3 [(.t 2, 1), (.t 3, 1), (.t 83, 1), (.t 607, 1)], 1)], .l 349013919889 7 [(.t 2, 4), (.t 3, 2), (.t 23, 1),
    (.t 1091, 1), (.l 96589 6 [(.t 2, 2), (.t 3, 2), (.t 2683, 1)], 1)]⟩,
  ⟨875, 67139, 310, .l 838739831 13 [(.t 2, 1), (.t 5, 1), (.t 107, 1), (.l 783869 2 [(.t 2, 2), (.l 195967 5 [(.t 2, 1), (.t 3, 3), (.t 19, 1), (.t 191, 1)], 1)], 1)], .l 838739833 5 [(.t 2, 3),
    (.t 3, 1), (.t 7, 1), (.l 4992499 2 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 39623, 1)], 1)]⟩,
  ⟨876, 67187, 265, .l 9229709 2 [(.t 2, 2), (.t 17, 1), (.l 135731 6 [(.t 2, 1), (.t 5, 1), (.t 7, 2), (.t 277, 1)], 1)], .l 9229711 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 43951, 1)]⟩,
  ⟨877, 67211, 316, .l 1065696341 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 73, 1), (.t 42937, 1)], .l 1065696343 3 [(.t 2, 1), (.t 3, 1), (.t 191, 1), (.t 199, 1), (.t 4673, 1)]⟩,
  ⟨878, 67217, 31, .l 4389857567 5 [(.t 2, 1), (.t 33751, 1), (.t 65033, 1)], .l 4389857569 7 [(.t 2, 5), (.t 3, 2), (.t 193, 1), (.t 78977, 1)]⟩,
  ⟨879, 67271, 262, .l 1885391 7 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 14503, 1)], .l 1885393 5 [(.t 2, 4), (.t 3, 2), (.t 13093, 1)]⟩,
  ⟨880, 67409, 265, .l 7930121 3 [(.t 2, 3), (.t 5, 1), (.t 11, 1), (.t 67, 1), (.t 269, 1)], .l 7930123 2 [(.t 2, 1), (.t 3, 1), (.t 47, 1), (.t 61, 1), (.t 461, 1)]⟩,
  ⟨881, 67427, 238, .l 116273327 7 [(.t 2, 1), (.t 13, 1), (.t 23, 1), (.t 127, 1), (.t 1531, 1)], .l 116273329 22 [(.t 2, 4), (.t 3, 1), (.t 1213, 1), (.t 1997, 1)]⟩,
  ⟨882, 67577, 235, .l 152572139 2 [(.t 2, 1), (.t 8053, 1), (.t 9473, 1)], .l 152572141 17 [(.t 2, 2), (.t 3, 3), (.t 5, 1), (.t 7, 1), (.t 181, 1), (.t 223, 1)]⟩,
  ⟨883, 67757, 235, .l 157051259 6 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.l 862919 13 [(.t 2, 1), (.t 7, 1), (.t 61637, 1)], 1)], .l 157051261 6 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 491, 1), (.t 1777,
    1)]⟩,
  ⟨884, 67931, 265, .l 5262701 2 [(.t 2, 2), (.t 5, 2), (.t 52627, 1)], .l 5262703 3 [(.t 2, 1), (.t 3, 1), (.l 877117 2 [(.t 2, 2), (.t 3, 1), (.t 19, 1), (.t 3847, 1)], 1)]⟩,
  ⟨885, 68111, 244, .l 73530869 2 [(.t 2, 2), (.t 1531, 1), (.t 12007, 1)], .l 73530871 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 2), (.t 50021, 1)]⟩,
  ⟨886, 68207, 406, .l 9337164047 5 [(.t 2, 1), (.t 7, 1), (.t 29, 1), (.l 22997941 18 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 17, 1), (.t 3221, 1)], 1)], .l 9337164049 7 [(.t 2, 4), (.t 3,
    2), (.t 17, 1), (.t 239, 1), (.t 15959, 1)]⟩,
  ⟨887, 68279, 700, .l 177848602541 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 47, 1), (.t 227, 1), (.l 119069 3 [(.t 2, 2), (.t 17, 2), (.t 103, 1)], 1)], .l 177848602543 3 [(.t 2, 1), (.t 3, 2),
    (.t 13, 1), (.l 760036763 2 [(.t 2, 1), (.t 41, 1), (.l 9268741 6 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 13, 1), (.t 17, 1), (.t 233, 1)], 1)], 1)]⟩,
  ⟨888, 68447, 241, .l 107454197 2 [(.t 2, 2), (.t 19, 1), (.t 947, 1), (.t 1493, 1)], .l 107454199 13 [(.t 2, 1), (.t 3, 1), (.t 67, 1), (.l 267299 2 [(.t 2, 1), (.l 133649 3 [(.t 2, 4), (.t 8353,
    1)], 1)], 1)]⟩,
  ⟨889, 68489, 505, .l 34795679801 3 [(.t 2, 3), (.t 5, 2), (.t 7, 1), (.t 229, 1), (.l 108533 2 [(.t 2, 2), (.t 43, 1), (.t 631, 1)], 1)], .l 34795679803 2 [(.t 2, 1), (.t 3, 1), (.t 13, 1), (.t 103,
    1), (.t 281, 1), (.t 15413, 1)]⟩,
  ⟨890, 68711, 265, .l 2292461 2 [(.t 2, 2), (.t 5, 1), (.t 83, 1), (.t 1381, 1)], .l 2292463 3 [(.t 2, 1), (.t 3, 5), (.t 53, 1), (.t 89, 1)]⟩,
  ⟨891, 68819, 175, .l 1458781811 2 [(.t 2, 1), (.t 5, 1), (.t 19, 1), (.l 7677799 3 [(.t 2, 1), (.t 3, 1), (.t 67, 1), (.t 71, 1), (.t 269, 1)], 1)], .l 1458781813 5 [(.t 2, 2), (.t 3, 4),
    (.l 4502413 5 [(.t 2, 2), (.t 3, 3), (.t 47, 1), (.t 887, 1)], 1)]⟩,
  ⟨892, 68879, 817, .l 358333932917 2 [(.t 2, 2), (.l 89583483229 2 [(.t 2, 2), (.t 3, 1), (.t 2861, 1), (.l 2609329 11 [(.t 2, 4), (.t 3, 1), (.t 54361, 1)], 1)], 1)], .l 358333932919 3 [(.t 2, 1),
    (.t 3, 1), (.t 13, 1), (.t 433, 1), (.t 1103, 1), (.t 9619, 1)]⟩,
  ⟨893, 68897, 265, .l 1763849 3 [(.t 2, 3), (.t 97, 1), (.t 2273, 1)], .l 1763851 2 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 11, 1), (.t 1069, 1)]⟩,
  ⟨894, 69029, 595, .l 81222720611 2 [(.t 2, 1), (.t 5, 1), (.t 61, 1), (.l 133152001 13 [(.t 2, 8), (.t 3, 1), (.t 5, 3), (.t 19, 1), (.t 73, 1)], 1)], .l 81222720613 5 [(.t 2, 2), (.t 3, 1), (.t 11,
    1), (.t 151, 1), (.l 4074991 6 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 41, 1), (.t 3313, 1)], 1)]⟩,
  ⟨895, 69149, 310, .l 726356711 11 [(.t 2, 1), (.t 5, 1), (.l 72635671 3 [(.t 2, 1), (.t 3, 3), (.t 5, 1), (.t 19, 1), (.t 14159, 1)], 1)], .l 726356713 5 [(.t 2, 3), (.t 3, 1),
    (.l 30264863 5 [(.t 2, 1), (.t 17, 1), (.t 43, 1), (.t 127, 1), (.t 163, 1)], 1)]⟩,
  ⟨896, 69191, 262, .l 299471 7 [(.t 2, 1), (.t 5, 1), (.t 29947, 1)], .l 299473 5 [(.t 2, 4), (.t 3, 1), (.t 17, 1), (.t 367, 1)]⟩,
  ⟨897, 69257, 271, .l 17506127 5 [(.t 2, 1), (.t 11, 1), (.t 59, 1), (.t 13487, 1)], .l 17506129 29 [(.t 2, 4), (.t 3, 1), (.t 23, 1), (.t 101, 1), (.t 157, 1)]⟩,
  ⟨898, 69401, 271, .l 16321871 11 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.t 67, 1), (.t 1433, 1)], .l 16321873 5 [(.t 2, 4), (.t 3, 1), (.t 7, 1), (.t 31, 1), (.t 1567, 1)]⟩,
  ⟨899, 69491, 271, .l 15602771 2 [(.t 2, 1), (.t 5, 1), (.t 17, 1), (.l 91781 2 [(.t 2, 2), (.t 5, 1), (.t 13, 1), (.t 353, 1)], 1)], .l 15602773 2 [(.t 2, 2), (.t 3, 1), (.t 947, 1), (.t 1373, 1)]⟩,
  ⟨900, 69497, 265, .l 530249 3 [(.t 2, 3), (.t 79, 1), (.t 839, 1)], .l 530251 7 [(.t 2, 1), (.t 3, 1), (.t 5, 3), (.t 7, 1), (.t 101, 1)]⟩]

/-- Rows 901 to 1000. -/
def T9 : List Row := [
  ⟨901, 69737, 241, .l 135862577 3 [(.t 2, 4), (.l 8491411 3 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.l 94349 2 [(.t 2, 2), (.t 103, 1), (.t 229, 1)], 1)], 1)], .l 135862579 10 [(.t 2, 1), (.t 3, 2),
    (.t 19, 1), (.l 397259 2 [(.t 2, 1), (.t 307, 1), (.t 647, 1)], 1)]⟩,
  ⟨902, 69761, 205, .l 769285901 2 [(.t 2, 2), (.t 5, 2), (.t 29, 1), (.l 265271 13 [(.t 2, 1), (.t 5, 1), (.t 41, 1), (.t 647, 1)], 1)], .l 769285903 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 11, 1),
    (.l 1665121 11 [(.t 2, 5), (.t 3, 1), (.t 5, 1), (.t 3469, 1)], 1)]⟩,
  ⟨903, 69827, 340, .l 2095167869 2 [(.t 2, 2), (.t 89, 3), (.t 743, 1)], .l 2095167871 6 [(.t 2, 1), (.t 3, 7), (.t 5, 1), (.l 95801 3 [(.t 2, 3), (.t 5, 2), (.t 479, 1)], 1)]⟩,
  ⟨904, 69857, 286, .l 142540007 5 [(.t 2, 1), (.t 7, 1), (.t 137, 1), (.t 74317, 1)], .l 142540009 7 [(.t 2, 3), (.t 3, 1), (.t 13, 2), (.t 113, 1), (.t 311, 1)]⟩,
  ⟨905, 69929, 100, .l 3591485141 3 [(.t 2, 2), (.t 5, 1), (.t 97, 1), (.t 137, 1), (.t 13513, 1)], .l 3591485143 3 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 37, 1), (.l 2311123 2 [(.t 2, 1), (.t 3, 1),
    (.t 11, 1), (.t 19, 2), (.t 97, 1)], 1)]⟩,
  ⟨906, 70001, 262, .l 1841711 7 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 31, 1), (.t 457, 1)], .l 1841713 7 [(.t 2, 4), (.t 3, 1), (.t 17, 1), (.t 37, 1), (.t 61, 1)]⟩,
  ⟨907, 70121, 253, .l 37356797 2 [(.t 2, 2), (.t 127, 1), (.t 151, 1), (.t 487, 1)], .l 37356799 3 [(.t 2, 1), (.t 3, 1), (.t 31, 1), (.l 200843 2 [(.t 2, 1), (.t 137, 1), (.t 733, 1)], 1)]⟩,
  ⟨908, 70139, 487, .l 27899021387 2 [(.t 2, 1), (.t 347, 1), (.t 1571, 1), (.t 25589, 1)], .l 27899021389 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 857, 1), (.l 387551 13 [(.t 2, 1), (.t 5, 2), (.t 23,
    1), (.t 337, 1)], 1)]⟩,
  ⟨909, 70181, 259, .l 9610259 2 [(.t 2, 1), (.t 7, 1), (.t 257, 1), (.t 2671, 1)], .l 9610261 2 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 14561, 1)]⟩,
  ⟨910, 70199, 175, .l 1566101651 2 [(.t 2, 1), (.t 5, 2), (.l 31322033 3 [(.t 2, 4), (.t 7, 1), (.t 19, 1), (.t 41, 1), (.t 359, 1)], 1)], .l 1566101653 5 [(.t 2, 2), (.t 3, 1),
    (.l 130508471 7 [(.t 2, 1), (.t 5, 1), (.l 13050847 3 [(.t 2, 1), (.t 3, 2), (.t 499, 1), (.t 1453, 1)], 1)], 1)]⟩,
  ⟨911, 70379, 55, .l 4536561371 2 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.l 41241467 2 [(.t 2, 1), (.t 7, 1), (.t 47, 1), (.t 233, 1), (.t 269, 1)], 1)], .l 4536561373 2 [(.t 2, 2), (.t 3, 1), (.t 7,
    1), (.t 19, 2), (.l 149603 2 [(.t 2, 1), (.t 131, 1), (.t 571, 1)], 1)]⟩,
  ⟨912, 70457, 235, .l 232014059 2 [(.t 2, 1), (.t 673, 1), (.l 172373 2 [(.t 2, 2), (.t 43093, 1)], 1)], .l 232014061 7 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.l 1288967 5 [(.t 2, 1), (.t 7, 1), (.t 23,
    1), (.t 4003, 1)], 1)]⟩,
  ⟨913, 70487, 235, .l 232928879 7 [(.t 2, 1), (.t 7, 1), (.t 13, 1), (.t 863, 1), (.t 1483, 1)], .l 232928881 7 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.l 970537 5 [(.t 2, 3), (.t 3, 1), (.t 7, 1),
    (.t 53, 1), (.t 109, 1)], 1)]⟩,
  ⟨914, 70571, 265, .l 119981 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 857, 1)], .l 119983 6 [(.t 2, 1), (.t 3, 1), (.t 19997, 1)]⟩,
  ⟨915, 70619, 352, .l 2839291577 3 [(.t 2, 3), (.t 11, 1), (.t 1993, 1), (.t 16189, 1)], .l 2839291579 13 [(.t 2, 1), (.t 3, 2), (.l 157738421 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1),
    (.l 1126703 5 [(.t 2, 1), (.l 563351 17 [(.t 2, 1), (.t 5, 2), (.t 19, 1), (.t 593, 1)], 1)], 1)], 1)]⟩,
  ⟨916, 70841, 265, .l 379721 3 [(.t 2, 3), (.t 5, 1), (.t 11, 1), (.t 863, 1)], .l 379723 2 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 9041, 1)]⟩,
  ⟨917, 70877, 292, .l 206986061 3 [(.t 2, 2), (.t 5, 1), (.l 10349303 5 [(.t 2, 1), (.t 41, 1), (.l 126211 2 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 601, 1)], 1)], 1)],
    .l 206986063 5 [(.t 2, 1), (.t 3, 1), (.t 23, 2), (.t 65213, 1)]⟩,
  ⟨918, 70919, 187, .l 1292402687 5 [(.t 2, 1), (.t 19, 1), (.l 34010597 2 [(.t 2, 2), (.t 31, 1), (.t 157, 1), (.t 1747, 1)], 1)], .l 1292402689 11 [(.t 2, 15), (.t 3, 1), (.t 13147, 1)]⟩,
  ⟨919, 70949, 67, .l 4416931667 2 [(.t 2, 1), (.t 7, 1), (.t 97, 1), (.l 3252527 5 [(.t 2, 1), (.l 1626263 7 [(.t 2, 1), (.t 11, 1), (.t 29, 1), (.t 2549, 1)], 1)], 1)], .l 4416931669 7 [(.t 2, 2),
    (.t 3, 1), (.l 368077639 13 [(.t 2, 1), (.t 3, 1), (.l 61346273 3 [(.t 2, 5), (.t 13, 1), (.t 31, 1), (.t 67, 1), (.t 71, 1)], 1)], 1)]⟩,
  ⟨920, 70979, 142, .l 2582164367 5 [(.t 2, 1), (.l 1291082183 5 [(.t 2, 1), (.t 13, 1), (.l 49657007 5 [(.t 2, 1), (.t 7, 1), (.l 3546929 3 [(.t 2, 4), (.t 7, 1), (.t 11, 1), (.t 2879, 1)], 1)], 1)],
    1)], .l 2582164369 39 [(.t 2, 4), (.t 3, 2), (.t 7, 3), (.t 23, 1), (.t 2273, 1)]⟩,
  ⟨921, 70997, 391, .l 6704989847 5 [(.t 2, 1), (.l 3352494923 2 [(.t 2, 1), (.t 7, 1), (.l 239463923 2 [(.t 2, 1), (.t 3023, 1), (.t 39607, 1)], 1)], 1)], .l 6704989849 7 [(.t 2, 3), (.t 3, 2),
    (.t 73, 1), (.l 1275683 2 [(.t 2, 1), (.l 637841 21 [(.t 2, 4), (.t 5, 1), (.t 7, 1), (.t 17, 1), (.t 67, 1)], 1)], 1)]⟩,
  ⟨922, 71261, 262, .l 6848951 7 [(.t 2, 1), (.t 5, 2), (.l 136979 2 [(.t 2, 1), (.t 68489, 1)], 1)], .l 6848953 5 [(.t 2, 3), (.t 3, 1), (.t 11, 1), (.t 25943, 1)]⟩,
  ⟨923, 71327, 265, .l 1214669 2 [(.t 2, 2), (.t 7, 1), (.t 13, 1), (.t 47, 1), (.t 71, 1)], .l 1214671 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 19, 1), (.t 2131, 1)]⟩,
  ⟨924, 71339, 445, .l 16049343041 3 [(.t 2, 6), (.t 5, 1), (.t 151, 1), (.l 332147 2 [(.t 2, 1), (.t 17, 1), (.t 9769, 1)], 1)], .l 16049343043 2 [(.t 2, 1), (.t 3, 2), (.l 891630169 29 [(.t 2, 3),
    (.t 3, 1), (.t 11, 1), (.t 13, 1), (.t 61, 1), (.t 4259, 1)], 1)]⟩,
  ⟨925, 71387, 265, .l 1350509 2 [(.t 2, 2), (.l 337627 2 [(.t 2, 1), (.t 3, 2), (.t 18757, 1)], 1)], .l 1350511 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 7, 1), (.t 59, 1), (.t 109, 1)]⟩,
  ⟨926, 71411, 256, .l 34515881 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 131, 1), (.t 941, 1)], .l 34515883 2 [(.t 2, 1), (.t 3, 4), (.t 17, 1), (.t 83, 1), (.t 151, 1)]⟩,
  ⟨927, 71471, 280, .l 48011321 3 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.l 171469 2 [(.t 2, 2), (.t 3, 2), (.t 11, 1), (.t 433, 1)], 1)], .l 48011323 2 [(.t 2, 1), (.t 3, 1), (.t 53, 1),
    (.l 150979 2 [(.t 2, 1), (.t 3, 1), (.t 25163, 1)], 1)]⟩,
  ⟨928, 71549, 292, .l 188101517 2 [(.t 2, 2), (.t 173, 1), (.t 229, 1), (.t 1187, 1)], .l 188101519 6 [(.t 2, 1), (.t 3, 1), (.t 11, 2), (.t 109, 1), (.t 2377, 1)]⟩,
  ⟨929, 71711, 283, .l 70191167 5 [(.t 2, 1), (.t 643, 1), (.t 54581, 1)], .l 70191169 7 [(.t 2, 6), (.t 3, 1), (.t 19, 1), (.t 71, 1), (.t 271, 1)]⟩,
  ⟨930, 71807, 262, .l 10004831 13 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 19, 1), (.t 4787, 1)], .l 10004833 5 [(.t 2, 5), (.t 3, 2), (.t 34739, 1)]⟩,
  ⟨931, 71879, 70, .l 4486186511 17 [(.t 2, 1), (.t 5, 1), (.t 13, 1), (.t 89, 1), (.l 387743 5 [(.t 2, 1), (.l 193871 13 [(.t 2, 1), (.t 5, 1), (.t 19387, 1)], 1)], 1)], .l 4486186513 11 [(.t 2, 4),
    (.t 3, 3), (.l 10384691 6 [(.t 2, 1), (.t 5, 1), (.t 31, 1), (.t 139, 1), (.t 241, 1)], 1)]⟩,
  ⟨932, 72089, 280, .l 39829001 3 [(.t 2, 3), (.t 5, 3), (.t 39829, 1)], .l 39829003 5 [(.t 2, 1), (.t 3, 1), (.l 6638167 3 [(.t 2, 1), (.t 3, 3), (.l 122929 19 [(.t 2, 4), (.t 3, 1), (.t 13, 1),
    (.t 197, 1)], 1)], 1)]⟩,
  ⟨933, 72101, 199, .l 1056250199 7 [(.t 2, 1), (.t 83, 1), (.l 6362953 5 [(.t 2, 3), (.t 3, 1), (.l 265123 2 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 13, 1), (.t 103, 1)], 1)], 1)],
    .l 1056250201 11 [(.t 2, 3), (.t 3, 1), (.t 5, 2), (.t 41, 1), (.t 42937, 1)]⟩,
  ⟨934, 72167, 256, .l 43970417 3 [(.t 2, 4), (.t 7, 1), (.l 392593 5 [(.t 2, 4), (.t 3, 1), (.t 8179, 1)], 1)], .l 43970419 2 [(.t 2, 1), (.t 3, 3), (.t 193, 1), (.t 4219, 1)]⟩,
  ⟨935, 72221, 190, .l 1304726831 7 [(.t 2, 1), (.t 5, 1), (.t 11, 1), (.t 353, 1), (.t 33601, 1)], .l 1304726833 5 [(.t 2, 4), (.t 3, 3), (.l 3020201 3 [(.t 2, 3), (.t 5, 2), (.t 15101, 1)], 1)]⟩,
  ⟨936, 72227, 262, .l 12838151 7 [(.t 2, 1), (.t 5, 2), (.t 13, 1), (.t 19751, 1)], .l 12838153 7 [(.t 2, 3), (.t 3, 1), (.l 534923 2 [(.t 2, 1), (.t 17, 1), (.t 15733, 1)], 1)]⟩,
  ⟨937, 72251, 235, .l 289884911 19 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.l 4141213 2 [(.t 2, 2), (.t 3, 1), (.t 433, 1), (.t 797, 1)], 1)], .l 289884913 10 [(.t 2, 4), (.t 3, 1), (.t 263, 1),
    (.t 22963, 1)]⟩,
  ⟨938, 72269, 280, .l 37589441 6 [(.t 2, 6), (.t 5, 1), (.t 7, 1), (.t 97, 1), (.t 173, 1)], .l 37589443 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 239, 1), (.t 2383, 1)]⟩,
  ⟨939, 72467, 262, .l 14615591 7 [(.t 2, 1), (.t 5, 1), (.t 11, 2), (.t 47, 1), (.t 257, 1)], .l 14615593 5 [(.t 2, 3), (.t 3, 1), (.t 37, 1), (.t 109, 1), (.t 151, 1)]⟩,
  ⟨940, 72647, 295, .l 206727179 2 [(.t 2, 1), (.t 7, 2), (.l 2109461 2 [(.t 2, 2), (.t 5, 1), (.t 29, 1), (.t 3637, 1)], 1)], .l 206727181 6 [(.t 2, 2), (.t 3, 1), (.t 5, 1), (.t 11, 1), (.t 103, 1),
    (.t 3041, 1)]⟩,
  ⟨941, 72671, 265, .l 5983181 2 [(.t 2, 2), (.t 5, 1), (.t 7, 1), (.t 42737, 1)], .l 5983183 6 [(.t 2, 1), (.t 3, 2), (.l 332399 7 [(.t 2, 1), (.t 11, 1), (.t 29, 1), (.t 521, 1)], 1)]⟩,
  ⟨942, 72869, 292, .l 153636317 2 [(.t 2, 2), (.t 29, 1), (.l 1324451 2 [(.t 2, 1), (.t 5, 2), (.t 26489, 1)], 1)], .l 153636319 3 [(.t 2, 1), (.t 3, 3), (.t 11, 1), (.t 19, 1), (.t 13613, 1)]⟩,
  ⟨943, 73037, 196, .l 1198613837 2 [(.t 2, 2), (.t 7, 1), (.t 1123, 1), (.t 38119, 1)], .l 1198613839 3 [(.t 2, 1), (.t 3, 1), (.l 199768973 3 [(.t 2, 2), (.t 13, 1), (.t 17, 1), (.l 225983 5 [(.t 2,
    1), (.t 103, 1), (.t 1097, 1)], 1)], 1)]⟩,
  ⟨944, 73061, 211, .l 814531811 2 [(.t 2, 1), (.t 5, 1), (.t 73, 1), (.t 419, 1), (.t 2663, 1)], .l 814531813 2 [(.t 2, 2), (.t 3, 1), (.t 17, 1), (.t 167, 1), (.t 23909, 1)]⟩,
  ⟨945, 73361, 268, .l 2362637 2 [(.t 2, 2), (.l 590659 2 [(.t 2, 1), (.t 3, 1), (.l 98443 2 [(.t 2, 1), (.t 3, 3), (.t 1823, 1)], 1)], 1)], .l 2362639 3 [(.t 2, 1), (.t 3, 1), (.t 449, 1), (.t 877,
    1)]⟩,
  ⟨946, 73607, 253, .l 92121857 3 [(.t 2, 8), (.l 359851 2 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 2399, 1)], 1)], .l 92121859 2 [(.t 2, 1), (.t 3, 2), (.t 1091, 1), (.t 4691, 1)]⟩,
  ⟨947, 73679, 1315, .l 2740832559431 7 [(.t 2, 1), (.t 5, 1), (.t 7, 1), (.t 31, 1), (.l 1263056479 3 [(.t 2, 1), (.t 3, 1), (.l 210509413 5 [(.t 2, 2), (.t 3, 1), (.t 2213, 1), (.t 7927, 1)], 1)],
    1)], .l 2740832559433 7 [(.t 2, 3), (.t 3, 3), (.t 11, 1), (.l 1153549057 10 [(.t 2, 8), (.t 3, 1), (.t 11, 1), (.l 136547 2 [(.t 2, 1), (.t 67, 1), (.t 1019, 1)], 1)], 1)]⟩,
  ⟨948, 73847, 253, .l 96786497 3 [(.t 2, 6), (.l 1512289 17 [(.t 2, 5), (.t 3, 2), (.t 59, 1), (.t 89, 1)], 1)], .l 96786499 2 [(.t 2, 1), (.t 3, 1), (.t 853, 1), (.t 18911, 1)]⟩,
  ⟨949, 74099, 277, .l 6917177 3 [(.t 2, 3), (.t 7, 1), (.t 149, 1), (.t 829, 1)], .l 6917179 10 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.t 47, 1), (.t 1291, 1)]⟩,
  ⟨950, 74159, 232, .l 413512457 3 [(.t 2, 3), (.t 7, 1), (.t 197, 1), (.t 37483, 1)], .l 413512459 2 [(.t 2, 1), (.t 3, 1), (.t 2383, 1), (.t 28921, 1)]⟩,
  ⟨951, 74201, 286, .l 57684311 11 [(.t 2, 1), (.t 5, 1), (.t 751, 1), (.t 7681, 1)], .l 57684313 5 [(.t 2, 3), (.t 3, 8), (.t 7, 1), (.t 157, 1)]⟩,
  ⟨952, 74381, 247, .l 178810631 17 [(.t 2, 1), (.t 5, 1), (.t 3323, 1), (.t 5381, 1)], .l 178810633 19 [(.t 2, 3), (.t 3, 3), (.t 7, 1), (.t 11, 1), (.t 13, 1), (.t 827, 1)]⟩,
  ⟨953, 74411, 274, .l 442499 2 [(.t 2, 1), (.t 7, 1), (.t 31607, 1)], .l 442501 6 [(.t 2, 2), (.t 3, 1), (.t 5, 4), (.t 59, 1)]⟩,
  ⟨954, 74507, 256, .l 80479097 3 [(.t 2, 3), (.t 401, 1), (.t 25087, 1)], .l 80479099 3 [(.t 2, 1), (.t 3, 2), (.t 7, 1), (.t 19, 1), (.t 33617, 1)]⟩,
  ⟨955, 74609, 322, .l 845355947 2 [(.t 2, 1), (.t 37, 1), (.t 317, 1), (.t 36037, 1)], .l 845355949 6 [(.t 2, 2), (.t 3, 1), (.l 70446329 3 [(.t 2, 3), (.t 53, 1), (.l 166147 3 [(.t 2, 1), (.t 3, 1),
    (.t 27691, 1)], 1)], 1)]⟩,
  ⟨956, 74717, 187, .l 1579903691 2 [(.t 2, 1), (.t 5, 1), (.l 157990369 14 [(.t 2, 5), (.t 3, 1), (.l 1645733 2 [(.t 2, 2), (.t 11, 1), (.t 113, 1), (.t 331, 1)], 1)], 1)], .l 1579903693 5 [(.t 2,
    2), (.t 3, 1), (.t 661, 1), (.l 199181 3 [(.t 2, 2), (.t 5, 1), (.t 23, 1), (.t 433, 1)], 1)]⟩,
  ⟨957, 74729, 280, .l 13476521 3 [(.t 2, 3), (.t 5, 1), (.t 103, 1), (.t 3271, 1)], .l 13476523 3 [(.t 2, 1), (.t 3, 1), (.t 53, 1), (.t 42379, 1)]⟩,
  ⟨958, 74759, 130, .l 3347664011 2 [(.t 2, 1), (.t 5, 1), (.t 29, 1), (.t 257, 1), (.t 44917, 1)], .l 3347664013 5 [(.t 2, 2), (.t 3, 3), (.t 7, 1), (.t 11, 1), (.t 59, 1), (.t 6823, 1)]⟩,
  ⟨959, 75011, 277, .l 2951801 3 [(.t 2, 3), (.t 5, 2), (.t 14759, 1)], .l 2951803 2 [(.t 2, 1), (.t 3, 4), (.t 7, 1), (.t 19, 1), (.t 137, 1)]⟩,
  ⟨960, 75167, 232, .l 455523881 6 [(.t 2, 3), (.t 5, 1), (.t 7, 1), (.t 29, 1), (.t 56099, 1)], .l 455523883 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 157, 1), (.t 43961, 1)]⟩,
  ⟨961, 75209, 160, .l 2461053041 3 [(.t 2, 4), (.t 5, 1), (.l 30763163 2 [(.t 2, 1), (.t 97, 1), (.l 158573 2 [(.t 2, 2), (.t 29, 1), (.t 1367, 1)], 1)], 1)], .l 2461053043 3 [(.t 2, 1), (.t 3, 2),
    (.t 7, 1), (.t 17, 1), (.t 29, 1), (.t 39619, 1)]⟩,
  ⟨962, 75389, 145, .l 2955444641 3 [(.t 2, 5), (.t 5, 1), (.t 613, 1), (.t 30133, 1)], .l 2955444643 2 [(.t 2, 1), (.t 3, 2), (.t 19, 1), (.l 8641651 2 [(.t 2, 1), (.t 3, 1), (.t 5, 2), (.t 53, 1),
    (.t 1087, 1)], 1)]⟩,
  ⟨963, 75401, 289, .l 65934689 3 [(.t 2, 5), (.t 251, 1), (.t 8209, 1)], .l 65934691 10 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 29, 1), (.t 75787, 1)]⟩,
  ⟨964, 75539, 292, .l 94575917 2 [(.t 2, 2), (.t 31, 1), (.t 821, 1), (.t 929, 1)], .l 94575919 3 [(.t 2, 1), (.t 3, 1), (.t 227, 1), (.t 69439, 1)]⟩,
  ⟨965, 75617, 226, .l 602260907 2 [(.t 2, 1), (.t 13, 2), (.l 1781837 2 [(.t 2, 2), (.t 7, 2), (.t 9091, 1)], 1)], .l 602260909 2 [(.t 2, 2), (.t 3, 1), (.t 59, 1), (.t 71, 1), (.t 11981, 1)]⟩,
  ⟨966, 75707, 271, .l 5135027 2 [(.t 2, 1), (.t 13, 1), (.t 23, 1), (.t 31, 1), (.t 277, 1)], .l 5135029 2 [(.t 2, 2), (.t 3, 1), (.l 427919 7 [(.t 2, 1), (.t 19, 1), (.t 11261, 1)], 1)]⟩,
  ⟨967, 75989, 7, .l 5766883607 5 [(.t 2, 1), (.t 11, 1), (.l 262131073 15 [(.t 2, 7), (.t 3, 1), (.t 7, 1), (.t 113, 1), (.t 863, 1)], 1)], .l 5766883609 13 [(.t 2, 3), (.t 3, 1), (.t 12289, 1),
    (.t 19553, 1)]⟩,
  ⟨968, 76001, 283, .l 16712027 2 [(.t 2, 1), (.l 8356013 2 [(.t 2, 2), (.t 7, 1), (.t 167, 1), (.t 1787, 1)], 1)], .l 16712029 2 [(.t 2, 2), (.t 3, 3), (.t 271, 1), (.t 571, 1)]⟩,
  ⟨969, 76079, 325, .l 872966441 11 [(.t 2, 3), (.t 5, 1), (.l 21824161 13 [(.t 2, 5), (.t 3, 1), (.t 5, 1), (.t 19, 1), (.t 2393, 1)], 1)], .l 872966443 2 [(.t 2, 1), (.t 3, 1), (.t 71, 1), (.t 587,
    1), (.t 3491, 1)]⟩,
  ⟨970, 76157, 298, .l 159946907 2 [(.t 2, 1), (.t 7, 1), (.l 11424779 2 [(.t 2, 1), (.l 5712389 2 [(.t 2, 2), (.t 11, 1), (.t 19, 1), (.t 6833, 1)], 1)], 1)], .l 159946909 2 [(.t 2, 2), (.t 3, 1),
    (.t 11, 1), (.l 1211719 3 [(.t 2, 1), (.t 3, 1), (.l 201953 3 [(.t 2, 5), (.t 6311, 1)], 1)], 1)]⟩,
  ⟨971, 76259, 55, .l 5363218811 2 [(.t 2, 1), (.t 5, 1), (.l 536321881 22 [(.t 2, 3), (.t 3, 2), (.t 5, 1), (.l 1489783 6 [(.t 2, 1), (.t 3, 1), (.t 7, 1), (.t 79, 1), (.t 449, 1)], 1)], 1)],
    .l 5363218813 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 139, 1), (.l 459337 10 [(.t 2, 3), (.t 3, 1), (.t 19139, 1)], 1)]⟩,
  ⟨972, 76367, 253, .l 152720417 3 [(.t 2, 5), (.l 4772513 3 [(.t 2, 5), (.t 17, 1), (.t 31, 1), (.t 283, 1)], 1)], .l 152720419 11 [(.t 2, 1), (.t 3, 1), (.t 17, 1), (.t 263, 1), (.t 5693, 1)]⟩,
  ⟨973, 76421, 211, .l 1017610211 2 [(.t 2, 1), (.t 5, 1), (.l 101761021 2 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 113, 1), (.t 5003, 1)], 1)], .l 1017610213 2 [(.t 2, 2), (.t 3, 1), (.t 83, 1),
    (.l 1021697 3 [(.t 2, 8), (.t 13, 1), (.t 307, 1)], 1)]⟩,
  ⟨974, 76541, 292, .l 76091021 2 [(.t 2, 2), (.t 5, 1), (.l 3804551 7 [(.t 2, 1), (.t 5, 2), (.t 76091, 1)], 1)], .l 76091023 3 [(.t 2, 1), (.t 3, 3), (.t 7, 2), (.t 149, 1), (.t 193, 1)]⟩,
  ⟨975, 76649, 40, .l 5632352441 3 [(.t 2, 3), (.t 5, 1), (.t 11, 1), (.t 13, 1), (.t 439, 1), (.t 2243, 1)], .l 5632352443 2 [(.t 2, 1), (.t 3, 3), (.t 47, 1), (.l 2219209 7 [(.t 2, 3), (.t 3, 1),
    (.l 92467 2 [(.t 2, 1), (.t 3, 2), (.t 11, 1), (.t 467, 1)], 1)], 1)]⟩,
  ⟨976, 76829, 295, .l 103958711 17 [(.t 2, 1), (.t 5, 1), (.l 10395871 3 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.l 346529 3 [(.t 2, 5), (.t 7, 2), (.t 13, 1), (.t 17, 1)], 1)], 1)],
    .l 103958713 10 [(.t 2, 3), (.t 3, 2), (.t 11, 1), (.t 13, 1), (.t 23, 1), (.t 439, 1)]⟩,
  ⟨977, 76871, 277, .t 20441, .t 20443⟩,
  ⟨978, 76961, 283, .l 9784667 2 [(.t 2, 1), (.t 1249, 1), (.t 3917, 1)], .l 9784669 2 [(.t 2, 2), (.t 3, 1), (.l 815389 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 17, 1), (.t 571, 1)], 1)]⟩,
  ⟨979, 77237, 313, .l 429816137 3 [(.t 2, 3), (.l 53727017 3 [(.t 2, 3), (.t 7, 1), (.t 47, 1), (.t 137, 1), (.t 149, 1)], 1)], .l 429816139 7 [(.t 2, 1), (.t 3, 1), (.t 19, 1), (.l 3770317 2 [(.t 2,
    2), (.t 3, 2), (.t 11, 1), (.t 9521, 1)], 1)]⟩,
  ⟨980, 77261, 271, .l 14592671 11 [(.t 2, 1), (.t 5, 1), (.t 199, 1), (.t 7333, 1)], .l 14592673 5 [(.t 2, 5), (.t 3, 2), (.t 23, 1), (.t 2203, 1)]⟩,
  ⟨981, 77267, 262, .l 74356391 7 [(.t 2, 1), (.t 5, 1), (.l 7435639 3 [(.t 2, 1), (.t 3, 4), (.t 7, 1), (.t 79, 1), (.t 83, 1)], 1)], .l 74356393 7 [(.t 2, 3), (.t 3, 1), (.t 11, 1),
    (.l 281653 2 [(.t 2, 2), (.t 3, 1), (.t 7, 2), (.t 479, 1)], 1)]⟩,
  ⟨982, 77417, 286, .l 19175927 5 [(.t 2, 1), (.t 7, 1), (.t 11, 1), (.t 239, 1), (.t 521, 1)], .l 19175929 13 [(.t 2, 3), (.t 3, 1), (.t 23, 1), (.t 34739, 1)]⟩,
  ⟨983, 77477, 391, .l 5685763607 5 [(.t 2, 1), (.t 29, 1), (.l 98030407 5 [(.t 2, 1), (.t 3, 1), (.l 16338401 3 [(.t 2, 5), (.t 5, 2), (.t 13, 1), (.t 1571, 1)], 1)], 1)], .l 5685763609 13 [(.t 2,
    3), (.t 3, 2), (.t 7, 2), (.t 83, 1), (.t 19417, 1)]⟩,
  ⟨984, 77489, 307, .l 280897907 2 [(.t 2, 1), (.t 8783, 1), (.t 15991, 1)], .l 280897909 7 [(.t 2, 2), (.t 3, 1), (.l 23408159 11 [(.t 2, 1), (.t 23, 1), (.t 83, 1), (.t 6131, 1)], 1)]⟩,
  ⟨985, 77549, 7, .l 6006250007 5 [(.t 2, 1), (.t 1973, 1), (.l 1522111 29 [(.t 2, 1), (.t 3, 1), (.t 5, 1), (.t 113, 1), (.t 449, 1)], 1)], .l 6006250009 13 [(.t 2, 3), (.t 3, 3), (.t 11, 1),
    (.t 17, 2), (.t 8747, 1)]⟩,
  ⟨986, 77687, 316, .l 491464877 2 [(.t 2, 2), (.t 7, 1), (.l 17552317 5 [(.t 2, 2), (.t 3, 1), (.l 1462693 2 [(.t 2, 2), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 1583, 1)], 1)], 1)],
    .l 491464879 3 [(.t 2, 1), (.t 3, 1), (.t 149, 1), (.l 549737 3 [(.t 2, 3), (.t 11, 1), (.t 6247, 1)], 1)]⟩,
  ⟨987, 77711, 217, .l 937707101 2 [(.t 2, 2), (.t 5, 2), (.t 11, 1), (.t 269, 1), (.t 3169, 1)], .l 937707103 3 [(.t 2, 1), (.t 3, 2), (.t 23, 1), (.t 233, 1), (.t 9721, 1)]⟩,
  ⟨988, 78137, 310, .l 322669679 13 [(.t 2, 1), (.t 43, 1), (.t 89, 1), (.t 42157, 1)], .l 322669681 7 [(.t 2, 4), (.t 3, 1), (.t 5, 1), (.l 1344457 5 [(.t 2, 3), (.t 3, 2), (.t 71, 1), (.t 263, 1)],
    1)]⟩,
  ⟨989, 78191, 280, .t 43961, .t 43963⟩,
  ⟨990, 78437, 262, .l 95903111 13 [(.t 2, 1), (.t 5, 1), (.l 9590311 3 [(.t 2, 1), (.t 3, 2), (.t 5, 1), (.t 23, 1), (.t 41, 1), (.t 113, 1)], 1)], .l 95903113 5 [(.t 2, 3), (.t 3, 1), (.t 37, 1),
    (.l 107999 13 [(.t 2, 1), (.t 11, 1), (.t 4909, 1)], 1)]⟩,
  ⟨991, 78509, 280, .t 12161, .t 12163⟩,
  ⟨992, 78539, 322, .l 632271347 2 [(.t 2, 1), (.t 7, 1), (.t 107, 1), (.l 422077 2 [(.t 2, 2), (.t 3, 1), (.t 17, 1), (.t 2069, 1)], 1)], .l 632271349 7 [(.t 2, 2), (.t 3, 2), (.t 1987, 1), (.t 8839,
    1)]⟩,
  ⟨993, 78569, 262, .l 98505887 5 [(.t 2, 1), (.t 1607, 1), (.t 30649, 1)], .l 98505889 7 [(.t 2, 5), (.t 3, 1), (.t 13, 1), (.t 17, 1), (.t 4643, 1)]⟩,
  ⟨994, 78779, 10, .l 6190385051 2 [(.t 2, 1), (.t 5, 2), (.t 3181, 1), (.t 38921, 1)], .l 6190385053 2 [(.t 2, 2), (.t 3, 1), (.l 515865421 2 [(.t 2, 2), (.t 3, 2), (.t 5, 1), (.t 7, 1), (.t 31, 1),
    (.t 47, 1), (.t 281, 1)], 1)]⟩,
  ⟨995, 78887, 316, .l 439699277 2 [(.t 2, 2), (.t 29, 1), (.t 857, 1), (.t 4423, 1)], .l 439699279 3 [(.t 2, 1), (.t 3, 1), (.l 73283213 2 [(.t 2, 2), (.t 113, 1), (.t 197, 1), (.t 823, 1)], 1)]⟩,
  ⟨996, 78977, 301, .l 135117677 2 [(.t 2, 2), (.l 33779419 2 [(.t 2, 1), (.t 3, 1), (.t 641, 1), (.t 8783, 1)], 1)], .l 135117679 3 [(.t 2, 1), (.t 3, 1), (.l 22519613 2 [(.t 2, 2), (.t 641, 1),
    (.t 8783, 1)], 1)]⟩,
  ⟨997, 79151, 292, .l 37369061 2 [(.t 2, 2), (.t 5, 1), (.t 17, 1), (.t 131, 1), (.t 839, 1)], .l 37369063 3 [(.t 2, 1), (.t 3, 2), (.l 2076059 2 [(.t 2, 1), (.l 1038029 2 [(.t 2, 2),
    (.l 259507 3 [(.t 2, 1), (.t 3, 2), (.t 13, 1), (.t 1109, 1)], 1)], 1)], 1)]⟩,
  ⟨998, 79229, 280, .l 687521 3 [(.t 2, 5), (.t 5, 1), (.t 4297, 1)], .l 687523 2 [(.t 2, 1), (.t 3, 1), (.t 11, 2), (.t 947, 1)]⟩,
  ⟨999, 79397, 271, .l 35474207 5 [(.t 2, 1), (.t 17, 1), (.t 409, 1), (.t 2551, 1)], .l 35474209 23 [(.t 2, 5), (.t 3, 1), (.t 7, 1), (.t 11, 1), (.t 4799, 1)]⟩,
  ⟨1000, 79559, 445, .l 14034193601 3 [(.t 2, 6), (.t 5, 2), (.t 7, 1), (.t 17, 1), (.t 73709, 1)], .l 14034193603 2 [(.t 2, 1), (.t 3, 1), (.t 11, 1), (.t 13, 1), (.t 487, 1), (.t 33587, 1)]⟩]

theorem g0 : (∀ x ∈ T0, Good x) ∧ Nat.count IsLesserTwin 3821 = 99 :=
  ck_sound T0 0 0 3821 99 (by simp) (by decide +kernel)

theorem g1 : (∀ x ∈ T1, Good x) ∧ Nat.count IsLesserTwin 9629 = 199 :=
  ck_sound T1 3821 99 9629 199 (g0).2 (by decide +kernel)

theorem g2 : (∀ x ∈ T2, Good x) ∧ Nat.count IsLesserTwin 17207 = 299 :=
  ck_sound T2 9629 199 17207 299 (g1).2 (by decide +kernel)

theorem g3 : (∀ x ∈ T3, Good x) ∧ Nat.count IsLesserTwin 23741 = 399 :=
  ck_sound T3 17207 299 23741 399 (g2).2 (by decide +kernel)

theorem g4 : (∀ x ∈ T4, Good x) ∧ Nat.count IsLesserTwin 32411 = 499 :=
  ck_sound T4 23741 399 32411 499 (g3).2 (by decide +kernel)

theorem g5 : (∀ x ∈ T5, Good x) ∧ Nat.count IsLesserTwin 41141 = 599 :=
  ck_sound T5 32411 499 41141 599 (g4).2 (by decide +kernel)

theorem g6 : (∀ x ∈ T6, Good x) ∧ Nat.count IsLesserTwin 49667 = 699 :=
  ck_sound T6 41141 599 49667 699 (g5).2 (by decide +kernel)

theorem g7 : (∀ x ∈ T7, Good x) ∧ Nat.count IsLesserTwin 58907 = 799 :=
  ck_sound T7 49667 699 58907 799 (g6).2 (by decide +kernel)

theorem g8 : (∀ x ∈ T8, Good x) ∧ Nat.count IsLesserTwin 69497 = 899 :=
  ck_sound T8 58907 799 69497 899 (g7).2 (by decide +kernel)

theorem g9 : (∀ x ∈ T9, Good x) ∧ Nat.count IsLesserTwin 79559 = 999 :=
  ck_sound T9 69497 899 79559 999 (g8).2 (by decide +kernel)

theorem o0 : T0.all ok = true := by decide +kernel

theorem o1 : T1.all ok = true := by decide +kernel

theorem o2 : T2.all ok = true := by decide +kernel

theorem o3 : T3.all ok = true := by decide +kernel

theorem o4 : T4.all ok = true := by decide +kernel

theorem o5 : T5.all ok = true := by decide +kernel

theorem o6 : T6.all ok = true := by decide +kernel

theorem o7 : T7.all ok = true := by decide +kernel

theorem o8 : T8.all ok = true := by decide +kernel

theorem o9 : T9.all ok = true := by decide +kernel

/-- All rows. -/
def T : List Row := T0 ++ T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7 ++ T8 ++ T9

theorem hT : T.map Row.n = List.range' 1 1000 := by decide +kernel

theorem hG : ∀ x ∈ T, Good x := by
  simp only [T, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨(g0).1, (g1).1⟩, (g2).1⟩, (g3).1⟩, (g4).1⟩, (g5).1⟩, (g6).1⟩, (g7).1⟩, (g8).1⟩, (g9).1⟩

theorem hO : ∀ x ∈ T, ok x = true := by
  simp only [T, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.1 o0, List.all_eq_true.1 o1⟩, List.all_eq_true.1 o2⟩, List.all_eq_true.1 o3⟩, List.all_eq_true.1 o4⟩, List.all_eq_true.1 o5⟩, List.all_eq_true.1 o6⟩, List.all_eq_true.1 o7⟩, List.all_eq_true.1 o8⟩, List.all_eq_true.1 o9⟩

end OMA.A099742R1H1

open OMA.A099742R1H1 OMA.S_oeis_a099742 in
theorem OMA.solution : OMA.R_oeis_a099742_R1.H1 := by
  intro n h1 h2
  have hn : n ∈ T.map Row.n := by rw [hT, List.mem_range'_1]; omega
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
  have hg := hG x hx
  have ho := hO x hx
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
  obtain ⟨⟨⟨⟨hB, e1⟩, e2⟩, c1⟩, c2⟩ := ho
  refine ⟨x.B, hB, ?_⟩
  have hl : lesserTwin x.n = x.p := by
    show Nat.nth IsLesserTwin (x.n - 1) = x.p
    rw [← hg.1]; exact Nat.nth_count hg.2
  rw [hl, vN_eq]
  exact ⟨e1 ▸ checkCert_sound _ c1, e2 ▸ checkCert_sound _ c2⟩
