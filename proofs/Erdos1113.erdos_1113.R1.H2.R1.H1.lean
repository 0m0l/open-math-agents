import OMAReductions.R_Erdos1113_erdos_1113_R1_H2_R1

-- Step Erdos1113.erdos_1113.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1113.erdos_1113.R1.H2.R1
-- Credit: @koolkao
-- seed + 1 = 4 y^4 + 1 with y = 44745755 * 2^53, and 4 y^4 + 1 = (2y^2+2y+1)(2y^2-2y+1).
-- The first factor is a prime PA (48 digits); the second is P2 * P3 (21 and 27 digits), both prime.
-- Primality: Lucas certificates (kernel modular powers). For each prime p | seed + 1 the matching
-- factor q of sieveModulus divides p - 1 and 16^((p-1)/q) is not 1 mod p, so orderOf 16 does not
-- divide (p-1)/q; an order coprime to q (hence to sieveModulus) would divide it.

namespace E1113

/-- Trial division of `n` by `d, d + 2, d + 6, d + 8, ...` (at most `f` pairs) while `d * d ≤ n`. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else
      if n % (d + 2) = 0 then false else noDiv n f (d + 6)

lemma noDiv_spec (n : ℕ) : ∀ (f d : ℕ), noDiv n f d = true →
    ∀ j : ℕ, j < f → (d + 6 * j) * (d + 6 * j) ≤ n →
      ¬ (d + 6 * j) ∣ n ∧ ¬ (d + 6 * j + 2) ∣ n := by
  intro f
  induction f with
  | zero => intro d _ j hj; omega
  | succ f ih =>
    intro d h j hj hsq
    unfold noDiv at h
    split_ifs at h with ha hb hc
    · exfalso
      have : d * d ≤ (d + 6 * j) * (d + 6 * j) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · cases j with
      | zero =>
        exact ⟨fun hd => hb (Nat.mod_eq_zero_of_dvd (by simpa using hd)),
          fun hd => hc (Nat.mod_eq_zero_of_dvd (by simpa using hd))⟩
      | succ j =>
        have e : d + 6 + 6 * j = d + 6 * (j + 1) := by ring
        have := ih (d + 6) h j (by omega) (by rw [e]; exact hsq)
        rwa [e] at this

lemma prime_of_noDiv (n f : ℕ) (h2 : 2 ≤ n) (hm2 : n % 2 ≠ 0) (hm3 : n % 3 ≠ 0)
    (hf : n < (5 + 6 * f) * (5 + 6 * f)) (h : noDiv n f 5 = true) : n.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd := Nat.minFac_dvd n
  generalize n.minFac = m at hsq hmp hdvd
  have h2' : ¬ 2 ∣ m := fun hd => by
    have : 2 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd
    rw [← this] at hdvd
    omega
  have h3' : ¬ 3 ∣ m := fun hd => by
    have : 3 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd
    rw [← this] at hdvd
    omega
  have hm2' := hmp.two_le
  have hmm : m * m ≤ n := by rw [← sq]; exact hsq
  have hlt : m < 5 + 6 * f := by
    by_contra hge
    have : (5 + 6 * f) * (5 + 6 * f) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases (by omega : m % 6 = 5 ∨ m % 6 = 1) with h5 | h1
  · have e : 5 + 6 * ((m - 5) / 6) = m := by omega
    have := noDiv_spec n f 5 h ((m - 5) / 6) (by omega) (by rw [e]; exact hmm)
    rw [e] at this
    exact this.1 hdvd
  · have e : 5 + 6 * ((m - 7) / 6) = m - 2 := by omega
    have := noDiv_spec n f 5 h ((m - 7) / 6) (by omega)
      (by rw [e]; exact le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) hmm)
    rw [e, show m - 2 + 2 = m by omega] at this
    exact this.2 hdvd

/-- Trial division test, valid for `n < (5 + 6 * F) ^ 2`. -/
def isPc (F n : ℕ) : Bool :=
  decide (n = 2) || decide (n = 3) || (decide (2 ≤ n) && decide (n % 2 ≠ 0) && decide (n % 3 ≠ 0) &&
    decide (n < (5 + 6 * F) * (5 + 6 * F)) && noDiv n F 5)

lemma isPc_prime (F n : ℕ) (h : isPc F n = true) : n.Prime := by
  simp only [isPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact prime_of_noDiv n F a b c d e

/-- Primality test by trial division (the `match` makes the kernel evaluate the argument once). -/
def isP (F v : ℕ) : Bool :=
  match v with
  | 0 => false
  | k + 1 => isPc F (k + 1)

lemma isP_prime (F n : ℕ) (h : isP F n = true) : n.Prime := by
  cases n with
  | zero => simp [isP] at h
  | succ k => exact isPc_prime F (k + 1) h

/-- `sqm m c x = x * x % m * c % m` (the `match` makes the kernel evaluate `x` once). -/
def sqm (m c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (k + 1) % m * c % m

lemma sqm_eq (m c x : ℕ) : sqm m c x = x * x % m * c % m := by
  cases x <;> simp [sqm]

/-- `a ^ e % m` by repeated squaring, for `e < 2 ^ f`. -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else sqm m (if e % 2 = 0 then 1 else a) (pm a m f (e / 2))

lemma pm_eq (a m : ℕ) : ∀ (f e : ℕ), e < 2 ^ f → pm a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro e he
    unfold pm
    split_ifs with h0 hpar
    · subst h0; simp
    · rw [sqm_eq, ih (e / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he))]
      have h1 : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡ a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * 1 ≡ a ^ (e / 2) * a ^ (e / 2) * 1 [MOD m] :=
        ((Nat.mod_modEq _ _).trans h1).mul_right 1
      have h3 : a ^ e = a ^ (e / 2) * a ^ (e / 2) * 1 := by
        rw [mul_one, ← pow_add]
        congr 1
        omega
      rw [h3]
      exact h2
    · rw [sqm_eq, ih (e / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he))]
      have h1 : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡ a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * a ≡ a ^ (e / 2) * a ^ (e / 2) * a [MOD m] :=
        ((Nat.mod_modEq _ _).trans h1).mul_right a
      have h3 : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [h3]
      exact h2

/-- Lucas test from a primitive root `g` and the prime factors `qs` of `p - 1` (with multiplicity). -/
lemma lucas (p g f : ℕ) (qs : List ℕ) (hp2 : 2 ≤ p) (hf : p < 2 ^ f) (h1 : pm g p f (p - 1) = 1)
    (hprod : qs.prod = p - 1) (hqs : ∀ q ∈ qs, q.Prime ∧ pm g p f ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [pm_eq g p f (p - 1) (by omega)] at h1
    have h : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [h1, Nat.mod_eq_of_lt (by omega)])
    simpa using h
  · intro q hq hdvd hpow
    rw [← hprod] at hdvd
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq (hqs a ha).1).mp hqa
    subst hqa'
    apply (hqs q ha).2
    rw [pm_eq g p f ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hpow
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [h', Nat.mod_eq_of_lt (by omega)]

/-- One certificate row `(p, g, qs)` checked against the primes `P` certified so far. -/
def rowOk (P : List ℕ) (g : ℕ) (qs : List ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => decide (2 ≤ k + 1) && decide (k + 1 < 2 ^ 200) && decide (pm g (k + 1) 200 k = 1) &&
      decide (qs.prod = k) &&
      qs.all (fun q => (isP 170 q || P.contains q) && decide (pm g (k + 1) 200 (k / q) ≠ 1))

lemma rowOk_prime (P : List ℕ) (hP : ∀ q ∈ P, q.Prime) (g : ℕ) (qs : List ℕ) (p : ℕ)
    (h : rowOk P g qs p = true) : p.Prime := by
  cases p with
  | zero => simp [rowOk] at h
  | succ k =>
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
    refine lucas (k + 1) g 200 qs a b (by simpa using c) (by simpa using d) ?_
    intro q hq
    obtain ⟨h1, h2⟩ := e q hq
    refine ⟨?_, by simpa using h2⟩
    rcases h1 with h1 | h1
    · exact isP_prime _ _ h1
    · exact hP q (by simpa using h1)

/-- Rows `(p, g, qs)` in order; later rows may use earlier `p` as certified primes. -/
def chkAll : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | e :: es, P => rowOk P e.2.1 e.2.2 e.1 && chkAll es (e.1 :: P)

lemma chkAll_sound : ∀ (es : List (ℕ × ℕ × List ℕ)) (P : List ℕ), (∀ q ∈ P, q.Prime) →
    chkAll es P = true → ∀ e ∈ es, e.1.Prime := by
  intro es
  induction es with
  | nil => intro P _ _ e he; simp at he
  | cons e es ih =>
    intro P hP h x hx
    simp only [chkAll, Bool.and_eq_true] at h
    have he := rowOk_prime P hP _ _ _ h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · refine ih (e.1 :: P) ?_ h.2 x hx
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact he
      · exact hP q hq

/-- Lucas certificates, in dependency order. -/
def Certs : List (ℕ × ℕ × List ℕ) := [
  (8949151, 23, [2, 3, 3, 3, 5, 5, 7, 947]),
  (1248383, 5, [2, 624191]),
  (1504379, 2, [2, 752189]),
  (255744431, 13, [2, 5, 17, 1504379]),
  (324872699217820280011073330191298297737636741121, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 13, 41, 338347, 1248383, 8949151, 255744431]),
  (28175030690878621283, 2, [2, 53, 277, 13421, 139871, 511171]),
  (338100368290543455397, 5, [2, 2, 3, 28175030690878621283]),
  (27208009, 7, [2, 2, 2, 3, 3, 3, 125963]),
  (1510812110108891689109077, 2, [2, 2, 3, 11, 101, 131, 88079, 360973, 27208009]),
  (960876502029255114273372973, 2, [2, 2, 3, 53, 1510812110108891689109077])]

lemma certs_ok : chkAll Certs [] = true := by
  decide +kernel

lemma prime_of_mem {p g : ℕ} {qs : List ℕ} (h : (p, g, qs) ∈ Certs) : p.Prime :=
  chkAll_sound Certs [] (by simp) certs_ok (p, g, qs) h

/-- If `p - 1 = q * r`, `q ∣ M` and `16 ^ r ≠ 1 mod p`, then `orderOf 16` is not coprime to `M`. -/
lemma key (p q r M : ℕ) (hp : p.Prime) (h16 : 16 < p) (hp2 : p < 2 ^ 200) (hqr : p - 1 = q * r)
    (hq : q ∣ M) (hpow : pm 16 p 200 r ≠ 1) : ¬ (orderOf (16 : ZMod p)).Coprime M := by
  haveI := Fact.mk hp
  intro hc
  have hne : (16 : ZMod p) ≠ 0 := by
    intro h0
    have h' : ((16 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h0
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [Nat.mod_eq_of_lt h16] at h'
    simp at h'
  have hord : orderOf (16 : ZMod p) ∣ q * r := hqr ▸ ZMod.orderOf_dvd_card_sub_one hne
  have hcq : (orderOf (16 : ZMod p)).Coprime q := Nat.Coprime.coprime_dvd_right hq hc
  have hr : orderOf (16 : ZMod p) ∣ r := hcq.dvd_of_dvd_mul_left hord
  have h1 : (16 : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hr
  apply hpow
  have hr' : r < 2 ^ 200 := by
    have : r ≤ p - 1 := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; simp at hqr; omega
      · rw [hqr]; exact Nat.le_mul_of_pos_left r h0
    omega
  rw [pm_eq 16 p 200 r hr']
  have h2 : ((16 ^ r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; exact h1
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  rw [h2, Nat.mod_eq_of_lt hp.one_lt]

end E1113

open E1113 in
theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_R1_H2_R1.H1 := by
  intro p hp hdvd
  change p ∣ 105542270697072325575711435977548643586364704850079343118154197476313459822004817432401674240001 at hdvd
  change ¬ (orderOf (16 : ZMod p)).Coprime
    (28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023)
  have hA : Nat.Prime 324872699217820280011073330191298297737636741121 := prime_of_mem (g := 3)
    (qs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 13, 41, 338347, 1248383, 8949151, 255744431])
    (by simp [Certs])
  have h2 : Nat.Prime 338100368290543455397 := prime_of_mem (g := 5) (qs := [2, 2, 3, 28175030690878621283])
    (by simp [Certs])
  have h3 : Nat.Prime 960876502029255114273372973 := prime_of_mem (g := 2) (qs := [2, 2, 3, 53, 1510812110108891689109077])
    (by simp [Certs])
  have hN : (105542270697072325575711435977548643586364704850079343118154197476313459822004817432401674240001 : ℕ) = 324872699217820280011073330191298297737636741121 * 338100368290543455397 * 960876502029255114273372973 := by norm_num
  rw [hN] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h12 | hd3
  · rcases (Nat.Prime.dvd_mul hp).mp h12 with hd1 | hd2
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hA).mp hd1
      exact key _ 2857168592362399043023 113704420553358059178557440 _ hA (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp h2).mp hd2
      exact key _ 28175030690878621283 12 _ h2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp h3).mp hd3
    exact key _ 1510812110108891689109077 636 _ h3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
