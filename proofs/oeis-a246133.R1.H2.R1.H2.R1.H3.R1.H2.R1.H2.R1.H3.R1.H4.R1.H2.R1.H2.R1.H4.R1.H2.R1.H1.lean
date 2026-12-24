import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Credit: @Pampasgras

/-!
Near the top digit, modulo q^2. For a prime q and an odd c > 1 with 2c < q and q / 2 - c ≤ 24, the number
C(2c,c) is not congruent to 2 modulo q^2.

Write h = (q - 1) / 2 and j = h - c.
1. Modulo q: C(2m,m) = (-4)^m C(h,m) for m ≤ h, hence 16^j C(2c,c) = (-1)^h C(2j,j). With C(2c,c) = 2 and
   c odd this says that q divides `Dn j` = 2 * 16^j + C(2j,j) (j even) or 2 * 16^j - C(2j,j) (j odd).
2. Modulo q^2: C(2h,h) = (-16)^h (Morley). Proof without harmonic sums: with O the product of the odd numbers
   below 2h, O^2 = (-4)^h (2h)! because (2k+1)^2 = -(q - (2k+1))(q + (2k+1)) modulo q^2, and
   (2h)! = 2^h O h!, h! C(2h,h) = 2^h O; cancel the units O and h!.
   The exact identity C(2(h-j),h-j) * prod 4(q-2-2i) = C(2h,h) * prod (q-1-2i) (products over i < j) then turns
   C(2c,c) = 2 modulo q^2 into the congruence that `so q j` tests with one modular power.
3. For each j ≤ 24 the prime factors of `Dn j` are listed, with Lucas certificates for the large ones, and
   the kernel checks for every listed prime p that it is too small (p < 2j + 7), or has the wrong parity
   (p / 2 - j even), or fails the test `so p j`.
-/

namespace NearHalf

/-- exact central binomial coefficient by its recurrence -/
def cb : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

/-- modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- Lucas primality certificate check: `fs` is the factorisation of `p - 1` -/
def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 128) && ((fs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    (powMod p 128 a (p - 1) 1 == 1) && fs.all (fun x => powMod p 128 a ((p - 1) / x.1) 1 != 1)

/-- the product of `q - 1 - 2 i` over `i < j` -/
def P1 (q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun i a => a * (q - 1 - 2 * i))

/-- the product of `4 (q - 2 - 2 i)` over `i < j` -/
def P4 (q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun i a => a * (4 * (q - 2 - 2 * i)))

/-- the test modulo `q ^ 2`: true if `C(2c,c) = 2` modulo `q ^ 2` is possible for `c = q / 2 - j` -/
def so (q j : ℕ) : Bool :=
  if q < 2 ^ 128 then
    if q / 2 % 2 = 0 then
      (2 * P4 q j) % q ^ 2 == (powMod (q ^ 2) 128 16 (q / 2) 1 * P1 q j) % q ^ 2
    else
      (2 * P4 q j + powMod (q ^ 2) 128 16 (q / 2) 1 * P1 q j) % q ^ 2 == 0
  else true

/-- the number that `q` divides when `C(2c,c) = 2` modulo `q` for an odd `c = q / 2 - j` -/
def Dn (j : ℕ) : ℕ := if j % 2 = 0 then 2 * 16 ^ j + cb j else 2 * 16 ^ j - cb j

/-- a prime factor `p` of `Dn j` that cannot be the prime `q` -/
def okp (j p : ℕ) : Bool := decide (p < 2 * j + 7 ∨ (p / 2 - j) % 2 = 0 ∨ so p j = false)

lemma cb_eq : ∀ d, cb d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : cb (k + 1) = cb k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · simp only [powMod, h0, if_false]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      split_ifs with h1
      · rw [h1, pow_one]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        rw [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

theorem prime_of_lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := h
  have : Fact (1 < p) := ⟨h2⟩
  have hpm : ∀ k, k ≤ p - 1 → powMod p 128 a k 1 = a ^ k % p := by
    intro k hk; rw [powMod_eq p 128 a k 1 (by omega), one_mul]
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 := by rw [← hpm _ le_rfl]; exact hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hqx
    apply hall x hx
    rw [hpm _ (Nat.div_le_self _ _)]
    have := congrArg ZMod.val heq
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this

/-! ### lists of primes -/

lemma np_nil : ∀ p ∈ ([] : List ℕ), p.Prime := by simp

lemma np_cons {a : ℕ} {l : List ℕ} (ha : a.Prime) (hl : ∀ p ∈ l, p.Prime) :
    ∀ p ∈ a :: l, p.Prime := by
  intro p hp
  rcases List.mem_cons.mp hp with h | h
  · rw [h]; exact ha
  · exact hl p h

lemma fs_nil : ∀ x ∈ ([] : List (ℕ × ℕ)), x.1.Prime := by simp

lemma fs_cons {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (ha : a.1.Prime) (hl : ∀ x ∈ l, x.1.Prime) :
    ∀ x ∈ a :: l, x.1.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]; exact ha
  · exact hl x h

lemma mem_of_dvd {q : ℕ} (hq : q.Prime) {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) (h : q ∣ L.prod) :
    q ∈ L := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL a ha)).mp hqa]
  exact ha

lemma okp_false {j q : ℕ} (h1 : 2 * j + 7 ≤ q) (h2 : (q / 2 - j) % 2 = 1) (h3 : so q j = true)
    (h : okp j q = true) : False := by
  rcases of_decide_eq_true h with h | h | h
  · omega
  · omega
  · rw [h3] at h
    exact absurd h (by decide)

/-! ### reflection modulo q -/

theorem cb_eq_neg_four_pow (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (m : ℕ) (hm : m ≤ (q - 1) / 2) :
    (Nat.centralBinom m : ZMod q) = (-4) ^ m * (Nat.choose ((q - 1) / 2) m : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  induction m with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have h1 : ((k : ZMod q) + 1) * (Nat.centralBinom (k + 1) : ZMod q) =
        2 * (2 * (k : ZMod q) + 1) * (Nat.centralBinom k : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.succ_mul_centralBinom_succ k)
      push_cast at h
      exact h
    have h2 : (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1) =
        (Nat.choose ((q - 1) / 2) k : ZMod q) * (((q - 1) / 2 - k : ℕ) : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.choose_succ_right_eq ((q - 1) / 2) k)
      push_cast at h
      exact h
    have h3 : 2 * (((q - 1) / 2 - k : ℕ) : ZMod q) = -(2 * (k : ZMod q) + 1) := by
      have e : 2 * ((q - 1) / 2 - k) + (2 * k + 1) = q := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod q) e
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have hu : ((k : ZMod q) + 1) ≠ 0 := by
      have h : ((k + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      push_cast at h
      exact h
    apply mul_left_cancel₀ hu
    rw [h1, ih']
    have h4 : ((k : ZMod q) + 1) * ((-4) ^ (k + 1) * (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q)) =
        (-4) ^ k * (-2) * (2 * ((Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1))) := by
      ring
    rw [h4, h2]
    linear_combination 2 * (-4) ^ k * (Nat.choose ((q - 1) / 2) k : ZMod q) * h3

theorem cb_reflect (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (j : ℕ) (hj : j ≤ (q - 1) / 2) :
    (16 : ZMod q) ^ j * (Nat.centralBinom ((q - 1) / 2 - j) : ZMod q) =
      (-1) ^ ((q - 1) / 2) * (Nat.centralBinom j : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hA := cb_eq_neg_four_pow q hq2 ((q - 1) / 2 - j) (Nat.sub_le _ _)
  have hB := cb_eq_neg_four_pow q hq2 j hj
  rw [hA, hB, Nat.choose_symm hj]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h2h : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hF : (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) := by
    calc (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) * (2 ^ 2) ^ ((q - 1) / 2) := by
          rw [← mul_pow]; norm_num
      _ = (-1) ^ ((q - 1) / 2) * 2 ^ (q - 1) := by rw [← pow_mul, h2h]
      _ = (-1) ^ ((q - 1) / 2) := by rw [hf, mul_one]
  have hsplit : (-4 : ZMod q) ^ ((q - 1) / 2) = (-4) ^ ((q - 1) / 2 - j) * (-4) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h16 : (16 : ZMod q) ^ j = (-4) ^ j * (-4) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h16, ← hF, hsplit]
  ring

/-- first order: `q` divides `Dn j` -/
theorem first_order (q c : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hc : c % 2 = 1) (h2c : 2 * c < q)
    (hm : Nat.centralBinom c ≡ 2 [MOD q]) : q ∣ Dn (q / 2 - c) := by
  have : Fact q.Prime := ⟨hq⟩
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  obtain ⟨j, hjdef⟩ : ∃ j, j = q / 2 - c := ⟨_, rfl⟩
  rw [← hjdef]
  have hj : j ≤ (q - 1) / 2 := by omega
  have hcj : (q - 1) / 2 - j = c := by omega
  have h1 : (Nat.centralBinom ((q - 1) / 2 - j) : ZMod q) = 2 := by
    rw [hcj]
    have h := (ZMod.natCast_eq_natCast_iff _ 2 q).mpr hm
    exact_mod_cast h
  have h2 := cb_reflect q hq2 j hj
  rw [h1] at h2
  have hle : Nat.centralBinom j ≤ 2 ^ (2 * j) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_two_pow _ _
  have h416 : 2 ^ (2 * j) ≤ 16 ^ j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) j
  have hpos : 0 < 16 ^ j := by positivity
  unfold Dn
  rw [cb_eq]
  rcases Nat.even_or_odd ((q - 1) / 2) with he | ho
  · have hjpar : j % 2 = 1 := by
      have := Nat.even_iff.mp he
      omega
    rw [if_neg (by omega)]
    rw [he.neg_one_pow, one_mul] at h2
    have h3 : ((2 * 16 ^ j - Nat.centralBinom j : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by linarith)]
      push_cast
      linear_combination h2
    exact (ZMod.natCast_eq_zero_iff _ _).mp h3
  · have hjpar : j % 2 = 0 := by
      have := Nat.odd_iff.mp ho
      omega
    rw [if_pos hjpar]
    rw [ho.neg_one_pow] at h2
    have h3 : ((2 * 16 ^ j + Nat.centralBinom j : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h2
    exact (ZMod.natCast_eq_zero_iff _ _).mp h3

/-! ### Morley's congruence modulo q^2 -/

lemma central_factorial (n : ℕ) : Nat.centralBinom n * n.factorial ^ 2 = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  simpa only [Nat.centralBinom, show 2 * n - n = n by omega, pow_two, mul_assoc] using h

theorem fact_cb_odd (h : ℕ) :
    h.factorial * Nat.centralBinom h = 2 ^ h * ∏ k ∈ Finset.range h, (2 * k + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := Nat.succ_mul_centralBinom_succ h
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    calc (h + 1) * h.factorial * Nat.centralBinom (h + 1)
        = h.factorial * ((h + 1) * Nat.centralBinom (h + 1)) := by ring
      _ = h.factorial * (2 * (2 * h + 1) * Nat.centralBinom h) := by rw [e]
      _ = (h.factorial * Nat.centralBinom h) * (2 * (2 * h + 1)) := by ring
      _ = (2 ^ h * ∏ k ∈ Finset.range h, (2 * k + 1)) * (2 * (2 * h + 1)) := by rw [ih]
      _ = 2 ^ h * 2 * ((∏ k ∈ Finset.range h, (2 * k + 1)) * (2 * h + 1)) := by ring

theorem pair_prod (h : ℕ) : ∀ t, t ≤ h →
    (h - t).factorial * ∏ k ∈ Finset.range t, ((h - k) * (h + k + 1)) = (h + t).factorial := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨m, hm⟩ : ∃ m, h - t = m + 1 := ⟨h - t - 1, by omega⟩
    have hm' : h - (t + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm, Nat.factorial_succ] at ih'
    have e : (h + (t + 1)).factorial = (h + t + 1) * (h + t).factorial := Nat.factorial_succ (h + t)
    rw [Finset.prod_range_succ, hm', hm, e, ← ih']
    ring

theorem odd_sq (h : ℕ) :
    ((∏ k ∈ Finset.range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
  have hp0 : (2 * (h : ZMod ((2 * h + 1) ^ 2)) + 1) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self ((2 * h + 1) ^ 2)
    push_cast at h0
    exact h0
  have term : ∀ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro k hk
    have hk' : k ≤ h := (Finset.mem_range.mp hk).le
    push_cast [Nat.cast_sub hk']
    linear_combination hp0
  have hpair := pair_prod h h le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, one_mul, ← two_mul] at hpair
  calc ((∏ k ∈ Finset.range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2
      = (∏ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2))) ^ 2 := by
        rw [Nat.cast_prod]
    _ = ∏ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 :=
        (Finset.prod_pow _ _ _).symm
    _ = ∏ k ∈ Finset.range h, ((-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2))) :=
        Finset.prod_congr rfl term
    _ = (-4) ^ h * ∏ k ∈ Finset.range h, (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
        rw [← Nat.cast_prod, hpair]

/-- Morley's congruence modulo `q ^ 2` for `q = 2 h + 1` prime: `C(2h,h) = (-16) ^ h` -/
theorem morley (h : ℕ) (hp : (2 * h + 1).Prime) :
    ((Nat.centralBinom h : ℕ) : ZMod ((2 * h + 1) ^ 2)) = (-16) ^ h := by
  have hcop : ∀ x : ℕ, ¬ (2 * h + 1) ∣ x → IsUnit ((x : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro x hx
    rw [ZMod.isUnit_iff_coprime]
    exact ((hp.coprime_iff_not_dvd.mpr hx).symm).pow_right 2
  have hfac : ¬ (2 * h + 1) ∣ (2 * h).factorial := by
    rw [hp.dvd_factorial]
    omega
  have hmain := fact_cb_odd h
  have hcf := central_factorial h
  have hO2 := odd_sq h
  generalize hO : ∏ k ∈ Finset.range h, (2 * k + 1) = O at hmain hO2
  have h2h : (2 * h).factorial = 2 ^ h * O * h.factorial := by
    rw [← hcf, ← hmain]
    ring
  have hOu : IsUnit ((O : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    apply hcop
    intro hd
    apply hfac
    rw [h2h]
    exact (hd.mul_left _).mul_right _
  have hfu : IsUnit ((h.factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    apply hcop
    intro hd
    apply hfac
    rw [h2h]
    exact hd.mul_left _
  rw [h2h] at hO2
  push_cast at hO2
  have e8 : (-8 : ZMod ((2 * h + 1) ^ 2)) ^ h = (-4) ^ h * 2 ^ h := by
    rw [← mul_pow]; norm_num
  have e16 : (-16 : ZMod ((2 * h + 1) ^ 2)) ^ h = 2 ^ h * (-8) ^ h := by
    rw [← mul_pow]; norm_num
  have h1 : (O : ZMod ((2 * h + 1) ^ 2)) * (O : ZMod ((2 * h + 1) ^ 2)) =
      (O : ZMod ((2 * h + 1) ^ 2)) * ((-8) ^ h * (h.factorial : ZMod ((2 * h + 1) ^ 2))) := by
    rw [e8]
    linear_combination hO2
  have h2 := hOu.mul_left_cancel h1
  have h3 : (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (Nat.centralBinom h : ZMod ((2 * h + 1) ^ 2)) =
      (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (-16) ^ h := by
    have hc := congrArg (Nat.cast : ℕ → ZMod ((2 * h + 1) ^ 2)) hmain
    push_cast at hc
    rw [hc, h2, e16]
    ring
  exact hfu.mul_left_cancel h3

theorem ratio (h : ℕ) : ∀ j, j ≤ h →
    Nat.centralBinom (h - j) * P4 (2 * h + 1) j = Nat.centralBinom h * P1 (2 * h + 1) j := by
  intro j
  induction j with
  | zero =>
    intro _
    show Nat.centralBinom (h - 0) * 1 = Nat.centralBinom h * 1
    rw [Nat.sub_zero]
  | succ j ih =>
    intro hj
    obtain ⟨m, hm⟩ : ∃ m, h - j = m + 1 := ⟨h - j - 1, by omega⟩
    have hm' : h - (j + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm] at ih'
    have e := Nat.succ_mul_centralBinom_succ m
    have e1 : 2 * h + 1 - 2 - 2 * j = 2 * m + 1 := by omega
    have e2 : 2 * h + 1 - 1 - 2 * j = 2 * m + 2 := by omega
    have s4 : P4 (2 * h + 1) (j + 1) = P4 (2 * h + 1) j * (4 * (2 * h + 1 - 2 - 2 * j)) := rfl
    have s1 : P1 (2 * h + 1) (j + 1) = P1 (2 * h + 1) j * (2 * h + 1 - 1 - 2 * j) := rfl
    rw [hm', s4, s1, e1, e2]
    calc Nat.centralBinom m * (P4 (2 * h + 1) j * (4 * (2 * m + 1)))
        = 2 * P4 (2 * h + 1) j * (2 * (2 * m + 1) * Nat.centralBinom m) := by ring
      _ = 2 * P4 (2 * h + 1) j * ((m + 1) * Nat.centralBinom (m + 1)) := by rw [e]
      _ = (2 * m + 2) * (Nat.centralBinom (m + 1) * P4 (2 * h + 1) j) := by ring
      _ = (2 * m + 2) * (Nat.centralBinom h * P1 (2 * h + 1) j) := by rw [ih']
      _ = Nat.centralBinom h * (P1 (2 * h + 1) j * (2 * m + 2)) := by ring

/-- second order: the congruence modulo `q ^ 2` passes the test `so` -/
theorem so_spec (h j : ℕ) (hp : (2 * h + 1).Prime) (hj : j ≤ h)
    (hm : Nat.centralBinom (h - j) ≡ 2 [MOD (2 * h + 1) ^ 2]) : so (2 * h + 1) j = true := by
  have hh : (2 * h + 1) / 2 = h := by omega
  have hr := congrArg (Nat.cast : ℕ → ZMod ((2 * h + 1) ^ 2)) (ratio h j hj)
  push_cast at hr
  have hc2 : ((Nat.centralBinom (h - j) : ℕ) : ZMod ((2 * h + 1) ^ 2)) = 2 := by
    have h' := (ZMod.natCast_eq_natCast_iff _ 2 _).mpr hm
    exact_mod_cast h'
  rw [hc2, morley h hp] at hr
  unfold so
  rw [hh]
  split_ifs with hb hpar
  · have hpm : powMod ((2 * h + 1) ^ 2) 128 16 h 1 = 16 ^ h % (2 * h + 1) ^ 2 := by
      rw [powMod_eq _ 128 16 h 1 (by omega), one_mul]
    rw [beq_iff_eq, hpm]
    have he : Even h := Nat.even_iff.mpr hpar
    rw [he.neg_pow] at hr
    have hnat : ((2 * P4 (2 * h + 1) j : ℕ) : ZMod ((2 * h + 1) ^ 2)) =
        ((16 ^ h * P1 (2 * h + 1) j : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
      push_cast
      exact hr
    rw [ZMod.natCast_eq_natCast_iff'] at hnat
    rw [hnat]
    exact ((Nat.mod_modEq (16 ^ h) _).mul_right _).symm
  · have hpm : powMod ((2 * h + 1) ^ 2) 128 16 h 1 = 16 ^ h % (2 * h + 1) ^ 2 := by
      rw [powMod_eq _ 128 16 h 1 (by omega), one_mul]
    rw [beq_iff_eq, hpm]
    have ho : Odd h := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_pow] at hr
    have hnat : ((2 * P4 (2 * h + 1) j + 16 ^ h * P1 (2 * h + 1) j : ℕ) :
        ZMod ((2 * h + 1) ^ 2)) = 0 := by
      push_cast
      linear_combination hr
    rw [ZMod.natCast_eq_zero_iff] at hnat
    have h1 : (2 * P4 (2 * h + 1) j + 16 ^ h * P1 (2 * h + 1) j) % (2 * h + 1) ^ 2 = 0 :=
      Nat.mod_eq_zero_of_dvd hnat
    have h2 : 2 * P4 (2 * h + 1) j + 16 ^ h % (2 * h + 1) ^ 2 * P1 (2 * h + 1) j ≡
        2 * P4 (2 * h + 1) j + 16 ^ h * P1 (2 * h + 1) j [MOD (2 * h + 1) ^ 2] :=
      ((Nat.mod_modEq (16 ^ h) _).mul_right _).add_left _
    unfold Nat.ModEq at h2
    exact h2.trans h1
  · rfl

/-! ### primes -/

theorem sp2 : Nat.Prime 2 := by norm_num

theorem sp3 : Nat.Prime 3 := by norm_num

theorem sp5 : Nat.Prime 5 := by norm_num

theorem sp7 : Nat.Prime 7 := by norm_num

theorem sp11 : Nat.Prime 11 := by norm_num

theorem sp13 : Nat.Prime 13 := by norm_num

theorem sp17 : Nat.Prime 17 := by norm_num

theorem sp19 : Nat.Prime 19 := by norm_num

theorem sp23 : Nat.Prime 23 := by norm_num

theorem sp29 : Nat.Prime 29 := by norm_num

theorem sp31 : Nat.Prime 31 := by norm_num

theorem sp37 : Nat.Prime 37 := by norm_num

theorem sp41 : Nat.Prime 41 := by norm_num

theorem sp43 : Nat.Prime 43 := by norm_num

theorem sp47 : Nat.Prime 47 := by norm_num

theorem sp53 : Nat.Prime 53 := by norm_num

theorem sp59 : Nat.Prime 59 := by norm_num

theorem sp71 : Nat.Prime 71 := by norm_num

theorem sp73 : Nat.Prime 73 := by norm_num

theorem sp79 : Nat.Prime 79 := by norm_num

theorem sp83 : Nat.Prime 83 := by norm_num

theorem sp107 : Nat.Prime 107 := by norm_num

theorem sp109 : Nat.Prime 109 := by norm_num

theorem sp127 : Nat.Prime 127 := by norm_num

theorem sp137 : Nat.Prime 137 := by norm_num

theorem sp139 : Nat.Prime 139 := by norm_num

theorem sp163 : Nat.Prime 163 := by norm_num

theorem sp167 : Nat.Prime 167 := by norm_num

theorem sp191 : Nat.Prime 191 := by norm_num

theorem sp197 : Nat.Prime 197 := by norm_num

theorem sp227 : Nat.Prime 227 := by norm_num

theorem sp281 : Nat.Prime 281 := by norm_num

theorem sp293 : Nat.Prime 293 := by norm_num

theorem sp311 : Nat.Prime 311 := by norm_num

theorem sp331 : Nat.Prime 331 := by norm_num

theorem sp349 : Nat.Prime 349 := by norm_num

theorem sp449 : Nat.Prime 449 := by norm_num

theorem sp557 : Nat.Prime 557 := by norm_num

theorem sp571 : Nat.Prime 571 := by norm_num

theorem sp601 : Nat.Prime 601 := by norm_num

theorem sp619 : Nat.Prime 619 := by norm_num

theorem sp823 : Nat.Prime 823 := by norm_num

theorem sp1019 : Nat.Prime 1019 := by norm_num

theorem sp1091 : Nat.Prime 1091 := by norm_num

theorem sp1097 : Nat.Prime 1097 := by norm_num

theorem sp1123 : Nat.Prime 1123 := by norm_num

theorem sp1259 : Nat.Prime 1259 := by norm_num

theorem sp1427 : Nat.Prime 1427 := by norm_num

theorem sp1487 : Nat.Prime 1487 := by norm_num

theorem sp1499 : Nat.Prime 1499 := by norm_num

theorem sp1531 : Nat.Prime 1531 := by norm_num

theorem sp1613 : Nat.Prime 1613 := by norm_num

theorem sp1621 : Nat.Prime 1621 := by norm_num

theorem sp1987 : Nat.Prime 1987 := by norm_num

theorem sp2143 : Nat.Prime 2143 := by norm_num

theorem sp2161 : Nat.Prime 2161 := by norm_num

theorem sp2269 : Nat.Prime 2269 := by norm_num

theorem sp2521 : Nat.Prime 2521 := by norm_num

theorem sp2633 : Nat.Prime 2633 := by norm_num

theorem sp2713 : Nat.Prime 2713 := by norm_num

theorem sp3049 : Nat.Prime 3049 := by norm_num

theorem sp3767 : Nat.Prime 3767 := by norm_num

theorem sp5297 : Nat.Prime 5297 := by norm_num

theorem sp5419 : Nat.Prime 5419 := by norm_num

theorem sp5483 : Nat.Prime 5483 := by norm_num

theorem sp8011 : Nat.Prime 8011 := by norm_num

theorem sp8171 : Nat.Prime 8171 := by norm_num

theorem sp9601 : Nat.Prime 9601 := by norm_num

theorem sp10193 : Nat.Prime 10193 := by norm_num

theorem sp10613 : Nat.Prime 10613 := by norm_num

theorem sp15073 : Nat.Prime 15073 := by norm_num

theorem sp16477 : Nat.Prime 16477 := by norm_num

theorem sp17599 : Nat.Prime 17599 := by norm_num

theorem sp26317 : Nat.Prime 26317 := by norm_num

theorem sp26669 : Nat.Prime 26669 := by norm_num

theorem sp31817 : Nat.Prime 31817 := by norm_num

theorem sp47387 : Nat.Prime 47387 := by norm_num

theorem sp50093 : Nat.Prime 50093 := by norm_num

theorem sp51239 : Nat.Prime 51239 := by norm_num

theorem pr137909 : Nat.Prime 137909 :=
  prime_of_lucasOK 137909 2 [(2, 2), (23, 1), (1499, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp23 (fs_cons sp1499 fs_nil)))

theorem pr171827 : Nat.Prime 171827 :=
  prime_of_lucasOK 171827 2 [(2, 1), (53, 1), (1621, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp53 (fs_cons sp1621 fs_nil)))

theorem pr173743 : Nat.Prime 173743 :=
  prime_of_lucasOK 173743 3 [(2, 1), (3, 1), (23, 1), (1259, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp23 (fs_cons sp1259 fs_nil))))

theorem pr250043 : Nat.Prime 250043 :=
  prime_of_lucasOK 250043 2 [(2, 1), (13, 1), (59, 1), (163, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp59 (fs_cons sp163 fs_nil))))

theorem pr254537 : Nat.Prime 254537 :=
  prime_of_lucasOK 254537 3 [(2, 3), (31817, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp31817 fs_nil))

theorem pr285533 : Nat.Prime 285533 :=
  prime_of_lucasOK 285533 2 [(2, 2), (13, 1), (17, 2), (19, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp17 (fs_cons sp19 fs_nil))))

theorem pr354253 : Nat.Prime 354253 :=
  prime_of_lucasOK 354253 2 [(2, 2), (3, 1), (53, 1), (557, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp53 (fs_cons sp557 fs_nil))))

theorem pr526291 : Nat.Prime 526291 :=
  prime_of_lucasOK 526291 3 [(2, 1), (3, 1), (5, 1), (53, 1), (331, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp53 (fs_cons sp331 fs_nil)))))

theorem pr589793 : Nat.Prime 589793 :=
  prime_of_lucasOK 589793 3 [(2, 5), (7, 1), (2633, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp2633 fs_nil)))

theorem pr618593 : Nat.Prime 618593 :=
  prime_of_lucasOK 618593 3 [(2, 5), (13, 1), (1487, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp1487 fs_nil)))

theorem pr789511 : Nat.Prime 789511 :=
  prime_of_lucasOK 789511 7 [(2, 1), (3, 1), (5, 1), (26317, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp26317 fs_nil))))

theorem pr1173173 : Nat.Prime 1173173 :=
  prime_of_lucasOK 1173173 2 [(2, 2), (7, 1), (11, 1), (13, 1), (293, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp11 (fs_cons sp13 (fs_cons sp293 fs_nil)))))

theorem pr2346347 : Nat.Prime 2346347 :=
  prime_of_lucasOK 2346347 2 [(2, 1), (1173173, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr1173173 fs_nil))

theorem pr2902777 : Nat.Prime 2902777 :=
  prime_of_lucasOK 2902777 5 [(2, 3), (3, 1), (79, 1), (1531, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp79 (fs_cons sp1531 fs_nil))))

theorem pr3025241 : Nat.Prime 3025241 :=
  prime_of_lucasOK 3025241 3 [(2, 3), (5, 1), (53, 1), (1427, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp53 (fs_cons sp1427 fs_nil))))

theorem pr3908711 : Nat.Prime 3908711 :=
  prime_of_lucasOK 3908711 7 [(2, 1), (5, 1), (13, 1), (107, 1), (281, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp13 (fs_cons sp107 (fs_cons sp281 fs_nil)))))

theorem pr4130003 : Nat.Prime 4130003 :=
  prime_of_lucasOK 4130003 2 [(2, 1), (137, 1), (15073, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp137 (fs_cons sp15073 fs_nil)))

theorem pr4709401 : Nat.Prime 4709401 :=
  prime_of_lucasOK 4709401 13 [(2, 3), (3, 1), (5, 2), (47, 1), (167, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp47 (fs_cons sp167 fs_nil)))))

theorem pr8502073 : Nat.Prime 8502073 :=
  prime_of_lucasOK 8502073 10 [(2, 3), (3, 1), (354253, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr354253 fs_nil)))

theorem pr17721787 : Nat.Prime 17721787 :=
  prime_of_lucasOK 17721787 2 [(2, 1), (3, 1), (17, 1), (173743, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp17 (fs_cons pr173743 fs_nil))))

theorem pr18770777 : Nat.Prime 18770777 :=
  prime_of_lucasOK 18770777 3 [(2, 3), (2346347, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr2346347 fs_nil))

theorem pr52732723 : Nat.Prime 52732723 :=
  prime_of_lucasOK 52732723 2 [(2, 1), (3, 1), (7, 2), (83, 1), (2161, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons sp83 (fs_cons sp2161 fs_nil)))))

theorem pr70761287 : Nat.Prime 70761287 :=
  prime_of_lucasOK 70761287 5 [(2, 1), (139, 1), (254537, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp139 (fs_cons pr254537 fs_nil)))

theorem pr90485359 : Nat.Prime 90485359 :=
  prime_of_lucasOK 90485359 6 [(2, 1), (3, 1), (23, 1), (601, 1), (1091, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp23 (fs_cons sp601 (fs_cons sp1091 fs_nil)))))

theorem pr156653479 : Nat.Prime 156653479 :=
  prime_of_lucasOK 156653479 3 [(2, 1), (3, 2), (31, 1), (53, 1), (5297, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp31 (fs_cons sp53 (fs_cons sp5297 fs_nil)))))

theorem pr200111969 : Nat.Prime 200111969 :=
  prime_of_lucasOK 200111969 3 [(2, 5), (7, 1), (293, 1), (3049, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp293 (fs_cons sp3049 fs_nil))))

theorem pr226051249 : Nat.Prime 226051249 :=
  prime_of_lucasOK 226051249 11 [(2, 4), (3, 1), (4709401, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr4709401 fs_nil)))

theorem pr258347039 : Nat.Prime 258347039 :=
  prime_of_lucasOK 258347039 11 [(2, 1), (2521, 1), (51239, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp2521 (fs_cons sp51239 fs_nil)))

theorem pr400039681 : Nat.Prime 400039681 :=
  prime_of_lucasOK 400039681 11 [(2, 8), (3, 1), (5, 1), (19, 1), (5483, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp19 (fs_cons sp5483 fs_nil)))))

theorem pr885275137 : Nat.Prime 885275137 :=
  prime_of_lucasOK 885275137 5 [(2, 9), (3, 3), (17, 1), (3767, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp17 (fs_cons sp3767 fs_nil))))

theorem pr1143541099 : Nat.Prime 1143541099 :=
  prime_of_lucasOK 1143541099 7 [(2, 1), (3, 3), (7, 1), (3025241, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons pr3025241 fs_nil))))

theorem pr1628736463 : Nat.Prime 1628736463 :=
  prime_of_lucasOK 1628736463 3 [(2, 1), (3, 2), (90485359, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr90485359 fs_nil)))

theorem pr2885360339 : Nat.Prime 2885360339 :=
  prime_of_lucasOK 2885360339 2 [(2, 1), (7, 1), (71, 1), (2902777, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp71 (fs_cons pr2902777 fs_nil))))

theorem pr11016785833 : Nat.Prime 11016785833 :=
  prime_of_lucasOK 11016785833 5 [(2, 3), (3, 1), (13, 1), (2143, 1), (16477, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp13 (fs_cons sp2143 (fs_cons sp16477 fs_nil)))))

theorem pr11887896217 : Nat.Prime 11887896217 :=
  prime_of_lucasOK 11887896217 5 [(2, 3), (3, 1), (7, 1), (70761287, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons pr70761287 fs_nil))))

theorem pr18307419751 : Nat.Prime 18307419751 :=
  prime_of_lucasOK 18307419751 17 [(2, 1), (3, 2), (5, 3), (59, 1), (137909, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp59 (fs_cons pr137909 fs_nil)))))

theorem pr22409396279 : Nat.Prime 22409396279 :=
  prime_of_lucasOK 22409396279 7 [(2, 1), (2713, 1), (4130003, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp2713 (fs_cons pr4130003 fs_nil)))

theorem pr39129705697 : Nat.Prime 39129705697 :=
  prime_of_lucasOK 39129705697 10 [(2, 5), (3, 1), (23, 1), (17721787, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp23 (fs_cons pr17721787 fs_nil))))

theorem pr44818792559 : Nat.Prime 44818792559 :=
  prime_of_lucasOK 44818792559 7 [(2, 1), (22409396279, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr22409396279 fs_nil))

theorem pr47551584869 : Nat.Prime 47551584869 :=
  prime_of_lucasOK 47551584869 2 [(2, 2), (11887896217, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr11887896217 fs_nil))

theorem pr280156756601 : Nat.Prime 280156756601 :=
  prime_of_lucasOK 280156756601 3 [(2, 3), (5, 2), (7, 1), (200111969, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp7 (fs_cons pr200111969 fs_nil))))

theorem pr501781600261 : Nat.Prime 501781600261 :=
  prime_of_lucasOK 501781600261 10 [(2, 2), (3, 2), (5, 1), (311, 1), (1097, 1), (8171, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp311 (fs_cons sp1097 (fs_cons sp8171 fs_nil))))))

theorem pr1176584550377 : Nat.Prime 1176584550377 :=
  prime_of_lucasOK 1176584550377 3 [(2, 3), (191, 1), (197, 1), (3908711, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp191 (fs_cons sp197 (fs_cons pr3908711 fs_nil))))

theorem pr1788923410181 : Nat.Prime 1788923410181 :=
  prime_of_lucasOK 1788923410181 2 [(2, 2), (5, 1), (31, 1), (2885360339, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp31 (fs_cons pr2885360339 fs_nil))))

theorem pr2232110534839 : Nat.Prime 2232110534839 :=
  prime_of_lucasOK 2232110534839 3 [(2, 1), (3, 1), (619, 1), (1019, 1), (589793, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp619 (fs_cons sp1019 (fs_cons pr589793 fs_nil)))))

theorem pr5659236413267 : Nat.Prime 5659236413267 :=
  prime_of_lucasOK 5659236413267 2 [(2, 1), (571, 1), (8011, 1), (618593, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp571 (fs_cons sp8011 (fs_cons pr618593 fs_nil))))

theorem pr67979089586879 : Nat.Prime 67979089586879 :=
  prime_of_lucasOK 67979089586879 7 [(2, 1), (19, 1), (1788923410181, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp19 (fs_cons pr1788923410181 fs_nil)))

theorem pr83015661357127 : Nat.Prime 83015661357127 :=
  prime_of_lucasOK 83015661357127 3 [(2, 1), (3, 3), (17, 1), (171827, 1), (526291, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp17 (fs_cons pr171827 (fs_cons pr526291 fs_nil)))))

theorem pr1450399308279791 : Nat.Prime 1450399308279791 :=
  prime_of_lucasOK 1450399308279791 7 [(2, 1), (5, 1), (11, 1), (250043, 1), (52732723, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp11 (fs_cons pr250043 (fs_cons pr52732723 fs_nil)))))

theorem pr1012378717179294119 : Nat.Prime 1012378717179294119 :=
  prime_of_lucasOK 1012378717179294119 7 [(2, 1), (349, 1), (1450399308279791, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp349 (fs_cons pr1450399308279791 fs_nil)))

theorem pr14057276972263931371751 : Nat.Prime 14057276972263931371751 :=
  prime_of_lucasOK 14057276972263931371751 7 [(2, 1), (5, 3), (47, 1), (17599, 1), (67979089586879, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp47 (fs_cons sp17599 (fs_cons pr67979089586879 fs_nil)))))

/-! ### the cases -/

lemma case0 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 0) (h7 : 2 * 0 + 7 ≤ q)
    (hpar : (q / 2 - 0) % 2 = 1) (hso : so q 0 = true) : False := by
  have hprod : ([3] : List ℕ).prod = Dn 0 := by decide +kernel
  have hall : ([3] : List ℕ).all (okp 0) = true := by decide +kernel
  have hmem : q ∈ ([3] : List ℕ) :=
    mem_of_dvd hq (np_cons sp3 np_nil) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case1 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 1) (h7 : 2 * 1 + 7 ≤ q)
    (hpar : (q / 2 - 1) % 2 = 1) (hso : so q 1 = true) : False := by
  have hprod : ([2, 3, 5] : List ℕ).prod = Dn 1 := by decide +kernel
  have hall : ([2, 3, 5] : List ℕ).all (okp 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 5] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp5 np_nil))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case2 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 2) (h7 : 2 * 2 + 7 ≤ q)
    (hpar : (q / 2 - 2) % 2 = 1) (hso : so q 2 = true) : False := by
  have hprod : ([2, 7, 37] : List ℕ).prod = Dn 2 := by decide +kernel
  have hall : ([2, 7, 37] : List ℕ).all (okp 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 7, 37] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp7 (np_cons sp37 np_nil))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case3 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 3) (h7 : 2 * 3 + 7 ≤ q)
    (hpar : (q / 2 - 3) % 2 = 1) (hso : so q 3 = true) : False := by
  have hprod : ([2, 2, 3, 3, 227] : List ℕ).prod = Dn 3 := by decide +kernel
  have hall : ([2, 2, 3, 3, 227] : List ℕ).all (okp 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 227] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp227 np_nil))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case4 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 4) (h7 : 2 * 4 + 7 ≤ q)
    (hpar : (q / 2 - 4) % 2 = 1) (hso : so q 4 = true) : False := by
  have hprod : ([2, 3, 11, 1987] : List ℕ).prod = Dn 4 := by decide +kernel
  have hall : ([2, 3, 11, 1987] : List ℕ).all (okp 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 11, 1987] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp11 (np_cons sp1987 np_nil)))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case5 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 5) (h7 : 2 * 5 + 7 ≤ q)
    (hpar : (q / 2 - 5) % 2 = 1) (hso : so q 5 = true) : False := by
  have hprod : ([2, 2, 5, 5, 13, 1613] : List ℕ).prod = Dn 5 := by decide +kernel
  have hall : ([2, 2, 5, 5, 13, 1613] : List ℕ).all (okp 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 5, 5, 13, 1613] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp13 (np_cons sp1613 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case6 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 6) (h7 : 2 * 6 + 7 ≤ q)
    (hpar : (q / 2 - 6) % 2 = 1) (hso : so q 6 = true) : False := by
  have hprod : ([2, 2, 823, 10193] : List ℕ).prod = Dn 6 := by decide +kernel
  have hall : ([2, 2, 823, 10193] : List ℕ).all (okp 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 823, 10193] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp823 (np_cons sp10193 np_nil)))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case7 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 7) (h7 : 2 * 7 + 7 ≤ q)
    (hpar : (q / 2 - 7) % 2 = 1) (hso : so q 7 = true) : False := by
  have hprod : ([2, 2, 2, 5, 17, 789511] : List ℕ).prod = Dn 7 := by decide +kernel
  have hall : ([2, 2, 2, 5, 17, 789511] : List ℕ).all (okp 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 17, 789511] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp17 (np_cons pr789511 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case8 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 8) (h7 : 2 * 8 + 7 ≤ q)
    (hpar : (q / 2 - 8) % 2 = 1) (hso : so q 8 = true) : False := by
  have hprod : ([2, 19, 226051249] : List ℕ).prod = Dn 8 := by decide +kernel
  have hall : ([2, 19, 226051249] : List ℕ).all (okp 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 19, 226051249] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp19 (np_cons pr226051249 np_nil))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case9 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 9) (h7 : 2 * 9 + 7 ≤ q)
    (hpar : (q / 2 - 9) % 2 = 1) (hso : so q 9 = true) : False := by
  have hprod : ([2, 2, 3, 3, 37, 53, 73, 26669] : List ℕ).prod = Dn 9 := by decide +kernel
  have hall : ([2, 2, 3, 3, 37, 53, 73, 26669] : List ℕ).all (okp 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 37, 53, 73, 26669] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp37 (np_cons sp53 (np_cons sp73 (np_cons sp26669 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case10 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 10) (h7 : 2 * 10 + 7 ≤ q)
    (hpar : (q / 2 - 10) % 2 = 1) (hso : so q 10 = true) : False := by
  have hprod : ([2, 2, 3, 3, 3, 23, 885275137] : List ℕ).prod = Dn 10 := by decide +kernel
  have hall : ([2, 2, 3, 3, 3, 23, 885275137] : List ℕ).all (okp 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 3, 23, 885275137] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3 (np_cons sp23 (np_cons pr885275137 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case11 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 11) (h7 : 2 * 11 + 7 ≤ q)
    (hpar : (q / 2 - 11) % 2 = 1) (hso : so q 11 = true) : False := by
  have hprod : ([2, 2, 2, 5, 5, 1123, 156653479] : List ℕ).prod = Dn 11 := by decide +kernel
  have hall : ([2, 2, 2, 5, 5, 1123, 156653479] : List ℕ).all (okp 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 5, 1123, 156653479] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp1123 (np_cons pr156653479 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case12 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 12) (h7 : 2 * 12 + 7 ≤ q)
    (hpar : (q / 2 - 12) % 2 = 1) (hso : so q 12 = true) : False := by
  have hprod : ([2, 2, 3, 3, 9601, 1628736463] : List ℕ).prod = Dn 12 := by decide +kernel
  have hall : ([2, 2, 3, 3, 9601, 1628736463] : List ℕ).all (okp 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 9601, 1628736463] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp9601 (np_cons pr1628736463 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case13 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 13) (h7 : 2 * 13 + 7 ≤ q)
    (hpar : (q / 2 - 13) % 2 = 1) (hso : so q 13 = true) : False := by
  have hprod : ([2, 2, 2, 3, 29, 50093, 258347039] : List ℕ).prod = Dn 13 := by decide +kernel
  have hall : ([2, 2, 2, 3, 29, 50093, 258347039] : List ℕ).all (okp 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 29, 50093, 258347039] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp29 (np_cons sp50093 (np_cons pr258347039 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case14 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 14) (h7 : 2 * 14 + 7 ≤ q)
    (hpar : (q / 2 - 14) % 2 = 1) (hso : so q 14 = true) : False := by
  have hprod : ([2, 2, 2, 7, 31, 83015661357127] : List ℕ).prod = Dn 14 := by decide +kernel
  have hall : ([2, 2, 2, 7, 31, 83015661357127] : List ℕ).all (okp 14) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 7, 31, 83015661357127] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp31 (np_cons pr83015661357127 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case15 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 15) (h7 : 2 * 15 + 7 ≤ q)
    (hpar : (q / 2 - 15) % 2 = 1) (hso : so q 15 = true) : False := by
  have hprod : ([2, 2, 2, 2, 53, 5419, 501781600261] : List ℕ).prod = Dn 15 := by decide +kernel
  have hall : ([2, 2, 2, 2, 53, 5419, 501781600261] : List ℕ).all (okp 15) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 53, 5419, 501781600261] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp53 (np_cons sp5419 (np_cons pr501781600261 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case16 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 16) (h7 : 2 * 16 + 7 ≤ q)
    (hpar : (q / 2 - 16) % 2 = 1) (hso : so q 16 = true) : False := by
  have hprod : ([2, 53, 73, 1123, 10613, 400039681] : List ℕ).prod = Dn 16 := by decide +kernel
  have hall : ([2, 53, 73, 1123, 10613, 400039681] : List ℕ).all (okp 16) = true := by decide +kernel
  have hmem : q ∈ ([2, 53, 73, 1123, 10613, 400039681] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp53 (np_cons sp73 (np_cons sp1123 (np_cons sp10613 (np_cons pr400039681 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case17 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 17) (h7 : 2 * 17 + 7 ≤ q)
    (hpar : (q / 2 - 17) % 2 = 1) (hso : so q 17 = true) : False := by
  have hprod : ([2, 2, 7, 37, 109, 285533, 18307419751] : List ℕ).prod = Dn 17 := by decide +kernel
  have hall : ([2, 2, 7, 37, 109, 285533, 18307419751] : List ℕ).all (okp 17) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 7, 37, 109, 285533, 18307419751] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp37 (np_cons sp109 (np_cons pr285533 (np_cons pr18307419751 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case18 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 18) (h7 : 2 * 18 + 7 ≤ q)
    (hpar : (q / 2 - 18) % 2 = 1) (hso : so q 18 = true) : False := by
  have hprod : ([2, 2, 449, 18770777, 280156756601] : List ℕ).prod = Dn 18 := by decide +kernel
  have hall : ([2, 2, 449, 18770777, 280156756601] : List ℕ).all (okp 18) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 449, 18770777, 280156756601] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp449 (np_cons pr18770777 (np_cons pr280156756601 np_nil))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case19 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 19) (h7 : 2 * 19 + 7 ≤ q)
    (hpar : (q / 2 - 19) % 2 = 1) (hso : so q 19 = true) : False := by
  have hprod : ([2, 2, 2, 41, 47387, 8502073, 1143541099] : List ℕ).prod = Dn 19 := by decide +kernel
  have hall : ([2, 2, 2, 41, 47387, 8502073, 1143541099] : List ℕ).all (okp 19) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 41, 47387, 8502073, 1143541099] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp41 (np_cons sp47387 (np_cons pr8502073 (np_cons pr1143541099 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case20 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 20) (h7 : 2 * 20 + 7 ≤ q)
    (hpar : (q / 2 - 20) % 2 = 1) (hso : so q 20 = true) : False := by
  have hprod : ([2, 2, 43, 14057276972263931371751] : List ℕ).prod = Dn 20 := by decide +kernel
  have hall : ([2, 2, 43, 14057276972263931371751] : List ℕ).all (okp 20) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 43, 14057276972263931371751] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp43 (np_cons pr14057276972263931371751 np_nil)))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case21 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 21) (h7 : 2 * 21 + 7 ≤ q)
    (hpar : (q / 2 - 21) % 2 = 1) (hso : so q 21 = true) : False := by
  have hprod : ([2, 2, 2, 2269, 44818792559, 47551584869] : List ℕ).prod = Dn 21 := by decide +kernel
  have hall : ([2, 2, 2, 2269, 44818792559, 47551584869] : List ℕ).all (okp 21) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2269, 44818792559, 47551584869] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2269 (np_cons pr44818792559 (np_cons pr47551584869 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case22 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 22) (h7 : 2 * 22 + 7 ≤ q)
    (hpar : (q / 2 - 22) % 2 = 1) (hso : so q 22 = true) : False := by
  have hprod : ([2, 2, 2, 47, 127, 11016785833, 1176584550377] : List ℕ).prod = Dn 22 := by decide +kernel
  have hall : ([2, 2, 2, 47, 127, 11016785833, 1176584550377] : List ℕ).all (okp 22) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 47, 127, 11016785833, 1176584550377] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp47 (np_cons sp127 (np_cons pr11016785833 (np_cons pr1176584550377 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case23 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 23) (h7 : 2 * 23 + 7 ≤ q)
    (hpar : (q / 2 - 23) % 2 = 1) (hso : so q 23 = true) : False := by
  have hprod : ([2, 2, 2, 2, 7, 7, 2232110534839, 5659236413267] : List ℕ).prod = Dn 23 := by decide +kernel
  have hall : ([2, 2, 2, 2, 7, 7, 2232110534839, 5659236413267] : List ℕ).all (okp 23) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 7, 7, 2232110534839, 5659236413267] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp7 (np_cons pr2232110534839 (np_cons pr5659236413267 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

lemma case24 (q : ℕ) (hq : q.Prime) (hd : q ∣ Dn 24) (h7 : 2 * 24 + 7 ≤ q)
    (hpar : (q / 2 - 24) % 2 = 1) (hso : so q 24 = true) : False := by
  have hprod : ([2, 2, 39129705697, 1012378717179294119] : List ℕ).prod = Dn 24 := by decide +kernel
  have hall : ([2, 2, 39129705697, 1012378717179294119] : List ℕ).all (okp 24) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 39129705697, 1012378717179294119] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons pr39129705697 (np_cons pr1012378717179294119 np_nil)))) (by rw [hprod]; exact hd)
  exact okp_false h7 hpar hso (List.all_eq_true.mp hall q hmem)

/-- the family: a single-digit cofactor within 24 of `q / 2` fails modulo `q ^ 2` -/
theorem family (q c : ℕ) (hq : q.Prime) (hodd : Odd c) (h1 : 1 < c) (h2c : 2 * c < q)
    (hj : q / 2 - c ≤ 24) : ¬ Nat.centralBinom c ≡ 2 [MOD q ^ 2] := by
  intro hm
  have hc : c % 2 = 1 := Nat.odd_iff.mp hodd
  have hq2 : q ≠ 2 := by omega
  have hm1 : Nat.centralBinom c ≡ 2 [MOD q] := hm.of_dvd (dvd_pow_self q (by norm_num))
  have hd := first_order q c hq hq2 hc h2c hm1
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  obtain ⟨h, rfl⟩ : ∃ h, q = 2 * h + 1 := ⟨q / 2, by omega⟩
  have hh : (2 * h + 1) / 2 = h := by omega
  rw [hh] at hd hj
  obtain ⟨j, hjdef⟩ : ∃ j, j = h - c := ⟨_, rfl⟩
  rw [← hjdef] at hd hj
  have hcj : h - j = c := by omega
  have hso : so (2 * h + 1) j = true := so_spec h j hq (by omega) (by rw [hcj]; exact hm)
  have h7 : 2 * j + 7 ≤ 2 * h + 1 := by omega
  have hpar : ((2 * h + 1) / 2 - j) % 2 = 1 := by rw [hh, hcj]; exact hc
  interval_cases j
  exacts [case0 _ hq hd h7 hpar hso,
    case1 _ hq hd h7 hpar hso,
    case2 _ hq hd h7 hpar hso,
    case3 _ hq hd h7 hpar hso,
    case4 _ hq hd h7 hpar hso,
    case5 _ hq hd h7 hpar hso,
    case6 _ hq hd h7 hpar hso,
    case7 _ hq hd h7 hpar hso,
    case8 _ hq hd h7 hpar hso,
    case9 _ hq hd h7 hpar hso,
    case10 _ hq hd h7 hpar hso,
    case11 _ hq hd h7 hpar hso,
    case12 _ hq hd h7 hpar hso,
    case13 _ hq hd h7 hpar hso,
    case14 _ hq hd h7 hpar hso,
    case15 _ hq hd h7 hpar hso,
    case16 _ hq hd h7 hpar hso,
    case17 _ hq hd h7 hpar hso,
    case18 _ hq hd h7 hpar hso,
    case19 _ hq hd h7 hpar hso,
    case20 _ hq hd h7 hpar hso,
    case21 _ hq hd h7 hpar hso,
    case22 _ hq hd h7 hpar hso,
    case23 _ hq hd h7 hpar hso,
    case24 _ hq hd h7 hpar hso]

end NearHalf

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro q c hq hodd h1 h2c hj
  exact NearHalf.family q c hq hodd h1 h2c hj
