import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R1
-- Credit: @adammcarter
-- Builds on the reduction and the merged 1..30 proof by Pampasgras, whose method this extends.
-- Finite settlement for 30 < n <= 70. For each n the least candidate is the explicit term a(n),
-- a near-repunit with n - 1 digits 1. Primality: recursive Lucas (Pratt) certificates, checked by
-- kernel evaluation of a modular exponentiation that eats eight exponent bits per step.
-- Minimality: a digit list of length n with n - 1 equal entries is a constant list with one entry
-- reset. A size bound shows only the values listed in vals can lie between 10 ^ (n - 1) and a(n),
-- and each of those is shown composite by an explicit divisor.

namespace A241100Big
open OMA.S_oeis_a241100

/-- a ^ e % m, consuming eight bits of e per step (fuel steps). -/
def powW (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e => cond (Nat.beq e 0) (1 % m)
      (powW m a fuel (e / 256) ^ 256 % m * (a ^ (e % 256) % m) % m)

theorem powW_eq (m a : ℕ) : ∀ fuel e, e < 256 ^ fuel → powW m a fuel e = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this; simp [powW]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [powW]
    · have hb : Nat.beq e 0 = false := by
        cases hc : Nat.beq e 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) h0
      simp only [powW, hb, cond_false]
      rw [ih (e / 256) (by rw [pow_succ] at he; omega)]
      have he' : a ^ e = (a ^ (e / 256)) ^ 256 * a ^ (e % 256) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [he', ← Nat.pow_mod, ← Nat.mul_mod]

/-- Lucas primality certificate check: fs is the factorization of p - 1. -/
def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 256) && ((fs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    (powW p a 32 (p - 1) == 1) && fs.all (fun x => powW p a 32 ((p - 1) / x.1) != 1)

theorem prime_of_lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := h
  have : Fact (1 < p) := ⟨h2⟩
  have hpm : ∀ k, k ≤ p - 1 → powW p a 32 k = a ^ k % p := by
    intro k hk; exact powW_eq p a 32 k (by norm_num at hbig ⊢; omega)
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

/-- Decimal value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq (L : List ℕ) : ofD L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

/-- A list with at most one entry different from `d` is a constant list with one entry reset. -/
theorem list_struct (d : ℕ) : ∀ L : List ℕ, L.length ≤ L.count d + 1 →
    ∃ j ≤ L.length, ∃ e, (e ∈ L ∨ e = d) ∧ L = (List.replicate L.length d).set j e
  | [], _ => ⟨0, le_refl _, d, Or.inr rfl, rfl⟩
  | a :: t, h => by
    by_cases had : a = d
    · subst had
      have h' : t.length ≤ t.count a + 1 := by
        simp only [List.length_cons, List.count_cons_self] at h; omega
      obtain ⟨j, hj, e, he, ht⟩ := list_struct a t h'
      refine ⟨j + 1, by simp only [List.length_cons]; omega, e,
        he.imp_left (List.mem_cons_of_mem _), ?_⟩
      simp only [List.length_cons, List.replicate_succ, List.set_cons_succ]
      rw [← ht]
    · have hc : t.count d = t.length := by
        have := List.count_le_length (a := d) (l := t)
        simp only [List.length_cons, List.count_cons, beq_iff_eq, had, if_false, add_zero] at h
        omega
      have ht : t = List.replicate t.length d :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ((List.count_eq_length.mp hc) b hb).symm⟩
      refine ⟨0, Nat.zero_le _, a, Or.inl List.mem_cons_self, ?_⟩
      simp only [List.length_cons, List.replicate_succ, List.set_cons_zero]
      rw [← ht]


/-- Value of the constant digit list of length n with digit d. -/
def repV : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, d => d + 10 * repV n d

theorem ofD_rep (d : ℕ) : ∀ n, ofD (List.replicate n d) = repV n d
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, ofD, repV, ofD_rep d n]

theorem ofD_set_lt (d e : ℕ) : ∀ n j, j < n →
    ofD ((List.replicate n d).set j e) + d * 10 ^ j = repV n d + e * 10 ^ j
  | 0, j, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    simp only [List.replicate_succ, List.set_cons_zero, ofD, repV, pow_zero, mul_one]
    rw [ofD_rep]; omega
  | n + 1, j + 1, h => by
    have ih := ofD_set_lt d e n j (by omega)
    simp only [List.replicate_succ, List.set_cons_succ, ofD, repV, pow_succ]
    have h10 := congrArg (fun x => 10 * x) ih
    simp only [mul_add] at h10
    nlinarith [h10]

theorem ofD_set_ge (d e : ℕ) : ∀ n j, n ≤ j → ofD ((List.replicate n d).set j e) = repV n d
  | 0, _, _ => rfl
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, j + 1, h => by
    simp only [List.replicate_succ, List.set_cons_succ, ofD, repV]
    rw [ofD_set_ge d e n j (by omega)]

/-- Arithmetic value of the constant list with entry j reset to e. -/
def valF (n d j e : ℕ) : ℕ :=
  if j < n then d * (10 ^ n / 9) + e * 10 ^ j - d * 10 ^ j else d * (10 ^ n / 9)

theorem repV_one : ∀ n, 9 * repV n 1 + 1 = 10 ^ n
  | 0 => rfl
  | n + 1 => by
    have := repV_one n
    simp only [repV, pow_succ]
    omega

theorem repV_mul (d : ℕ) : ∀ n, repV n d = d * repV n 1
  | 0 => by simp [repV]
  | n + 1 => by
    simp only [repV, repV_mul d n]
    ring

theorem repV_eq (n d : ℕ) : repV n d = d * (10 ^ n / 9) := by
  rw [repV_mul]
  have := repV_one n
  congr 1
  omega

theorem ofD_set (n d j e : ℕ) : ofD ((List.replicate n d).set j e) = valF n d j e := by
  unfold valF
  rw [← repV_eq n d]
  split_ifs with h
  · have := ofD_set_lt d e n j h; omega
  · exact ofD_set_ge d e n j (by omega)


theorem not_prime_of_dvd {c w : ℕ} (h2 : 2 ≤ w) (hlt : w < c) (hd : c % w = 0) : ¬ c.Prime := by
  intro hc
  rcases hc.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

/-- The values that can fall in the window: digit 1 with an early entry reset, digit 1 with
an entry reset to 0, or any digit with the leading entry reset. -/
def vals (n J : ℕ) : List ℕ :=
  ((List.range (J + 1)).flatMap fun j => (List.range 10).map fun e => valF n 1 j e) ++
    ((List.range (n + 1)).map fun j => valF n 1 j 0) ++
    ((List.range 10).flatMap fun d => (List.range 10).map fun e => valF n d (n - 1) e)

/-- Walk the values; every value in the window [lo, p) consumes the next explicit divisor. -/
def goC (lo p : ℕ) (cs : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun c _ ih ws => cond (decide (c < lo) || decide (p ≤ c)) (ih ws)
      (List.rec (motive := fun _ => Bool) false
        (fun w ws' _ => decide (2 ≤ w) && decide (w < c) && c % w == 0 && ih ws') ws)) cs

theorem goC_sound (lo p : ℕ) : ∀ (cs ws : List ℕ), goC lo p cs ws = true →
    ∀ c ∈ cs, c < lo ∨ p ≤ c ∨ ¬ c.Prime := by
  intro cs
  induction cs with
  | nil => intro _ _ c hc; simp at hc
  | cons c cs ih =>
    intro ws h x hx
    have hstep : goC lo p (c :: cs) ws = cond (decide (c < lo) || decide (p ≤ c)) (goC lo p cs ws)
        (List.rec (motive := fun _ => Bool) false
          (fun w ws' _ => decide (2 ≤ w) && decide (w < c) && c % w == 0 && goC lo p cs ws') ws) := rfl
    rw [hstep] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hb : (decide (x < lo) || decide (p ≤ x))
      · rw [hb, cond_false] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          have h' : (decide (2 ≤ w) && decide (w < x) && x % w == 0 && goC lo p cs ws') = true := h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
          exact Or.inr (Or.inr (not_prime_of_dvd h'.1.1.1 h'.1.1.2 h'.1.2))
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | hb
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
    · cases hb : (decide (c < lo) || decide (p ≤ c))
      · rw [hb, cond_false] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          have h' : (decide (2 ≤ w) && decide (w < c) && c % w == 0 && goC lo p cs ws') = true := h
          simp only [Bool.and_eq_true] at h'
          exact ih ws' h'.2 x hx
      · rw [hb, cond_true] at h
        exact ih ws h x hx

theorem caseN (n j e p J : ℕ) (ws : List ℕ) (hn : 3 ≤ n)
    (hp : p = ofD ((List.replicate n 1).set j e))
    (hdig : ∀ l ∈ (List.replicate n 1).set j e, l < 10)
    (hlast : ∀ h : (List.replicate n 1).set j e ≠ [], ((List.replicate n 1).set j e).getLast h ≠ 0)
    (hcnt : n - 1 ≤ ((List.replicate n 1).set j e).count 1)
    (hprime : p.Prime) (hp2 : p < 2 * 10 ^ (n - 1))
    (hJ : p ≤ 10 ^ n / 9 + 10 ^ (J + 1)) (hcheck : goC (10 ^ (n - 1)) p (vals n J) ws = true) :
    ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate n r} q ∧ n - 1 ≤ (Nat.digits 10 q).count 1 := by
  have hL : Nat.digits 10 p = (List.replicate n 1).set j e := by
    rw [hp, ofD_eq]; exact Nat.digits_ofDigits 10 (by norm_num) _ hdig hlast
  refine ⟨p, ⟨⟨hprime, by rw [hL]; simp, 1, by rw [hL]; exact hcnt⟩, ?_⟩, by rw [hL]; exact hcnt⟩
  rintro q ⟨hqp, hqlen, d, hqd⟩
  by_contra hlt
  push Not at hlt
  have hlenM : (Nat.digits 10 q).length ≤ (Nat.digits 10 q).count d + 1 := by omega
  obtain ⟨j', hj', e', he', hM⟩ := list_struct d _ hlenM
  have hd10 : d < 10 := by
    have : 0 < (Nat.digits 10 q).count d := by omega
    exact Nat.digits_lt_base (by norm_num) (List.count_pos_iff.mp this)
  have he10 : e' < 10 := he'.elim (Nat.digits_lt_base (by norm_num)) (fun h => h ▸ hd10)
  have hq : q = ofD ((List.replicate n d).set j' e') := by
    rw [ofD_eq, ← hqlen, ← hM, Nat.ofDigits_digits]
  have hX : 10 ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hX100 : 100 ≤ 10 ^ (n - 1) := by
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlo : 10 ^ (n - 1) ≤ q := by
    have h1 := Nat.base_pow_length_digits_le 10 q (by norm_num) hqp.ne_zero
    rw [hqlen] at h1
    omega
  have hkey : q ∈ vals n J ∨ q < 10 ^ (n - 1) ∨ p ≤ q := by
    rw [hq, ofD_set]
    by_cases h1 : d = 1
    · subst h1
      by_cases hjJ : j' ≤ J
      · left
        simp only [vals, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
        exact Or.inl (Or.inl ⟨j', by omega, e', he10, rfl⟩)
      by_cases he0 : e' = 0
      · subst he0
        left
        simp only [vals, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
        exact Or.inl (Or.inr ⟨j', by omega, rfl⟩)
      have hR : e' = 1 ∨ n ≤ j' → valF n 1 j' e' = valF n 1 0 1 := by
        intro h
        unfold valF
        rcases h with rfl | h
        · split_ifs <;> omega
        · rw [if_neg (by omega), if_pos (by omega)]
          omega
      by_cases hRc : e' = 1 ∨ n ≤ j'
      · left
        rw [hR hRc]
        simp only [vals, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
        exact Or.inl (Or.inl ⟨0, by omega, 1, by omega, rfl⟩)
      right
      right
      push Not at hRc
      unfold valF
      rw [if_pos hRc.2]
      have hZ : 10 ^ (J + 1) ≤ 10 ^ j' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have heY : 2 * 10 ^ j' ≤ e' * 10 ^ j' := Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases h2 : j' = n - 1
    · subst h2
      left
      simp only [vals, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inr ⟨d, hd10, e', he10, rfl⟩
    right
    unfold valF
    split_ifs with hj
    · have hY : 10 * 10 ^ j' ≤ 10 ^ (n - 1) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have heY : e' * 10 ^ j' ≤ 9 * 10 ^ j' := Nat.mul_le_mul_right _ (by omega)
      interval_cases d <;> omega
    · interval_cases d <;> omega
  rcases hkey with hmem | h | h
  · rcases goC_sound _ _ _ ws hcheck q hmem with h | h | h
    · omega
    · omega
    · exact h hqp
  · omega
  · omega

theorem pr_103079 : Nat.Prime 103079 :=
  prime_of_lucasOK 103079 7 [(2, 1), (51539, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_103511 : Nat.Prime 103511 :=
  prime_of_lucasOK 103511 7 [(2, 1), (5, 1), (11, 1), (941, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_104803 : Nat.Prime 104803 :=
  prime_of_lucasOK 104803 3 [(2, 1), (3, 1), (17467, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_109567 : Nat.Prime 109567 :=
  prime_of_lucasOK 109567 5 [(2, 1), (3, 3), (2029, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_113153 : Nat.Prime 113153 :=
  prime_of_lucasOK 113153 3 [(2, 9), (13, 1), (17, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_113903 : Nat.Prime 113903 :=
  prime_of_lucasOK 113903 5 [(2, 1), (56951, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_121403 : Nat.Prime 121403 :=
  prime_of_lucasOK 121403 2 [(2, 1), (101, 1), (601, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_131447 : Nat.Prime 131447 :=
  prime_of_lucasOK 131447 5 [(2, 1), (7, 1), (41, 1), (229, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_135019 : Nat.Prime 135019 :=
  prime_of_lucasOK 135019 2 [(2, 1), (3, 2), (13, 1), (577, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_135049 : Nat.Prime 135049 :=
  prime_of_lucasOK 135049 7 [(2, 3), (3, 1), (17, 1), (331, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_144583 : Nat.Prime 144583 :=
  prime_of_lucasOK 144583 3 [(2, 1), (3, 1), (24097, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_149711 : Nat.Prime 149711 :=
  prime_of_lucasOK 149711 7 [(2, 1), (5, 1), (11, 1), (1361, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_157207 : Nat.Prime 157207 :=
  prime_of_lucasOK 157207 5 [(2, 1), (3, 1), (7, 1), (19, 1), (197, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_159209 : Nat.Prime 159209 :=
  prime_of_lucasOK 159209 3 [(2, 3), (7, 1), (2843, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_172049 : Nat.Prime 172049 :=
  prime_of_lucasOK 172049 3 [(2, 4), (10753, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_173309 : Nat.Prime 173309 :=
  prime_of_lucasOK 173309 2 [(2, 2), (37, 1), (1171, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_173969 : Nat.Prime 173969 :=
  prime_of_lucasOK 173969 3 [(2, 4), (83, 1), (131, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_176081 : Nat.Prime 176081 :=
  prime_of_lucasOK 176081 3 [(2, 4), (5, 1), (31, 1), (71, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_176227 : Nat.Prime 176227 :=
  prime_of_lucasOK 176227 2 [(2, 1), (3, 1), (23, 1), (1277, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_184231 : Nat.Prime 184231 :=
  prime_of_lucasOK 184231 12 [(2, 1), (3, 2), (5, 1), (23, 1), (89, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_189493 : Nat.Prime 189493 :=
  prime_of_lucasOK 189493 2 [(2, 2), (3, 1), (15791, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_223229 : Nat.Prime 223229 :=
  prime_of_lucasOK 223229 2 [(2, 2), (55807, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_237053 : Nat.Prime 237053 :=
  prime_of_lucasOK 237053 2 [(2, 2), (59263, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_242807 : Nat.Prime 242807 :=
  prime_of_lucasOK 242807 5 [(2, 1), (121403, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_121403])

theorem pr_247001 : Nat.Prime 247001 :=
  prime_of_lucasOK 247001 3 [(2, 3), (5, 3), (13, 1), (19, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_268049 : Nat.Prime 268049 :=
  prime_of_lucasOK 268049 3 [(2, 4), (11, 1), (1523, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_283553 : Nat.Prime 283553 :=
  prime_of_lucasOK 283553 3 [(2, 5), (8861, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_293749 : Nat.Prime 293749 :=
  prime_of_lucasOK 293749 6 [(2, 2), (3, 1), (7, 1), (13, 1), (269, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_293989 : Nat.Prime 293989 :=
  prime_of_lucasOK 293989 2 [(2, 2), (3, 1), (24499, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_303817 : Nat.Prime 303817 :=
  prime_of_lucasOK 303817 7 [(2, 3), (3, 1), (12659, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_340999 : Nat.Prime 340999 :=
  prime_of_lucasOK 340999 3 [(2, 1), (3, 1), (7, 1), (23, 1), (353, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_362903 : Nat.Prime 362903 :=
  prime_of_lucasOK 362903 5 [(2, 1), (421, 1), (431, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_364873 : Nat.Prime 364873 :=
  prime_of_lucasOK 364873 5 [(2, 3), (3, 1), (23, 1), (661, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_365983 : Nat.Prime 365983 :=
  prime_of_lucasOK 365983 6 [(2, 1), (3, 1), (181, 1), (337, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_381917 : Nat.Prime 381917 :=
  prime_of_lucasOK 381917 2 [(2, 2), (95479, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_387509 : Nat.Prime 387509 :=
  prime_of_lucasOK 387509 2 [(2, 2), (11, 1), (8807, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_392177 : Nat.Prime 392177 :=
  prime_of_lucasOK 392177 3 [(2, 4), (127, 1), (193, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_394291 : Nat.Prime 394291 :=
  prime_of_lucasOK 394291 3 [(2, 1), (3, 2), (5, 1), (13, 1), (337, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_408703 : Nat.Prime 408703 :=
  prime_of_lucasOK 408703 3 [(2, 1), (3, 1), (7, 1), (37, 1), (263, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_414313 : Nat.Prime 414313 :=
  prime_of_lucasOK 414313 15 [(2, 3), (3, 1), (61, 1), (283, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_438961 : Nat.Prime 438961 :=
  prime_of_lucasOK 438961 7 [(2, 4), (3, 1), (5, 1), (31, 1), (59, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_478801 : Nat.Prime 478801 :=
  prime_of_lucasOK 478801 29 [(2, 4), (3, 2), (5, 2), (7, 1), (19, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_482711 : Nat.Prime 482711 :=
  prime_of_lucasOK 482711 11 [(2, 1), (5, 1), (48271, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_492467 : Nat.Prime 492467 :=
  prime_of_lucasOK 492467 2 [(2, 1), (13, 2), (31, 1), (47, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_499033 : Nat.Prime 499033 :=
  prime_of_lucasOK 499033 7 [(2, 3), (3, 2), (29, 1), (239, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_513841 : Nat.Prime 513841 :=
  prime_of_lucasOK 513841 14 [(2, 4), (3, 1), (5, 1), (2141, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_567107 : Nat.Prime 567107 :=
  prime_of_lucasOK 567107 2 [(2, 1), (283553, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_283553])

theorem pr_577831 : Nat.Prime 577831 :=
  prime_of_lucasOK 577831 7 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (103, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_588569 : Nat.Prime 588569 :=
  prime_of_lucasOK 588569 3 [(2, 3), (73571, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_643073 : Nat.Prime 643073 :=
  prime_of_lucasOK 643073 3 [(2, 12), (157, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_657403 : Nat.Prime 657403 :=
  prime_of_lucasOK 657403 2 [(2, 1), (3, 1), (109567, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_109567])

theorem pr_709547 : Nat.Prime 709547 :=
  prime_of_lucasOK 709547 2 [(2, 1), (17, 1), (41, 1), (509, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_728873 : Nat.Prime 728873 :=
  prime_of_lucasOK 728873 3 [(2, 3), (31, 1), (2939, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_743047 : Nat.Prime 743047 :=
  prime_of_lucasOK 743047 3 [(2, 1), (3, 1), (59, 1), (2099, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_753619 : Nat.Prime 753619 :=
  prime_of_lucasOK 753619 2 [(2, 1), (3, 1), (23, 1), (43, 1), (127, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_792703 : Nat.Prime 792703 :=
  prime_of_lucasOK 792703 5 [(2, 1), (3, 2), (47, 1), (937, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_807931 : Nat.Prime 807931 :=
  prime_of_lucasOK 807931 3 [(2, 1), (3, 2), (5, 1), (47, 1), (191, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_830447 : Nat.Prime 830447 :=
  prime_of_lucasOK 830447 5 [(2, 1), (277, 1), (1499, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_862067 : Nat.Prime 862067 :=
  prime_of_lucasOK 862067 2 [(2, 1), (41, 1), (10513, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_879667 : Nat.Prime 879667 :=
  prime_of_lucasOK 879667 2 [(2, 1), (3, 1), (271, 1), (541, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_906641 : Nat.Prime 906641 :=
  prime_of_lucasOK 906641 3 [(2, 4), (5, 1), (7, 1), (1619, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_939157 : Nat.Prime 939157 :=
  prime_of_lucasOK 939157 5 [(2, 2), (3, 1), (61, 1), (1283, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_958687 : Nat.Prime 958687 :=
  prime_of_lucasOK 958687 3 [(2, 1), (3, 1), (23, 1), (6947, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1081939 : Nat.Prime 1081939 :=
  prime_of_lucasOK 1081939 10 [(2, 1), (3, 1), (11, 1), (13, 2), (97, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1102249 : Nat.Prime 1102249 :=
  prime_of_lucasOK 1102249 17 [(2, 3), (3, 9), (7, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_1117889 : Nat.Prime 1117889 :=
  prime_of_lucasOK 1117889 3 [(2, 6), (17467, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_1145077 : Nat.Prime 1145077 :=
  prime_of_lucasOK 1145077 5 [(2, 2), (3, 1), (37, 1), (2579, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1248593 : Nat.Prime 1248593 :=
  prime_of_lucasOK 1248593 3 [(2, 4), (73, 1), (1069, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_1403791 : Nat.Prime 1403791 :=
  prime_of_lucasOK 1403791 6 [(2, 1), (3, 1), (5, 1), (73, 1), (641, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1510279 : Nat.Prime 1510279 :=
  prime_of_lucasOK 1510279 3 [(2, 1), (3, 1), (7, 2), (11, 1), (467, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1543067 : Nat.Prime 1543067 :=
  prime_of_lucasOK 1543067 2 [(2, 1), (7, 1), (19, 1), (5801, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1561589 : Nat.Prime 1561589 :=
  prime_of_lucasOK 1561589 2 [(2, 2), (7, 1), (43, 1), (1297, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1620589 : Nat.Prime 1620589 :=
  prime_of_lucasOK 1620589 2 [(2, 2), (3, 1), (135049, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_135049])

theorem pr_1624417 : Nat.Prime 1624417 :=
  prime_of_lucasOK 1624417 5 [(2, 5), (3, 1), (16921, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_1626283 : Nat.Prime 1626283 :=
  prime_of_lucasOK 1626283 5 [(2, 1), (3, 2), (7, 1), (12907, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1822903 : Nat.Prime 1822903 :=
  prime_of_lucasOK 1822903 3 [(2, 1), (3, 1), (303817, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_303817])

theorem pr_1909949 : Nat.Prime 1909949 :=
  prime_of_lucasOK 1909949 2 [(2, 2), (59, 1), (8093, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_2045891 : Nat.Prime 2045891 :=
  prime_of_lucasOK 2045891 2 [(2, 1), (5, 1), (7, 1), (11, 1), (2657, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2181031 : Nat.Prime 2181031 :=
  prime_of_lucasOK 2181031 3 [(2, 1), (3, 1), (5, 1), (72701, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2384153 : Nat.Prime 2384153 :=
  prime_of_lucasOK 2384153 3 [(2, 3), (53, 1), (5623, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_2553457 : Nat.Prime 2553457 :=
  prime_of_lucasOK 2553457 5 [(2, 4), (3, 1), (53197, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_2596933 : Nat.Prime 2596933 :=
  prime_of_lucasOK 2596933 2 [(2, 2), (3, 2), (13, 1), (31, 1), (179, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2917877 : Nat.Prime 2917877 :=
  prime_of_lucasOK 2917877 2 [(2, 2), (13, 1), (56113, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_3028699 : Nat.Prime 3028699 :=
  prime_of_lucasOK 3028699 2 [(2, 1), (3, 3), (56087, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_3076397 : Nat.Prime 3076397 :=
  prime_of_lucasOK 3076397 2 [(2, 2), (509, 1), (1511, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_3161339 : Nat.Prime 3161339 :=
  prime_of_lucasOK 3161339 2 [(2, 1), (59, 1), (73, 1), (367, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_3259517 : Nat.Prime 3259517 :=
  prime_of_lucasOK 3259517 2 [(2, 2), (13, 1), (62683, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_3586859 : Nat.Prime 3586859 :=
  prime_of_lucasOK 3586859 2 [(2, 1), (11, 1), (19, 1), (8581, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_3756629 : Nat.Prime 3756629 :=
  prime_of_lucasOK 3756629 2 [(2, 2), (939157, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_939157])

theorem pr_3819899 : Nat.Prime 3819899 :=
  prime_of_lucasOK 3819899 2 [(2, 1), (1909949, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_1909949])

theorem pr_3959981 : Nat.Prime 3959981 :=
  prime_of_lucasOK 3959981 3 [(2, 2), (5, 1), (17, 1), (19, 1), (613, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_4257283 : Nat.Prime 4257283 :=
  prime_of_lucasOK 4257283 3 [(2, 1), (3, 1), (709547, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_709547])

theorem pr_4439273 : Nat.Prime 4439273 :=
  prime_of_lucasOK 4439273 3 [(2, 3), (643, 1), (863, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_5051611 : Nat.Prime 5051611 :=
  prime_of_lucasOK 5051611 2 [(2, 1), (3, 2), (5, 1), (37, 2), (41, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_5755517 : Nat.Prime 5755517 :=
  prime_of_lucasOK 5755517 2 [(2, 2), (13, 1), (151, 1), (733, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_5783321 : Nat.Prime 5783321 :=
  prime_of_lucasOK 5783321 3 [(2, 3), (5, 1), (144583, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_144583])

theorem pr_6383917 : Nat.Prime 6383917 :=
  prime_of_lucasOK 6383917 5 [(2, 2), (3, 2), (7, 3), (11, 1), (47, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_6385739 : Nat.Prime 6385739 :=
  prime_of_lucasOK 6385739 2 [(2, 1), (821, 1), (3889, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_6417683 : Nat.Prime 6417683 :=
  prime_of_lucasOK 6417683 2 [(2, 1), (31, 1), (103511, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_103511])

theorem pr_6799477 : Nat.Prime 6799477 :=
  prime_of_lucasOK 6799477 5 [(2, 2), (3, 1), (53, 1), (10691, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_7243583 : Nat.Prime 7243583 :=
  prime_of_lucasOK 7243583 5 [(2, 1), (881, 1), (4111, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_7392103 : Nat.Prime 7392103 :=
  prime_of_lucasOK 7392103 11 [(2, 1), (3, 1), (19, 1), (61, 1), (1063, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_7401367 : Nat.Prime 7401367 :=
  prime_of_lucasOK 7401367 6 [(2, 1), (3, 2), (7, 1), (58741, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_7569697 : Nat.Prime 7569697 :=
  prime_of_lucasOK 7569697 5 [(2, 5), (3, 1), (29, 1), (2719, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_7763137 : Nat.Prime 7763137 :=
  prime_of_lucasOK 7763137 15 [(2, 6), (3, 1), (40433, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_8177041 : Nat.Prime 8177041 :=
  prime_of_lucasOK 8177041 7 [(2, 4), (3, 2), (5, 1), (41, 1), (277, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_9449471 : Nat.Prime 9449471 :=
  prime_of_lucasOK 9449471 11 [(2, 1), (5, 1), (313, 1), (3019, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_10191647 : Nat.Prime 10191647 :=
  prime_of_lucasOK 10191647 5 [(2, 1), (1759, 1), (2897, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_11134091 : Nat.Prime 11134091 :=
  prime_of_lucasOK 11134091 6 [(2, 1), (5, 1), (11, 1), (127, 1), (797, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_11343617 : Nat.Prime 11343617 :=
  prime_of_lucasOK 11343617 3 [(2, 8), (73, 1), (607, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_12652987 : Nat.Prime 12652987 :=
  prime_of_lucasOK 12652987 2 [(2, 1), (3, 1), (61, 1), (181, 1), (191, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_13086187 : Nat.Prime 13086187 :=
  prime_of_lucasOK 13086187 2 [(2, 1), (3, 1), (2181031, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_2181031])

theorem pr_14487167 : Nat.Prime 14487167 :=
  prime_of_lucasOK 14487167 5 [(2, 1), (7243583, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_7243583])

theorem pr_17695123 : Nat.Prime 17695123 :=
  prime_of_lucasOK 17695123 2 [(2, 1), (3, 1), (113, 1), (26099, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_18263761 : Nat.Prime 18263761 :=
  prime_of_lucasOK 18263761 7 [(2, 4), (3, 1), (5, 1), (76099, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_18437917 : Nat.Prime 18437917 :=
  prime_of_lucasOK 18437917 2 [(2, 2), (3, 1), (7, 2), (31357, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_20818643 : Nat.Prime 20818643 :=
  prime_of_lucasOK 20818643 5 [(2, 1), (13, 1), (17, 1), (19, 1), (37, 1), (67, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_21763309 : Nat.Prime 21763309 :=
  prime_of_lucasOK 21763309 2 [(2, 2), (3, 1), (7, 1), (97, 1), (2671, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_29773729 : Nat.Prime 29773729 :=
  prime_of_lucasOK 29773729 7 [(2, 5), (3, 2), (67, 1), (1543, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_32633551 : Nat.Prime 32633551 :=
  prime_of_lucasOK 32633551 3 [(2, 1), (3, 3), (5, 2), (23, 1), (1051, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_33861677 : Nat.Prime 33861677 :=
  prime_of_lucasOK 33861677 2 [(2, 2), (29, 1), (83, 1), (3517, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_35652959 : Nat.Prime 35652959 :=
  prime_of_lucasOK 35652959 11 [(2, 1), (11, 1), (1620589, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_1620589])

theorem pr_38506099 : Nat.Prime 38506099 :=
  prime_of_lucasOK 38506099 2 [(2, 1), (3, 1), (6417683, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_6417683])

theorem pr_38576591 : Nat.Prime 38576591 :=
  prime_of_lucasOK 38576591 7 [(2, 1), (5, 1), (13, 1), (43, 1), (67, 1), (103, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_43709903 : Nat.Prime 43709903 :=
  prime_of_lucasOK 43709903 5 [(2, 1), (29, 1), (753619, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_753619])

theorem pr_50376169 : Nat.Prime 50376169 :=
  prime_of_lucasOK 50376169 11 [(2, 3), (3, 4), (17, 2), (269, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_58529083 : Nat.Prime 58529083 :=
  prime_of_lucasOK 58529083 5 [(2, 1), (3, 1), (19, 1), (691, 1), (743, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_73638379 : Nat.Prime 73638379 :=
  prime_of_lucasOK 73638379 10 [(2, 1), (3, 2), (11, 1), (41, 1), (47, 1), (193, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_75703729 : Nat.Prime 75703729 :=
  prime_of_lucasOK 75703729 11 [(2, 4), (3, 1), (239, 1), (6599, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_77470721 : Nat.Prime 77470721 :=
  prime_of_lucasOK 77470721 6 [(2, 10), (5, 1), (15131, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_87096721 : Nat.Prime 87096721 :=
  prime_of_lucasOK 87096721 7 [(2, 4), (3, 1), (5, 1), (362903, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_362903])

theorem pr_91203913 : Nat.Prime 91203913 :=
  prime_of_lucasOK 91203913 5 [(2, 3), (3, 2), (17, 1), (269, 1), (277, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_120912923 : Nat.Prime 120912923 :=
  prime_of_lucasOK 120912923 2 [(2, 1), (13, 1), (19, 1), (157, 1), (1559, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_124911859 : Nat.Prime 124911859 :=
  prime_of_lucasOK 124911859 2 [(2, 1), (3, 1), (20818643, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_20818643])

theorem pr_133871071 : Nat.Prime 133871071 :=
  prime_of_lucasOK 133871071 11 [(2, 1), (3, 1), (5, 1), (239, 1), (18671, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_144321137 : Nat.Prime 144321137 :=
  prime_of_lucasOK 144321137 3 [(2, 4), (23, 1), (392177, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_392177])

theorem pr_146229761 : Nat.Prime 146229761 :=
  prime_of_lucasOK 146229761 3 [(2, 9), (5, 1), (239, 2)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_150861569 : Nat.Prime 150861569 :=
  prime_of_lucasOK 150861569 3 [(2, 8), (11, 1), (13, 2), (317, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_178459907 : Nat.Prime 178459907 :=
  prime_of_lucasOK 178459907 2 [(2, 1), (1789, 1), (49877, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_221024161 : Nat.Prime 221024161 :=
  prime_of_lucasOK 221024161 11 [(2, 5), (3, 3), (5, 1), (7, 1), (7309, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_221647157 : Nat.Prime 221647157 :=
  prime_of_lucasOK 221647157 2 [(2, 2), (17, 1), (3259517, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_3259517])

theorem pr_230535869 : Nat.Prime 230535869 :=
  prime_of_lucasOK 230535869 2 [(2, 2), (5779, 1), (9973, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_241752619 : Nat.Prime 241752619 :=
  prime_of_lucasOK 241752619 2 [(2, 1), (3, 2), (19, 1), (59, 1), (11981, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_254597033 : Nat.Prime 254597033 :=
  prime_of_lucasOK 254597033 3 [(2, 3), (17, 1), (29, 1), (64553, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_254709619 : Nat.Prime 254709619 :=
  prime_of_lucasOK 254709619 10 [(2, 1), (3, 1), (449, 1), (94547, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_255764429 : Nat.Prime 255764429 :=
  prime_of_lucasOK 255764429 2 [(2, 2), (653, 1), (97919, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_278041537 : Nat.Prime 278041537 :=
  prime_of_lucasOK 278041537 5 [(2, 6), (3, 2), (482711, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_482711])

theorem pr_292459523 : Nat.Prime 292459523 :=
  prime_of_lucasOK 292459523 2 [(2, 1), (146229761, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_146229761])

theorem pr_303834133 : Nat.Prime 303834133 :=
  prime_of_lucasOK 303834133 2 [(2, 2), (3, 3), (7, 1), (17, 1), (47, 1), (503, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_319493323 : Nat.Prime 319493323 :=
  prime_of_lucasOK 319493323 2 [(2, 1), (3, 4), (19, 1), (23, 1), (4513, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_341424613 : Nat.Prime 341424613 :=
  prime_of_lucasOK 341424613 2 [(2, 2), (3, 3), (3161339, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_3161339])

theorem pr_356799479 : Nat.Prime 356799479 :=
  prime_of_lucasOK 356799479 7 [(2, 1), (7, 2), (733, 1), (4967, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_357024691 : Nat.Prime 357024691 :=
  prime_of_lucasOK 357024691 12 [(2, 1), (3, 2), (5, 1), (11, 1), (47, 1), (7673, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_434615011 : Nat.Prime 434615011 :=
  prime_of_lucasOK 434615011 3 [(2, 1), (3, 1), (5, 1), (14487167, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_14487167])

theorem pr_475197721 : Nat.Prime 475197721 :=
  prime_of_lucasOK 475197721 14 [(2, 3), (3, 1), (5, 1), (3959981, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_3959981])

theorem pr_546265633 : Nat.Prime 546265633 :=
  prime_of_lucasOK 546265633 10 [(2, 5), (3, 1), (11, 2), (31, 1), (37, 1), (41, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_556066453 : Nat.Prime 556066453 :=
  prime_of_lucasOK 556066453 2 [(2, 2), (3, 1), (127, 1), (364873, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_364873])

theorem pr_653252069 : Nat.Prime 653252069 :=
  prime_of_lucasOK 653252069 2 [(2, 2), (7, 1), (1979, 1), (11789, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_765032227 : Nat.Prime 765032227 :=
  prime_of_lucasOK 765032227 3 [(2, 1), (3, 1), (7, 1), (19, 1), (958687, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_958687])

theorem pr_803696419 : Nat.Prime 803696419 :=
  prime_of_lucasOK 803696419 2 [(2, 1), (3, 4), (7, 1), (503, 1), (1409, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_823913609 : Nat.Prime 823913609 :=
  prime_of_lucasOK 823913609 3 [(2, 3), (7, 1), (653, 1), (22531, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_832373063 : Nat.Prime 832373063 :=
  prime_of_lucasOK 832373063 7 [(2, 1), (41, 1), (59, 1), (172049, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_172049])

theorem pr_875991797 : Nat.Prime 875991797 :=
  prime_of_lucasOK 875991797 2 [(2, 2), (379, 1), (577831, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_577831])

theorem pr_975271859 : Nat.Prime 975271859 :=
  prime_of_lucasOK 975271859 2 [(2, 1), (11, 2), (701, 1), (5749, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1015211011 : Nat.Prime 1015211011 :=
  prime_of_lucasOK 1015211011 3 [(2, 1), (3, 1), (5, 1), (11, 1), (3076397, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_3076397])

theorem pr_1043561383 : Nat.Prime 1043561383 :=
  prime_of_lucasOK 1043561383 3 [(2, 1), (3, 1), (23, 1), (263, 1), (28753, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1057283741 : Nat.Prime 1057283741 :=
  prime_of_lucasOK 1057283741 2 [(2, 2), (5, 1), (29, 1), (1822903, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1822903])

theorem pr_1061758853 : Nat.Prime 1061758853 :=
  prime_of_lucasOK 1061758853 2 [(2, 2), (7, 2), (11, 1), (492467, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_492467])

theorem pr_1075130263 : Nat.Prime 1075130263 :=
  prime_of_lucasOK 1075130263 5 [(2, 1), (3, 2), (23, 1), (2596933, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_2596933])

theorem pr_1137157603 : Nat.Prime 1137157603 :=
  prime_of_lucasOK 1137157603 3 [(2, 1), (3, 1), (7, 2), (83, 1), (46601, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1326805981 : Nat.Prime 1326805981 :=
  prime_of_lucasOK 1326805981 11 [(2, 2), (3, 1), (5, 1), (211, 1), (104803, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_104803])

theorem pr_1427679257 : Nat.Prime 1427679257 :=
  prime_of_lucasOK 1427679257 3 [(2, 3), (178459907, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_178459907])

theorem pr_1955948063 : Nat.Prime 1955948063 :=
  prime_of_lucasOK 1955948063 5 [(2, 1), (383, 1), (2553457, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_2553457])

theorem pr_1960025069 : Nat.Prime 1960025069 :=
  prime_of_lucasOK 1960025069 2 [(2, 2), (97, 1), (5051611, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_5051611])

theorem pr_1969708709 : Nat.Prime 1969708709 :=
  prime_of_lucasOK 1969708709 2 [(2, 2), (11, 1), (5653, 1), (7919, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2101922539 : Nat.Prime 2101922539 :=
  prime_of_lucasOK 2101922539 10 [(2, 1), (3, 1), (19, 1), (18437917, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_18437917])

theorem pr_2604685639 : Nat.Prime 2604685639 :=
  prime_of_lucasOK 2604685639 3 [(2, 1), (3, 1), (41, 1), (659, 1), (16067, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_4235804537 : Nat.Prime 4235804537 :=
  prime_of_lucasOK 4235804537 3 [(2, 3), (31, 1), (97, 1), (176081, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_176081])

theorem pr_4604822219 : Nat.Prime 4604822219 :=
  prime_of_lucasOK 4604822219 2 [(2, 1), (97, 1), (509, 1), (46633, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_5111893169 : Nat.Prime 5111893169 :=
  prime_of_lucasOK 5111893169 3 [(2, 4), (319493323, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_319493323])

theorem pr_5836278841 : Nat.Prime 5836278841 :=
  prime_of_lucasOK 5836278841 23 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (408703, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_408703])

theorem pr_5945561329 : Nat.Prime 5945561329 :=
  prime_of_lucasOK 5945561329 23 [(2, 4), (3, 1), (7, 1), (17695123, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_17695123])

theorem pr_12046947299 : Nat.Prime 12046947299 :=
  prime_of_lucasOK 12046947299 2 [(2, 1), (53233, 1), (113153, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_113153])

theorem pr_12831796541 : Nat.Prime 12831796541 :=
  prime_of_lucasOK 12831796541 2 [(2, 2), (5, 1), (593, 1), (1081939, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1081939])

theorem pr_15680200553 : Nat.Prime 15680200553 :=
  prime_of_lucasOK 15680200553 3 [(2, 3), (1960025069, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_1960025069])

theorem pr_32159502971 : Nat.Prime 32159502971 :=
  prime_of_lucasOK 32159502971 2 [(2, 1), (5, 1), (7, 1), (89, 1), (547, 1), (9437, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_48126544747 : Nat.Prime 48126544747 :=
  prime_of_lucasOK 48126544747 3 [(2, 1), (3, 1), (7, 1), (67, 1), (223, 1), (271, 1), (283, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_48795128491 : Nat.Prime 48795128491 :=
  prime_of_lucasOK 48795128491 10 [(2, 1), (3, 1), (5, 1), (43, 2), (879667, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_879667])

theorem pr_50965746899 : Nat.Prime 50965746899 :=
  prime_of_lucasOK 50965746899 2 [(2, 1), (11, 1), (53, 1), (43709903, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_43709903])

theorem pr_52299732577 : Nat.Prime 52299732577 :=
  prime_of_lucasOK 52299732577 5 [(2, 5), (3, 1), (7, 1), (13, 1), (19, 1), (487, 1), (647, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_60284955491 : Nat.Prime 60284955491 :=
  prime_of_lucasOK 60284955491 6 [(2, 1), (5, 1), (103, 1), (58529083, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_58529083])

theorem pr_64319005943 : Nat.Prime 64319005943 :=
  prime_of_lucasOK 64319005943 5 [(2, 1), (32159502971, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_32159502971])

theorem pr_77482857779 : Nat.Prime 77482857779 :=
  prime_of_lucasOK 77482857779 2 [(2, 1), (29, 1), (2677, 1), (499033, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_499033])

theorem pr_88743392827 : Nat.Prime 88743392827 :=
  prime_of_lucasOK 88743392827 2 [(2, 1), (3, 1), (11, 1), (17, 1), (29, 1), (691, 1), (3947, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_93615437129 : Nat.Prime 93615437129 :=
  prime_of_lucasOK 93615437129 3 [(2, 3), (1051, 1), (11134091, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_11134091])

theorem pr_136682733683 : Nat.Prime 136682733683 :=
  prime_of_lucasOK 136682733683 2 [(2, 1), (11, 1), (107, 1), (113, 1), (513841, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_513841])

theorem pr_139326800237 : Nat.Prime 139326800237 :=
  prime_of_lucasOK 139326800237 2 [(2, 2), (13, 1), (7321, 1), (365983, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_365983])

theorem pr_152929450979 : Nat.Prime 152929450979 :=
  prime_of_lucasOK 152929450979 2 [(2, 1), (73, 1), (937, 1), (1117889, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1117889])

theorem pr_162803786573 : Nat.Prime 162803786573 :=
  prime_of_lucasOK 162803786573 3 [(2, 2), (7, 1), (151, 1), (38506099, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_38506099])

theorem pr_187343391409 : Nat.Prime 187343391409 :=
  prime_of_lucasOK 187343391409 7 [(2, 4), (3, 1), (43, 1), (479, 1), (189493, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_189493])

theorem pr_218722323719 : Nat.Prime 218722323719 :=
  prime_of_lucasOK 218722323719 7 [(2, 1), (103, 1), (1061758853, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_1061758853])

theorem pr_273365467367 : Nat.Prime 273365467367 :=
  prime_of_lucasOK 273365467367 5 [(2, 1), (136682733683, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_136682733683])

theorem pr_353827877723 : Nat.Prime 353827877723 :=
  prime_of_lucasOK 353827877723 2 [(2, 1), (11, 1), (739, 1), (21763309, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_21763309])

theorem pr_389937110051 : Nat.Prime 389937110051 :=
  prime_of_lucasOK 389937110051 6 [(2, 1), (5, 2), (139, 1), (191, 1), (293749, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_293749])

theorem pr_482469699949 : Nat.Prime 482469699949 :=
  prime_of_lucasOK 482469699949 6 [(2, 2), (3, 1), (23, 1), (31, 1), (577, 1), (97729, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_576592916719 : Nat.Prime 576592916719 :=
  prime_of_lucasOK 576592916719 3 [(2, 1), (3, 1), (7, 2), (13, 1), (150861569, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_150861569])

theorem pr_619862862233 : Nat.Prime 619862862233 :=
  prime_of_lucasOK 619862862233 3 [(2, 3), (77482857779, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_77482857779])

theorem pr_703391504113 : Nat.Prime 703391504113 :=
  prime_of_lucasOK 703391504113 5 [(2, 4), (3, 2), (11, 1), (191, 1), (1223, 1), (1901, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1219658124859 : Nat.Prime 1219658124859 :=
  prime_of_lucasOK 1219658124859 2 [(2, 1), (3, 1), (73, 1), (17713, 1), (157207, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_157207])

theorem pr_1330899549097 : Nat.Prime 1330899549097 :=
  prime_of_lucasOK 1330899549097 5 [(2, 3), (3, 1), (13, 1), (229, 1), (2221, 1), (8387, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_3464253939763 : Nat.Prime 3464253939763 :=
  prime_of_lucasOK 3464253939763 2 [(2, 1), (3, 2), (7, 1), (11, 1), (191, 1), (13086187, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_13086187])

theorem pr_4600171453091 : Nat.Prime 4600171453091 :=
  prime_of_lucasOK 4600171453091 2 [(2, 1), (5, 1), (17, 1), (97, 1), (1583, 1), (176227, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_176227])

theorem pr_4685183494661 : Nat.Prime 4685183494661 :=
  prime_of_lucasOK 4685183494661 2 [(2, 2), (5, 1), (29, 1), (59, 1), (787, 1), (173969, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_173969])

theorem pr_4900002728011 : Nat.Prime 4900002728011 :=
  prime_of_lucasOK 4900002728011 23 [(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (546265633, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_546265633])

theorem pr_5452775335739 : Nat.Prime 5452775335739 :=
  prime_of_lucasOK 5452775335739 2 [(2, 1), (2473, 1), (17923, 1), (61511, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_5563064687969 : Nat.Prime 5563064687969 :=
  prime_of_lucasOK 5563064687969 3 [(2, 5), (211, 1), (823913609, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_823913609])

theorem pr_6790124465921 : Nat.Prime 6790124465921 :=
  prime_of_lucasOK 6790124465921 6 [(2, 8), (5, 1), (373, 1), (563, 1), (25261, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_10005099277973 : Nat.Prime 10005099277973 :=
  prime_of_lucasOK 10005099277973 2 [(2, 2), (33967, 1), (73638379, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_73638379])

theorem pr_10905550671479 : Nat.Prime 10905550671479 :=
  prime_of_lucasOK 10905550671479 7 [(2, 1), (5452775335739, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_5452775335739])

theorem pr_20979164510869 : Nat.Prime 20979164510869 :=
  prime_of_lucasOK 20979164510869 7 [(2, 2), (3, 1), (29, 1), (60284955491, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_60284955491])

theorem pr_24787925273429 : Nat.Prime 24787925273429 :=
  prime_of_lucasOK 24787925273429 2 [(2, 2), (127, 1), (48795128491, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_48795128491])

theorem pr_29386700644009 : Nat.Prime 29386700644009 :=
  prime_of_lucasOK 29386700644009 39 [(2, 3), (3, 1), (23, 1), (135019, 1), (394291, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_135019, pr_394291])

theorem pr_38326241668049 : Nat.Prime 38326241668049 :=
  prime_of_lucasOK 38326241668049 3 [(2, 4), (47, 1), (50965746899, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_50965746899])

theorem pr_42721177404029 : Nat.Prime 42721177404029 :=
  prime_of_lucasOK 42721177404029 2 [(2, 2), (499, 1), (733, 1), (1753, 1), (16657, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_49400681400019 : Nat.Prime 49400681400019 :=
  prime_of_lucasOK 49400681400019 10 [(2, 1), (3, 2), (13, 1), (241, 1), (875991797, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_875991797])

theorem pr_52588641368621 : Nat.Prime 52588641368621 :=
  prime_of_lucasOK 52588641368621 2 [(2, 2), (5, 1), (7, 1), (414313, 1), (906641, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_414313, pr_906641])

theorem pr_64016938573831 : Nat.Prime 64016938573831 :=
  prime_of_lucasOK 64016938573831 12 [(2, 1), (3, 2), (5, 1), (11, 1), (709, 1), (91203913, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_91203913])

theorem pr_72067457891731 : Nat.Prime 72067457891731 :=
  prime_of_lucasOK 72067457891731 2 [(2, 1), (3, 1), (5, 1), (7, 2), (61, 1), (803696419, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_803696419])

theorem pr_72286402534769 : Nat.Prime 72286402534769 :=
  prime_of_lucasOK 72286402534769 3 [(2, 4), (193, 1), (20443, 1), (1145077, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1145077])

theorem pr_86792585480389 : Nat.Prime 86792585480389 :=
  prime_of_lucasOK 86792585480389 11 [(2, 2), (3, 2), (31, 1), (37, 1), (2101922539, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_2101922539])

theorem pr_87244405371833 : Nat.Prime 87244405371833 :=
  prime_of_lucasOK 87244405371833 3 [(2, 3), (10905550671479, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_10905550671479])

theorem pr_92414147458159 : Nat.Prime 92414147458159 :=
  prime_of_lucasOK 92414147458159 6 [(2, 1), (3, 4), (163, 1), (227, 1), (683, 1), (22573, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_105401380976813 : Nat.Prime 105401380976813 :=
  prime_of_lucasOK 105401380976813 2 [(2, 2), (199, 1), (313, 1), (2441, 1), (173309, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_173309])

theorem pr_139690574112821 : Nat.Prime 139690574112821 :=
  prime_of_lucasOK 139690574112821 2 [(2, 2), (5, 1), (151, 1), (12109, 1), (3819899, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_3819899])

theorem pr_189675884485693 : Nat.Prime 189675884485693 :=
  prime_of_lucasOK 189675884485693 6 [(2, 2), (3, 2), (11, 1), (2161, 1), (221647157, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_221647157])

theorem pr_210802761953627 : Nat.Prime 210802761953627 :=
  prime_of_lucasOK 210802761953627 2 [(2, 1), (105401380976813, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_105401380976813])

theorem pr_299644780752139 : Nat.Prime 299644780752139 :=
  prime_of_lucasOK 299644780752139 2 [(2, 1), (3, 1), (71, 1), (703391504113, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_703391504113])

theorem pr_305094296037803 : Nat.Prime 305094296037803 :=
  prime_of_lucasOK 305094296037803 2 [(2, 1), (937, 1), (162803786573, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_162803786573])

theorem pr_408483813961133 : Nat.Prime 408483813961133 :=
  prime_of_lucasOK 408483813961133 2 [(2, 2), (7, 1), (13, 1), (743047, 1), (1510279, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_743047, pr_1510279])

theorem pr_448148214750787 : Nat.Prime 448148214750787 :=
  prime_of_lucasOK 448148214750787 2 [(2, 1), (3, 1), (11, 1), (6790124465921, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_6790124465921])

theorem pr_594910206562297 : Nat.Prime 594910206562297 :=
  prime_of_lucasOK 594910206562297 5 [(2, 3), (3, 1), (24787925273429, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_24787925273429])

theorem pr_1050592799370467 : Nat.Prime 1050592799370467 :=
  prime_of_lucasOK 1050592799370467 2 [(2, 1), (11, 1), (47, 1), (619, 1), (17137, 1), (95783, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1110863448180163 : Nat.Prime 1110863448180163 :=
  prime_of_lucasOK 1110863448180163 3 [(2, 1), (3, 2), (74143, 1), (832373063, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_832373063])

theorem pr_1138481542535033 : Nat.Prime 1138481542535033 :=
  prime_of_lucasOK 1138481542535033 3 [(2, 3), (2957, 1), (48126544747, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_48126544747])

theorem pr_1626100893551807 : Nat.Prime 1626100893551807 :=
  prime_of_lucasOK 1626100893551807 5 [(2, 1), (7, 1), (43, 1), (1381, 1), (1955948063, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_1955948063])

theorem pr_2586648733858807 : Nat.Prime 2586648733858807 :=
  prime_of_lucasOK 2586648733858807 3 [(2, 1), (3, 1), (2819, 1), (152929450979, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_152929450979])

theorem pr_2684800240939919 : Nat.Prime 2684800240939919 :=
  prime_of_lucasOK 2684800240939919 7 [(2, 1), (1248593, 1), (1075130263, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, pr_1248593, pr_1075130263])

theorem pr_4423432455393463 : Nat.Prime 4423432455393463 :=
  prime_of_lucasOK 4423432455393463 3 [(2, 1), (3, 2), (7, 1), (71, 1), (673, 1), (19387, 1), (37897, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_5397718984551967 : Nat.Prime 5397718984551967 :=
  prime_of_lucasOK 5397718984551967 5 [(2, 1), (3, 1), (862067, 1), (1043561383, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_862067, pr_1043561383])

theorem pr_7478116247952611 : Nat.Prime 7478116247952611 :=
  prime_of_lucasOK 7478116247952611 6 [(2, 1), (5, 1), (13, 1), (263, 1), (218722323719, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_218722323719])

theorem pr_8585078133642977 : Nat.Prime 8585078133642977 :=
  prime_of_lucasOK 8585078133642977 3 [(2, 5), (7, 1), (38326241668049, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_38326241668049])

theorem pr_8593956844019747 : Nat.Prime 8593956844019747 :=
  prime_of_lucasOK 8593956844019747 2 [(2, 1), (29773729, 1), (144321137, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, pr_29773729, pr_144321137])

theorem pr_14708299191186539 : Nat.Prime 14708299191186539 :=
  prime_of_lucasOK 14708299191186539 2 [(2, 1), (7, 1), (1050592799370467, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_1050592799370467])

theorem pr_18092884619176553 : Nat.Prime 18092884619176553 :=
  prime_of_lucasOK 18092884619176553 3 [(2, 3), (387509, 1), (5836278841, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, pr_387509, pr_5836278841])

theorem pr_27600042182763703 : Nat.Prime 27600042182763703 :=
  prime_of_lucasOK 27600042182763703 3 [(2, 1), (3, 1), (53, 1), (86792585480389, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_86792585480389])

theorem pr_53029856791273429 : Nat.Prime 53029856791273429 :=
  prime_of_lucasOK 53029856791273429 2 [(2, 2), (3, 3), (11, 1), (503, 1), (88743392827, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_88743392827])

theorem pr_295733428700632133 : Nat.Prime 295733428700632133 :=
  prime_of_lucasOK 295733428700632133 2 [(2, 2), (7, 2), (107, 1), (109, 1), (199, 1), (1481, 1), (438961, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_438961])

theorem pr_337632573671485879 : Nat.Prime 337632573671485879 :=
  prime_of_lucasOK 337632573671485879 6 [(2, 1), (3, 1), (221024161, 1), (254597033, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_221024161, pr_254597033])

theorem pr_366832186492520449 : Nat.Prime 366832186492520449 :=
  prime_of_lucasOK 366832186492520449 11 [(2, 11), (3, 2), (7, 1), (829, 1), (5827, 1), (588569, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_588569])

theorem pr_511127168278351643 : Nat.Prime 511127168278351643 :=
  prime_of_lucasOK 511127168278351643 2 [(2, 1), (17, 1), (311, 1), (6385739, 1), (7569697, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_6385739, pr_7569697])

theorem pr_591466857401264267 : Nat.Prime 591466857401264267 :=
  prime_of_lucasOK 591466857401264267 2 [(2, 1), (295733428700632133, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_295733428700632133])

theorem pr_596361395341997573 : Nat.Prime 596361395341997573 :=
  prime_of_lucasOK 596361395341997573 3 [(2, 2), (7, 1), (8177041, 1), (2604685639, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_8177041, pr_2604685639])

theorem pr_1109162560493495537 : Nat.Prime 1109162560493495537 :=
  prime_of_lucasOK 1109162560493495537 3 [(2, 4), (7, 1), (137, 1), (72286402534769, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_72286402534769])

theorem pr_1113363715491218281 : Nat.Prime 1113363715491218281 :=
  prime_of_lucasOK 1113363715491218281 11 [(2, 3), (3, 1), (5, 1), (139, 1), (2351, 1), (35141, 1), (807931, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_807931])

theorem pr_3666904026979335983 : Nat.Prime 3666904026979335983 :=
  prime_of_lucasOK 3666904026979335983 5 [(2, 1), (7, 1), (137, 1), (179, 1), (223, 1), (10789, 1), (4439273, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_4439273])

theorem pr_3957361841851774709 : Nat.Prime 3957361841851774709 :=
  prime_of_lucasOK 3957361841851774709 2 [(2, 2), (11, 1), (79, 1), (1138481542535033, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1138481542535033])

theorem pr_10937876181589230007 : Nat.Prime 10937876181589230007 :=
  prime_of_lucasOK 10937876181589230007 3 [(2, 1), (3, 1), (7, 1), (97, 1), (2684800240939919, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_2684800240939919])

theorem pr_12803952982974743081 : Nat.Prime 12803952982974743081 :=
  prime_of_lucasOK 12803952982974743081 3 [(2, 3), (5, 1), (17, 1), (33861677, 1), (556066453, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_33861677, pr_556066453])

theorem pr_29674081421228795387 : Nat.Prime 29674081421228795387 :=
  prime_of_lucasOK 29674081421228795387 2 [(2, 1), (11, 1), (4421, 1), (305094296037803, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_305094296037803])

theorem pr_32569836352786568879 : Nat.Prime 32569836352786568879 :=
  prime_of_lucasOK 32569836352786568879 7 [(2, 1), (7, 1), (431, 1), (5397718984551967, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_5397718984551967])

theorem pr_86831752290450621059 : Nat.Prime 86831752290450621059 :=
  prime_of_lucasOK 86831752290450621059 2 [(2, 1), (11, 2), (17, 1), (19, 1), (1110863448180163, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_1110863448180163])

theorem pr_132605116852249422743 : Nat.Prime 132605116852249422743 :=
  prime_of_lucasOK 132605116852249422743 5 [(2, 1), (7723, 1), (8585078133642977, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_8585078133642977])

theorem pr_148281768061956857989 : Nat.Prime 148281768061956857989 :=
  prime_of_lucasOK 148281768061956857989 7 [(2, 2), (3, 2), (11, 1), (379, 1), (11343617, 1), (87096721, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_11343617, pr_87096721])

theorem pr_260674855821959337931 : Nat.Prime 260674855821959337931 :=
  prime_of_lucasOK 260674855821959337931 2 [(2, 1), (3, 1), (5, 1), (17, 1), (511127168278351643, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_511127168278351643])

theorem pr_527002582025476477373 : Nat.Prime 527002582025476477373 :=
  prime_of_lucasOK 527002582025476477373 2 [(2, 2), (293989, 1), (448148214750787, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, pr_293989, pr_448148214750787])

theorem pr_688702513566054485087 : Nat.Prime 688702513566054485087 :=
  prime_of_lucasOK 688702513566054485087 5 [(2, 1), (17, 1), (2357, 1), (8593956844019747, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_8593956844019747])

theorem pr_887811306595610936579 : Nat.Prime 887811306595610936579 :=
  prime_of_lucasOK 887811306595610936579 6 [(2, 1), (13, 1), (124911859, 1), (273365467367, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_124911859, pr_273365467367])

theorem pr_1454695155839012508719 : Nat.Prime 1454695155839012508719 :=
  prime_of_lucasOK 1454695155839012508719 7 [(2, 1), (11, 1), (113, 1), (1571, 1), (381917, 1), (975271859, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_381917, pr_975271859])

theorem pr_1598966335367291386877 : Nat.Prime 1598966335367291386877 :=
  prime_of_lucasOK 1598966335367291386877 2 [(2, 2), (643073, 1), (2045891, 1), (303834133, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, pr_643073, pr_2045891, pr_303834133])

theorem pr_2606748558219593379311 : Nat.Prime 2606748558219593379311 :=
  prime_of_lucasOK 2606748558219593379311 11 [(2, 1), (5, 1), (260674855821959337931, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_260674855821959337931])

theorem pr_3951113901357566941163 : Nat.Prime 3951113901357566941163 :=
  prime_of_lucasOK 3951113901357566941163 2 [(2, 1), (11, 1), (127, 1), (22541, 1), (1626283, 1), (38576591, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_1626283, pr_38576591])

theorem pr_6619436607617561577821 : Nat.Prime 6619436607617561577821 :=
  prime_of_lucasOK 6619436607617561577821 2 [(2, 2), (5, 1), (43, 1), (5783321, 1), (1330899549097, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_5783321, pr_1330899549097])

theorem pr_13238873215235123155643 : Nat.Prime 13238873215235123155643 :=
  prime_of_lucasOK 13238873215235123155643 2 [(2, 1), (6619436607617561577821, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_6619436607617561577821])

theorem pr_41786392085941336711513 : Nat.Prime 41786392085941336711513 :=
  prime_of_lucasOK 41786392085941336711513 5 [(2, 3), (3, 1), (478801, 1), (10191647, 1), (356799479, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_478801, pr_10191647, pr_356799479])

theorem pr_66372872811537965419349 : Nat.Prime 66372872811537965419349 :=
  prime_of_lucasOK 66372872811537965419349 2 [(2, 2), (7, 1), (599, 1), (3957361841851774709, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_3957361841851774709])

theorem pr_67486673498103093587263 : Nat.Prime 67486673498103093587263 :=
  prime_of_lucasOK 67486673498103093587263 3 [(2, 1), (3, 1), (7, 1), (13, 1), (113, 1), (223229, 1), (4900002728011, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_223229, pr_4900002728011])

theorem pr_178913424522778273121797 : Nat.Prime 178913424522778273121797 :=
  prime_of_lucasOK 178913424522778273121797 5 [(2, 2), (3, 2), (101, 1), (765032227, 1), (64319005943, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_765032227, pr_64319005943])

theorem pr_191152515728455804990297 : Nat.Prime 191152515728455804990297 :=
  prime_of_lucasOK 191152515728455804990297 5 [(2, 3), (3, 3), (1427679257, 1), (619862862233, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_1427679257, pr_619862862233])

theorem pr_1458333589512210893020823 : Nat.Prime 1458333589512210893020823 :=
  prime_of_lucasOK 1458333589512210893020823 5 [(2, 1), (657403, 1), (1109162560493495537, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, pr_657403, pr_1109162560493495537])

theorem pr_3074533063536629768994083 : Nat.Prime 3074533063536629768994083 :=
  prime_of_lucasOK 3074533063536629768994083 2 [(2, 1), (2917, 1), (527002582025476477373, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_527002582025476477373])

theorem pr_5356754545738045665610501 : Nat.Prime 5356754545738045665610501 :=
  prime_of_lucasOK 5356754545738045665610501 2 [(2, 2), (3, 1), (5, 3), (7, 1), (19, 1), (37, 1), (347, 1), (8161, 1), (34667, 1), (7392103, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_7392103])

theorem pr_7260403595671318333992941 : Nat.Prime 7260403595671318333992941 :=
  prime_of_lucasOK 7260403595671318333992941 2 [(2, 2), (5, 1), (7, 1), (269, 1), (571, 1), (337632573671485879, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_337632573671485879])

theorem pr_23827906652643024892817221 : Nat.Prime 23827906652643024892817221 :=
  prime_of_lucasOK 23827906652643024892817221 6 [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (1454695155839012508719, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1454695155839012508719])

theorem pr_36894396762439557227928997 : Nat.Prime 36894396762439557227928997 :=
  prime_of_lucasOK 36894396762439557227928997 2 [(2, 2), (3, 1), (3074533063536629768994083, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_3074533063536629768994083])

theorem pr_56461321328388570954549281 : Nat.Prime 56461321328388570954549281 :=
  prime_of_lucasOK 56461321328388570954549281 6 [(2, 5), (5, 1), (7, 1), (13, 1), (184231, 1), (75703729, 1), (278041537, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_184231, pr_75703729, pr_278041537])

theorem pr_87881882040069269554006567 : Nat.Prime 87881882040069269554006567 :=
  prime_of_lucasOK 87881882040069269554006567 5 [(2, 1), (3, 1), (13, 1), (254709619, 1), (4423432455393463, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_254709619, pr_4423432455393463])

theorem pr_1694861886913019051785007323 : Nat.Prime 1694861886913019051785007323 :=
  prime_of_lucasOK 1694861886913019051785007323 3 [(2, 1), (3, 1), (1093, 1), (15061, 1), (268049, 1), (64016938573831, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_268049, pr_64016938573831])

theorem pr_4346742439588489660447090837 : Nat.Prime 4346742439588489660447090837 :=
  prime_of_lucasOK 4346742439588489660447090837 2 [(2, 2), (3, 1), (11, 1), (31, 1), (653252069, 1), (1626100893551807, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_653252069, pr_1626100893551807])

theorem pr_4437001783442413298102238517 : Nat.Prime 4437001783442413298102238517 :=
  prime_of_lucasOK 4437001783442413298102238517 2 [(2, 2), (3, 1), (1117, 1), (1561589, 1), (35652959, 1), (5945561329, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1561589, pr_35652959, pr_5945561329])

theorem pr_7404904172828233502802168709 : Nat.Prime 7404904172828233502802168709 :=
  prime_of_lucasOK 7404904172828233502802168709 2 [(2, 2), (3, 1), (6553, 1), (159209, 1), (591466857401264267, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_159209, pr_591466857401264267])

theorem pr_8948330625021238038517043357 : Nat.Prime 8948330625021238038517043357 :=
  prime_of_lucasOK 8948330625021238038517043357 2 [(2, 2), (11, 1), (6383917, 1), (6799477, 1), (4685183494661, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_6383917, pr_6799477, pr_4685183494661])

theorem pr_30401756084641400260447133321 : Nat.Prime 30401756084641400260447133321 :=
  prime_of_lucasOK 30401756084641400260447133321 6 [(2, 3), (5, 1), (7, 1), (29, 1), (16993, 1), (2384153, 1), (92414147458159, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_2384153, pr_92414147458159])

theorem pr_33921408232943332551995234411 : Nat.Prime 33921408232943332551995234411 :=
  prime_of_lucasOK 33921408232943332551995234411 6 [(2, 1), (5, 1), (7, 1), (187343391409, 1), (2586648733858807, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_187343391409, pr_2586648733858807])

theorem pr_832301230152246929017211697509 : Nat.Prime 832301230152246929017211697509 :=
  prime_of_lucasOK 832301230152246929017211697509 2 [(2, 2), (43, 1), (32633551, 1), (148281768061956857989, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_32633551, pr_148281768061956857989])

theorem pr_1111111111111111111111141111111 : Nat.Prime 1111111111111111111111141111111 :=
  prime_of_lucasOK 1111111111111111111111141111111 3 [(2, 1), (3, 1), (5, 1), (1137157603, 1), (32569836352786568879, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1137157603, pr_32569836352786568879])

theorem pr_1600700297935202629890927463843 : Nat.Prime 1600700297935202629890927463843 :=
  prime_of_lucasOK 1600700297935202629890927463843 3 [(2, 1), (3, 1), (7, 1), (1033, 1), (36894396762439557227928997, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_36894396762439557227928997])

theorem pr_2523821063378969121668352860701 : Nat.Prime 2523821063378969121668352860701 :=
  prime_of_lucasOK 2523821063378969121668352860701 2 [(2, 2), (3, 1), (5, 2), (149, 1), (56461321328388570954549281, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_56461321328388570954549281])

theorem pr_11111101111111111111111111111111 : Nat.Prime 11111101111111111111111111111111 :=
  prime_of_lucasOK 11111101111111111111111111111111 7 [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (13, 1), (37, 1), (179, 1), (431, 1), (38977, 1), (1624417, 1), (292459523, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1624417, pr_292459523])

theorem pr_29788501638367590107536490914507 : Nat.Prime 29788501638367590107536490914507 :=
  prime_of_lucasOK 29788501638367590107536490914507 3 [(2, 1), (3, 1), (59, 1), (27067, 1), (242807, 1), (12803952982974743081, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_242807, pr_12803952982974743081])

theorem pr_83423676869493185729136941814167 : Nat.Prime 83423676869493185729136941814167 :=
  prime_of_lucasOK 83423676869493185729136941814167 5 [(2, 1), (17, 1), (43, 1), (139690574112821, 1), (408483813961133, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_139690574112821, pr_408483813961133])

theorem pr_111111111111111111101111111111111 : Nat.Prime 111111111111111111101111111111111 :=
  prime_of_lucasOK 111111111111111111101111111111111 17 [(2, 1), (5, 1), (761, 1), (2011, 1), (7260403595671318333992941, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_7260403595671318333992941])

theorem pr_1111111111111111111111111111111121 : Nat.Prime 1111111111111111111111111111111121 :=
  prime_of_lucasOK 1111111111111111111111111111111121 6 [(2, 4), (5, 1), (7, 1), (1543, 1), (1567, 1), (1102249, 1), (1543067, 1), (482469699949, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1102249, pr_1543067, pr_482469699949])

theorem pr_1399652279406269080621034534905807 : Nat.Prime 1399652279406269080621034534905807 :=
  prime_of_lucasOK 1399652279406269080621034534905807 5 [(2, 1), (3, 2), (434615011, 1), (178913424522778273121797, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_434615011, pr_178913424522778273121797])

theorem pr_2093091671680083614108387128602769 : Nat.Prime 2093091671680083614108387128602769 :=
  prime_of_lucasOK 2093091671680083614108387128602769 31 [(2, 4), (3, 1), (7, 1), (83, 1), (14011, 1), (5356754545738045665610501, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_5356754545738045665610501])

theorem pr_11111111111111111111111111101111111 : Nat.Prime 11111111111111111111111111101111111 :=
  prime_of_lucasOK 11111111111111111111111111101111111 3 [(2, 1), (3, 1), (5, 1), (37, 1), (113903, 1), (87881882040069269554006567, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_113903, pr_87881882040069269554006567])

theorem pr_111111111111111111101111111111111111 : Nat.Prime 111111111111111111101111111111111111 :=
  prime_of_lucasOK 111111111111111111101111111111111111 17 [(2, 1), (5, 1), (373, 1), (29788501638367590107536490914507, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_29788501638367590107536490914507])

theorem pr_482703292578213139057521352494675431 : Nat.Prime 482703292578213139057521352494675431 :=
  prime_of_lucasOK 482703292578213139057521352494675431 7 [(2, 1), (5, 1), (17, 3), (23, 1), (12373, 1), (728873, 1), (133871071, 1), (353827877723, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_728873, pr_133871071, pr_353827877723])

theorem pr_1111111111111111111111111111151111111 : Nat.Prime 1111111111111111111111111111151111111 :=
  prime_of_lucasOK 1111111111111111111111111111151111111 13 [(2, 1), (5, 1), (41, 1), (311, 1), (4217, 1), (792703, 1), (2606748558219593379311, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_792703, pr_2606748558219593379311])

theorem pr_1122918453144078772725010591416132199 : Nat.Prime 1122918453144078772725010591416132199 :=
  prime_of_lucasOK 1122918453144078772725010591416132199 6 [(2, 1), (3, 1), (210802761953627, 1), (887811306595610936579, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_210802761953627, pr_887811306595610936579])

theorem pr_11111111111111011111111111111111111111 : Nat.Prime 11111111111111011111111111111111111111 :=
  prime_of_lucasOK 11111111111111011111111111111111111111 3 [(2, 1), (3, 5), (5, 1), (11, 1), (223, 1), (78229, 1), (23827906652643024892817221, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_23827906652643024892817221])

theorem pr_38168185038414504508531842680009660957 : Nat.Prime 38168185038414504508531842680009660957 :=
  prime_of_lucasOK 38168185038414504508531842680009660957 2 [(2, 2), (7, 2), (19, 1), (61, 1), (26723, 1), (72067457891731, 1), (87244405371833, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_72067457891731, pr_87244405371833])

theorem pr_111111111111111011111111111111111111111 : Nat.Prime 111111111111111011111111111111111111111 :=
  prime_of_lucasOK 111111111111111011111111111111111111111 21 [(2, 1), (5, 1), (7, 1), (67957, 1), (20979164510869, 1), (1113363715491218281, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_20979164510869, pr_1113363715491218281])

theorem pr_146099252234807211809728515447512236543 : Nat.Prime 146099252234807211809728515447512236543 :=
  prime_of_lucasOK 146099252234807211809728515447512236543 6 [(2, 1), (3, 1), (11, 1), (41, 1), (8291, 1), (12652987, 1), (12046947299, 1), (42721177404029, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_12652987, pr_12046947299, pr_42721177404029])

theorem pr_164044702176889384684788152692809921439 : Nat.Prime 164044702176889384684788152692809921439 :=
  prime_of_lucasOK 164044702176889384684788152692809921439 6 [(2, 1), (3, 1), (7, 1), (103079, 1), (3464253939763, 1), (10937876181589230007, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_103079, pr_3464253939763, pr_10937876181589230007])

theorem pr_326471263654722279024238903873914541409 : Nat.Prime 326471263654722279024238903873914541409 :=
  prime_of_lucasOK 326471263654722279024238903873914541409 3 [(2, 5), (7, 1), (2917877, 1), (7401367, 1), (67486673498103093587263, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_2917877, pr_7401367, pr_67486673498103093587263])

theorem pr_1111111111111111111111111111111111111117 : Nat.Prime 1111111111111111111111111111111111111117 :=
  prime_of_lucasOK 1111111111111111111111111111111111111117 6 [(2, 2), (3, 2), (1015211011, 1), (30401756084641400260447133321, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_1015211011, pr_30401756084641400260447133321])

theorem pr_6047995790874768864885111465396126619373 : Nat.Prime 6047995790874768864885111465396126619373 :=
  prime_of_lucasOK 6047995790874768864885111465396126619373 2 [(2, 2), (567107, 1), (475197721, 1), (1219658124859, 1), (4600171453091, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, pr_567107, pr_475197721, pr_1219658124859, pr_4600171453091])

theorem pr_11111111111111111111111111111111111611111 : Nat.Prime 11111111111111111111111111111111111611111 :=
  prime_of_lucasOK 11111111111111111111111111111111111611111 19 [(2, 1), (3, 2), (5, 1), (311, 1), (787, 1), (80629, 1), (149711, 1), (41786392085941336711513, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_149711, pr_41786392085941336711513])

theorem pr_60485090425210185689227605395270065928803 : Nat.Prime 60485090425210185689227605395270065928803 :=
  prime_of_lucasOK 60485090425210185689227605395270065928803 3 [(2, 1), (3, 2), (23, 1), (146099252234807211809728515447512236543, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_146099252234807211809728515447512236543])

theorem pr_111101111111111111111111111111111111111111 : Nat.Prime 111101111111111111111111111111111111111111 :=
  prime_of_lucasOK 111101111111111111111111111111111111111111 7 [(2, 1), (5, 1), (11, 1), (31, 1), (101, 1), (18397, 1), (35759, 1), (37039, 1), (13238873215235123155643, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_13238873215235123155643])

theorem pr_1111111111111111111111111111111111118111111 : Nat.Prime 1111111111111111111111111111111111118111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111118111111 7 [(2, 1), (5, 1), (7, 1), (4337, 1), (27600042182763703, 1), (132605116852249422743, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_27600042182763703, pr_132605116852249422743])

theorem pr_1302909164471317525903242981724809786428153 : Nat.Prime 1302909164471317525903242981724809786428153 :=
  prime_of_lucasOK 1302909164471317525903242981724809786428153 3 [(2, 3), (17, 1), (251, 1), (38168185038414504508531842680009660957, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_38168185038414504508531842680009660957])

theorem pr_11111111111111111111111011111111111111111111 : Nat.Prime 11111111111111111111111011111111111111111111 :=
  prime_of_lucasOK 11111111111111111111111011111111111111111111 3 [(2, 1), (3, 1), (5, 1), (19, 1), (8293, 1), (594910206562297, 1), (3951113901357566941163, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_594910206562297, pr_3951113901357566941163])

theorem pr_111111111111111111111111111111111111111151111 : Nat.Prime 111111111111111111111111111111111111111151111 :=
  prime_of_lucasOK 111111111111111111111111111111111111111151111 3 [(2, 1), (3, 1), (5, 1), (7, 1), (389, 1), (2371, 1), (77470721, 1), (7404904172828233502802168709, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_77470721, pr_7404904172828233502802168709])

theorem pr_1111111111111111111111111111111111111112111111 : Nat.Prime 1111111111111111111111111111111111111112111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111112111111 11 [(2, 1), (5, 1), (11, 1), (167, 1), (60485090425210185689227605395270065928803, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_60485090425210185689227605395270065928803])

theorem pr_1111111111111111111111111111111711111111111111 : Nat.Prime 1111111111111111111111111111111711111111111111 :=
  prime_of_lucasOK 1111111111111111111111111111111711111111111111 6 [(2, 1), (3, 1), (5, 1), (293, 1), (397, 1), (3666904026979335983, 1), (86831752290450621059, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_3666904026979335983, pr_86831752290450621059])

theorem pr_11111111111111111111111111111117111111111111111 : Nat.Prime 11111111111111111111111111111117111111111111111 :=
  prime_of_lucasOK 11111111111111111111111111111117111111111111111 37 [(2, 1), (5, 1), (1111111111111111111111111111111711111111111111, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_1111111111111111111111111111111711111111111111])

theorem pr_111111111111111111111101111111111111111111111111 : Nat.Prime 111111111111111111111101111111111111111111111111 :=
  prime_of_lucasOK 111111111111111111111101111111111111111111111111 11 [(2, 1), (5, 1), (11, 1), (93615437129, 1), (18092884619176553, 1), (596361395341997573, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_93615437129, pr_18092884619176553, pr_596361395341997573])

theorem pr_411311625406168723996380999085883083570538602631 : Nat.Prime 411311625406168723996380999085883083570538602631 :=
  prime_of_lucasOK 411311625406168723996380999085883083570538602631 11 [(2, 1), (5, 1), (29386700644009, 1), (1399652279406269080621034534905807, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_29386700644009, pr_1399652279406269080621034534905807])

theorem pr_1111111111111111111111111111111111111111111111811 : Nat.Prime 1111111111111111111111111111111111111111111111811 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111111811 2 [(2, 1), (5, 1), (7, 2), (5449, 1), (4257283, 1), (5755517, 1), (341424613, 1), (357024691, 1), (139326800237, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_4257283, pr_5755517, pr_341424613, pr_357024691, pr_139326800237])

theorem pr_11111101111111111111111111111111111111111111111111 : Nat.Prime 11111101111111111111111111111111111111111111111111 :=
  prime_of_lucasOK 11111101111111111111111111111111111111111111111111 6 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (37, 1), (47, 1), (1297, 1), (164044702176889384684788152692809921439, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_164044702176889384684788152692809921439])

theorem pr_111111101111111111111111111111111111111111111111111 : Nat.Prime 111111101111111111111111111111111111111111111111111 :=
  prime_of_lucasOK 111111101111111111111111111111111111111111111111111 17 [(2, 1), (5, 1), (53, 1), (239, 1), (4649, 1), (21589, 1), (1969708709, 1), (4437001783442413298102238517, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1969708709, pr_4437001783442413298102238517])

theorem pr_1111111111111111111111111111111111111111111151111111 : Nat.Prime 1111111111111111111111111111111111111111111151111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111151111111 26 [(2, 1), (5, 1), (41, 1), (1598966335367291386877, 1), (1694861886913019051785007323, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1598966335367291386877, pr_1694861886913019051785007323])

theorem pr_5875678039926084253846465247385716226021581836988737 : Nat.Prime 5875678039926084253846465247385716226021581836988737 :=
  prime_of_lucasOK 5875678039926084253846465247385716226021581836988737 5 [(2, 6), (3, 1), (366832186492520449, 1), (83423676869493185729136941814167, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_366832186492520449, pr_83423676869493185729136941814167])

theorem pr_11111111111111101111111111111111111111111111111111111 : Nat.Prime 11111111111111101111111111111111111111111111111111111 :=
  prime_of_lucasOK 11111111111111101111111111111111111111111111111111111 6 [(2, 1), (3, 1), (5, 1), (29, 1), (37, 1), (1057283741, 1), (326471263654722279024238903873914541409, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1057283741, pr_326471263654722279024238903873914541409])

theorem pr_47856930239258543374426922005640668539599307493322113 : Nat.Prime 47856930239258543374426922005640668539599307493322113 :=
  prime_of_lucasOK 47856930239258543374426922005640668539599307493322113 5 [(2, 7), (3, 2), (101, 1), (411311625406168723996380999085883083570538602631, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_411311625406168723996380999085883083570538602631])

theorem pr_111111111111111111111101111111111111111111111111111111 : Nat.Prime 111111111111111111111101111111111111111111111111111111 :=
  prime_of_lucasOK 111111111111111111111101111111111111111111111111111111 7 [(2, 1), (5, 1), (11, 1), (653, 1), (255764429, 1), (6047995790874768864885111465396126619373, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_255764429, pr_6047995790874768864885111465396126619373])

theorem pr_1111111111111111111111111111111111111111111141111111111 : Nat.Prime 1111111111111111111111111111111111111111111141111111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111141111111111 6 [(2, 1), (3, 1), (5, 1), (109, 1), (7763137, 1), (52588641368621, 1), (832301230152246929017211697509, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_7763137, pr_52588641368621, pr_832301230152246929017211697509])

theorem pr_11111111111111111111111111111111111111111111111011111111 : Nat.Prime 11111111111111111111111111111111111111111111111011111111 :=
  prime_of_lucasOK 11111111111111111111111111111111111111111111111011111111 3 [(2, 1), (3, 2), (5, 1), (12941, 1), (15680200553, 1), (576592916719, 1), (5563064687969, 1), (189675884485693, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_15680200553, pr_576592916719, pr_5563064687969, pr_189675884485693])

theorem pr_111111111111111111111111111111111111111111111611111111111 : Nat.Prime 111111111111111111111111111111111111111111111611111111111 :=
  prime_of_lucasOK 111111111111111111111111111111111111111111111611111111111 37 [(2, 1), (5, 1), (13, 1), (719, 1), (247001, 1), (3586859, 1), (18263761, 1), (50376169, 1), (1458333589512210893020823, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_247001, pr_3586859, pr_18263761, pr_50376169, pr_1458333589512210893020823])

theorem pr_1111111111111111111111111111111111111111111111171111111111 : Nat.Prime 1111111111111111111111111111111111111111111111171111111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111111171111111111 7 [(2, 1), (3, 2), (5, 1), (7, 1), (83, 1), (1326805981, 1), (10005099277973, 1), (1600700297935202629890927463843, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1326805981, pr_10005099277973, pr_1600700297935202629890927463843])

theorem pr_11111111111111111111111111111111111111111111111111111111611 : Nat.Prime 11111111111111111111111111111111111111111111111111111111611 :=
  prime_of_lucasOK 11111111111111111111111111111111111111111111111111111111611 2 [(2, 1), (3, 7), (5, 1), (389937110051, 1), (1302909164471317525903242981724809786428153, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_389937110051, pr_1302909164471317525903242981724809786428153])

theorem pr_111111111111111111111111111111111111111111111111111111111151 : Nat.Prime 111111111111111111111111111111111111111111111111111111111151 :=
  prime_of_lucasOK 111111111111111111111111111111111111111111111111111111111151 12 [(2, 1), (3, 2), (5, 2), (13, 1), (19, 1), (31327, 1), (241752619, 1), (52299732577, 1), (2523821063378969121668352860701, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_241752619, pr_52299732577, pr_2523821063378969121668352860701])

theorem pr_164295227546813893967146045837249111483284937556168430917567 : Nat.Prime 164295227546813893967146045837249111483284937556168430917567 :=
  prime_of_lucasOK 164295227546813893967146045837249111483284937556168430917567 5 [(2, 1), (41, 1), (340999, 1), (5875678039926084253846465247385716226021581836988737, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_340999, pr_5875678039926084253846465247385716226021581836988737])

theorem pr_1111111111111111111111111111111111111111181111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111181111111111111111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111181111111111111111111 13 [(2, 1), (5, 1), (7, 1), (223, 1), (237053, 1), (230535869, 1), (299644780752139, 1), (4346742439588489660447090837, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_237053, pr_230535869, pr_299644780752139, pr_4346742439588489660447090837])

theorem pr_11111111111111111111011111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111011111111111111111111111111111111111111111 :=
  prime_of_lucasOK 11111111111111111111011111111111111111111111111111111111111111 13 [(2, 1), (3, 1), (5, 1), (11, 1), (41, 1), (101, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1), (55897, 1), (830447, 1), (3756629, 1), (191152515728455804990297, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_830447, pr_3756629, pr_191152515728455804990297])

theorem pr_111111111111111111111111111111111111111111111111111111111113111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111113111 :=
  prime_of_lucasOK 111111111111111111111111111111111111111111111111111111111113111 7 [(2, 1), (5, 1), (97, 1), (211, 1), (8999, 1), (120912923, 1), (14708299191186539, 1), (33921408232943332551995234411, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_120912923, pr_14708299191186539, pr_33921408232943332551995234411])

theorem pr_1111111111111111111111111111111111111111111111111111111111111171 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111171 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111111111111111111111171 10 [(2, 1), (3, 1), (5, 1), (13, 1), (36493, 1), (131447, 1), (66372872811537965419349, 1), (8948330625021238038517043357, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_131447, pr_66372872811537965419349, pr_8948330625021238038517043357])

theorem pr_11111111111111111111111111111111111111111111111111111111111119111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111119111 :=
  prime_of_lucasOK 11111111111111111111111111111111111111111111111111111111111119111 6 [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (9449471, 1), (47856930239258543374426922005640668539599307493322113, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_9449471, pr_47856930239258543374426922005640668539599307493322113])

theorem pr_111111111111110111111111111111111111111111111111111111111111111111 : Nat.Prime 111111111111110111111111111111111111111111111111111111111111111111 :=
  prime_of_lucasOK 111111111111110111111111111111111111111111111111111111111111111111 11 [(2, 1), (5, 1), (7, 3), (11, 1), (13, 1), (2909, 1), (1403791, 1), (49400681400019, 1), (1122918453144078772725010591416132199, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1403791, pr_49400681400019, pr_1122918453144078772725010591416132199])

theorem pr_468823253633380215658696671354899203000468823253633380215658699203 : Nat.Prime 468823253633380215658696671354899203000468823253633380215658699203 :=
  prime_of_lucasOK 468823253633380215658696671354899203000468823253633380215658699203 11 [(2, 1), (3, 4), (11, 1), (4235804537, 1), (29674081421228795387, 1), (2093091671680083614108387128602769, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_4235804537, pr_29674081421228795387, pr_2093091671680083614108387128602769])

theorem pr_584795321637426900584796374269005847953216374269005847953216374269 : Nat.Prime 584795321637426900584796374269005847953216374269005847953216374269 :=
  prime_of_lucasOK 584795321637426900584796374269005847953216374269005847953216374269 2 [(2, 2), (3, 1), (19, 1), (139, 1), (5111893169, 1), (7478116247952611, 1), (482703292578213139057521352494675431, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_5111893169, pr_7478116247952611, pr_482703292578213139057521352494675431])

theorem pr_1111111111111111111111111111111111111111111111111111111111112111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111112111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111111111111111111112111111 7 [(2, 1), (5, 1), (17, 1), (3028699, 1), (4604822219, 1), (12831796541, 1), (53029856791273429, 1), (688702513566054485087, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_3028699, pr_4604822219, pr_12831796541, pr_53029856791273429, pr_688702513566054485087])

theorem pr_10111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 10111111111111111111111111111111111111111111111111111111111111111111 :=
  prime_of_lucasOK 10111111111111111111111111111111111111111111111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (19, 1), (101, 1), (1069, 1), (164295227546813893967146045837249111483284937556168430917567, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_164295227546813893967146045837249111483284937556168430917567])

theorem pr_111111111111111111111111311111111111111111111111111111111111111111111 : Nat.Prime 111111111111111111111111311111111111111111111111111111111111111111111 :=
  prime_of_lucasOK 111111111111111111111111311111111111111111111111111111111111111111111 19 [(2, 1), (5, 1), (19, 1), (584795321637426900584796374269005847953216374269005847953216374269, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_584795321637426900584796374269005847953216374269005847953216374269])

theorem pr_1111111111111111111111111111111111111111111111111111111111111117111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111117111111 :=
  prime_of_lucasOK 1111111111111111111111111111111111111111111111111111111111111117111111 6 [(2, 1), (3, 1), (5, 1), (79, 1), (468823253633380215658696671354899203000468823253633380215658699203, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_468823253633380215658696671354899203000468823253633380215658699203])

/-- Divisors of the values in the window, in walk order, for n = 31. -/
def ws31 : List ℕ := [2, 2791, 2, 3, 2, 5, 2, 7, 2, 3, 3, 2791, 11, 3, 31, 41, 3, 89, 919, 3, 3, 2791, 19, 3, 7, 47, 3, 5689, 61543, 3, 3, 2791, 7, 3, 2657, 1069, 3, 7121, 86623787, 3, 3, 2791, 136747219457, 3, 17, 13, 3, 3463, 193, 3, 3, 2791, 11, 3, 13, 7, 3, 38483103484043, 77951, 3, 3, 2791, 163, 3, 84142710293, 41, 3, 7, 17, 3, 3, 2791, 11, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2791, 2, 2791]

theorem case_31 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 31 r} q ∧ 31 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 31 7 4 1111111111111111111111141111111 7 ws31
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111141111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 32. -/
def ws32 : List ℕ := [29, 43, 7, 1323733, 971, 2]

theorem case_32 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 32 r} q ∧ 32 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 32 25 0 11111101111111111111111111111111 0 ws32
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111101111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 33. -/
def ws33 : List ℕ := [11, 7, 11, 211, 11, 31, 11, 7, 11, 23, 11, 2381, 11, 7, 11, 3217, 11, 811, 2]

theorem case_33 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 33 r} q ∧ 33 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 33 13 0 111111111111111111101111111111111 0 ws33
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111101111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 34. -/
def ws34 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 3, 11, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_34 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 34 r} q ∧ 34 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 34 1 2 1111111111111111111111111111111121 1 ws34
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111121 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 35. -/
def ws35 : List ℕ := [7, 101, 11, 23, 11, 101, 7, 373, 11, 101, 11, 46115566752289, 7, 101, 11, 389, 11, 101, 7, 113, 11, 83, 11, 43, 7, 23, 2]

theorem case_35 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 35 r} q ∧ 35 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 35 7 0 11111111111111111111111111101111111 0 ws35
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111111101111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 36. -/
def ws36 : List ℕ := [31, 388273, 2399, 41, 17, 164911, 332393, 269, 41, 1237, 4441, 239, 23, 41, 83, 31, 809, 29, 2]

theorem case_36 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 36 r} q ∧ 36 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 36 16 0 111111111111111111101111111111111111 0 ws36
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111101111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 37. -/
def ws37 : List ℕ := [2, 502221106216547, 2, 3, 2, 5, 2, 7, 2, 3, 3, 502221106216547, 11, 3, 41, 29, 3, 53, 223, 3, 3, 502221106216547, 101, 3, 7, 2571001, 3, 571, 89, 3, 3, 502221106216547, 7, 3, 137, 73, 3, 23, 29, 3, 3, 502221106216547, 71, 3, 19, 13, 3, 17, 671519, 3, 3, 502221106216547, 11, 3, 13, 7, 3, 19, 12073, 3, 3, 502221106216547, 101, 3, 41, 43, 3, 7, 24677413090999, 3, 3, 502221106216547, 11, 3, 131, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 502221106216547, 2, 502221106216547]

theorem case_37 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 37 r} q ∧ 37 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 37 7 5 1111111111111111111111111111151111111 7 ws37
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111151111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 38. -/
def ws38 : List ℕ := [17, 28359151, 127, 223, 7, 107, 587, 2441, 1151, 373, 7, 191, 5576579897011, 2]

theorem case_38 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 38 r} q ∧ 38 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 38 23 0 11111111111111011111111111111111111111 0 ws38
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111011111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 39. -/
def ws39 : List ℕ := [11, 101, 11, 7, 11, 101, 11, 367, 11, 7, 11, 73, 11, 101, 2]

theorem case_39 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 39 r} q ∧ 39 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 39 23 0 111111111111111011111111111111111111111 0 ws39
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111011111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 40. -/
def ws40 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_40 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 40 r} q ∧ 40 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 40 0 7 1111111111111111111111111111111111111117 0 ws40
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111117 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 41. -/
def ws41 : List ℕ := [2, 83, 2, 1733, 2, 3, 2, 3477561184499, 2, 23, 47, 83, 3, 9059, 13, 3, 107, 31, 3, 19, 7, 83, 3, 1432563425897, 128831, 3, 1709, 7, 3, 409, 197, 83, 3, 7, 3083, 3, 109, 563, 3, 49613, 11, 83, 3, 8200529, 7, 3, 127, 67, 3, 59, 41, 83, 3, 199, 19016314989577, 3, 2, 47, 7, 197, 11, 41, 11, 19, 7, 401, 11, 11867, 11, 23, 7, 17, 11, 3048164831, 11, 217739, 7, 31, 11, 503, 11, 19, 7, 257, 11, 32021833, 11, 17, 7, 4507, 11, 23, 11, 211, 7, 89620423, 83, 2, 83]

theorem case_41 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 41 r} q ∧ 41 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 41 5 6 11111111111111111111111111111111111611111 5 ws41
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111111111111111611111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 42. -/
def ws42 : List ℕ := [47, 1884829, 71, 2]

theorem case_42 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 42 r} q ∧ 42 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 42 37 0 111101111111111111111111111111111111111111 0 ws42
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111101111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 43. -/
def ws43 : List ℕ := [2, 173, 2, 3, 2, 5, 2, 7, 2, 3, 3, 173, 11, 3, 17, 691, 3, 18233, 47, 3, 3, 173, 172102913, 3, 7, 73, 3, 61, 307, 3, 3, 173, 7, 3, 17290774253, 29, 3, 977, 17, 3, 3, 173, 557, 3, 53, 13, 3, 1229, 197, 3, 3, 173, 11, 3, 13, 7, 3, 79, 29, 3, 3, 173, 947, 3, 31, 3229, 3, 7, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 173, 2, 173]

theorem case_43 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 43 r} q ∧ 43 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 43 6 8 1111111111111111111111111111111111118111111 6 ws43
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111118111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 44. -/
def ws44 : List ℕ := [1039, 7, 15583, 43, 17, 113, 234383, 7, 367, 3889, 1321, 7927, 206027, 7, 61, 28051, 181, 22194040783, 5821, 7, 17, 935744727865410751, 2]

theorem case_44 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 44 r} q ∧ 44 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 44 20 0 11111111111111111111111011111111111111111111 0 ws44
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111011111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 45. -/
def ws45 : List ℕ := [2, 3, 2, 828280403, 2, 5, 2, 3, 2, 7, 41034036548310533771, 3, 11, 67, 3, 269, 7, 3, 4305781, 47, 11, 3, 101, 79, 3, 7, 13, 3, 919, 89, 7, 3, 11, 23, 3, 73, 21250211, 3, 13, 27587184992309177, 11, 3, 404291, 7, 3, 2, 41034036548310533771, 11, 7, 11, 29, 11, 5309, 11, 7, 11, 17, 11, 1031, 11, 7, 11, 9343, 11, 71, 11, 7, 11, 109, 11, 5844167963, 11, 7, 11, 1933, 11, 1759, 11, 7, 11, 151, 11, 61, 11, 7, 11, 7681, 11, 17, 3, 2, 3]

theorem case_45 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 45 r} q ∧ 45 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 45 4 5 111111111111111111111111111111111111111151111 4 ws45
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111111111111111111111151111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 46. -/
def ws46 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 29, 2, 3, 3, 11, 25741, 3, 7, 41, 3, 59, 379, 3, 3, 11, 7, 3, 1949, 67, 3, 74521, 17, 3, 3, 11, 2579, 3, 2854316959211841859, 7558813, 3, 13, 157, 3, 3, 11, 146436790751, 3, 25692571, 7, 3, 227, 55249, 3, 3, 11, 601, 3, 21013, 179, 3, 7, 481389472013, 3, 3, 11, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_46 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 46 r} q ∧ 46 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 46 6 2 1111111111111111111111111111111111111112111111 6 ws46
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111112111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 47. -/
def ws47 : List ℕ := [2, 35121409, 2, 79, 2, 3, 2, 71, 2, 6229, 101, 35121409, 3, 31, 13, 3, 23, 491, 3, 17, 7, 35121409, 3, 5737, 238602231067, 3, 349, 7, 3, 43, 19, 35121409, 3, 7, 397, 3, 220301, 1487, 3, 359, 11, 35121409, 3, 4517, 7, 3, 53, 27361, 3, 31, 23, 35121409, 3, 17, 47, 3, 67, 627664339, 3, 7, 11, 35121409, 3, 157, 41, 3, 7, 197, 3, 53, 17, 35121409, 3, 75029, 13, 3, 89, 59, 3, 2466647545231, 7, 35121409, 3, 23, 103, 3, 17, 7, 3, 3623, 101, 35121409, 3, 7, 83, 3, 589008936747563, 239, 3, 953983, 11, 35121409, 3, 67, 7, 3, 19, 17, 3, 3803, 73, 35121409, 3, 1039, 41, 3, 20747, 227, 3, 7, 11, 35121409, 3, 193, 307, 3, 7, 601, 3, 86693, 101, 35121409, 3, 19, 13, 3, 4391, 139, 3, 6743069, 7, 35121409, 3, 13413859, 491, 3, 211, 7, 3, 23, 1292257, 35121409, 3, 7, 2851, 3, 1093, 2, 101, 7, 19, 11, 23, 11, 17, 7, 101, 11, 73, 11, 101, 7, 1292257, 11, 101, 11, 73, 7, 19, 11, 17, 11, 101, 7, 23, 11, 43, 11, 4049, 7, 101, 11, 59, 11, 101, 7, 17, 11, 67, 11, 73, 7, 101, 35121409, 2, 35121409]

theorem case_47 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 47 r} q ∧ 47 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 47 15 7 11111111111111111111111111111117111111111111111 15 ws47
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111111111117111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 48. -/
def ws48 : List ℕ := [601, 47, 211219, 613, 19, 30461419, 71, 151, 31, 853, 4969, 167, 11047456959403, 70709, 29, 219931, 776518109, 23, 131, 2473, 3203, 2]

theorem case_48 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 48 r} q ∧ 48 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 48 25 0 111111111111111111111101111111111111111111111111 0 ws48
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111101111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 49. -/
def ws49 : List ℕ := [2, 239, 2, 3, 2, 5, 2, 7, 2, 3, 3, 239, 11, 3, 47, 224201, 3, 29, 1259, 3, 3, 239, 19, 3, 7, 97, 3, 109, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 239, 2, 239]

theorem case_49 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 49 r} q ∧ 49 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 49 2 8 1111111111111111111111111111111111111111111111811 2 ws49
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111111811 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 50. -/
def ws50 : List ℕ := [1101692399, 17, 7, 1297, 1181, 2]

theorem case_50 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 50 r} q ∧ 50 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 50 43 0 11111101111111111111111111111111111111111111111111 0 ws50
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111101111111111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 51. -/
def ws51 : List ℕ := [11, 7, 11, 31, 11, 59, 2]

theorem case_51 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 51 r} q ∧ 51 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 51 43 0 111111101111111111111111111111111111111111111111111 0 ws51
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111101111111111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 52. -/
def ws52 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 3, 11, 26449, 3, 7, 839, 3, 829, 61, 3, 3, 11, 7, 3, 17, 157, 3, 86171077, 29, 3, 3, 11, 397, 3, 146545981, 942639456427633, 3, 13, 41, 3, 3, 11, 19, 3, 283, 7, 3, 604783763, 17, 3, 3, 11, 59, 3, 719, 1087, 3, 7, 173, 3, 3, 11, 389, 3, 41, 19, 3, 59, 13, 3, 3, 11, 2482914929497883640499501, 3, 7, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_52 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 52 r} q ∧ 52 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 52 7 5 1111111111111111111111111111111111111111111151111111 7 ws52
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111151111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 53. -/
def ws53 : List ℕ := [7, 53, 11, 15607, 11, 29, 7, 173, 11, 113, 11, 17, 7, 47, 2]

theorem case_53 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 53 r} q ∧ 53 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 53 37 0 11111111111111101111111111111111111111111111111111111 0 ws53
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111101111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 54. -/
def ws54 : List ℕ := [173, 1696916632776373, 1847, 29, 157, 683, 17341, 23, 17, 587, 7333, 47, 5334448553353, 25081379, 673, 101051303234736351014677, 8534917, 3793, 569, 13361373481, 89, 2]

theorem case_54 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 54 r} q ∧ 54 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 54 31 0 111111111111111111111101111111111111111111111111111111 0 ws54
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111101111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 55. -/
def ws55 : List ℕ := [2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 3, 41, 11, 3, 1009, 1997, 3, 17, 787, 3, 3, 41, 3229, 3, 7, 17, 3, 79, 4559534554007, 3, 3, 41, 7, 3, 3641387, 13627, 3, 811, 99103391843, 3, 3, 41, 32887, 3, 19, 13, 3, 43, 4462868894116866391, 3, 3, 41, 11, 3, 13, 7, 3, 19, 191, 3, 3, 41, 17, 3, 409, 4157, 3, 7, 79, 3, 3, 41, 11, 3, 617, 677, 3, 277, 29, 3, 3, 41, 71, 3, 7, 127, 3, 1447, 7854211, 3, 3, 41, 7, 3, 805773617820211, 421, 3, 31, 67, 3, 3, 41, 313, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 41, 2, 41]

theorem case_55 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 55 r} q ∧ 55 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 55 10 4 1111111111111111111111111111111111111111111141111111111 10 ws55
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111141111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 56. -/
def ws56 : List ℕ := [97, 7, 729852737, 17, 2078339, 59, 41, 7, 1151, 23, 421, 41, 31, 7, 84467, 19, 41, 83, 4483, 7, 6551, 41, 43, 311, 11111111111, 7, 41, 31, 199, 1640657, 173, 7, 47, 19, 563, 17, 41, 7, 1327, 127, 11801, 41, 31, 7, 269, 241, 2]

theorem case_56 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 56 r} q ∧ 56 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 56 8 0 11111111111111111111111111111111111111111111111011111111 0 ws56
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111111111111111111111111111011111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 57. -/
def ws57 : List ℕ := [2, 3, 2, 30517, 2, 5, 2, 3, 2, 7, 853, 3, 11, 103, 3, 173, 7, 3, 23, 24575951, 11, 3, 101, 4877, 3, 7, 13, 3, 443, 71, 7, 3, 11, 29, 3, 17, 19, 3, 13, 43609, 11, 3, 73, 7, 3, 31, 3947, 3, 167, 18044561, 1901, 3, 11, 5189, 3, 72379, 3456043706160013, 3, 47, 13, 11, 3, 7, 19, 3, 23, 31, 3, 154708739, 7, 239, 3, 11, 30891433, 3, 19, 7, 3, 97, 578537, 11, 3, 25111, 3224154643, 3, 7, 13, 3, 41, 19, 7, 3, 11, 16190047168663741979, 3, 331, 12671, 3, 13, 17, 11, 3, 101, 7, 3, 10667, 88969, 3, 829, 7529059, 23, 3, 11, 67, 3, 487, 2, 853, 11, 7, 11, 1901, 11, 239, 11, 7, 11, 23, 11, 1972812947857457977, 11, 7, 11, 167, 11, 5329223963039, 11, 7, 11, 756437633724981059, 11, 2749, 11, 7, 11, 173, 11, 17, 11, 7, 11, 239, 11, 1439, 11, 7, 11, 311737220491, 11, 98944187, 11, 7, 11, 17, 11, 239, 11, 7, 11, 601, 11, 23, 3, 2, 3]

theorem case_57 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 57 r} q ∧ 57 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 57 11 6 111111111111111111111111111111111111111111111611111111111 11 ws57
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111111111111111111111111111611111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 58. -/
def ws58 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 3, 11, 19, 3, 7, 4433855711389854623, 3, 1291, 241, 3, 3, 11, 7, 3, 113, 23, 3, 34371410898730463, 1987, 3, 3, 11, 43, 3, 52081, 19, 3, 13, 233, 3, 3, 11, 4517, 3, 1151, 7, 3, 1547449, 37089409817701, 3, 3, 11, 3576373, 3, 20049241, 251, 3, 7, 24700301597912136924078019, 3, 3, 11, 7757, 3, 31, 43, 3, 4073, 13, 3, 3, 11, 18661, 3, 7, 837257, 3, 631, 19, 3, 3, 11, 7, 3, 5364377, 7639, 3, 2003, 122743981, 3, 3, 11, 29, 3, 1573937051677, 61, 3, 13, 17, 3, 3, 11, 9354442962977253254609, 3, 29, 7, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_58 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 58 r} q ∧ 58 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 58 10 7 1111111111111111111111111111111111111111111111171111111111 10 ws58
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111111171111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 59. -/
def ws59 : List ℕ := [2, 2559647034361, 2, 1811, 2, 3, 2, 4013, 2, 337, 101, 2559647034361, 3, 23, 13, 3, 58765810383936188021, 10321, 3, 19, 7, 2559647034361, 3, 17, 137, 3, 2, 101, 7, 31151, 11, 101, 11, 19, 7, 101, 11, 17027608091569, 11, 101, 7, 11779, 11, 101, 11, 2833, 7, 101, 11, 331, 11, 19, 7, 773, 11, 61, 11, 311, 7, 101, 11, 32905867082489, 11, 101, 7, 811, 11, 101, 11, 19, 7, 83, 11, 251, 11, 101, 7, 4391, 11, 101, 11, 175723901, 7, 101, 2559647034361, 2, 2559647034361]

theorem case_59 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 59 r} q ∧ 59 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 59 2 6 11111111111111111111111111111111111111111111111111111111611 2 ws59
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111111111111111111111111111111111111611 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 60. -/
def ws60 : List ℕ := [2, 3, 2, 79, 2, 5, 2, 3, 2, 27847, 139, 3, 17, 19, 3, 2, 139, 23, 167, 5839, 419, 131, 383, 46439, 17, 5834080742351005230739, 118601822753058757157707, 443, 163, 24944913767, 293, 881, 487, 103, 5880575943373, 86423, 1447639, 2038831, 38183, 23, 17, 29, 19, 47, 827, 107, 8461, 3251, 8369, 83, 158047, 7867, 420886977734709093931, 509, 223, 28097, 17, 229, 1173578469281, 887, 19, 23, 139, 401, 277, 199, 30273116383, 103, 81242652418929077, 29, 2011, 3846751, 17, 744377, 3, 2, 3]

theorem case_60 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 60 r} q ∧ 60 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 60 1 5 111111111111111111111111111111111111111111111111111111111151 1 ws60
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111111111111111111111111111111111111111151 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 61. -/
def ws61 : List ℕ := [2, 733, 2, 3, 2, 5, 2, 7, 2, 3, 3, 733, 11, 3, 31, 41, 3, 61, 12323, 3, 3, 733, 71, 3, 7, 1613, 3, 239, 1100598272753869, 3, 3, 733, 7, 3, 137, 73, 3, 5846591, 103, 3, 3, 733, 23878770484279, 3, 1468801, 13, 3, 109, 23, 3, 3, 733, 11, 3, 13, 7, 3, 30478065209, 491, 3, 3, 733, 101, 3, 199, 41, 3, 7, 131, 3, 3, 733, 11, 3, 619, 226789, 3, 653, 61, 3, 3, 733, 29, 3, 7, 131, 3, 199, 88290563443727588183987, 3, 3, 733, 7, 3, 29, 23, 3, 239, 65779874349743, 3, 3, 733, 19, 3, 659, 13, 3, 31, 17, 3, 3, 733, 11, 3, 13, 7, 3, 5245301, 6585829044266051960199094660277, 3, 3, 733, 8447, 3, 59, 19, 3, 7, 15299, 3, 3, 733, 11, 3, 46489, 67, 3, 1091, 399176526031, 3, 3, 733, 101, 3, 7, 29, 3, 17, 40787, 3, 3, 733, 7, 3, 3911, 17, 3, 43, 971, 3, 3, 733, 16223, 3, 31, 13, 3, 239, 19, 3, 3, 733, 11, 3, 13, 7, 3, 138337051, 463, 3, 3, 733, 101, 3, 806791591189, 2207, 3, 7, 7396477229, 3, 3, 733, 11, 3, 137, 73, 3, 23, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 733, 2, 733]

theorem case_61 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 61 r} q ∧ 61 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 61 19 8 1111111111111111111111111111111111111111181111111111111111111 19 ws61
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111181111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 62. -/
def ws62 : List ℕ := [2777, 77135371, 197, 61, 7, 907, 263, 29, 23, 17, 7, 1559, 983, 563, 69079917131, 404052353, 7, 619, 65033, 2]

theorem case_62 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 62 r} q ∧ 62 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 62 41 0 11111111111111111111011111111111111111111111111111111111111111 0 ws62
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111011111111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 63. -/
def ws63 : List ℕ := [2, 3, 2, 89, 2, 5, 2, 3, 2, 7, 101, 3, 11, 2437, 3, 59, 7, 3, 11613401, 17, 11, 3, 23, 342331173829, 3, 7, 13, 3, 16099570723, 367, 7, 3, 11, 2, 101, 11, 7, 11, 101, 11, 17, 11, 7, 11, 73, 11, 23, 11, 7, 11, 97, 11, 31, 11, 7, 11, 17, 11, 101, 11, 7, 11, 53, 11, 2791, 11, 7, 11, 23, 11, 101, 11, 7, 11, 101, 11, 73, 11, 7, 11, 211, 11, 31, 11, 7, 11, 101, 11, 17, 11, 7, 11, 73, 11, 101, 3, 2, 3]

theorem case_63 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 63 r} q ∧ 63 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 63 3 3 111111111111111111111111111111111111111111111111111111111113111 3 ws63
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111111111111111111111111111111111111111113111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 64. -/
def ws64 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 428528289205271, 2, 3, 3, 11, 23, 3, 7, 523, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_64 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 64 r} q ∧ 64 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 64 1 7 1111111111111111111111111111111111111111111111111111111111111171 1 ws64
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111111111111111111111171 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 65. -/
def ws65 : List ℕ := [2, 41, 2, 47, 2, 3, 2, 5189, 2, 1301, 71, 41, 3, 2551, 13, 3, 17, 139345561, 3, 31, 7, 41, 3, 439, 719, 3, 53522177, 7, 3, 17287046494455458980937, 19, 41, 3, 7, 10789443337, 3, 281, 17, 3, 2, 71, 7, 19, 11, 40171271702187574339, 11, 47, 7, 29, 11, 5317008271, 11, 52553, 7, 3361, 11, 162124273, 11, 557, 7, 19, 11, 523, 11, 3433313483438357, 7, 59, 11, 776484623949497, 11, 2039, 7, 97, 11, 14071, 11, 29, 7, 19, 11, 2035963529, 11, 92219, 7, 43, 11, 1605029, 11, 1503683, 7, 5201297, 11, 47, 11, 413461, 7, 19, 11, 10889, 11, 5078169211, 7, 433, 41, 2, 41]

theorem case_65 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 65 r} q ∧ 65 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 65 3 9 11111111111111111111111111111111111111111111111111111111111119111 3 ws65
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111111111111111111111111111111111111111119111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 66. -/
def ws66 : List ℕ := [47, 1413859, 127857449, 41, 385771, 173, 7309, 89, 41, 17, 31, 59, 90965937317, 2]

theorem case_66 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 66 r} q ∧ 66 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 66 51 0 111111111111110111111111111111111111111111111111111111111111111111 0 ws66
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111110111111111111111111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 67. -/
def ws67 : List ℕ := [2, 493121, 2, 3, 2, 5, 2, 7, 2, 3, 3, 493121, 11, 3, 41, 811, 3, 13121, 18917, 3, 3, 493121, 19, 3, 7, 73, 3, 9455889723227717388391, 79, 3, 3, 493121, 7, 3, 17, 151, 3, 107, 41, 3, 3, 493121, 4889, 3, 109, 13, 3, 1121391269, 113, 3, 3, 493121, 11, 3, 13, 7, 3, 23, 17, 3, 3, 493121, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 493121, 2, 493121]

theorem case_67 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 67 r} q ∧ 67 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 67 6 2 1111111111111111111111111111111111111111111111111111111111112111111 6 ws67
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111111111111111111112111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 68. -/
def ws68 : List ℕ := [2]

theorem case_68 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 68 r} q ∧ 68 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 68 66 0 10111111111111111111111111111111111111111111111111111111111111111111 0 ws68
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_10111111111111111111111111111111111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 69. -/
def ws69 : List ℕ := [2, 3, 2, 53, 2, 5, 2, 3, 2, 7, 17, 3, 11, 3313, 3, 107, 7, 3, 938329199, 1039, 11, 3, 101, 109, 3, 7, 13, 3, 47, 1171, 7, 3, 11, 89, 3, 43, 1031, 3, 13, 317, 11, 3, 41, 7, 3, 779455514821, 527897, 3, 29, 643, 23, 3, 11, 31, 3, 17, 163564617823, 3, 3499, 13, 11, 3, 7, 1871, 3, 1372646347, 29, 3, 97, 7, 323538790413011, 3, 11, 13721, 3, 83, 7, 3, 109, 18337159, 11, 3, 1291, 23, 3, 7, 13, 3, 19288824086759, 31, 7, 3, 11, 283, 3, 147679626209, 19, 3, 13, 7309, 11, 3, 67, 7, 3, 32426670942463273141, 521, 3, 131, 395767, 97, 3, 11, 234138307237, 3, 71, 124681294523, 3, 1177243511, 13, 11, 3, 7, 19, 3, 131, 59, 3, 852145098792149, 7, 1988837, 3, 11, 29, 3, 19, 7, 3, 67938164266864466033, 2646556278818526411451, 11, 3, 41, 73630878935268208741498379, 3, 7, 13, 3, 7512724956703541, 19, 7, 3, 11, 17, 3, 6280442311111, 6301, 3, 13, 373, 11, 3, 23, 7, 3, 577, 31, 3, 17, 51021024907, 17, 3, 11, 1336465660542727681726730092613, 3, 109, 1831, 3, 19, 13, 11, 3, 7, 31647765209, 3, 1523, 17, 3, 316853, 7, 337, 3, 11, 1373, 3, 73, 7, 3, 1429, 29, 11, 3, 239, 31, 3, 7, 13, 3, 151, 191, 7, 3, 11, 59, 3, 17, 587, 3, 13, 55901772240617, 11, 3, 101, 7, 3, 23, 10037, 3, 79, 1315048174202081323096141455493, 97903781, 3, 11, 112909, 3, 485671, 23, 3, 181, 13, 11, 3, 7, 10793063711, 3, 43, 449, 3, 31, 7, 241093, 3, 11, 14496773, 3, 228881099, 7, 3, 1987, 827, 11, 3, 31, 53, 3, 7, 13, 3, 74047, 139, 7, 3, 11, 191, 3, 73, 19, 3, 13, 17, 11, 3, 1279, 7, 3, 7591, 709, 3, 63832396339, 2815254283, 186566948800553183777, 3, 11, 941, 3, 31, 98511879032656753436999293, 3, 10133, 13, 11, 3, 7, 19, 3, 29, 89, 3, 7213, 7, 1367, 3, 11, 17, 3, 19, 7, 3, 18043, 77521, 11, 3, 2549, 27939874967, 3, 7, 13, 3, 17, 19, 7, 3, 11, 4987, 3, 736441, 191, 3, 13, 2546051, 11, 3, 41, 7, 3, 415722883, 17, 3, 285629, 4593527, 1993672786691, 3, 11, 31, 3, 73, 1244141, 3, 19, 13, 11, 3, 7, 197, 3, 1034731411412609, 14737, 3, 659195363, 7, 3041, 3, 11, 247873361, 3, 17, 7, 3, 797258123, 7151, 11, 3, 23, 14387, 3, 7, 13, 3, 166602478319, 31, 7, 3, 11, 53, 3, 990085171282079, 93319, 3, 13, 103, 11, 3, 47, 7, 3, 25612314802843, 863, 3, 907, 557, 109, 3, 11, 29, 3, 463, 73727, 3, 153462897047, 13, 11, 3, 7, 643, 3, 179, 173, 3, 185931398681555495687569, 7, 400337503507, 3, 11, 31547, 3, 73, 7, 3, 1223, 17, 11, 3, 41, 2, 17, 11, 7, 11, 23, 11, 323538790413011, 11, 7, 11, 97, 11, 1988837, 11, 7, 11, 17, 11, 337, 11, 7, 11, 97903781, 11, 241093, 11, 7, 11, 186566948800553183777, 11, 1367, 11, 7, 11, 1993672786691, 11, 3041, 11, 7, 11, 109, 11, 400337503507, 11, 7, 11, 2027, 11, 17, 11, 7, 11, 2251, 11, 1091, 11, 7, 11, 167, 11, 89, 11, 7, 11, 17, 11, 4337, 3, 2, 3]

theorem case_69 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 69 r} q ∧ 69 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 69 44 3 111111111111111111111111311111111111111111111111111111111111111111111 44 ws69
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111111311111111111111111111111111111111111111111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Divisors of the values in the window, in walk order, for n = 70. -/
def ws70 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 3, 11, 1283, 3, 7, 229, 3, 2753, 157012153919, 3, 3, 11, 7, 3, 2461297, 509, 3, 1489, 499, 3, 3, 11, 5934346493, 3, 89, 4930444910401, 3, 13, 61, 3, 3, 11, 19, 3, 68443, 7, 3, 23, 601, 3, 3, 11, 751, 3, 17, 6229, 3, 7, 835643, 3, 3, 11, 749149, 3, 349, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 2, 11]

theorem case_70 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 70 r} q ∧ 70 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 70 6 7 1111111111111111111111111111111111111111111111111111111111111117111111 6 ws70
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111111111111111111111111111111111111111117111111 (by decide +kernel) (by decide +kernel) (by decide +kernel)


end A241100Big

open A241100Big in
theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn70
  interval_cases n
  exacts [case_31, case_32, case_33, case_34, case_35, case_36, case_37, case_38, case_39, case_40, case_41, case_42, case_43, case_44, case_45, case_46, case_47, case_48, case_49, case_50, case_51, case_52, case_53, case_54, case_55, case_56, case_57, case_58, case_59, case_60, case_61, case_62, case_63, case_64, case_65, case_66, case_67, case_68, case_69, case_70]
