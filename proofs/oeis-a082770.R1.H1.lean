import OMAReductions.R_oeis_a082770_R1

-- Step oeis-a082770.R1.H1: hypothesis H1 of reduction oeis-a082770.R1
-- Credit: @YevhenDiachenko0
-- For each of the 444 prefixes m (leading digit 1, 3, 7, 9, at most three digits) the
-- palindrome digits(m) · core · reverse(digits(m)) is prime for some core [c] or [a, b, a].
-- Kernel search over the cores; primality by wheel trial division below 31657 and, above,
-- by gcd with the product of all wheel candidates up to 31657 (sound via Nat.minFac).

namespace OMA.F1A082770

open OMA.S_oeis_a082770

/-- Wheel trial division: in the block at `b` (a multiple of `30`) test the divisors
`b + 7, b + 11, b + 13, b + 17, b + 19, b + 23, b + 29, b + 31`; `true` only if the search
reaches `(b + 7)² > n` within the fuel. -/
def tw (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih b => n < (b + 7) * (b + 7) ||
      (n % (b + 7) != 0 && n % (b + 11) != 0 && n % (b + 13) != 0 && n % (b + 17) != 0 &&
        n % (b + 19) != 0 && n % (b + 23) != 0 && n % (b + 29) != 0 && n % (b + 31) != 0 &&
        ih (b + 30)))

theorem tw_succ (n f b : ℕ) : tw n (f + 1) b = (n < (b + 7) * (b + 7) ||
      (n % (b + 7) != 0 && n % (b + 11) != 0 && n % (b + 13) != 0 && n % (b + 17) != 0 &&
        n % (b + 19) != 0 && n % (b + 23) != 0 && n % (b + 29) != 0 && n % (b + 31) != 0 &&
        tw n f (b + 30))) := rfl

theorem tw_sound (n : ℕ) : ∀ f b, b % 30 = 0 → tw n f b = true →
    ∀ m, b + 7 ≤ m → m % 2 = 1 → m % 3 ≠ 0 → m % 5 ≠ 0 → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro b _ h
    change false = true at h
    exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro b hb h m hbm h2 h3 h5 hmm hdvd
    rw [tw_succ] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    have hmod := Nat.mod_eq_zero_of_dvd hdvd
    rcases h with h | ⟨⟨⟨⟨⟨⟨⟨⟨e7, e11⟩, e13⟩, e17⟩, e19⟩, e23⟩, e29⟩, e31⟩, hr⟩
    · have : (b + 7) * (b + 7) ≤ m * m := Nat.mul_le_mul hbm hbm
      omega
    · rcases Nat.lt_or_ge m (b + 37) with hlt | hge
      · obtain ⟨t, rfl⟩ : ∃ t, m = b + t := ⟨m - b, by omega⟩
        have ht2 : t % 2 = 1 := by omega
        have ht3 : t % 3 ≠ 0 := by omega
        have ht5 : t % 5 ≠ 0 := by omega
        have ht7 : 7 ≤ t := by omega
        have ht37 : t < 37 := by omega
        clear hr hmm hdvd ih
        interval_cases t <;> omega
      · exact ih (b + 30) (by omega) hr m (by omega) h2 h3 h5 hmm hdvd

/-- Product of the wheel candidates `b + 7, b + 11, …, b + 31` over `f` blocks of `30`. -/
def wp : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih b => (b + 7) * (b + 11) * (b + 13) * (b + 17) * (b + 19) * (b + 23) * (b + 29) *
      (b + 31) * ih (b + 30))

theorem wp_succ (f b : ℕ) : wp (f + 1) b = (b + 7) * (b + 11) * (b + 13) * (b + 17) *
    (b + 19) * (b + 23) * (b + 29) * (b + 31) * wp f (b + 30) := rfl

/-- Every `m` coprime to `30` in `[b + 7, b + 7 + 30 f)` divides `wp f b`. -/
theorem wp_dvd : ∀ f b, b % 30 = 0 → ∀ m, b + 7 ≤ m → m < b + 7 + 30 * f →
    m % 2 = 1 → m % 3 ≠ 0 → m % 5 ≠ 0 → m ∣ wp f b := by
  intro f
  induction f with
  | zero => intro b _ m h1 h2; omega
  | succ f ih =>
    intro b hb m hbm hmf h2 h3 h5
    rw [wp_succ]
    rcases Nat.lt_or_ge m (b + 37) with hlt | hge
    · obtain ⟨t, rfl⟩ : ∃ t, m = b + t := ⟨m - b, by omega⟩
      have ht2 : t % 2 = 1 := by omega
      have ht3 : t % 3 ≠ 0 := by omega
      have ht5 : t % 5 ≠ 0 := by omega
      have ht7 : 7 ≤ t := by omega
      have ht37 : t < 37 := by omega
      clear ih hmf h2 h3 h5 hbm hlt
      interval_cases t <;> first | omega |
        repeat (first | exact dvd_refl _ | exact dvd_mul_left _ _ | apply Dvd.dvd.mul_right)
    · exact Dvd.dvd.mul_left (ih (b + 30) (by omega) m (by omega) (by omega) h2 h3 h5) _

/-- The wheel product up to `31657`. -/
def PW : ℕ := wp 1055 0

/-- Primality test for `2 ≤ n < 31657²` with no factor `2, 3, 5`: wheel trial division below
`31657`, otherwise coprime to `PW`. -/
def isPr (n : ℕ) : Bool :=
  decide (2 ≤ n) && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && decide (n < 31657 * 31657) &&
    (if n < 31657 then tw n 10 0 else Nat.gcd n PW == 1)

theorem isPr_sound (n : ℕ) (h : isPr n = true) : n.Prime := by
  unfold isPr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h2, n2⟩, n3⟩, n5⟩, hlt⟩, hg⟩ := h
  by_contra hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd := Nat.minFac_dvd n
  have m2 : n.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with e | e
    · rw [e] at hdvd; omega
    · exact e
  have m3 : n.minFac % 3 ≠ 0 := by
    intro e
    have h3 : 3 ∣ n := (Nat.dvd_of_mod_eq_zero e).trans hdvd
    omega
  have m5 : n.minFac % 5 ≠ 0 := by
    intro e
    have h5 : 5 ∣ n := (Nat.dvd_of_mod_eq_zero e).trans hdvd
    omega
  have m7 : 7 ≤ n.minFac := by
    have := hmp.two_le
    rcases (by omega : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨
      n.minFac = 6 ∨ 7 ≤ n.minFac) with e | e | e | e | e | e <;> omega
  split_ifs at hg with hsmall
  · exact tw_sound n 10 0 rfl hg n.minFac (by omega) m2 m3 m5 (by rw [pow_two] at hle; exact hle)
      hdvd
  rw [beq_iff_eq] at hg
  have hmB : n.minFac < 0 + 7 + 30 * 1055 := by
    rw [pow_two] at hle
    by_contra hge
    have : 31657 * 31657 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdP : n.minFac ∣ PW := wp_dvd 1055 0 rfl n.minFac (by omega) hmB m2 m3 m5
  have hg1 : n.minFac ∣ Nat.gcd n PW := Nat.dvd_gcd hdvd hdP
  rw [hg] at hg1
  exact absurd (Nat.dvd_one.mp hg1) hmp.one_lt.ne'

/-- Decimal digits (least significant first) with fuel `f`. -/
def dl (f n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih n => if n = 0 then [] else (n % 10) :: ih (n / 10)) f n

theorem dl_eq : ∀ f n, n < 10 ^ f → dl f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [dl]
  | succ f ih =>
    intro n hn
    show (if n = 0 then [] else (n % 10) :: dl f (n / 10)) = _
    split_ifs with h0
    · subst h0; simp
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        ih (n / 10) (by rw [pow_succ] at hn; omega)]

/-- The palindrome `m · core · reverse(m)` (digits of `m`, then `core`, then `m` reversed). -/
def pal (m : ℕ) (c : List ℕ) : ℕ :=
  Nat.ofDigits 10 ((dl 4 m).reverse ++ c ++ dl 4 m)

theorem pal_wit (m : ℕ) (hm0 : 0 < m) (hm : m < 10 ^ 4) (c : List ℕ) (hcr : c.reverse = c)
    (hc10 : ∀ x ∈ c, x < 10) (hcl : c ≠ []) (hp : (pal m c).Prime) :
    ∃ p, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m ∧ 2 * digitCount m < digitCount p := by
  have hdl := dl_eq 4 m hm
  have hA10 : ∀ x ∈ Nat.digits 10 m, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hAne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hAlast := Nat.getLast_digit_ne_zero 10 (show m ≠ 0 by omega)
  have hL10 : ∀ x ∈ (Nat.digits 10 m).reverse ++ c ++ Nat.digits 10 m, x < 10 := by
    intro x hx
    simp only [List.mem_append, List.mem_reverse] at hx
    rcases hx with (h | h) | h
    · exact hA10 x h
    · exact hc10 x h
    · exact hA10 x h
  have hLlast : ∀ (h : (Nat.digits 10 m).reverse ++ c ++ Nat.digits 10 m ≠ []),
      ((Nat.digits 10 m).reverse ++ c ++ Nat.digits 10 m).getLast h ≠ 0 := by
    intro h
    rw [List.getLast_append_of_ne_nil h hAne]
    exact hAlast
  have hdig := Nat.digits_ofDigits 10 (by norm_num) _ hL10 hLlast
  refine ⟨Nat.ofDigits 10 ((Nat.digits 10 m).reverse ++ c ++ Nat.digits 10 m), ?_, ?_, ?_, ?_⟩
  · rw [pal, hdl] at hp
    exact hp
  · unfold IsPalindrome
    rw [hdig]
    simp [hcr]
  · refine ⟨((Nat.digits 10 m).reverse ++ c).length, ?_⟩
    have hlt : Nat.ofDigits 10 ((Nat.digits 10 m).reverse ++ c) <
        10 ^ ((Nat.digits 10 m).reverse ++ c).length :=
      Nat.ofDigits_lt_base_pow_length (by norm_num) (fun x hx => hL10 x (List.mem_append_left _ hx))
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  · unfold digitCount
    rw [hdig]
    simp only [List.length_append, List.length_reverse]
    have := List.length_pos_of_ne_nil hcl
    omega

/-- Candidate cores: one middle digit, then three digits `a b a`. -/
def cores : List (List ℕ) :=
  (List.range 10).map (fun c => [c]) ++ (List.range 100).map (fun t => [t / 10, t % 10, t / 10])

theorem cores_ok : cores.all (fun c => c.reverse == c && c.all (· < 10) && c.length != 0) = true := by
  decide +kernel

/-- Some core gives a palindromic prime. -/
def ok (m : ℕ) : Bool := cores.any (fun c => isPr (pal m c))

/-- All prefixes with leading digit `d` and at most three digits. -/
def okD (d : ℕ) : Bool :=
  (List.range 3).all (fun k => (List.range (10 ^ k)).all (fun r => ok (d * 10 ^ k + r)))
set_option maxHeartbeats 100000000 in
theorem okD1 : okD 1 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem okD3 : okD 3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem okD7 : okD 7 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
theorem okD9 : okD 9 = true := by decide +kernel

theorem H1_holds : ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ k : ℕ, k ≤ 2 → ∀ r : ℕ, r < 10 ^ k →
    ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p (d * 10 ^ k + r) ∧
      2 * digitCount (d * 10 ^ k + r) < digitCount p := by
  intro d hd k hk r hr
  have hdD : okD d = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact okD1
    · exact okD3
    · exact okD7
    · exact okD9
  have hok : ok (d * 10 ^ k + r) = true := by
    unfold okD at hdD
    simp only [List.all_eq_true, List.mem_range] at hdD
    exact hdD k (by omega) r hr
  obtain ⟨c, hc, hpc⟩ := List.any_eq_true.mp hok
  have hcp := List.all_eq_true.mp cores_ok c hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at hcp
  have hd9 : 1 ≤ d ∧ d ≤ 9 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  have hm : d * 10 ^ k + r < 10 ^ 4 := by
    interval_cases k <;> omega
  have hm0 : 0 < d * 10 ^ k + r := by
    have : 0 < 10 ^ k := by positivity
    have : 0 < d * 10 ^ k := Nat.mul_pos (by omega) this
    omega
  exact pal_wit _ hm0 hm c hcp.1.1 hcp.1.2 (fun e => hcp.2 (by rw [e]; rfl)) (isPr_sound _ hpc)

end OMA.F1A082770

theorem OMA.solution : OMA.R_oeis_a082770_R1.H1 := OMA.F1A082770.H1_holds
