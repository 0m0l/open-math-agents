import OMAReductions.R_oeis_a237284_R1_H1_R1
import Mathlib

/-! For each `21 ≤ n ≤ 278` an explicit prime `p < 2 n` with `2 n - p` and `π(p)` prime. A bitset sieve up to `560` (fields of width `10`) gives primality, and `π(p)` is read off the same
sieve by casting out `2 ^ 10 - 1`; the kernel checks every witness. -/
/-- `a237284_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a237284_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a237284_trial p fuel (d + 1))

theorem a237284_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a237284_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a237284_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a237284_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test by trial division, agreeing with `Nat.Prime`. -/
def a237284_isPrime (p : ℕ) : Bool := 2 ≤ p && a237284_trial p p 2

theorem a237284_isPrime_iff (p : ℕ) : a237284_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a237284_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a237284_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩

theorem a237284_isPrime_false (p : ℕ) (h : ¬ p.Prime) : a237284_isPrime p = false := by
  cases hb : a237284_isPrime p
  · rfl
  · exact absurd ((a237284_isPrime_iff p).mp hb) h


/- ### Arithmetic-progression masks, built by doubling -/

/-- Doubling loop: with `r` holding the bits `a + j * s` for `j < m` and `u = m * s`,
add a shifted copy until the step exceeds `L`. -/
def a237284_apLoop (L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, r, _ => r
  | g + 1, r, u => if L < u then r else a237284_apLoop L g (r ||| (r <<< u)) (2 * u)

/-- The bits `a + j * s` (for all `j`) that are at most `L`. -/
def a237284_ap (a s L : ℕ) : ℕ := a237284_apLoop L 64 (1 <<< a) s &&& ((1 <<< (L + 1)) - 1)

theorem a237284_apLoop_spec (L a s : ℕ) (hs : 0 < s) : ∀ g r m,
    (∀ i, r.testBit i = true ↔ ∃ j, j < m ∧ i = a + j * s) → 0 < m → L < 2 ^ g * (m * s) →
    (∀ i, (a237284_apLoop L g r (m * s)).testBit i = true → ∃ j, i = a + j * s) ∧
    (∀ j, j * s ≤ L → (a237284_apLoop L g r (m * s)).testBit (a + j * s) = true) := by
  intro g
  induction g with
  | zero =>
    intro r m hr hm hL
    simp only [pow_zero, one_mul] at hL
    simp only [a237284_apLoop]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨j, _, rfl⟩ := (hr i).mp hi
      exact ⟨j, rfl⟩
    · exact (hr _).mpr ⟨j, Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hj hL), rfl⟩
  | succ g ih =>
    intro r m hr hm hL
    by_cases hLu : L < m * s
    · simp only [a237284_apLoop, if_pos hLu]
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · obtain ⟨j, _, rfl⟩ := (hr i).mp hi
        exact ⟨j, rfl⟩
      · exact (hr _).mpr ⟨j, Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hj hLu), rfl⟩
    · simp only [a237284_apLoop, if_neg hLu]
      have hr' : ∀ i, (r ||| (r <<< (m * s))).testBit i = true ↔
          ∃ j, j < 2 * m ∧ i = a + j * s := by
        intro i
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, hr]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨hi, j, hj, hij⟩)
          · exact ⟨j, by omega, rfl⟩
          · refine ⟨j + m, by omega, ?_⟩
            rw [Nat.add_mul]
            omega
        · rintro ⟨j, hj, rfl⟩
          by_cases hjm : j < m
          · exact Or.inl ⟨j, hjm, rfl⟩
          · right
            have h1 : m * s ≤ j * s := Nat.mul_le_mul_right s (by omega)
            have h2 : (j - m) * s = j * s - m * s := Nat.sub_mul j m s
            refine ⟨by omega, j - m, by omega, by omega⟩
      have hL' : L < 2 ^ g * ((2 * m) * s) := by
        rw [pow_succ] at hL
        calc L < 2 ^ g * 2 * (m * s) := hL
          _ = 2 ^ g * ((2 * m) * s) := by ring
      have := ih (r ||| (r <<< (m * s))) (2 * m) hr' (by omega) hL'
      rwa [show 2 * m * s = 2 * (m * s) by ring] at this

theorem a237284_ap_spec (a s L : ℕ) (hs : 0 < s) (hL : L < 2 ^ 64) (i : ℕ) :
    (a237284_ap a s L).testBit i = true ↔ i ≤ L ∧ ∃ j, i = a + j * s := by
  have h1 : ∀ i, (1 <<< a).testBit i = true ↔ ∃ j, j < 1 ∧ i = a + j * s := by
    intro i
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    constructor
    · intro h
      exact ⟨0, by omega, by simp at h; omega⟩
    · rintro ⟨j, hj, rfl⟩
      simp [show j = 0 by omega]
  have hL' : L < 2 ^ 64 * (1 * s) := by
    calc L < 2 ^ 64 := hL
      _ ≤ 2 ^ 64 * (1 * s) := by rw [one_mul]; exact Nat.le_mul_of_pos_right _ hs
  have hspec := a237284_apLoop_spec L a s hs 64 (1 <<< a) 1 h1 (by omega) hL'
  rw [one_mul] at hspec
  unfold a237284_ap
  rw [Nat.one_shiftLeft (L + 1), Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨by omega, hspec.1 i h⟩
  · rintro ⟨hi, j, rfl⟩
    refine ⟨hspec.2 j ?_, by omega⟩
    omega

/- ### The prime sieve: bit `c * f` is set exactly when `c ≤ N` is prime -/

/-- OR in the multiples `e * e, e * e + e, …` (scaled by `f`) of every prime `e ≥ d` with
`e * e ≤ N`. -/
def a237284_comp (f N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | g + 1, d, acc =>
    if N < d * d then acc
    else a237284_comp f N g (d + 1)
      (if a237284_isPrime d = true then acc ||| a237284_ap (f * (d * d)) (f * d) (f * N) else acc)

theorem a237284_comp_spec (f N i : ℕ) : ∀ g d acc, N < (d + g) * (d + g) →
    ((a237284_comp f N g d acc).testBit i = true ↔ acc.testBit i = true ∨
      ∃ e, d ≤ e ∧ e * e ≤ N ∧ e.Prime ∧
        (a237284_ap (f * (e * e)) (f * e) (f * N)).testBit i = true) := by
  intro g
  induction g with
  | zero =>
    intro d acc hN
    simp only [a237284_comp, Nat.add_zero] at hN ⊢
    constructor
    · exact Or.inl
    · rintro (h | ⟨e, hde, he, _⟩)
      · exact h
      · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
        omega
  | succ g ih =>
    intro d acc hN
    by_cases hd : N < d * d
    · simp only [a237284_comp, if_pos hd]
      constructor
      · exact Or.inl
      · rintro (h | ⟨e, hde, he, _⟩)
        · exact h
        · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
          omega
    · simp only [a237284_comp, if_neg hd]
      rw [ih (d + 1) _ (by rw [show d + 1 + g = d + (g + 1) by omega]; exact hN)]
      have hacc : ∀ x : ℕ, ((if a237284_isPrime d = true then acc ||| x else acc).testBit i = true
          ↔ acc.testBit i = true ∨ (d.Prime ∧ x.testBit i = true)) := by
        intro x
        by_cases hp : d.Prime
        · simp [(a237284_isPrime_iff d).mpr hp, hp]
        · simp [a237284_isPrime_false d hp, hp]
      rw [hacc]
      constructor
      · rintro ((h | ⟨hp, h⟩) | ⟨e, hde, he, hp, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, le_rfl, by omega, hp, h⟩
        · exact Or.inr ⟨e, by omega, he, hp, h⟩
      · rintro (h | ⟨e, hde, he, hp, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
          · exact Or.inl (Or.inr ⟨hp, h⟩)
          · exact Or.inr ⟨e, hlt, he, hp, h⟩

/-- `c ≥ 2` is composite exactly when a prime `e` with `e * e ≤ c` divides it. -/
theorem a237284_composite (c : ℕ) (hc : 2 ≤ c) :
    (∃ e, e.Prime ∧ e * e ≤ c ∧ e ∣ c) ↔ ¬ c.Prime := by
  constructor
  · rintro ⟨e, he, hec, hdvd⟩ hcp
    rcases hcp.eq_one_or_self_of_dvd e hdvd with h | h
    · exact he.one_lt.ne' h
    · subst h
      have := he.two_le
      nlinarith
  · intro hcp
    refine ⟨c.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd c⟩
    have := Nat.minFac_sq_le_self (by omega) hcp
    nlinarith

/-- The sieve: bit `i` is set iff `i = c * f` with `c ≤ N` prime. -/
def a237284_sieve (f N : ℕ) : ℕ :=
  ((a237284_ap 0 f (f * N) ^^^ a237284_comp f N (N + 1) 2 0) >>> (2 * f)) <<< (2 * f)

theorem a237284_sieve_spec (f N : ℕ) (hf : 0 < f) (hN : f * N < 2 ^ 64) (i : ℕ) :
    (a237284_sieve f N).testBit i = true ↔ ∃ c, i = c * f ∧ c ≤ N ∧ c.Prime := by
  have hU : ∀ i, (a237284_ap 0 f (f * N)).testBit i = true ↔ i ≤ f * N ∧ ∃ j, i = j * f := by
    intro i
    rw [a237284_ap_spec 0 f (f * N) hf hN]
    simp
  have hC : ∀ i, (a237284_comp f N (N + 1) 2 0).testBit i = true ↔
      ∃ e, 2 ≤ e ∧ e * e ≤ N ∧ e.Prime ∧ i ≤ f * N ∧ ∃ j, i = (e * e + j * e) * f := by
    intro i
    rw [a237284_comp_spec f N i (N + 1) 2 0 (by nlinarith)]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    apply exists_congr
    intro e
    apply and_congr_right
    intro he2
    apply and_congr_right
    intro hee
    apply and_congr_right
    intro hp
    rw [a237284_ap_spec _ _ _ (Nat.mul_pos hf (by omega)) hN]
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    constructor <;> intro h <;> rw [h] <;> ring
  unfold a237284_sieve
  simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_xor]
  constructor
  · rintro ⟨hi, hx⟩
    rw [show 2 * f + (i - 2 * f) = i by omega] at hx
    cases hu : (a237284_ap 0 f (f * N)).testBit i <;>
      cases hc : (a237284_comp f N (N + 1) 2 0).testBit i <;> rw [hu, hc] at hx <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        Bool.false_eq_true] at hx
    · obtain ⟨e, _, hee, _, hiN, j, rfl⟩ := (hC _).mp hc
      have := (hU ((e * e + j * e) * f)).mpr ⟨hiN, _, rfl⟩
      rw [hu] at this
      exact absurd this (by simp)
    · obtain ⟨hiN, c, rfl⟩ := (hU _).mp hu
      have hcN : c ≤ N := by
        rw [mul_comm] at hiN
        exact Nat.le_of_mul_le_mul_left hiN hf
      have hc2 : 2 ≤ c := by
        by_contra h
        have : c * f < 2 * f := Nat.mul_lt_mul_of_pos_right (by omega) hf
        omega
      refine ⟨c, rfl, hcN, ?_⟩
      by_contra hcp
      obtain ⟨e, he, hec, hdvd⟩ := (a237284_composite c hc2).mpr hcp
      obtain ⟨t, rfl⟩ := hdvd
      have het : e ≤ t := Nat.le_of_mul_le_mul_left hec he.pos
      have h1 : (e * e + (t - e) * e) * f = e * t * f := by
        congr 1
        rw [Nat.sub_mul, mul_comm t e]
        have : e * e ≤ e * t := hec
        omega
      have := (hC (e * t * f)).mpr ⟨e, he.two_le, le_trans hec hcN, he, hiN, t - e, h1.symm⟩
      rw [hc] at this
      exact absurd this (by simp)
  · rintro ⟨c, rfl, hcN, hcp⟩
    have hc2 := hcp.two_le
    have hge : c * f ≥ 2 * f := Nat.mul_le_mul_right f hc2
    refine ⟨hge, ?_⟩
    rw [show 2 * f + (c * f - 2 * f) = c * f by omega]
    have hu : (a237284_ap 0 f (f * N)).testBit (c * f) = true :=
      (hU _).mpr ⟨by rw [mul_comm]; exact Nat.mul_le_mul_left f hcN, c, rfl⟩
    have hc : (a237284_comp f N (N + 1) 2 0).testBit (c * f) = false := by
      cases h : (a237284_comp f N (N + 1) 2 0).testBit (c * f)
      · rfl
      · exfalso
        obtain ⟨e, _, _, he, _, j, hj⟩ := (hC _).mp h
        have hcj : c = e * e + j * e := Nat.eq_of_mul_eq_mul_right hf hj
        apply (a237284_composite c hc2).mp _ hcp
        refine ⟨e, he, by omega, ?_⟩
        rw [hcj]
        exact Dvd.dvd.add (Dvd.intro e rfl) (Dvd.intro_left j rfl)
    rw [hu, hc]
    rfl


/- ### Counting: casting out `2 ^ f - 1` -/

/-- If every set bit of `x < 2 ^ (f * m)` sits at a multiple of `f`, then modulo `2 ^ f - 1`
the number `x` is the number of `c < m` with bit `f * c` set (since `2 ^ f ≡ 1`). -/
theorem a237284_castout (f : ℕ) (hf : 0 < f) : ∀ m x, x < 2 ^ (f * m) →
    (∀ i, x.testBit i = true → f ∣ i) →
    x % (2 ^ f - 1) = Nat.count (fun c => x.testBit (f * c) = true) m % (2 ^ f - 1) := by
  intro m
  induction m with
  | zero =>
    intro x hx _
    simp at hx
    subst hx
    simp
  | succ m ih =>
    intro x hx hbits
    set M := 2 ^ f - 1 with hM
    have h2f : 2 ≤ 2 ^ f := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
    -- the low field holds only bit 0
    have hb : x % 2 ^ f = if x.testBit 0 = true then 1 else 0 := by
      have hlow : ∀ i, 0 < i → (x % 2 ^ f).testBit i = false := by
        intro i hi
        rw [Nat.testBit_mod_two_pow]
        cases h : x.testBit i
        · simp
        · have := hbits i h
          have : f ≤ i := Nat.le_of_dvd hi this
          simp; omega
      have hdiv : x % 2 ^ f / 2 = 0 := by
        apply Nat.zero_of_testBit_eq_false
        intro i
        rw [← Nat.testBit_succ]
        exact hlow (i + 1) (by omega)
      have h0 : (x % 2 ^ f).testBit 0 = x.testBit 0 := by
        rw [Nat.testBit_mod_two_pow]
        simp [hf]
      have hsplit := Nat.mod_add_div (x % 2 ^ f) 2
      rw [hdiv, Nat.mul_zero, Nat.add_zero] at hsplit
      rw [← hsplit, ← h0, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one (x % 2 ^ f) with h | h <;> simp [h]
    set y := x / 2 ^ f with hy
    have hyl : y < 2 ^ (f * m) := by
      rw [hy, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rw [show f * m + f = f * (m + 1) by ring]
      exact hx
    have hybits : ∀ i, y.testBit i = true → f ∣ i := by
      intro i hi
      rw [hy, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at hi
      have := hbits _ hi
      exact (Nat.dvd_add_right (dvd_refl f)).mp this
    have ihy := ih y hyl hybits
    have hyc : Nat.count (fun c => y.testBit (f * c) = true) m =
        Nat.count (fun c => x.testBit (f * (c + 1)) = true) m := by
      congr 1
      funext c
      rw [hy, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, mul_add, mul_one, add_comm]
    rw [hyc] at ihy
    rw [Nat.count_succ', Nat.mul_zero]
    have hx2 : x = x % 2 ^ f + 2 ^ f * y := (Nat.mod_add_div x (2 ^ f)).symm
    have hmod : 2 ^ f ≡ 1 [MOD M] := by
      have : 2 ^ f = M + 1 := by omega
      rw [this]
      exact Nat.ModEq.symm (by simp [Nat.ModEq])
    have key : x ≡ x % 2 ^ f + y [MOD M] := by
      conv_lhs => rw [hx2]
      exact Nat.ModEq.add_left _ (by simpa using hmod.mul_right y)
    show x ≡ _ [MOD M]
    refine key.trans ?_
    rw [hb, add_comm]
    exact Nat.ModEq.add_right _ ihy

theorem a237284_count_congr (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ∀ q, (∀ c, c < q → (P c ↔ Q c)) → Nat.count P q = Nat.count Q q := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro h
    rw [Nat.count_succ, Nat.count_succ, ih (fun c hc => h c (by omega))]
    simp only [h q (by omega)]

/-- `Nat.count Nat.Prime q`, read off the sieve with fields of width `f`. -/
theorem a237284_count (f N q : ℕ) (hf : 0 < f) (hN : f * N < 2 ^ 64) (hq : q ≤ N + 1)
    (hqf : q < 2 ^ f - 1) :
    Nat.count Nat.Prime q = a237284_sieve f N % 2 ^ (f * q) % (2 ^ f - 1) := by
  set x := a237284_sieve f N % 2 ^ (f * q) with hx
  have hxl : x < 2 ^ (f * q) := Nat.mod_lt _ (by positivity)
  have hbit : ∀ i, x.testBit i = (decide (i < f * q) && (a237284_sieve f N).testBit i) := by
    intro i
    rw [hx, Nat.testBit_mod_two_pow]
  have hxb : ∀ i, x.testBit i = true → f ∣ i := by
    intro i hi
    rw [hbit, Bool.and_eq_true] at hi
    obtain ⟨c, rfl, _⟩ := (a237284_sieve_spec f N hf hN i).mp hi.2
    exact Dvd.intro_left c rfl
  have hc := a237284_castout f hf q x hxl hxb
  have hcc : Nat.count (fun c => x.testBit (f * c) = true) q = Nat.count Nat.Prime q := by
    apply a237284_count_congr
    intro c hc
    rw [hbit, Bool.and_eq_true, decide_eq_true_eq, a237284_sieve_spec f N hf hN]
    constructor
    · rintro ⟨_, c', h, _, hp⟩
      rw [mul_comm] at h
      rwa [Nat.eq_of_mul_eq_mul_right hf h]
    · intro hp
      exact ⟨Nat.mul_lt_mul_of_pos_left hc hf, c, mul_comm f c, by omega, hp⟩
  rw [hc, hcc, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.count_le Nat.Prime) hqf)]

/-- `nth Nat.Prime i = q` from the sieve: `q` is prime and `i` primes lie below it. -/
theorem a237284_nth (f N q i : ℕ) (hf : 0 < f) (hN : f * N < 2 ^ 64) (hq : q ≤ N + 1)
    (hqf : q < 2 ^ f - 1) (hp : q.Prime)
    (hi : a237284_sieve f N % 2 ^ (f * q) % (2 ^ f - 1) = i) : Nat.nth Nat.Prime i = q := by
  rw [← hi, ← a237284_count f N q hf hN hq hqf]
  exact Nat.nth_count hp


def a237284_S : ℕ := a237284_sieve 10 560

def a237284_pr (q : ℕ) : Bool := a237284_S.testBit (10 * q)

def a237284_cnt (x : ℕ) : ℕ := a237284_S % (1 <<< (10 * x)) % (2 ^ 10 - 1)

theorem a237284_pr_sound (q : ℕ) (h : a237284_pr q = true) : q.Prime := by
  unfold a237284_pr at h
  rw [a237284_S, a237284_sieve_spec 10 560 (by norm_num) (by norm_num)] at h
  obtain ⟨c, hc, _, hp⟩ := h
  have : q = c := by omega
  rwa [this]

theorem a237284_cnt_eq (x : ℕ) (hx : x ≤ 561) : Nat.count Nat.Prime x = a237284_cnt x := by
  rw [a237284_cnt, Nat.one_shiftLeft, a237284_S]
  exact a237284_count 10 560 x (by norm_num) (by norm_num) hx (by norm_num; omega)

/-- `p` is a witness for `n`: `p < 2 n`, and `p`, `2 n - p` and `π(p)` are prime. -/
def a237284_ok (n p : ℕ) : Bool :=
  decide (p < 2 * n) && decide (p + 1 ≤ 561) && decide (2 * n - p ≤ 560) && a237284_pr p &&
    a237284_pr (2 * n - p) && a237284_pr (a237284_cnt (p + 1))

theorem a237284_ok_mem (n p : ℕ) (h : a237284_ok n p = true) :
    p ∈ (Finset.range (2 * n)).filter
      (fun p => p.Prime ∧ (2 * n - p).Prime ∧ (Nat.primeCounting p).Prime) := by
  simp only [a237284_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨h1, a237284_pr_sound _ h4, a237284_pr_sound _ h5, ?_⟩
  have hc : Nat.primeCounting p = a237284_cnt (p + 1) := by
    rw [← a237284_cnt_eq (p + 1) h2]
    rfl
  rw [hc]
  exact a237284_pr_sound _ h6

theorem a237284_pos (n p : ℕ) (h : a237284_ok n p = true) : 0 < OMA.S_oeis_a237284.a n := by
  unfold OMA.S_oeis_a237284.a
  exact Finset.card_pos.mpr ⟨p, a237284_ok_mem n p h⟩

def a237284_walk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: t => a237284_ok n p && a237284_walk (n + 1) t

theorem a237284_walk_sound : ∀ (T : List ℕ) (lo : ℕ), a237284_walk lo T = true →
    ∀ n, lo ≤ n → n < lo + T.length → 0 < OMA.S_oeis_a237284.a n := by
  intro T
  induction T with
  | nil => intro lo _ n h1 h2; simp at h2; omega
  | cons p t ih =>
    intro lo h n h1 h2
    simp only [a237284_walk, Bool.and_eq_true] at h
    by_cases hn : n = lo
    · subst hn
      exact a237284_pos n p h.1
    · simp only [List.length_cons] at h2
      exact ih (lo + 1) h.2 n (by omega) (by omega)

set_option maxRecDepth 100000 in
def a237284_T : List ℕ := [5, 3, 3, 5, 3, 5, 11, 3, 5, 17, 3, 3, 5, 31, 3, 5, 3, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 17, 31, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 11, 109, 11, 17, 31, 3, 5, 3, 5, 11, 3, 3, 5, 67, 11, 11, 3, 3, 5, 31, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 17, 3, 3, 5, 31, 11, 11, 3, 3, 5, 3, 3, 5, 67, 11, 11, 31, 3, 5, 67, 41, 11, 31, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 11, 11, 3, 5, 17, 3, 5, 31, 3, 5, 31, 3, 3, 5, 67, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 17, 31, 11, 67, 31, 3, 5, 3, 3, 5, 3, 5, 11, 127, 11, 17, 109, 3, 5, 31, 3, 5, 31, 83, 11, 3, 3, 5, 3, 5, 11, 3, 5, 17, 31, 3, 5, 67, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 17, 31, 3, 5, 3, 5, 11, 31, 3, 5, 67, 17, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 17, 109, 3, 5, 3, 3, 5, 3, 5, 11, 67, 11, 17, 3, 5, 67, 31, 3, 5, 3, 5, 11, 67, 3, 5, 3, 5, 11, 3, 5, 17, 31, 11, 31, 3, 3, 5, 31, 11, 11, 127, 17, 17, 109, 3, 5, 109, 3, 5, 31, 509]

theorem a237284_T_ok : a237284_walk 21 a237284_T = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem a237284_T_len : a237284_T.length = 258 := rfl

theorem OMA.solution : OMA.R_oeis_a237284_R1_H1_R1.H1 := by
  intro n h1 h2
  exact a237284_walk_sound a237284_T 21 a237284_T_ok n h1 (by rw [a237284_T_len]; omega)
