import OMAReductions.R_oeis_a232898_R1_H1_R1

/-!
# Sun's residue bound for odd moduli with at least two prime factors

Credit: @Cameron-Lyons
Source: https://oeis.org/A232898 (Zhi-Wei Sun).
This proves H3 of @ordinarybob's reduction. We use its Kummer lemmas.

Force a carry at every place from e+1 through 2e for each prime power p^e.
For two primes, the last digits of these blocks can be varied independently.
The cofactor square condition lets us orient each change as a positive
step on the circle modulo n². Each step is at most half the circumference.
When the two steps together reach half the circumference, one of the three
points has a representative in the required half. A two-digit variant
works for 3 times a power of 5. The small exceptions are checked directly.
-/

open OMA.R_oeis_a232898_R1_H1_R1
open Finset
open scoped Function

namespace SunOdd

def Hit (n r : ℕ) : Prop :=
  ∃ w : ℕ, 1 ≤ w ∧ 2 * w ≤ n ^ 2 ∧ n ∣ Nat.centralBinom w ∧ w % n = r

def Good (p e r a : ℕ) : Prop :=
  ∀ w : ℕ, w ≡ a [MOD p ^ (e + e)] →
    w ≡ r [MOD p ^ e] ∧ p ^ e ∣ Nat.centralBinom w

theorem Good.translate {p e r a d : ℕ} (ha : Good p e r a) (hd : p ^ (e + e) ∣ d) :
    Good p e r (a + d) := by
  intro w hw
  apply ha w
  exact hw.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left a)

theorem complete {n r w : ℕ} (hn : 1 < n) (hr : r < n) (hw : 2 * w ≤ n ^ 2)
    (hc : w ≡ r [MOD n]) (hb : n ∣ Nat.centralBinom w) : Hit n r := by
  have hp : 1 ≤ w := by
    by_contra! h
    have : w = 0 := by omega
    rw [this, Nat.centralBinom_zero] at hb
    exact hn.ne (Nat.eq_one_of_dvd_one hb).symm
  exact ⟨w, hp, hw, hb, Eq.trans hc (Nat.mod_eq_of_lt hr)⟩

/-- Three simultaneous choices of local digit blocks suffice. -/
theorem three {n r d f : ℕ} (hn : 1 < n) (hr : r < n)
    (hd : 2 * d ≤ n ^ 2) (hf : 2 * f ≤ n ^ 2) (hlen : n ^ 2 ≤ 2 * (d + f))
    (choices : ∀ p ∈ n.primeFactors, ∃ a : ℕ, Good p (n.factorization p) r a ∧
      Good p (n.factorization p) r (a + d) ∧ Good p (n.factorization p) r (a + d + f)) :
    Hit n r := by
  classical
  let E := fun p => n.factorization p
  let M := fun p => p ^ (E p + E p)
  have mn (p) (hp : p ∈ n.primeFactors) : M p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have co : Set.Pairwise (n.primeFactors : Set ℕ) (Nat.Coprime on M) := by
    intro p hp q hq hne
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hne
  choose! a ha using choices
  let x := Nat.chineseRemainderOfFinset a M n.primeFactors mn co
  have hp : 0 < n ^ 2 := pow_pos (by omega) _
  by_contra missing
  have high (z : ℕ) (hz : ∀ p ∈ n.primeFactors, Good p (E p) r (a p + z)) :
      n ^ 2 < 2 * ((x.val + z) % n ^ 2) := by
    by_contra! h
    apply missing
    have valid (p) (hm : p ∈ n.primeFactors) :
        (x.val + z) % n ^ 2 ≡ r [MOD p ^ E p] ∧ p ^ E p ∣ Nat.centralBinom ((x.val + z) % n ^ 2) := by
      have dvd : M p ∣ n ^ 2 := by
        dsimp [M, E]
        rw [pow_add, pow_two]
        exact mul_dvd_mul (Nat.ordProj_dvd n p) (Nat.ordProj_dvd n p)
      exact hz p hm _ (((Nat.mod_modEq _ _).of_dvd dvd).trans ((x.prop p hm).add_right z))
    apply complete hn hr h
    · exact prime_power_congruences (by omega) fun p hm => (valid p hm).1
    · exact Nat.modEq_zero_iff_dvd.mp (prime_power_congruences (by omega) fun p hm =>
        Nat.modEq_zero_iff_dvd.mpr (valid p hm).2)
  have h0 := high 0 (fun p hm => by simpa using (ha p hm).1)
  have h1 := high d (fun p hm => (ha p hm).2.1)
  have h2 := high (d + f) (fun p hm => by rw [← add_assoc]; exact (ha p hm).2.2)
  rw [add_zero] at h0
  rw [← add_assoc] at h2
  have walk (y t : ℕ) (ht : 2 * t ≤ n ^ 2) (h : n ^ 2 < 2 * ((y + t) % n ^ 2)) :
      (y + t) % n ^ 2 = y % n ^ 2 + t := by
    have hy := Nat.mod_lt y hp
    rw [← Nat.mod_add_mod] at h ⊢
    by_cases carry : n ^ 2 ≤ y % n ^ 2 + t
    · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · exact Nat.mod_eq_of_lt (by omega)
  have last := Nat.mod_lt (x.val + d + f) hp
  rw [walk _ _ hf h2, walk _ _ hd h1] at last
  omega

theorem Good.congr {p e r a b : ℕ} (ha : Good p e r a) (h : b ≡ a [MOD p ^ (e+e)]) :
    Good p e r b := fun w hw => ha w (hw.trans h)

def block (p e : ℕ) : ℕ := p ^ (e + (e - 1))

lemma block_mul {p e : ℕ} (he : 0 < e) : block p e * p = p ^ (e + e) := by
  rw [block, ← pow_succ, show e + (e - 1) + 1 = e + e by omega]

lemma top_digit {p e r k : ℕ} (hp : p.Prime) (he : 0 < e)
    (hk : k < p) (h1 : p ≤ 2 * k + 1) (h2 : e = 1 → p ≤ 2 * k) :
    Good p e r (block p e * k + (block p e - p^e + r % p^e)) := by
  let B := block p e
  let b := B - p^e + r % p^e
  have hB : p^e ≤ B := Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _)
  have hd : r % p^e < p^e := Nat.mod_lt _ (pow_pos hp.pos _)
  have hsmall : b < B := by dsimp only [b]; omega
  have bound : B * k + b < p ^ (e + e) := by
    rw [← block_mul he]
    have := Nat.mul_le_mul_left B (show k + 1 ≤ p from hk)
    rw [Nat.mul_add, mul_one] at this
    change B*k+b < B*p
    omega
  have doubled : B * p ≤ (B * k + b) + (B * k + b) := by
    by_cases one : e = 1
    · have := Nat.mul_le_mul_left B (h2 one)
      nlinarith only [this, Nat.zero_le b]
    · have big : 2 * p ^ e ≤ B := calc
        _ ≤ p * p^e := Nat.mul_le_mul_right _ hp.two_le
        _ = p ^ (e + 1) := by ring
        _ ≤ B := Nat.pow_le_pow_right hp.pos (by omega : e + 1 ≤ e + (e - 1))
      have two : B ≤ 2*b := by
        have sub : p ^ e ≤ B - p ^ e := Nat.le_sub_of_add_le (by rw [← two_mul]; exact big)
        rw [two_mul]
        exact (Nat.sub_add_cancel hB).symm.le.trans
          (Nat.add_le_add (Nat.le_add_right _ _) (sub.trans (Nat.le_add_right _ _)))
      nlinarith only [two, Nat.mul_le_mul_left B h1]
  intro w hw
  change w % p ^ (e + e) = (B * k + b) % p ^ (e + e) at hw
  rw [Nat.mod_eq_of_lt bound] at hw
  have eq : w ≡ B * k + b [MOD p ^ (e + e)] :=
    Eq.trans hw (Nat.mod_eq_of_lt bound).symm
  have shift : B * k + b + p^e = B * (k+1) + r % p^e := by
    rw [mul_add, mul_one]
    dsimp only [b]
    omega
  have aligned : w + p^e ≡ r % p^e [MOD B] := by
    have t := (eq.of_dvd (show B ∣ p ^ (e+e) by rw [← block_mul he]; exact dvd_mul_right _ _)).add_right (p^e)
    rw [shift] at t
    exact t.trans Nat.ModEq.modulus_mul_add
  constructor
  · have := aligned.of_dvd (show p ^ e ∣ B from pow_dvd_pow p (Nat.le_add_right _ _))
    simpa [Nat.ModEq] using this
  · apply last_carry_block hp hd aligned
    rw [hw, ← block_mul he]
    exact doubled

def width (p e : ℕ) : ℕ := if e = 1 then (p-3)/2 else (p-1)/2

lemma width_spec {p e : ℕ} (h : 3 ≤ p) (ho : Odd p) :
    2 * width p e + (if e = 1 then 3 else 1) = p := by
  obtain ⟨m, hm⟩ := ho
  unfold width
  split <;> omega

lemma moving {p e r c : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hc : c % p = 1 ∨ c % p + 1 = p) :
    ∃ a : ℕ, Good p e r a ∧ Good p e r (a + width p e * (block p e * c)) := by
  have h3 : 3 ≤ p := by obtain ⟨_, _⟩ := ho; have := hp.two_le; omega
  have w := width_spec (e := e) h3 ho
  let t := width p e
  let B := block p e
  let k := p - 1 - t
  let a := B * k + (B - p^e + r % p^e)
  have hs : 2*t + 1 ≤ p ∧ (e = 1 → 2*t + 3 = p) := by
    change 2*t + (if e = 1 then 3 else 1) = p at w
    split at w <;> omega
  have lo : Good p e r a := top_digit hp he (by dsimp [k]; omega)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hi : Good p e r (a + t*B) := by
    have hkt : k + t = p - 1 := by dsimp only [k]; omega
    dsimp only [a]
    rw [add_right_comm, mul_comm t, ← mul_add, hkt]
    exact top_digit hp he (by omega) (by omega) (by omega)
  rcases hc with up | down
  · refine ⟨a, lo, hi.congr ?_⟩
    have g : c ≡ 1 [MOD p] := Eq.trans up (Nat.mod_eq_of_lt hp.one_lt).symm
    rw [← block_mul he]
    simpa only [mul_one] using (((g.mul_left' B).mul_left t).add_left a)
  · refine ⟨a + t*B, hi, lo.congr ?_⟩
    have g : 1 + c ≡ 0 [MOD p] := by
      have h := (Nat.mod_modEq c p).symm.add_left 1
      rw [add_comm 1 (c%p), down] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have h := ((g.mul_left' B).mul_left t).add_left a
    rw [← block_mul he, add_assoc]
    simpa only [mul_add, mul_one, mul_zero, add_zero] using h

def Signs (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, (n / p ^ n.factorization p) ^ 2 % p = 1 ∨
    (n / p ^ n.factorization p) ^ 2 % p + 1 = p

lemma odd_factor {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : Odd p ∧ 3 ≤ p := by
  have h := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨h, ?_⟩
  obtain ⟨_, _⟩ := h
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

lemma exponent_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)

lemma signs {n : ℕ} (ho : Odd n) (hs : ∀ p ∈ n.primeFactors, 7 ≤ p →
    (n / p ^ n.factorization p) ^ 2 % p = 1 ∨ (n / p ^ n.factorization p) ^ 2 % p + 1 = p) :
    Signs n := by
  intro p hp
  by_cases big : 7 ≤ p
  · exact hs p hp big
  let c := n / p ^ n.factorization p
  have hn : ¬ p ∣ c := Nat.not_dvd_ordCompl (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.2
  have h0 : c % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hn
  have hl := Nat.mod_lt c (Nat.prime_of_mem_primeFactors hp).pos
  change c ^ 2 % p = 1 ∨ c ^ 2 % p + 1 = p
  rw [pow_two, Nat.mul_mod]
  obtain ⟨⟨k, hk⟩, h3⟩ := odd_factor ho hp
  generalize c % p = d at *
  have alt : p = 3 ∨ p = 5 := by omega
  rcases alt with rfl | rfl <;> interval_cases d <;> first | decide | omega

def step (n p : ℕ) := width p (n.factorization p) * (n ^ 2 / p)

lemma step_mul {n p : ℕ} (hp : p ∈ n.primeFactors) :
    step n p * p = width p (n.factorization p) * n ^ 2 := by
  rw [step, mul_assoc, Nat.div_mul_cancel (dvd_pow (Nat.dvd_of_mem_primeFactors hp) (by decide))]

lemma step_half {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : 2 * step n p ≤ n ^ 2 := by
  obtain ⟨h, l⟩ := odd_factor ho hp
  have hw := width_spec (e := n.factorization p) l h
  apply Nat.le_of_mul_le_mul_right _ (Nat.prime_of_mem_primeFactors hp).pos
  rw [mul_assoc, step_mul hp, ← mul_assoc, mul_comm (n ^ 2)]
  exact Nat.mul_le_mul_right _ (by omega)

lemma other {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    q ^ (n.factorization q + n.factorization q) ∣ step n p := by
  have co := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
    (Nat.prime_of_mem_primeFactors hp)).mpr hne.symm).pow_left (n.factorization q + n.factorization q)
  rw [← co.dvd_mul_right, step_mul hp]
  apply dvd_mul_of_dvd_right
  rw [pow_add, pow_two]
  exact mul_dvd_mul (Nat.ordProj_dvd n q) (Nat.ordProj_dvd n q)

lemma move_step {n p r : ℕ} (ho : Odd n) (hs : Signs n) (hp : p ∈ n.primeFactors) :
    ∃ a : ℕ, Good p (n.factorization p) r a ∧ Good p (n.factorization p) r (a + step n p) := by
  let e := n.factorization p
  let c := n / p ^ e
  have ident : n ^ 2 / p = block p e * c ^ 2 := by
    have tmp : (block p e * c ^ 2) * p = n ^ 2 := calc
      _ = (block p e * p) * c ^ 2 := by ring
      _ = (p ^ e * c) ^ 2 := by rw [block_mul (exponent_pos hp), pow_add, mul_pow, pow_two (p ^ e)]
      _ = _ := by rw [show p ^ e * c = n from Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
    exact (congrArg (· / p) tmp.symm).trans (Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos)
  rw [step, ident]
  exact moving (Nat.prime_of_mem_primeFactors hp) (odd_factor ho hp).1 (exponent_pos hp) (hs p hp)

theorem pair {n p q r : ℕ} (hn : 1 < n) (hr : r < n) (ho : Odd n) (hs : Signs n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (reach : p * q ≤ 2 * (width p (n.factorization p) * q + width q (n.factorization q) * p)) :
    Hit n r := by
  apply three hn hr (step_half ho hp) (step_half ho hq)
  · have h := Nat.mul_le_mul_right (n ^ 2) reach
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.prime_of_mem_primeFactors hp).pos
      (Nat.prime_of_mem_primeFactors hq).pos)
    calc
      _ = p*q*n^2 := by ring
      _ ≤ _ := h
      _ = 2 * ((step n p * p) * q + (step n q * q) * p) := by rw [step_mul hp, step_mul hq]; ring
      _ = _ := by ring
  intro v hv
  obtain ⟨a, h, h'⟩ := move_step (r := r) ho hs hv
  by_cases f : p = v
  · subst v
    exact ⟨a, h, h', h'.translate (other hq hp hne.symm)⟩
  have g := other hp hv f
  refine ⟨a, h, h.translate g, ?_⟩
  by_cases e : q = v
  · subst v
    rw [add_right_comm]
    exact h'.translate g
  exact (h.translate g).translate (other hq hv e)

lemma digit_carry {w B b k m : ℕ} (he : w ≡ B*k+b [MOD B*m]) (hb : b < B)
    (hm : 0 < m) (hk : m ≤ 2*(k % m)) : B*m ≤ w % (B*m) + w % (B*m) := by
  have e := he.trans (((Nat.mod_modEq k m).symm.mul_left' B).add_right b)
  have lt : B * (k % m) + b < B*m := by
    have := Nat.mul_le_mul_left B (show k % m + 1 ≤ m from Nat.mod_lt k hm)
    rw [mul_add, mul_one] at this
    omega
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt lt] at e
  rw [e]
  nlinarith only [Nat.mul_le_mul_left B hk, Nat.zero_le b]

def short5 (e : ℕ) := 5 ^ (e + (e - 2))

lemma short5_mul {e : ℕ} (he : 2 ≤ e) : short5 e * 25 = 5 ^ (e+e) := by
  rw [short5, show 25 = 5 ^ 2 by decide, ← pow_add, show e + (e-2) + 2 = e + e by omega]

lemma double_digit {e r k : ℕ} (he : 2 ≤ e) (h₁ : 5 ≤ 2*(k%5)) (h₂ : 25 ≤ 2*(k%25)) :
    Good 5 e r (short5 e * k + (short5 e - 5^e + r % 5^e)) := by
  let B := short5 e
  let b := B - 5^e + r % 5^e
  have hp : Nat.Prime 5 := by decide
  have hB : 5^e ≤ B := Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _)
  have hd : r % 5^e < 5^e := Nat.mod_lt _ (pow_pos hp.pos _)
  have hsmall : b < B := by dsimp only [b]; omega
  intro w hw
  have eq : w ≡ B*k + b [MOD B*25] := by rw [show B*25 = _ from short5_mul he]; exact hw
  have align : w + 5^e ≡ r % 5^e [MOD B] := by
    have t := (eq.of_dvd (dvd_mul_right B 25)).add_right (5^e)
    have s : B*k + b + 5^e = B*(k+1) + r % 5^e := by
      rw [mul_add, mul_one]
      dsimp only [b]
      omega
    rw [s] at t
    exact t.trans Nat.ModEq.modulus_mul_add
  constructor
  · have := align.of_dvd (show 5 ^ e ∣ B from pow_dvd_pow _ (Nat.le_add_right _ _))
    simpa [Nat.ModEq] using this
  · apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos w).ne').mpr
    have size : (Ico (e + 1) (e + e + 1)).card = e := by simp
    rw [← size]
    apply carries_bound hp
    intro i hi
    obtain ⟨il, ih⟩ := mem_Ico.mp hi
    refine ⟨by omega, ?_⟩
    by_cases low : i ≤ e + (e - 2)
    · exact high_carry hp hd (by omega) low align
    by_cases top : i = e + e
    · rw [top, ← short5_mul he]
      exact digit_carry eq hsmall (by decide) h₂
    have mid : 5 ^ i = B * 5 := by
      dsimp only [B, short5]
      rw [← pow_succ, show e + (e-2) + 1 = i by omega]
    rw [mid]
    exact digit_carry (eq.of_dvd (Nat.mul_dvd_mul_left B (by decide : 5 ∣ 25))) hsmall (by decide) h₁

/-- The top two base-5 digits can run through 44, 24 and 33 in base 5.
The corresponding displacements are 10/25 and 6/25 of the circumference. -/
lemma three_five {n r : ℕ} (hn : 1 < n) (hr : r < n)
    (hs : n.primeFactors = {3,5}) (he : n.factorization 3 = 1)
    (hf : 2 ≤ n.factorization 5) (form : n = 3 * 5 ^ n.factorization 5) :
    Hit n r := by
  let e := n.factorization 5
  let B := short5 e
  let b := B - 5^e + r % 5^e
  have size : n ^ 2 = B * 225 := calc
    _ = (3 * 5 ^ e) ^ 2 := congrArg (· ^ 2) form
    _ = 9 * (5 ^ (e + e)) := by rw [pow_add]; ring
    _ = _ := by rw [← short5_mul (show 2 ≤ e from hf)]; dsimp only [B]; ring
  apply three (d := B * 90) (f := B * 54) hn hr
  · rw [size]; omega
  · rw [size]; omega
  · rw [size]; omega
  intro p hp
  rw [hs, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · rw [he]
    have h := top_digit (p := 3) (e := 1) (k := 2) (r := r) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hd := h.translate (dvd_mul_of_dvd_right (by decide : 3 ^ (1+1) ∣ 90) B)
    exact ⟨_, h, hd, hd.translate (dvd_mul_of_dvd_right (by decide : 3 ^ (1+1) ∣ 54) B)⟩
  · refine ⟨B * 24 + b, double_digit hf (by decide) (by decide), ?_, ?_⟩
    · apply (double_digit (k := 14) (r := r) hf (by decide) (by decide)).congr
      change B * 24 + b + B * 90 ≡ B * 14 + b [MOD 5 ^ (e+e)]
      rw [← short5_mul (show 2 ≤ e from hf), show B * 24 + b + B * 90 =
        B * 14 + b + 4 * (B * 25) by ring]
      exact Nat.modEq_add_mul_modulus_iff.mpr Nat.ModEq.rfl |>.symm
    · apply (double_digit (k := 18) (r := r) hf (by decide) (by decide)).congr
      change B * 24 + b + B * 90 + B * 54 ≡ B * 18 + b [MOD 5 ^ (e+e)]
      rw [← short5_mul (show 2 ≤ e from hf), show B * 24 + b + B * 90 + B * 54 =
        B * 18 + b + 6 * (B * 25) by ring]
      exact Nat.modEq_add_mul_modulus_iff.mpr Nat.ModEq.rfl |>.symm

def carries (p w : ℕ) : Prop := p ≤ 2 * (w % p) ∨ p^2 ≤ 2 * (w % p^2)

instance carriesDec (p w : ℕ) : Decidable (carries p w) := by unfold carries; infer_instance

lemma carries_dvd {w p : ℕ} (hp : p.Prime) (hc : carries p w) : p ∣ Nat.centralBinom w := by
  rcases hc with h | h
  · exact first_carry_divides hp h
  have enough := carries_bound (places := {2}) (witness := w) hp (by
    intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨by decide, by simpa only [two_mul] using h⟩)
  simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos w).ne').mpr
    (show 1 ≤ (Nat.centralBinom w).factorization p by simpa using enough)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_table : ∀ r : Fin 105, ∃ t : Fin 52, carries 3 (r.val + 105*t.val) ∧
    carries 5 (r.val + 105*t.val) ∧ carries 7 (r.val + 105*t.val) := by decide +kernel

lemma small {n r : ℕ} (h : n = 15 ∨ n = 35 ∨ n = 105) (hr : r < n) : Hit n r := by
  have aux : ∃ t : ℕ, 2*t+2 ≤ n ∧ n ∣ Nat.centralBinom (r + n*t) := by
    rcases h with rfl | rfl | rfl
    · have tab : ∀ i : Fin 15, ∃ t : Fin 7, carries 3 (i.val + 15*t.val) ∧
          carries 5 (i.val + 15*t.val) := by decide +kernel
      obtain ⟨t, h₃, h₅⟩ := tab ⟨r, hr⟩
      exact ⟨t.val, by omega, (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
        (carries_dvd (by decide) h₃) (carries_dvd (by decide) h₅)⟩
    · have tab : ∀ i : Fin 35, ∃ t : Fin 17, carries 5 (i.val + 35*t.val) ∧
          carries 7 (i.val + 35*t.val) := by decide +kernel
      obtain ⟨t, h₅, h₇⟩ := tab ⟨r, hr⟩
      exact ⟨t.val, by omega, (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd
        (carries_dvd (by decide) h₅) (carries_dvd (by decide) h₇)⟩
    · obtain ⟨t, h₃, h₅, h₇⟩ := small_table ⟨r, hr⟩
      exact ⟨t.val, by omega, (show Nat.Coprime 3 35 by decide).mul_dvd_of_dvd_of_dvd
        (carries_dvd (by decide) h₃) ((show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd
          (carries_dvd (by decide) h₅) (carries_dvd (by decide) h₇))⟩
  obtain ⟨t, ht, hv⟩ := aux
  exact complete (by omega) hr (by nlinarith [Nat.mul_le_mul_left n ht])
    (by simp [Nat.ModEq]) hv

lemma exceptions {p q a b : ℕ} (hp : Odd p) (hq : Odd q) (h3 : 3 ≤ p) (hlt : p < q)
    (h : 2 * (width p a * q + width q b * p) < p * q) :
    (p = 3 ∧ a = 1) ∨ (p = 5 ∧ q = 7 ∧ a = 1 ∧ b = 1) := by
  have A := width_spec (e := a) h3 hp
  have B := width_spec (e := b) (by omega : 3 ≤ q) hq
  have ineq : p*q < (if a = 1 then 3 else 1)*q + (if b = 1 then 3 else 1)*p := by
    nlinarith only [congrArg (· * q) A, congrArg (· * p) B, h]
  obtain ⟨_, _⟩ := hp
  obtain ⟨_, _⟩ := hq
  have h5 : 5 ≤ q := by omega
  by_cases ha : a = 1
  · by_cases small : p = 3
    · exact .inl ⟨small, ha⟩
    have hp5 : 5 ≤ p := by omega
    have hq7 : 7 ≤ q := by omega
    rw [if_pos ha] at ineq
    by_cases hb : b = 1
    · rw [if_pos hb] at ineq
      have p5 : p = 5 := by
        by_contra ne
        have : 6 ≤ p := by omega
        nlinarith only [this, hq7, ineq]
      rw [p5] at ineq
      exact .inr ⟨p5, by omega, ha, hb⟩
    · rw [if_neg hb] at ineq
      nlinarith only [hp5, hq7, ineq]
  · rw [if_neg ha] at ineq
    split at ineq <;> nlinarith only [h3, h5, ineq]

theorem mixed {n r : ℕ} (hn : 1 < n) (ho : Odd n) (hpow : ¬IsPrimePow n)
    (hr : r < n) (hs : Signs n) : Hit n r := by
  by_contra miss
  have ex (p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hlt : p < q) :
      (p = 3 ∧ n.factorization p = 1) ∨
      (p = 5 ∧ q = 7 ∧ n.factorization p = 1 ∧ n.factorization q = 1) := by
    refine exceptions (odd_factor ho hp).1 (odd_factor ho hq).1 (odd_factor ho hp).2 hlt ?_
    exact lt_of_not_ge fun h => miss (pair hn hr ho hs hp hq hlt.ne h)
  have np := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hpow
  have prod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rw [Nat.prod_factorization_eq_prod_primeFactors] at prod
  by_cases two : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, 3 < p ∧ p < q
  · obtain ⟨p, hp, q, hq, h3, hlt⟩ := two
    obtain ⟨rfl, rfl, h5, h7⟩ := (ex p q hp hq hlt).resolve_left (by omega)
    have restrict (v : ℕ) (hv : v ∈ n.primeFactors) : v = 3 ∨ v = 5 ∨ v = 7 := by
      rcases lt_trichotomy v 5 with l | e | g
      · have := ex v 5 hv hp l
        omega
      · exact .inr (.inl e)
      · have := ex 5 v hp hv g
        omega
    apply miss
    apply small _ hr
    by_cases h : 3 ∈ n.primeFactors
    · have h₃ : n.factorization 3 = 1 := by have := ex 3 5 h hp (by decide); omega
      have he : n.primeFactors = {3,5,7} := by
        ext v
        simp only [mem_insert, mem_singleton]
        exact ⟨restrict v, by rintro (rfl | rfl | rfl) <;> assumption⟩
      rw [he] at prod
      norm_num [h₃,h5,h7] at prod
      exact .inr (.inr prod.symm)
    · have he : n.primeFactors = {5,7} := by
        ext v
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hv
          exact (restrict v hv).resolve_left fun eq => h (eq ▸ hv)
        · rintro (rfl | rfl) <;> assumption
      rw [he] at prod
      norm_num [h5,h7] at prod
      exact .inr (.inl prod.symm)
  · have only (p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
        (h : 3 < p) (h' : 3 < q) : p = q := by
      rcases lt_trichotomy p q with l | e | g
      · exact (two ⟨p,hp,q,hq,h,l⟩).elim
      · exact e
      · exact (two ⟨q,hq,p,hp,h',g⟩).elim
    have exbig : ∃ p ∈ n.primeFactors, 3 < p := by
      obtain ⟨a,ha,b,hb,ne⟩ := np
      have A := (odd_factor ho ha).2
      have B := (odd_factor ho hb).2
      by_cases l : 3 < a
      · exact ⟨a, ha, l⟩
      · exact ⟨b, hb, by omega⟩
    obtain ⟨p, hp, l⟩ := exbig
    have ht : 3 ∈ n.primeFactors := by
      by_contra h
      obtain ⟨a,ha,b,hb,ne⟩ := np
      have gt (v : ℕ) (hv : v ∈ n.primeFactors) : 3 < v :=
        lt_of_le_of_ne (odd_factor ho hv).2 fun eq => h (eq.symm ▸ hv)
      exact ne (only a b ha hb (gt a ha) (gt b hb))
    have h₃ : n.factorization 3 = 1 := by have := ex 3 p ht hp l; omega
    have he : n.primeFactors = {3,p} := by
      ext v
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hv
        have := (odd_factor ho hv).2
        by_cases e : v = 3
        · exact .inl e
        · exact .inr (only v p hv hp (by omega) l)
      · rintro (rfl | rfl) <;> assumption
    have form : n = 3 * p ^ n.factorization p := by
      rw [he, prod_insert (by simp [l.ne]), prod_singleton, h₃, pow_one] at prod
      exact prod.symm
    have five : p = 5 := by
      have H := hs p hp
      have c : n / p ^ n.factorization p = 3 :=
        (congrArg (· / p ^ n.factorization p) form).trans
          (Nat.mul_div_cancel _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
      rw [c, show 3^2 = 9 by decide] at H
      obtain ⟨_, _⟩ := (odd_factor ho hp).1
      by_cases gt : 9 < p
      · rw [Nat.mod_eq_of_lt gt] at H
        omega
      have L : p = 5 ∨ p = 7 ∨ p = 9 := by omega
      rcases L with rfl | rfl | rfl <;> first | rfl | norm_num at H
    subst p
    have pos := exponent_pos hp
    apply miss
    by_cases a : n.factorization 5 = 1
    · rw [a, pow_one] at form
      exact small (.inl form) hr
    · exact three_five hn hr he h₃ (by omega) form

/-- Combine the two-prime argument with the single-prime stride lemma
from the reduction. There is no restriction on the digits of the residue. -/
theorem all_mixed {n r : ℕ} (hn : 1 < n) (ho : Odd n) (hpow : ¬ IsPrimePow n)
    (hr : r < n) : Hit n r := by
  by_cases jump : ∃ p ∈ n.primeFactors, 7 ≤ p ∧
      2 ≤ (n / p ^ n.factorization p) ^ 2 % p ∧ (n / p ^ n.factorization p) ^ 2 % p + 2 ≤ p
  · obtain ⟨p,hp,h7,l,u⟩ := jump
    obtain ⟨w,a,b,c,d⟩ := witness_from_stride (by omega : 0 < n) hr hp h7 l u
    exact ⟨w,a,b.le,c,d⟩
  apply mixed hn ho hpow hr
  apply signs ho
  intro p hp h7
  have prime := Nat.prime_of_mem_primeFactors hp
  let c := n / p ^ n.factorization p
  have small := Nat.mod_lt (c ^ 2) prime.pos
  have nz : c ^ 2 % p ≠ 0 := fun h =>
    (Nat.not_dvd_ordCompl prime (by omega : n ≠ 0)) (prime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  change c ^ 2 % p = 1 ∨ c ^ 2 % p + 1 = p
  by_contra! bad
  exact jump ⟨p,hp,h7,by change 2 ≤ c ^ 2 % p; omega,by change c ^ 2 % p + 2 ≤ p; omega⟩

end SunOdd

theorem OMA.solution : OMA.R_oeis_a232898_R1_H1_R1.H3 := by
  intro n r hn ho hpow hr _ _
  obtain ⟨w,hw,short,divides,right⟩ := SunOdd.all_mixed hn ho hpow hr
  refine ⟨w, hw, by omega, ?_⟩
  simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, right, Nat.mod_eq_of_lt hr]
