import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R2

/-
Credit: @Energetix39

Kurepa's left factorial !p = 0! + 1! + ... + (p-1)! is not divisible by p for any prime 2 < p < 10000.
For each p the pair (k! mod p, !k mod p) is iterated in the kernel from k = 0 to k = p; composite p are
discarded by a trial division up to 99, which is complete below 10000.
-/

namespace KurepaSmall

/-- Evaluate a natural number before passing it on (keeps kernel terms small). -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

/-- `go p f a s`: with `f` steps left, `a = k! % p` and `s = !k % p` for `k = p - f`. -/
def go (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | f + 1, a, s =>
    force (Nat.mod (Nat.mul a (Nat.sub p f)) p) fun a' =>
      force (Nat.mod (Nat.add s a) p) fun s' => go p f a' s'

theorem go_spec (p : ℕ) : ∀ f k : ℕ, k + f = p →
    go p f (k.factorial % p) (Kurepa.left_factorial k % p) = Kurepa.left_factorial p % p := by
  intro f
  induction f with
  | zero => intro k hk; simp only [Nat.add_zero] at hk; subst hk; rfl
  | succ f ih =>
    intro k hk
    have h1 : Nat.mod (Nat.mul (k.factorial % p) (Nat.sub p f)) p = (k + 1).factorial % p := by
      have : Nat.sub p f = k + 1 := by change p - f = k + 1; omega
      rw [this]
      change (k.factorial % p * (k + 1)) % p = _
      rw [Nat.factorial_succ, Nat.mod_mul_mod, Nat.mul_comm]
    have h2 : Nat.mod (Nat.add (Kurepa.left_factorial k % p) (k.factorial % p)) p =
        Kurepa.left_factorial (k + 1) % p := by
      change (Kurepa.left_factorial k % p + k.factorial % p) % p = _
      simp only [Kurepa.left_factorial, Finset.sum_range_succ]
      rw [← Nat.add_mod]
    show force _ _ = _
    rw [force_eq, force_eq, h1, h2]
    exact ih (k + 1) (by omega)

/-- Is there a divisor `d` of `p` with `d0 ≤ d < d0 + fuel` and `d < p`? -/
def smallDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => (Nat.blt d p && Nat.beq (Nat.mod p d) 0) || smallDiv p (Nat.succ d) f

theorem smallDiv_false_of_prime {p : ℕ} (hp : p.Prime) : ∀ f d : ℕ, 2 ≤ d → smallDiv p d f = false := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    show ((Nat.blt d p && Nat.beq (Nat.mod p d) 0) || smallDiv p (Nat.succ d) f) = false
    rw [ih (d + 1) (by omega), Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Bool.and_eq_true, Nat.blt_eq] at h
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.2)
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1 <;> omega

def chk (p : ℕ) : Bool :=
  smallDiv p 2 98 || Nat.blt 0 (go p p (Nat.mod 1 p) 0)

def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk (Nat.add lo n) && chkRange lo n

theorem chk_sound {p : ℕ} (hp : p.Prime) (h : chk p = true) :
    Kurepa.left_factorial p % p ≠ 0 := by
  unfold chk at h
  rw [smallDiv_false_of_prime hp 98 2 (le_refl 2), Bool.false_or, Nat.blt_eq] at h
  have key := go_spec p p 0 (by omega)
  have e1 : Nat.factorial 0 % p = 1 % p := rfl
  have e2 : Kurepa.left_factorial 0 % p = 0 := by simp [Kurepa.left_factorial]
  rw [e1, e2] at key
  change 0 < go p p (1 % p) 0 at h
  rw [key] at h
  omega

theorem chkRange_sound (lo : ℕ) : ∀ n : ℕ, chkRange lo n = true →
    ∀ p : ℕ, lo ≤ p → p < lo + n → chk p = true := by
  intro n
  induction n with
  | zero => intro _ p h1 h2; omega
  | succ n ih =>
    intro h p h1 h2
    change (chk (lo + n) && chkRange lo n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases hp : p = lo + n
    · rw [hp]; exact h.1
    · exact ih h.2 p h1 (by omega)

set_option maxRecDepth 100000 in
theorem c0 : chkRange 3 997 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : chkRange 1000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : chkRange 2000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : chkRange 3000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : chkRange 4000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : chkRange 5000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : chkRange 6000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : chkRange 7000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : chkRange 8000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : chkRange 9000 1000 = true := by decide +kernel

end KurepaSmall

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2.H1 := by
  intro p hp hlt hprime
  apply KurepaSmall.chk_sound hprime
  have hcase : p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨ (3000 ≤ p ∧ p < 4000) ∨ (4000 ≤ p ∧ p < 5000) ∨ (5000 ≤ p ∧ p < 6000) ∨ (6000 ≤ p ∧ p < 7000) ∨ (7000 ≤ p ∧ p < 8000) ∨ (8000 ≤ p ∧ p < 9000) ∨ (9000 ≤ p ∧ p < 10000) := by omega
  rcases hcase with h | h | h | h | h | h | h | h | h | h
  · exact KurepaSmall.chkRange_sound 3 997 KurepaSmall.c0 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 1000 1000 KurepaSmall.c1 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 2000 1000 KurepaSmall.c2 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 3000 1000 KurepaSmall.c3 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 4000 1000 KurepaSmall.c4 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 5000 1000 KurepaSmall.c5 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 6000 1000 KurepaSmall.c6 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 7000 1000 KurepaSmall.c7 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 8000 1000 KurepaSmall.c8 p (by omega) (by omega)
  · exact KurepaSmall.chkRange_sound 9000 1000 KurepaSmall.c9 p (by omega) (by omega)
