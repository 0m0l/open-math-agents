import OMAStatements.S_oeis_a272322

/-!
# A decimal suffix sieve for the self-power conjecture

For M = 10^t and r = n mod M, the suffix is r^r modulo M whenever
r^M = 1 modulo M. Thus a single modular exponentiation certifies a whole
arithmetic progression. The worked ten-digit class ends in 2035678941.

The residual hypothesis only concerns inputs that survive every such suffix
test through 100 decimal places. For example, among the units modulo 10^100,
suffixes containing all ten digits occupy more than 99% of the classes.
See the statement source, OEIS A272322.
-/

namespace OMA.R_oeis_a272322_R1

open OMA.S_oeis_a272322 (IsTerm)

private theorem suffix {n t : ℕ} (period :
    ((n % 10^t : ℕ) : ZMod (10^t)) ^ (10^t : ℕ) = 1) :
    n^n % 10^t = (((n % 10^t : ℕ) : ZMod (10^t)) ^ (n % 10^t)).val := by
  let M := 10^t
  let r := n % M
  have hr : (n : ZMod M) = (r : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff' n r M).mpr (Nat.mod_mod n M).symm
  have hd : n = r + M * (n / M) := (Nat.mod_add_div n M).symm
  have eqn : ((n^n : ℕ) : ZMod M) = (r : ZMod M)^r := by
    rw [Nat.cast_pow, hr, hd, pow_add, pow_mul, period, one_pow, mul_one]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eqn

private theorem excludes {n t u : ℕ} (h : n^n % 10^t = u)
    (hu : (Nat.digits 10 u).length = t) (all : ∀ d : Fin 10, d.val ∈ Nat.digits 10 u) :
    ¬ IsTerm n := by
  intro bad
  obtain ⟨d,hd,missing⟩ := bad
  have split : u + 10^t * (n^n / 10^t) = n^n := by
    rw [← h]
    exact Nat.mod_add_div _ _
  have append := Nat.digits_append_digits (b := 10) (n := u) (m := n^n / 10^t) (by decide)
  rw [hu, split] at append
  apply missing
  rw [← append]
  exact List.mem_append_left _ (all ⟨d,hd⟩)

private def fast {G : Type*} [Monoid G] : ℕ → G → ℕ → G
  | 0, _, _ => 1
  | f+1, x, e => fast f (x*x) (e/2) * (if e%2=0 then 1 else x)

private theorem fast_eq {G : Type*} [Monoid G] (f : ℕ) (x : G) (e : ℕ)
    (h : e < 2^f) : fast f x e = x^e := by
  induction f generalizing e x with
  | zero =>
    have : e=0 := by simpa using h
    subst e
    simp [fast]
  | succ f ih =>
    rw [pow_succ] at h
    rw [fast, ih _ _ (by omega), ← pow_two, ← pow_mul]
    split
    · rw [mul_one, show 2*(e/2)=e by omega]
    · rw [← pow_succ, show 2*(e/2)+1=e by omega]

/-- Every member of this arithmetic progression has all ten decimal digits. -/
theorem congruence_class {n : ℕ} (r : n % 10000000000 = 742511341) : ¬ IsTerm n := by
  have hr : n % 10^10 = 742511341 := r
  let base : ZMod (10^10) := ((742511341 : ℕ) : ZMod (10^10))
  have period : base^(10^10 : ℕ) = 1 := by
    rw [← fast_eq 35 base (10^10) (by decide)]
    decide +kernel
  have tail : (base^(742511341 : ℕ)).val = 2035678941 := by
    rw [← fast_eq 30 base 742511341 (by decide)]
    decide +kernel
  have sub := suffix (n := n) (t := 10) (by rw [hr]; exact period)
  rw [hr] at sub
  change n^n % 10^10 = (base^(742511341 : ℕ)).val at sub
  rw [tail] at sub
  exact excludes (t := 10) (u := 2035678941) sub (by decide +kernel) (by decide +kernel)

/-- Finite verification through one million. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 1000000 → IsTerm n → ∃ k : ℕ, n=10^k

/-- Larger candidates surviving every decimal suffix test up to width 100. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → IsTerm n →
  (∀ t : ℕ, 2 ≤ t → t ≤ 100 →
    let M := 10^t
    let r := n % M
    let u := ((r : ZMod M) ^ r).val
    (r : ZMod M) ^ M ≠ 1 ∨ (Nat.digits 10 u).length ≠ t ∨
      ∃ d : Fin 10, d.val ∉ Nat.digits 10 u) →
  ∃ k : ℕ, n = 10^k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272322.main := by
  intro finite residual n hn bad
  by_cases small : n ≤ 1000000
  · exact finite n hn small bad
  apply residual n (by omega) bad
  intro t _ _
  dsimp only
  by_contra! h
  exact excludes (suffix h.1) h.2.1 h.2.2 bad

end OMA.R_oeis_a272322_R1
