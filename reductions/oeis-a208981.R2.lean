import OMAStatements.S_oeis_a208981

/-!
Reduction oeis-a208981.R2 of A208981: the 3x+1 problem (every trajectory reaches a power of 2).

Descent on n, one level deeper than oeis-a208981.R1 (which stops at the classes 7, 11, 15 mod 16).
The forced steps are written on the progressions:

* `2 * q -> q` (1 step),
* `4 * i + 1 -> 3 * i + 1` (3 steps),
* `16 * i + 3 -> 9 * i + 2` (6 steps),
* `32 * i + 11 -> 27 * i + 10` (8 steps),
* `32 * i + 23 -> 27 * i + 20` (8 steps).

Each image is positive and smaller than `n` (for `n > 1`), so by strong induction every `n ≥ 1`
satisfies the claim once the classes `n = 7, 15, 27, 31 (mod 32)` do. They are left as H1 to H4.
The classes `11 (mod 32)` and `23 (mod 32)` are new here: the open classes go from density `3/16`
(R1) to `1/8`. The four remaining classes do not descend in the same way and the conjecture
stays open.
-/

-- Credit: @DevinWatson

namespace OMA.R_oeis_a208981_R2

open OMA.S_oeis_a208981

/-- The class n = 7 (mod 32). -/
def H1 : Prop := ∀ n : ℕ, n % 32 = 7 → ∃ k : ℕ, ∃ m : ℕ, collatz^[k] n = 2 ^ m

/-- The class n = 15 (mod 32). -/
def H2 : Prop := ∀ n : ℕ, n % 32 = 15 → ∃ k : ℕ, ∃ m : ℕ, collatz^[k] n = 2 ^ m

/-- The class n = 27 (mod 32). -/
def H3 : Prop := ∀ n : ℕ, n % 32 = 27 → ∃ k : ℕ, ∃ m : ℕ, collatz^[k] n = 2 ^ m

/-- The class n = 31 (mod 32). -/
def H4 : Prop := ∀ n : ℕ, n % 32 = 31 → ∃ k : ℕ, ∃ m : ℕ, collatz^[k] n = 2 ^ m

lemma c_even {x : ℕ} (h : x % 2 = 0) : collatz x = x / 2 := by
  simp [collatz, h]

lemma c_odd {x : ℕ} (h : x % 2 = 1) : collatz x = 3 * x + 1 := by
  have h' : ¬ x % 2 = 0 := by omega
  simp [collatz, h']

lemma it3 {n : ℕ} (h : n % 4 = 1) : collatz^[3] n = (3 * n + 1) / 4 := by
  show collatz (collatz (collatz n)) = _
  have e1 : collatz n = 3 * n + 1 := c_odd (by omega)
  generalize hx1 : 3 * n + 1 = x1 at e1
  have e2 : collatz x1 = x1 / 2 := c_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : collatz x2 = x2 / 2 := c_even (by omega)
  generalize hx3 : x2 / 2 = x3 at e3
  rw [e1, e2, e3]
  omega

lemma it6 {n : ℕ} (h : n % 16 = 3) : collatz^[6] n = (9 * n + 5) / 16 := by
  show collatz (collatz (collatz (collatz (collatz (collatz n))))) = _
  have e1 : collatz n = 3 * n + 1 := c_odd (by omega)
  generalize hx1 : 3 * n + 1 = x1 at e1
  have e2 : collatz x1 = x1 / 2 := c_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : collatz x2 = 3 * x2 + 1 := c_odd (by omega)
  generalize hx3 : 3 * x2 + 1 = x3 at e3
  have e4 : collatz x3 = x3 / 2 := c_even (by omega)
  generalize hx4 : x3 / 2 = x4 at e4
  have e5 : collatz x4 = x4 / 2 := c_even (by omega)
  generalize hx5 : x4 / 2 = x5 at e5
  have e6 : collatz x5 = x5 / 2 := c_even (by omega)
  generalize hx6 : x5 / 2 = x6 at e6
  rw [e1, e2, e3, e4, e5, e6]
  omega

lemma it8a {n : ℕ} (h : n % 32 = 11) : collatz^[8] n = (27 * n + 23) / 32 := by
  show collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (n)))))))) = _
  have e1 : collatz n = 3 * n + 1 := c_odd (by omega)
  generalize hx1 : 3 * n + 1 = x1 at e1
  have e2 : collatz x1 = x1 / 2 := c_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : collatz x2 = 3 * x2 + 1 := c_odd (by omega)
  generalize hx3 : 3 * x2 + 1 = x3 at e3
  have e4 : collatz x3 = x3 / 2 := c_even (by omega)
  generalize hx4 : x3 / 2 = x4 at e4
  have e5 : collatz x4 = x4 / 2 := c_even (by omega)
  generalize hx5 : x4 / 2 = x5 at e5
  have e6 : collatz x5 = 3 * x5 + 1 := c_odd (by omega)
  generalize hx6 : 3 * x5 + 1 = x6 at e6
  have e7 : collatz x6 = x6 / 2 := c_even (by omega)
  generalize hx7 : x6 / 2 = x7 at e7
  have e8 : collatz x7 = x7 / 2 := c_even (by omega)
  generalize hx8 : x7 / 2 = x8 at e8
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  omega

lemma it8b {n : ℕ} (h : n % 32 = 23) : collatz^[8] n = (27 * n + 19) / 32 := by
  show collatz (collatz (collatz (collatz (collatz (collatz (collatz (collatz (n)))))))) = _
  have e1 : collatz n = 3 * n + 1 := c_odd (by omega)
  generalize hx1 : 3 * n + 1 = x1 at e1
  have e2 : collatz x1 = x1 / 2 := c_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : collatz x2 = 3 * x2 + 1 := c_odd (by omega)
  generalize hx3 : 3 * x2 + 1 = x3 at e3
  have e4 : collatz x3 = x3 / 2 := c_even (by omega)
  generalize hx4 : x3 / 2 = x4 at e4
  have e5 : collatz x4 = 3 * x4 + 1 := c_odd (by omega)
  generalize hx5 : 3 * x4 + 1 = x5 at e5
  have e6 : collatz x5 = x5 / 2 := c_even (by omega)
  generalize hx6 : x5 / 2 = x6 at e6
  have e7 : collatz x6 = x6 / 2 := c_even (by omega)
  generalize hx7 : x6 / 2 = x7 at e7
  have e8 : collatz x7 = x7 / 2 := c_even (by omega)
  generalize hx8 : x7 / 2 = x8 at e8
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a208981.main := by
  intro h1 h2 h3 h4
  have key : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, ∃ m : ℕ, collatz^[k] n = 2 ^ m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have desc : ∀ (j m : ℕ), collatz^[j] n = m → 1 ≤ m → m < n → ∃ k : ℕ, ∃ m : ℕ, collatz^[k] n = 2 ^ m := by
        intro j m hm hm1 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm1
        obtain ⟨m', hm'⟩ := hk
        exact ⟨k + j, m', by rw [Function.iterate_add_apply, hm, hm']⟩
      rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11 ∨ n % 32 = 23 ∨
          n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) with h | h | h | h | h | h | h | h | h
      · exact desc 1 (n / 2) (c_even h) (by omega) (by omega)
      · by_cases h1' : n = 1
        · subst h1'
          exact ⟨0, 0, by simp⟩
        · exact desc 3 ((3 * n + 1) / 4) (it3 h) (by omega) (by omega)
      · exact desc 6 ((9 * n + 5) / 16) (it6 h) (by omega) (by omega)
      · exact desc 8 ((27 * n + 23) / 32) (it8a h) (by omega) (by omega)
      · exact desc 8 ((27 * n + 19) / 32) (it8b h) (by omega) (by omega)
      · exact h1 n h
      · exact h2 n h
      · exact h3 n h
      · exact h4 n h
  exact key

end OMA.R_oeis_a208981_R2
