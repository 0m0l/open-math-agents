import OMAReductions.R_oeis_a131616_R1_H2_R2

-- Step oeis-a131616.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a131616.R1.H2.R2
-- Credit: @AaronChapman (kernel certificate adapted from empty-CI sibling PR #203874 / @alexwcraig)

/-! Kernel check of the certificate. `3 ^ (10 ^ 9 + 1) mod 10 ^ 112` is computed by fuel-bounded binary
exponentiation (proved equal to `Nat.pow` modulo `10 ^ 112`); the checker then walks `x ↦ 3 x mod 10 ^ 112`
for `2 ^ 15` steps and finds a digit `6` in every residue, using a fuel-bounded digit function that agrees
with `Nat.digits 10` below `10 ^ 112`. -/
namespace OMA.P_oeis_a131616_R1_H2_R2_H1

/-- The modulus `10 ^ 112`. -/
def M : ℕ := 10 ^ 112

/-- Decimal digits with explicit fuel (structural recursion, evaluable by the kernel). -/
def digF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 10) :: digF fuel (n / 10)

theorem digF_eq_digits : ∀ fuel n : ℕ, n < 10 ^ fuel → digF fuel n = Nat.digits 10 n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [digF]
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [digF]
    · have hlt : n / 10 < 10 ^ fuel := by
        rw [pow_succ] at hn
        omega
      rw [digF, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih (n / 10) hlt]

/-- Binary exponentiation modulo `M` with explicit fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % M
  | f + 1, b, e =>
    if e = 0 then 1 % M
    else if e % 2 = 1 then b * pm f (b * b % M) (e / 2) % M else pm f (b * b % M) (e / 2)

theorem pm_eq : ∀ f b e, e < 2 ^ f → pm f b e = b ^ e % M := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    unfold pm
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ he2, ← Nat.pow_mod, Nat.mul_mod_mod, ← sq, ← pow_mul, ← pow_succ']
      congr 2
      omega
    · rw [ih _ _ he2, ← Nat.pow_mod, ← sq, ← pow_mul]
      congr 2
      omega

/-- Walk `n` steps of `x ↦ 3 x mod M`, checking for a digit `6` in each residue. -/
def chk : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => (digF 112 (x % M)).contains 6 && chk n (3 * x % M)

theorem chk_spec : ∀ n x t, chk n x = true → t < n → 6 ∈ Nat.digits 10 (3 ^ t * x % M) := by
  intro n
  induction n with
  | zero => intro x t _ ht; omega
  | succ n ih =>
    intro x t h ht
    simp only [chk, Bool.and_eq_true] at h
    rcases t with _ | t
    · have hlt : x % M < 10 ^ 112 := Nat.mod_lt _ (by unfold M; positivity)
      rw [pow_zero, one_mul, ← digF_eq_digits 112 _ hlt]
      simpa using h.1
    · have := ih (3 * x % M) t h.2 (by omega)
      rwa [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ] at this

theorem base : chk (2 ^ 15) (pm 31 3 (10 ^ 9 + 1)) = true := by decide +kernel

end OMA.P_oeis_a131616_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a131616_R1_H2_R2.H1 := by
  intro t ht
  have h := OMA.P_oeis_a131616_R1_H2_R2_H1.chk_spec _ _ t OMA.P_oeis_a131616_R1_H2_R2_H1.base ht
  rw [OMA.P_oeis_a131616_R1_H2_R2_H1.pm_eq 31 3 _ (by norm_num), Nat.mul_mod_mod, ← pow_add,
    add_comm t] at h
  exact h
