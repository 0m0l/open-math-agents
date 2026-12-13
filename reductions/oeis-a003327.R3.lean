import OMAStatements.S_oeis_a003327

-- Reduction oeis-a003327.R3
-- Credit: @teamwong111

namespace OMA.R_oeis_a003327_R3

open OMA.S_oeis_a003327 (IsSumOfFourPositiveCubes)

/-- Lift modulo successive powers of 2 while keeping the first root odd. -/
private theorem lift_two (n : ℤ) (k : ℕ) :
    ∃ a b c d t r : ℤ, n = a^3+b^3+c^3+d^3+(2*2^k)*t ∧ a^2 = 1+2*r := by
  induction k with
  | zero =>
    have h : 0 ≤ n % 2 := Int.emod_nonneg _ (by decide)
    have h' : n % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    interval_cases hx : n % 2
    · refine ⟨1, -1, 0, 0, n / 2, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, 0, 0, 0, n / 2, 0, ?_, by norm_num⟩
      norm_num
      omega
  | succ k ih =>
    obtain ⟨a, b, c, d, t, r, hn, hr⟩ := ih
    let v := (2:ℤ)^k
    change n = a^3+b^3+c^3+d^3+(2*v)*t at hn
    refine ⟨a+2*v*t, b, c, d,-(1+3*r)*t-3*a*v*t^2-2*v^2*t^3,
      r+2*a*v*t+2*v^2*t^2, ?_, ?_⟩
    · rw [pow_succ]
      change n = _ + 2*(v*2)*_
      linear_combination hn - 6*v*t*hr
    · linear_combination hr

/-- Starting at modulus 9, changing a unit root by a multiple of 3 lifts one digit. -/
private theorem lift_three (n : ℤ) (k : ℕ) :
    ∃ a b c d t r : ℤ, n = a^3+b^3+c^3+d^3+(9*3^k)*t ∧ a^2 = 1+3*r := by
  induction k with
  | zero =>
    have h : 0 ≤ n % 9 := Int.emod_nonneg _ (by decide)
    have h' : n % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
    interval_cases hx : n % 9
    · refine ⟨1, 0, 0, -1, n / 9, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, 0, 0, 0, n / 9, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, 0, 0, 1, n / 9, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, 0, 1, 1, n / 9, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, 1, 1, 1, n / 9, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨-1, -1, -1, -1, n / 9 + 1, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨-1, 0, -1, -1, n / 9 + 1, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, -1, -1, -1, n / 9 + 1, 0, ?_, by norm_num⟩
      norm_num
      omega
    · refine ⟨1, 0, -1, -1, n / 9 + 1, 0, ?_, by norm_num⟩
      norm_num
      omega

  | succ k ih =>
    obtain ⟨a, b, c, d, t, r, hn, hr⟩ := ih
    let v := (3:ℤ)^k
    change n = a^3+b^3+c^3+d^3+(9*v)*t at hn
    refine ⟨a+3*v*t, b, c, d,-r*t-a*v*t^2-v^2*t^3,
      r+2*a*v*t+3*v^2*t^2, ?_, ?_⟩
    · rw [pow_succ]
      change n = _ + 9*(v*3)*_
      linear_combination hn - 9*v*t*hr
    · linear_combination hr

private theorem local_two (n k : ℕ) : ∃ a b c d : ZMod (2^k), (n : ZMod (2^k)) = a^3 + b^3 + c^3 + d^3 := by
  obtain ⟨a, b, c, d, t, _, hn, _⟩ := lift_two (n : ℤ) k
  refine ⟨a, b, c, d, ?_⟩
  have hz : (2 : ZMod (2^k))^k = 0 := by
    exact_mod_cast ZMod.natCast_self (2^k)
  have h := congrArg (fun z : ℤ => (z : ZMod (2^k))) hn
  push_cast at h
  simpa [hz] using h

private theorem local_three (n k : ℕ) : ∃ a b c d : ZMod (3^k), (n : ZMod (3^k)) = a^3 + b^3 + c^3 + d^3 := by
  obtain ⟨a, b, c, d, t, _, hn, _⟩ := lift_three (n : ℤ) k
  refine ⟨a, b, c, d, ?_⟩
  have hz : (3 : ZMod (3^k))^k = 0 := by
    exact_mod_cast ZMod.natCast_self (3^k)
  have h := congrArg (fun z : ℤ => (z : ZMod (3^k))) hn
  push_cast at h
  simpa [hz] using h

/-- The four roots x+1, x−1, −x, −x have cube sum 6x. -/
private theorem local_other (n m : ℕ) (hc : Nat.Coprime 6 m) :
    ∃ a b c d : ZMod m, (n : ZMod m) = a^3 + b^3 + c^3 + d^3 := by
  let x := (6 : ZMod m)⁻¹ * (n : ZMod m)
  have hi : (6 : ZMod m) * 6⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 6 hc
  refine ⟨x+1, x-1, -x, -x, ?_⟩
  calc
    (n : ZMod m) = 6*x := by rw [show 6*x = (6*6⁻¹ : ZMod m)*n by dsimp [x]; ring, hi, one_mul]
    _ = _ := by ring

/-- Combine each of the four roots separately by the Chinese remainder theorem. -/
private theorem local_crt (n m l : ℕ) (h : m.Coprime l)
    (h₁ : ∃ a b c d : ZMod m, (n : ZMod m) = a^3 + b^3 + c^3 + d^3)
    (h₂ : ∃ a b c d : ZMod l, (n : ZMod l) = a^3 + b^3 + c^3 + d^3) :
    ∃ a b c d : ZMod (m*l), (n : ZMod (m*l)) = a^3 + b^3 + c^3 + d^3 := by
  obtain ⟨a, b, c, d, hm⟩ := h₁
  obtain ⟨e, f, g, i, hl⟩ := h₂
  let E := ZMod.chineseRemainder h
  refine ⟨E.symm (a, e), E.symm (b, f), E.symm (c, g), E.symm (d, i), E.injective ?_⟩
  simp only [map_natCast, map_add, map_pow, RingEquiv.apply_symm_apply]
  exact Prod.ext hm hl

private theorem local_all (n m : ℕ) : 0 < m →
    ∃ a b c d : ZMod m, (n : ZMod m) = a^3 + b^3 + c^3 + d^3 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    intro _
    by_cases h₂ : p = 2
    · subst p
      exact local_two n k
    by_cases h₃ : p = 3
    · subst p
      exact local_three n k
    have h₆ : Nat.Coprime 6 p :=
      (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h₂) |>.mul_left
        ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm h₃))
    exact local_other n (p^k) (h₆.pow_right k)
  | coprime a b ha hb hab h₁ h₂ =>
    intro _
    exact local_crt n a b hab (h₁ (by omega)) (h₂ (by omega))

/-- Every residue modulo every positive modulus is represented by four strictly positive cubes. -/
theorem local_positive (n m : ℕ) (hm : 0 < m) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      n ≡ a^3+b^3+c^3+d^3 [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, b, c, d, h⟩ := local_all n m hm
  let r (z : ZMod m) := z.val + m
  have hr (z : ZMod m) : 0 < r z := Nat.add_pos_right _ hm
  have hc (z : ZMod m) : (r z : ZMod m) = z := by simp [r]
  refine ⟨r a, r b, r c, r d, hr _, hr _, hr _, hr _, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  simpa only [hc] using h

/-- The local-to-global assertion for four nonnegative cubes at the
Deshouillers–Hennecart–Landreau cutoff. The modular premise is proved above. -/
def H1 : Prop :=
  ∀ n : ℕ, 7373170279850 < n →
    (∀ m : ℕ, 0 < m → ∃ a b c d : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n ≡ a^3 + b^3 + c^3 + d^3 [MOD m]) →
    ∃ a b c d : ℕ, n = a^3 + b^3 + c^3 + d^3

/-- Correct the zero-root boundary. Only ternary sums with no smaller
above-cutoff quotient by a nontrivial cube require a new representation. -/
def H2 : Prop :=
  ∀ n : ℕ, 7373170279850 < n →
    (∃ a b c : ℕ, n = a^3 + b^3 + c^3) →
    (∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850) →
    IsSumOfFourPositiveCubes n

private theorem positive_or_ternary (a b c d : ℕ) :
    IsSumOfFourPositiveCubes (a^3 + b^3 + c^3 + d^3) ∨
      ∃ x y z : ℕ, a^3 + b^3 + c^3 + d^3 = x^3 + y^3 + z^3 := by
  by_cases ha : a = 0
  · exact Or.inr ⟨b, c, d, by simp [ha]⟩
  by_cases hb : b = 0
  · exact Or.inr ⟨a, c, d, by simp [hb]⟩
  by_cases hc : c = 0
  · exact Or.inr ⟨a, b, d, by simp [hc]⟩
  by_cases hd : d = 0
  · exact Or.inr ⟨a, b, c, by simp [hd]⟩
  exact Or.inl ⟨a, b, c, d, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
    Nat.pos_of_ne_zero hc, Nat.pos_of_ne_zero hd, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003327.main := by
  intro nonnegative boundary n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨a, b, c, d, hsum⟩ := nonnegative n hn (local_positive n)
    rcases hsum.symm ▸ positive_or_ternary a b c d with hpos | hthree
    · exact hpos
    by_cases minimal : ∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850
    · exact boundary n hn hthree minimal
    push_neg at minimal
    obtain ⟨q, s, hs, hscale, hq⟩ := minimal
    have hlt : q < n := by
      rw [hscale]
      have hcube : 1 < s^3 := one_lt_pow₀ hs (by decide)
      simpa using Nat.mul_lt_mul_of_pos_left hcube (by omega : 0 < q)
    obtain ⟨w, x, y, z, hw, hx, hy, hz, hrep⟩ := ih q hlt hq
    refine ⟨w*s, x*s, y*s, z*s, by positivity, by positivity, by positivity, by positivity, ?_⟩
    rw [hscale, hrep]
    ring

end OMA.R_oeis_a003327_R3
