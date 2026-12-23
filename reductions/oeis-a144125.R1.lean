import OMAStatements.S_oeis_a144125

-- Reduction oeis-a144125.R1
-- Credit: @kimihiro64

namespace OMA.R_oeis_a144125_R1

open OMA.S_oeis_a144125

private def num (x : ℤ) : ℤ := 35*x^4 - 30*x^2 + 3

private theorem numMod {q x y : ℤ} (h : x ≡ y [ZMOD q]) :
    num x ≡ num y [ZMOD q] := by
  exact (((Int.ModEq.refl 35).mul (h.pow 4)).sub
    ((Int.ModEq.refl 30).mul (h.pow 2))).add (Int.ModEq.refl 3)

private theorem rootExcluded {p n q r : ℕ} (hp : p.Prime)
    (he : 8 * (p : ℤ) = num n) (hq : q.Prime) (h8 : ¬ q ∣ 8)
    (hqp : q < p) (hr : n % q = r) (hd : (q : ℤ) ∣ num r) : False := by
  have hh : (n : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
    change (n : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ)
    exact_mod_cast (show n % q = r % q by rw [← hr, Nat.mod_mod])
  have hdiv := Int.modEq_zero_iff_dvd.mp
    ((numMod hh).trans (Int.modEq_zero_iff_dvd.mpr hd))
  rw [← he] at hdiv
  have hnat : q ∣ 8*p := by exact_mod_cast hdiv
  rcases hq.dvd_mul.mp hnat with h | h
  · exact h8 h
  · rcases (Nat.dvd_prime hp).mp h with h1 | h2
    · exact hq.ne_one h1
    · omega

private theorem oddArg {p n : ℕ} (he : 8 * (p : ℤ) = num n) : n % 2 = 1 := by
  by_contra hn
  have hz : n % 2 = 0 := by omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz
  have hik : (n : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
  have hh : 8 * (p : ℤ) = 8 * (70*(k : ℤ)^4 - 15*(k : ℤ)^2) + 3 := by
    rw [he, num, hik]
    ring
  omega

private def permitted (n : ℕ) : Prop :=
  n % 17 ≠ 4 ∧ n % 17 ≠ 13 ∧
  n % 19 ≠ 5 ∧ n % 19 ≠ 14 ∧
  n % 29 ≠ 6 ∧ n % 29 ≠ 23 ∧
  n % 37 ≠ 18 ∧ n % 37 ≠ 19

/-- A prime value above the sieve bound forces one of two residues modulo six
and avoids the eight roots at the other four sieving primes. -/
theorem primeSupport {p n : ℕ} (hp : p.Prime) (hb : 37 < p)
    (he : 8 * (p : ℤ) = num n) : (n % 6 = 1 ∨ n % 6 = 5) ∧ permitted n := by
  have h2 := oddArg he
  have h3 : n % 3 ≠ 0 := fun hr =>
    rootExcluded hp he (q := 3) (r := 0) (by decide) (by decide) (by omega) hr
      (by norm_num [num])
  have h62 : (n % 6) % 2 = n % 2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 6)
  have h63 : (n % 6) % 3 = n % 3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 6)
  refine ⟨by omega, ?_⟩
  unfold permitted
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr
    exact rootExcluded hp he (q := 17) (r := 4) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 17) (r := 13) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 19) (r := 5) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 19) (r := 14) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 29) (r := 6) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 29) (r := 23) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 37) (r := 18) (by decide) (by decide) (by omega) hr (by norm_num [num])
  · intro hr
    exact rootExcluded hp he (q := 37) (r := 19) (by decide) (by decide) (by omega) hr (by norm_num [num])

private def branch (r : ℕ) : Set ℕ :=
  {p | p.Prime ∧ 37 < p ∧
    ∃ n : ℕ, 8 * (p : ℤ) = num n ∧ n % 6 = r ∧ permitted n}

private theorem branchSub (r : ℕ) : branch r ⊆ a144125Set := by
  rintro p ⟨hp, _, n, he, _, _⟩
  exact ⟨hp, n, he⟩

/-- The prime values from the surviving inputs congruent to one modulo six. -/
def H1 : Prop := (branch 1).Infinite

/-- The prime values from the surviving inputs congruent to five modulo six. -/
def H2 : Prop := (branch 5).Infinite

/-- The original infinitude holds exactly when at least one sieved branch is infinite. -/
theorem exact_split : a144125Set.Infinite ↔ H1 ∨ H2 := by
  constructor
  · intro h
    have hb : (Set.Iic (37 : ℕ)).Finite := Set.finite_Iic _
    have ht := h.sdiff hb
    apply Set.infinite_union.mp
    apply ht.mono
    rintro p ⟨⟨hp, n, he⟩, hle⟩
    have hb' : 37 < p := Nat.lt_of_not_ge hle
    obtain ⟨hr, hc⟩ := primeSupport hp hb' he
    rcases hr with hr | hr
    · exact Or.inl ⟨hp, hb', n, he, hr, hc⟩
    · exact Or.inr ⟨hp, hb', n, he, hr, hc⟩
  · rintro (h | h)
    · exact h.mono (branchSub 1)
    · exact h.mono (branchSub 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144125.main :=
  fun h1 _ => exact_split.mpr (Or.inl h1)

end OMA.R_oeis_a144125_R1

