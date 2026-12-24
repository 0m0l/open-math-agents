import OMAStatements.S_mo_222130

/-!
# Reduction of the S-unit ABC conjecture

The real exponent is replaced by an integral power inequality using an
Archimedean approximation from below. The radical of `a * b * c` is then
replaced by the smaller radical of `c`.

Symmetry permits restriction to `a ≤ b`, and the equation determines `c`.
The remaining cases are separated into a one-variable problem with `a = 1`
and a two-variable problem with `2 ≤ a ≤ b`.

The first case requires a nonempty prime support, and the second requires
at least two distinct primes in the support.
-/

namespace OMA.R_mo_222130_R1

/- Passage from real exponents to natural-number powers. -/

private theorem choose_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / (m : ℝ) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm' : (0 : ℝ) < (m : ℝ) :=
    lt_trans (one_div_pos.mpr hε) hm
  have hm₀ : 0 < m := by
    exact_mod_cast hm'
  refine ⟨m, hm₀, (div_le_iff₀ hm').2 ?_⟩
  rw [mul_comm ε]
  exact ((div_lt_iff₀ hε).1 hm).le

private theorem nat_power_lt {r c m : ℕ} {ε : ℝ}
    (hr : 0 < r) (hm : 1 ≤ m) (hmε : 1 / (m : ℝ) ≤ ε)
    (h : (r : ℝ) ^ (1 + ε) < (c : ℝ)) :
    r ^ (m + 1) < c ^ m := by
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show 1 ≤ r from hr)
  have hr₀ : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hm₀ : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m from hm)
  have hexp : (1 : ℝ) + 1 / (m : ℝ) ≤ 1 + ε :=
    add_le_add (le_refl _) hmε
  have hlt : (r : ℝ) ^ (1 + 1 / (m : ℝ)) < (c : ℝ) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hr₁ hexp) h
  have hp : ((r : ℝ) ^ (1 + 1 / (m : ℝ))) ^ m < (c : ℝ) ^ m :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hr₀ _) (by omega)
  have hmul :
      (1 + 1 / (m : ℝ)) * (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hm₀.ne',
      Nat.cast_add, Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀, hmul,
    Real.rpow_natCast] at hp
  exact_mod_cast hp

/- Positivity and monotonicity of the radical. -/

private theorem rad_pos (n : ℕ) :
    0 < n.primeFactors.prod id := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp hp).1.pos

private theorem rad_mono {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    d.primeFactors.prod id ≤ n.primeFactors.prod id := by
  have hsub : d.primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd hd, hn⟩
  apply Nat.le_of_dvd (rad_pos n)
  refine ⟨(n.primeFactors \ d.primeFactors).prod id, ?_⟩
  rw [mul_comm]
  exact (Finset.prod_sdiff hsub).symm

private theorem sum_rad_power_lt {a b c m : ℕ} {ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 1 ≤ m) (hmε : 1 / (m : ℝ) ≤ ε)
    (h : (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) <
      (c : ℝ)) :
    (c.primeFactors.prod id) ^ (m + 1) < c ^ m := by
  have hp := nat_power_lt (rad_pos (a * b * c)) hm hmε h
  have hd : c ∣ a * b * c := dvd_mul_of_dvd_right (dvd_refl c) _
  have hr := rad_mono hd (by positivity)
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hr _) hp

/- The small-support cases. -/

private theorem factor_in_support {S : Finset ℕ} {n : ℕ}
    (hn : 2 ≤ n) (hs : n.primeFactors ⊆ S) :
    ∃ p ∈ S, Nat.Prime p ∧ p ∣ n := by
  obtain ⟨p, hp, hpn⟩ :=
    Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  exact ⟨p, hs hmem, hp, hpn⟩

private theorem unit_support {S : Finset ℕ} {b m : ℕ}
    (hb : 0 < b) (hs : b.primeFactors ⊆ S)
    (hlt : ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m) :
    S.Nonempty := by
  by_cases hb₁ : b = 1
  · subst b
    change ((2 : ℕ).primeFactors.prod id) ^ (m + 1) < 2 ^ m at hlt
    have hmem : 2 ∈ (2 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_refl _, by norm_num⟩
    have hd : 2 ∣ (2 : ℕ).primeFactors.prod id :=
      Finset.dvd_prod_of_mem id hmem
    have hr := Nat.le_of_dvd (rad_pos 2) hd
    have hp : (2 : ℕ) ^ (m + 1) < 2 ^ m :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hr _) hlt
    rw [pow_succ] at hp
    omega
  · obtain ⟨p, hp, _, _⟩ := factor_in_support (by omega) hs
    exact ⟨p, hp⟩

private theorem pair_support {S : Finset ℕ} {a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hcop : Nat.Coprime a b)
    (hsa : a.primeFactors ⊆ S) (hsb : b.primeFactors ⊆ S) :
    2 ≤ S.card := by
  obtain ⟨p, hpS, hp, hpa⟩ := factor_in_support ha hsa
  obtain ⟨q, hqS, _, hqb⟩ := factor_in_support (le_trans ha hab) hsb
  have hpq : p ≠ q := by
    intro heq
    subst q
    have hd := Nat.dvd_gcd hpa hqb
    rw [hcop.gcd_eq_one] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  have hsub : ({p, q} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [hpq] using Finset.card_le_card hsub

/- Finiteness of the ordered pairs, split according to the smaller summand. -/

private theorem finite_if_possible {α : Type} {T : Set α} {P : Prop}
    (h : P → T.Finite) (hp : ∀ x ∈ T, P) :
    T.Finite := by
  by_cases hP : P
  · exact h hP
  · refine Set.finite_empty.subset ?_
    intro x hx
    exact (hP (hp x hx)).elim

private def ordered (S : Finset ℕ) (m : ℕ) : Set (ℕ × ℕ) :=
  {(a, b) : ℕ × ℕ | 0 < a ∧ a ≤ b ∧ Nat.Coprime a b ∧
    a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
    ((a + b).primeFactors.prod id) ^ (m + 1) < (a + b) ^ m}

private theorem finite_ordered {S : Finset ℕ} {m : ℕ}
    (h₁ : S.Nonempty →
      {b : ℕ | 0 < b ∧ b.primeFactors ⊆ S ∧
        ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m}.Finite)
    (h₂ : 2 ≤ S.card →
      {(a, b) : ℕ × ℕ | 2 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
        a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
        ((a + b).primeFactors.prod id) ^ (m + 1) < (a + b) ^ m}.Finite) :
    (ordered S m).Finite := by
  have hu := finite_if_possible h₁ (by
    rintro b ⟨hb, hs, hlt⟩
    exact unit_support hb hs hlt)
  have hp := finite_if_possible h₂ (by
    rintro ⟨a, b⟩ ⟨ha, hab, hcop, hsa, hsb, _⟩
    exact pair_support ha hab hcop hsa hsb)
  refine ((hu.image (fun b : ℕ => (1, b))).union hp).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hab, hcop, hsa, hsb, hlt⟩
  by_cases ha₁ : a = 1
  · subst a
    rw [Nat.add_comm 1 b] at hlt
    exact Or.inl ⟨b, ⟨hab, hsb, hlt⟩, rfl⟩
  · exact Or.inr ⟨by omega, hab, hcop, hsa, hsb, hlt⟩

/- The two purely arithmetic hypotheses and the final reduction. -/

def H1 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ), (∀ p ∈ S, Nat.Prime p) → 1 ≤ m →
    {b : ℕ | 0 < b ∧ b.primeFactors ⊆ S ∧
      ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m}.Finite

def H2 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ), (∀ p ∈ S, Nat.Prime p) → 1 ≤ m →
    {(a, b) : ℕ × ℕ | 2 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
      a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
      ((a + b).primeFactors.prod id) ^ (m + 1) < (a + b) ^ m}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_222130.main := by
  intro h₁ h₂ S ε hS hε
  obtain ⟨m, hm, hmε⟩ := choose_exponent hε
  have ho : (ordered S m).Finite :=
    finite_ordered (fun _ => h₁ S m hS hm) (fun _ => h₂ S m hS hm)
  refine ((ho.image (fun p : ℕ × ℕ => (p.1, p.2, p.1 + p.2))).union
    (ho.image (fun p : ℕ × ℕ => (p.2, p.1, p.2 + p.1)))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hcop, heq, hsa, hsb, hr⟩
  have hc : 0 < c := by omega
  have hlt := sum_rad_power_lt ha hb hc hm hmε hr
  subst c
  rcases le_total a b with hab | hba
  · exact Or.inl ⟨(a, b), ⟨ha, hab, hcop, hsa, hsb, hlt⟩, rfl⟩
  · rw [Nat.add_comm a b] at hlt
    exact Or.inr ⟨(b, a), ⟨hb, hba, hcop.symm, hsb, hsa, hlt⟩, rfl⟩

end OMA.R_mo_222130_R1
