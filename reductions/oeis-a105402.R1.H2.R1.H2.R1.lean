import OMAReductions.R_oeis_a105402_R1_H2_R1

-- A105402: force a common divisor-sum chain when all exponents are 2 mod 3.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a105402_R1_H2_R1_H2_R1

open OMA.S_oeis_a105402 ArithmeticFunction Finset

private theorem three_block (p m : ℕ) :
    p^2+p+1 ∣ ∑ i ∈ range (3*m), p^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    refine ⟨p^(3*m), ?_⟩
    simp only [pow_add, ← mul_sum]
    norm_num [sum_range_succ]
    ring

private theorem sigma_block {k p : ℕ} (hk : IsTerm k) (hp : p.Prime)
    (he : 3 ∣ k.factorization p+1) : p^2+p+1 ∣ sigma 1 k := by
  let b := p^k.factorization p
  let c := k/b
  have heq : b*c = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hcop : Nat.Coprime b c :=
    (Nat.coprime_ordCompl hp hk.1.ne').pow_left _
  have hb : p^2+p+1 ∣ sigma 1 b := by
    obtain ⟨m,hm⟩ := he
    change p^2+p+1 ∣ sigma 1 (p^k.factorization p)
    rw [sigma_one_apply_prime_pow hp, hm]
    exact three_block p m
  have hd : sigma 1 b ∣ sigma 1 k := by
    rw [← heq, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_right _ _
  exact hb.trans hd

private theorem follows {k p q : ℕ} (hk : IsTerm k)
    (all : ∀ r ∈ k.primeFactors, 3 ∣ k.factorization r+1)
    (hp : p ∈ k.primeFactors) (hq : q.Prime)
    (hd : q ∣ p^2+p+1) : q ∈ k.primeFactors := by
  exact hk.2 (Nat.mem_primeFactors.mpr
    ⟨hq,hd.trans (sigma_block hk (Nat.prime_of_mem_primeFactors hp) (all p hp)),
      (sigma_pos 1 k hk.1.ne').ne'⟩)

private theorem block_three {p q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ p^2+p+1) : 3 ∣ q^2+q+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hne0 : (p : ZMod q) ≠ 0 := by
    intro hp0
    simp [hp0] at h0
  have hne1 : (p : ZMod q) ≠ 1 := by
    intro hp1
    rw [hp1] at h0
    have z : (3 : ZMod q) = 0 := by
      convert h0 using 1; ring
    have zz : q ∣ (3:ℕ) := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using z)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp zz)
  have hp3 : (p : ZMod q)^3 = 1 := by
    calc
      _ = ((p : ZMod q)-1)*((p : ZMod q)^2+p+1)+1 := by ring
      _ = _ := by rw [h0]; ring
  have ho : orderOf (p : ZMod q) = 3 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hp3)).resolve_left
      (fun he => hne1 (orderOf_eq_one_iff.mp he))
  have hh := ZMod.orderOf_dvd_card_sub_one hne0
  rw [ho] at hh
  have hmod : q ≡ 1 [MOD 3] := by
    obtain ⟨u,hu⟩ := hh
    change q%3 = 1
    have := hq.two_le
    omega
  exact Nat.modEq_zero_iff_dvd.mp (((hmod.pow 2).add hmod).add
    (Nat.ModEq.refl 1) |>.trans (by decide))

private theorem must_contain_five {k : ℕ} (hk : IsTerm k)
    (hne : k.primeFactors.Nonempty)
    (all : ∀ p ∈ k.primeFactors, 3 ∣ k.factorization p+1) :
    5 ≤ k.primeFactors.card := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd
    (show p^2+p+1 ≠ 1 by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
  have hqm := follows hk all hp hq hd
  have h3 : 3 ∈ k.primeFactors := by
    by_cases he : q=3
    · simpa [he] using hqm
    · exact follows hk all hqm (by decide) (block_three hq he hd)
  have h13 : 13 ∈ k.primeFactors := follows hk all h3 (by decide) (by decide)
  have h61 : 61 ∈ k.primeFactors := follows hk all h13 (by decide) (by decide)
  have h97 : 97 ∈ k.primeFactors := follows hk all h61 (by decide) (by decide)
  have h3169 : 3169 ∈ k.primeFactors := follows hk all h97 (by norm_num) (by decide)
  have hs : ({3,13,61,97,3169} : Finset ℕ) ⊆ k.primeFactors := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
  exact (by decide : 5 ≤ ({3,13,61,97,3169}:Finset ℕ).card).trans (card_le_card hs)

/-- If all supported exponents are 2 mod 3, at least five primes are necessary. -/
def H1 : Prop :=
  ∀ k : ℕ, IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
    (∀ p ∈ k.primeFactors, 3 ∣ k.factorization p+1) → 5 ≤ k.primeFactors.card → False

/-- The other branch has at least one supported exponent outside that residue. -/
def H2 : Prop :=
  ∀ k : ℕ, IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
    3 ≤ k.primeFactors.card → (∃ p ∈ k.primeFactors, ¬ 3 ∣ k.factorization p+1) → False

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1_H2_R1.H2 := by
  intro h1 h2 k hk hodd he hc
  by_cases ha : ∀ p ∈ k.primeFactors, 3 ∣ k.factorization p+1
  · exact h1 k hk hodd he ha (must_contain_five hk (card_pos.mp (by omega)) ha)
  · push Not at ha
    exact h2 k hk hodd he hc ha

end OMA.R_oeis_a105402_R1_H2_R1_H2_R1
