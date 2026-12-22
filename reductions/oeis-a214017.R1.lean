import OMAStatements.S_oeis_a214017

-- Credit: @RoaringRagnar
/-!
The factorization from @perturbedmuffin in A214017 desk note #1876006 is (6n+5)(24n+17).
For prime pairs the congruence at the smaller factor follows from Fermat.
For the larger factor an exponent of (q-1)/4 suffices.
H1 is the sufficient direction of Gauss's criterion for 2 to be a fourth power
(see D. A. Cox, Primes of the Form x² + ny², p. 83).
H2 is an open prime-pair problem with a binary quadratic form condition.
For example n = 14 gives p = 89 and q = 353 = 17² + 64.
-/
namespace OMA.R_oeis_a214017_R1

/-- Gauss's quartic residue criterion in the direction needed here. -/
def H1 : Prop :=
  ∀ q x y : ℕ, q.Prime → q % 8 = 1 → 0 < x → 0 < y →
    q = x^2 + 64*y^2 → 2 ^ ((q-1)/4) ≡ 1 [MOD q]

/-- Infinitely many prime pairs with the larger prime represented by the form. -/
def H2 : Prop :=
  {n : ℕ | (6*n+5).Prime ∧ (24*n+17).Prime ∧
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 24*n+17 = x^2 + 64*y^2}.Infinite

lemma pair_gives_poulet (n : ℕ) (hp : (6*n+5).Prime) (hq : (24*n+17).Prime)
    (hr : 2^(6*n+4) ≡ 1 [MOD 24*n+17]) :
    OMA.S_oeis_a214017.IsPoulet (144*n^2+222*n+85) := by
  have hc : Nat.Coprime 2 (6*n+5) := Nat.coprime_two_left.mpr ⟨3*n+2, by omega⟩
  have hm := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp, show 6*n+5-1 = 6*n+4 by omega] at hm
  have hd := (Nat.coprime_primes hp hq).mpr (by omega)
  have he := (Nat.modEq_and_modEq_iff_modEq_mul hd).mp ⟨hm,hr⟩
  have hpow := he.pow (24*n+21)
  rw [one_pow, ← pow_mul] at hpow
  rw [show 144*n^2+222*n+85 = (6*n+5)*(24*n+17) by ring]
  refine ⟨by nlinarith, Nat.not_prime_mul hp.ne_one hq.ne_one, ?_⟩
  rw [show (6*n+5)*(24*n+17)-1 = (6*n+4)*(24*n+21) by
    exact Nat.sub_eq_of_eq_add (by ring)]
  exact hpow

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214017.main := by
  intro h1 h2
  apply Set.Infinite.mono _ h2
  rintro n ⟨hp,hq,x,y,hx,hy,hxy⟩
  have hr := h1 _ x y hq (by omega) hx hy hxy
  rw [show (24*n+17-1)/4 = 6*n+4 by omega] at hr
  exact pair_gives_poulet n hp hq hr

end OMA.R_oeis_a214017_R1
