import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2

/-!
# The prime-square step at period 5: Wall–Sun–Sun and base-5 Wieferich primes

Step `AgrawalConjecture.agrawal_conjecture.R2.H2` asks that `(X - 1)^p ≡ X^p - 1 (mod p^2, X^(q^k) - 1)`
holds only for `2^k ∣ 8` and `3`. This reduction separates the period `q^k = 5`.

For `p ≠ 5`, write `ζ` for the class of `X` in `(ZMod (p^2))[X] / Φ₅`. If the test holds at
period 5, then (substituting `X ↦ X^j` and dividing, `ζ - 1` being a unit)
`(1 + ζ^j)^p = 1 + ζ^(jp)`, so the golden ratio `φ = -(ζ^2 + ζ^3)` and its conjugate satisfy
`φ^p + φ'^p = -(ζ^p + ζ^(2p) + ζ^(3p) + ζ^(4p)) = 1`: the Lucas number `L_p ≡ 1 (mod p^2)`, so `p`
is a Wall–Sun–Sun prime (the definition of Formal Conjectures). Raising `∏_{j=1}^{4} (ζ^j - 1) = 5` to
the power `p` permutes the factors, so `5^p ≡ 5` and `p` is a base-5 Wieferich prime. `p = 2` fails the
test outright.

* `H1`: no prime is both a Wall–Sun–Sun prime and a base-5 Wieferich prime. This is an open
  problem of its own (no Wall–Sun–Sun prime is known at all).
* `H2`: the step at every other prime-power period.

The converse direction (that such a prime would pass the test at period 5) is not used here and is
not proved here.
-/

open Polynomial

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1

/-- The class of `X` in `R[X] / Φ₅` is killed by `Φ₅`. -/
private theorem phi_zero (R : Type*) [CommRing R]
    (ζ : R[X] ⧸ Ideal.span ({(X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1} : Set R[X]))
    (hζ : ζ = Ideal.Quotient.mk _ X) : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have : Ideal.Quotient.mk (Ideal.span ({(X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1} : Set R[X]))
      ((X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hζ]
  simpa only [map_add, map_pow, map_one] using this

/-- Constants inject into `R[X] / Φ₅` (`Φ₅` is monic of degree 4). -/
private theorem const_inj (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective ((Ideal.Quotient.mk
      (Ideal.span ({(X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1} : Set R[X]))).comp
        (C : R →+* R[X])) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  rw [RingHom.comp_apply] at ha
  have hmem : (C a : R[X]) ∈
      Ideal.span ({(X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1} : Set R[X]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  have hmon : ((X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1).Monic := by monicity!
  have hdeg : ((X : R[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1).natDegree = 4 := by compute_degree!
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hb
    exact hne (C_eq_zero.mp hb)
  have := hmon.natDegree_mul' hb0
  rw [← hb, natDegree_C, hdeg] at this
  omega

/-- From the test at period 5, `(ζ^j - 1)^p = ζ^(j p) - 1` in any ring containing a root `ζ` of `Φ₅`. -/
private theorem pass_of {R A : Type*} [CommRing R] [CommRing A] (p : ℕ) (ζ : A)
    (hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (f : R →+* A)
    (h : Ideal.Quotient.mk (Ideal.span ({(X : R[X]) ^ 5 - 1} : Set R[X])) ((X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(X : R[X]) ^ 5 - 1} : Set R[X])) (X ^ p - 1))
    (j : ℕ) : (ζ ^ j - 1) ^ p = ζ ^ (j * p) - 1 := by
  have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hΦ
  have hg : ∀ a ∈ Ideal.span ({(X : R[X]) ^ 5 - 1} : Set R[X]),
      eval₂RingHom f (ζ ^ j) a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    have : eval₂RingHom f (ζ ^ j) ((X : R[X]) ^ 5 - 1) = 0 := by
      simp only [coe_eval₂RingHom, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      rw [pow_right_comm, h5, one_pow, sub_self]
    rw [this, zero_mul]
  have := congrArg (Ideal.Quotient.lift _ (eval₂RingHom f (ζ ^ j)) hg) h
  simp only [Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_pow, eval₂_sub, eval₂_X,
    eval₂_one] at this
  rw [← pow_mul] at this
  exact this

/-- The algebra: a root `ζ` of `Φ₅` with `(ζ^j - 1)^p = ζ^(j p) - 1` for all `j`, `5` a unit, `p ≠ 5`
prime: either `2 = 0`, or `5^p = 5` and `L_p = 1`. -/
private theorem core {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (ζ : A)
    (hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (hu5 : IsUnit (5 : A))
    (hpass : ∀ j : ℕ, (ζ ^ j - 1) ^ p = ζ ^ (j * p) - 1) :
    (2 : A) = 0 ∨ ((5 : A) ^ p = 5 ∧ ((lucasNumber p : ℤ) : A) = 1) := by
  have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hΦ
  have hr : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 5) := by
    intro n
    have hn := Nat.mod_add_div n 5
    calc ζ ^ n = ζ ^ (n % 5 + 5 * (n / 5)) := by rw [hn]
      _ = ζ ^ (n % 5) := by rw [pow_add, pow_mul, h5, one_pow, mul_one]
  have hprod : (ζ ^ 1 - 1) * (ζ ^ 2 - 1) * (ζ ^ 3 - 1) * (ζ ^ 4 - 1) = 5 := by
    linear_combination (-1 : A) * hΦ + (ζ ^ 5 + 3 - ζ ^ 3 - ζ ^ 4) * h5
  have hu : IsUnit ((ζ ^ 1 - 1) * (ζ ^ 2 - 1) * (ζ ^ 3 - 1) * (ζ ^ 4 - 1)) := by
    rw [hprod]; exact hu5
  obtain ⟨h123, h4⟩ := IsUnit.mul_iff.mp hu
  obtain ⟨h12, h3⟩ := IsUnit.mul_iff.mp h123
  obtain ⟨h1, h2⟩ := IsUnit.mul_iff.mp h12
  have hunit : ∀ j : ℕ, j % 5 ≠ 0 → IsUnit (ζ ^ j - 1) := by
    intro j hj
    rw [hr j]
    have hcases : j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hcases with h | h | h | h
    · rw [h]; exact h1
    · rw [h]; exact h2
    · rw [h]; exact h3
    · rw [h]; exact h4
  have hp5mod : p % 5 ≠ 0 := by
    intro h
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  by_cases hp2 : p = 2
  · left
    subst hp2
    have h2z : (2 : A) * (ζ - 1) = 0 := by
      have := hpass 1
      linear_combination (-1 : A) * this
    have hu1 : IsUnit (ζ - 1) := by rwa [pow_one] at h1
    exact hu1.mul_right_cancel (show 2 * (ζ - 1) = 0 * (ζ - 1) by rw [zero_mul]; exact h2z)
  right
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hm : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  have hred : ∀ n c : ℕ, (n * p) % 5 = c → ζ ^ (n * p) = ζ ^ c := by
    intro n c h
    rw [hr (n * p), h]
  have hperm : (ζ ^ (1 * p) - 1) * (ζ ^ (2 * p) - 1) * (ζ ^ (3 * p) - 1) * (ζ ^ (4 * p) - 1) = 5 ∧
      ζ ^ (1 * p) + ζ ^ (2 * p) + ζ ^ (3 * p) + ζ ^ (4 * p) = -1 := by
    rcases hm with hm | hm | hm | hm
    · rw [hred 1 1 (by omega), hred 2 2 (by omega), hred 3 3 (by omega), hred 4 4 (by omega)]
      exact ⟨by linear_combination hprod, by linear_combination hΦ⟩
    · rw [hred 1 2 (by omega), hred 2 4 (by omega), hred 3 1 (by omega), hred 4 3 (by omega)]
      exact ⟨by linear_combination hprod, by linear_combination hΦ⟩
    · rw [hred 1 3 (by omega), hred 2 1 (by omega), hred 3 4 (by omega), hred 4 2 (by omega)]
      exact ⟨by linear_combination hprod, by linear_combination hΦ⟩
    · rw [hred 1 4 (by omega), hred 2 3 (by omega), hred 3 2 (by omega), hred 4 1 (by omega)]
      exact ⟨by linear_combination hprod, by linear_combination hΦ⟩
  have h5p : (5 : A) ^ p = 5 := by
    have e : (5 : A) ^ p =
        (ζ ^ (1 * p) - 1) * (ζ ^ (2 * p) - 1) * (ζ ^ (3 * p) - 1) * (ζ ^ (4 * p) - 1) := by
      rw [← hprod, mul_pow, mul_pow, mul_pow, hpass 1, hpass 2, hpass 3, hpass 4]
    rw [e]
    exact hperm.1
  refine ⟨h5p, ?_⟩
  have hplus : ∀ j : ℕ, (j * p) % 5 ≠ 0 → (ζ ^ j + 1) ^ p = ζ ^ (j * p) + 1 := by
    intro j hj
    have h1' := hpass j
    have h2' := hpass (2 * j)
    refine (hunit (j * p) hj).mul_left_cancel ?_
    calc (ζ ^ (j * p) - 1) * (ζ ^ j + 1) ^ p = (ζ ^ j - 1) ^ p * (ζ ^ j + 1) ^ p := by rw [h1']
      _ = (ζ ^ (2 * j) - 1) ^ p := by
        rw [show ζ ^ (2 * j) - 1 = (ζ ^ j - 1) * (ζ ^ j + 1) by ring, mul_pow]
      _ = ζ ^ (2 * j * p) - 1 := h2'
      _ = (ζ ^ (j * p) - 1) * (ζ ^ (j * p) + 1) := by ring
  have hplus1 : (ζ + 1) ^ p = ζ ^ (1 * p) + 1 := by
    have := hplus 1 (by omega)
    rwa [pow_one] at this
  have hplus3 : (ζ ^ 3 + 1) ^ p = ζ ^ (3 * p) + 1 := hplus 3 (by omega)
  obtain ⟨φ, hφ⟩ : ∃ φ : A, φ = -(ζ ^ 2 + ζ ^ 3) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A, ψ = -(ζ + ζ ^ 4) := ⟨_, rfl⟩
  have hsum : φ + ψ = 1 := by
    rw [hφ, hψ]
    linear_combination (-1 : A) * hΦ
  have hmul : φ * ψ = -1 := by
    rw [hφ, hψ]
    linear_combination hΦ + (ζ + ζ ^ 2) * h5
  have hφ2 : φ ^ 2 = φ + 1 := by linear_combination φ * hsum - hmul
  have hψ2 : ψ ^ 2 = ψ + 1 := by linear_combination ψ * hsum - hmul
  have hφp : φ ^ p = -(ζ ^ (2 * p) + ζ ^ (3 * p)) := by
    have e : φ = (-1) * ζ ^ 2 * (ζ + 1) := by rw [hφ]; ring
    rw [e, mul_pow, mul_pow, (Odd.neg_one_pow hodd : ((-1 : A)) ^ p = -1), ← pow_mul, hplus1]
    ring
  have hψp : ψ ^ p = -(ζ ^ (1 * p) + ζ ^ (4 * p)) := by
    have e : ψ = (-1) * ζ * (ζ ^ 3 + 1) := by rw [hψ]; ring
    rw [e, mul_pow, mul_pow, (Odd.neg_one_pow hodd : ((-1 : A)) ^ p = -1), hplus3]
    ring
  have hfin : φ ^ p + ψ ^ p = 1 := by
    rw [hφp, hψp]
    linear_combination (-1 : A) * hperm.2
  have hL0 : lucasNumber 0 = 2 := rfl
  have hL1 : lucasNumber 1 = 1 := rfl
  have hV : ∀ n : ℕ, lucasNumber (n + 2) = lucasNumber (n + 1) + lucasNumber n := by
    intro n
    have : lucasNumber (n + 2) = 1 * lucasNumber (n + 1) - (-1) * lucasNumber n := rfl
    rw [this]
    ring
  have hLuc : ∀ n : ℕ, ((lucasNumber n : ℤ) : A) = φ ^ n + ψ ^ n ∧
      ((lucasNumber (n + 1) : ℤ) : A) = φ ^ (n + 1) + ψ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [hL0]; norm_num
      · show ((lucasNumber 1 : ℤ) : A) = φ ^ 1 + ψ ^ 1
        simp [hL1, hsum]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show ((lucasNumber (n + 2) : ℤ) : A) = φ ^ (n + 2) + ψ ^ (n + 2)
      rw [hV n, Int.cast_add, ih.2, ih.1]
      linear_combination (-(φ ^ n)) * hφ2 - ψ ^ n * hψ2
  rw [(hLuc p).1]
  exact hfin

/-- The two consequences for `p ≠ 5`, given the algebra data. -/
private theorem finish {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (ζ : A)
    (f : ZMod (p ^ 2) →+* A) (hinj : Function.Injective f)
    (hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (hpass : ∀ j : ℕ, (ζ ^ j - 1) ^ p = ζ ^ (j * p) - 1) :
    IsWallSunSunPrime p ∧ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hc : Nat.Coprime 5 (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5))
  have h5u : IsUnit ((5 : ℕ) : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime 5 (p ^ 2)).mpr hc
  have hu5 : IsUnit (5 : A) := by
    have := h5u.map f
    rw [map_natCast] at this
    exact_mod_cast this
  rcases core p hp hp5 ζ hΦ hu5 hpass with h2 | ⟨h5p, hL⟩
  · exfalso
    have h2R : ((2 : ℕ) : ZMod (p ^ 2)) = 0 := by
      apply hinj
      rw [map_natCast, map_zero]
      exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h2R
    have := Nat.le_of_dvd (by norm_num) h2R
    nlinarith [hp.two_le]
  · refine ⟨⟨hp, ?_⟩, ?_⟩
    · have hLR : ((lucasNumber p : ℤ) : ZMod (p ^ 2)) = ((1 : ℤ) : ZMod (p ^ 2)) := by
        apply hinj
        simpa using hL
      have := (ZMod.intCast_eq_intCast_iff _ _ _).mp hLR
      first | exact_mod_cast this | simpa using this
    · have h5R : ((5 : ℕ) : ZMod (p ^ 2)) ^ p = ((5 : ℕ) : ZMod (p ^ 2)) := by
        apply hinj
        rw [map_pow, map_natCast]
        exact_mod_cast h5p
      have e : ((5 : ℕ) : ZMod (p ^ 2)) ^ p =
          ((5 : ℕ) : ZMod (p ^ 2)) ^ (p - 1) * ((5 : ℕ) : ZMod (p ^ 2)) := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      have hx : ((5 : ℕ) : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
        h5u.mul_right_cancel (show ((5 : ℕ) : ZMod (p ^ 2)) ^ (p - 1) * ((5 : ℕ) : ZMod (p ^ 2))
          = 1 * ((5 : ℕ) : ZMod (p ^ 2)) by rw [← e, h5R, one_mul])
      exact (ZMod.natCast_eq_natCast_iff (5 ^ (p - 1)) 1 (p ^ 2)).mp
        (by rw [Nat.cast_pow, Nat.cast_one]; exact hx)

/-- At period 5 and `p ≠ 5`, the test forces a Wall-Sun-Sun prime which is also base-5 Wieferich. -/
private theorem wsd (p N : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) (hN : N = 5)
    (h : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ N - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ N - 1} : Set _))
        (Polynomial.X ^ p - 1)) :
    IsWallSunSunPrime p ∧ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  subst hN
  haveI : Fact (1 < p ^ 2) := ⟨by nlinarith [hp.two_le]⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : (ZMod (p ^ 2))[X] ⧸ Ideal.span
      ({(X : (ZMod (p ^ 2))[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1} : Set (ZMod (p ^ 2))[X]),
      ζ = Ideal.Quotient.mk _ X := ⟨_, rfl⟩
  have hΦ := phi_zero (ZMod (p ^ 2)) ζ hζ
  obtain ⟨f, hf⟩ : ∃ f : ZMod (p ^ 2) →+* ((ZMod (p ^ 2))[X] ⧸ Ideal.span
      ({(X : (ZMod (p ^ 2))[X]) ^ 4 + X ^ 3 + X ^ 2 + X + 1} : Set (ZMod (p ^ 2))[X])),
      f = (Ideal.Quotient.mk _).comp (C : ZMod (p ^ 2) →+* (ZMod (p ^ 2))[X]) := ⟨_, rfl⟩
  have hinj : Function.Injective f := by
    rw [hf]
    exact const_inj (ZMod (p ^ 2))
  exact finish p hp hp5 ζ f hinj hΦ (fun j => pass_of p ζ hΦ f h j)

/-- No Wall–Sun–Sun prime is a base-5 Wieferich prime. -/
def H1 : Prop :=
  ∀ p : ℕ, IsWallSunSunPrime p → ¬ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2]

/-- The prime-square step at every prime-power period other than 5. -/
def H2 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 0 < k → p.Coprime q → q ^ k ≠ 5 →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2.H2 := by
  intro hH1 hH2 p q k hp hq hk hc h
  have h' : (Ideal.Quotient.mk
      (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        Polynomial.X - 1) ^ p =
      (Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
          Polynomial.X) ^ p - 1 := h
  have h'' : Ideal.Quotient.mk
      (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
          (Polynomial.X ^ p - 1) := by
    simpa only [map_pow, map_sub, map_one] using h'
  by_cases hqk : q ^ k = 5
  · exfalso
    have hq5 : q = 5 := by
      have hd : q ∣ 5 := by
        rw [← hqk]
        exact dvd_pow_self q hk.ne'
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    have hp5 : p ≠ 5 := by
      intro hp5
      rw [hp5, hq5] at hc
      norm_num at hc
    have w := wsd p (q ^ k) hp hp5 hqk h''
    exact hH1 p w.1 w.2
  · exact hH2 p q k hp hq hk hc hqk h''

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1
