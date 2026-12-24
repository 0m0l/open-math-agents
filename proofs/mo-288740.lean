import OMAStatements.S_mo_288740
import Mathlib

open Complex ArithmeticFunction Finset
open OMA.S_mo_288740

private lemma maass_prod_eq {N : ℕ} {lam : ArithmeticFunction ℂ}
    (hsq : Squarefree N) (hmult : lam.IsMultiplicative) :
    maassRootNum N (lam N) = ∏ p ∈ N.primeFactors, (-(Real.sqrt p : ℂ) * lam p) := by
  have hN_ne : N ≠ 0 := hsq.ne_zero
  have hN_eq : N = ∏ p ∈ N.primeFactors, p :=
    (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hlam : lam N = ∏ p ∈ N.primeFactors, lam p := by
    conv_lhs => rw [hN_eq]
    have hdisj : Set.Pairwise (N.primeFactors : Set ℕ) Nat.Coprime := by
      intro p hp q hq hne
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne
    have hprod : ∀ s : Finset ℕ, (Set.Pairwise (s : Set ℕ) Nat.Coprime) →
        lam (∏ p ∈ s, p) = ∏ p ∈ s, lam p := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro _; simp [hmult.map_one]
      | cons a s ha ih =>
        intro hp
        rw [Finset.prod_cons, Finset.prod_cons]
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp' ↦
            hp (mem_cons_self a s) (mem_cons_of_mem hp') (fun h ↦ ha (h ▸ hp'))
        rw [hmult.map_mul_of_coprime hcop, ih (hp.mono (by intro x hx; exact mem_cons_of_mem hx))]
    exact hprod N.primeFactors hdisj
  have hsqrt : (Real.sqrt N : ℂ) = ∏ p ∈ N.primeFactors, (Real.sqrt p : ℂ) := by
    conv_lhs => rw [hN_eq]
    rw [← Complex.ofReal_prod]
    congr 1
    have hcast : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) :=
      Nat.cast_prod _ _
    rw [hcast]
    exact Real.sqrt_prod _ fun p _ ↦ by positivity
  have hmu : (ArithmeticFunction.moebius N : ℂ) = ∏ _p ∈ N.primeFactors, (-1 : ℂ) := by
    conv_lhs => rw [hN_eq]
    have hdisj : Set.Pairwise (N.primeFactors : Set ℕ) Nat.Coprime := fun p hp q hq hne ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne
    have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (Set.Pairwise (s : Set ℕ) Nat.Coprime) →
        (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℂ) = ∏ _p ∈ s, (-1 : ℂ) := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro _ _; simp
      | cons a s ha ih =>
        intro hpr hp
        rw [Finset.prod_cons, Finset.prod_cons]
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun q hq ↦
            hp (mem_cons_self a s) (mem_cons_of_mem hq) (fun h ↦ ha (h ▸ hq))
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime (hpr a (mem_cons_self a s)),
          Int.cast_mul, Int.cast_neg, Int.cast_one,
          ih (fun q hq ↦ hpr q (mem_cons_of_mem hq)) (hp.mono fun x hx ↦ mem_cons_of_mem hx)]
    exact hprod N.primeFactors (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) hdisj
  unfold maassRootNum
  rw [hmu, hsqrt, hlam, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ by ring

theorem OMA.solution : type_of% @OMA.S_mo_288740.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k N lam; unfold rootNum maassRootNum; ring
  · intro m N lam; unfold rootNum maassRootNum
    rw [pow_mul, Complex.I_sq]; ring
  · intro m N lam; unfold rootNum maassRootNum
    rw [pow_mul, show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num, one_pow, one_mul]
  · -- squarefree Atkin-Lehner properties
    intro N k lam hsq hmult hvals
    have hm : maassRootNum N (lam N) = ∏ p ∈ N.primeFactors, (-(Real.sqrt p : ℂ) * lam p) :=
      maass_prod_eq hsq hmult
    have hpm : ∀ s : Finset ℕ, (∀ p ∈ s, (Real.sqrt p : ℂ) * lam p = 1 ∨ (Real.sqrt p : ℂ) * lam p = -1) →
        (∏ p ∈ s, (-(Real.sqrt p : ℂ) * lam p)) = 1 ∨ (∏ p ∈ s, (-(Real.sqrt p : ℂ) * lam p)) = -1 := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro _; left; simp
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons]
        have ha' := hs a (mem_cons_self a s)
        have ih' := ih fun p hp ↦ hs p (mem_cons_of_mem hp)
        rcases ha' with h1 | h1 <;> rcases ih' with h2 | h2
        · right; rw [show -(Real.sqrt a : ℂ) * lam a = -((Real.sqrt a : ℂ) * lam a) by ring, h1, h2]; ring
        · left; rw [show -(Real.sqrt a : ℂ) * lam a = -((Real.sqrt a : ℂ) * lam a) by ring, h1, h2]; ring
        · left; rw [show -(Real.sqrt a : ℂ) * lam a = -((Real.sqrt a : ℂ) * lam a) by ring, h1, h2]; ring
        · right; rw [show -(Real.sqrt a : ℂ) * lam a = -((Real.sqrt a : ℂ) * lam a) by ring, h1, h2]; ring
    have hmaass_pm : maassRootNum N (lam N) = 1 ∨ maassRootNum N (lam N) = -1 := hm ▸ hpm _ hvals
    have hrt : rootNum k N (lam N) = Complex.I ^ k * maassRootNum N (lam N) := by
      unfold rootNum maassRootNum; ring
    refine ⟨by rw [hrt, hm], ?_, hmaass_pm, ?_⟩
    · rw [hrt, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      rcases hmaass_pm with h1 | h1 <;> simp [h1]
    · rintro ⟨m, rfl⟩
      rw [show m + m = 2 * m by ring]
      have hrt2 : rootNum (2 * m) N (lam N) = Complex.I ^ (2 * m) * maassRootNum N (lam N) := by
        unfold rootNum maassRootNum; ring
      rw [hrt2, pow_mul, Complex.I_sq]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hneg : (-1 : ℂ) ^ (r + r) = 1 := by
          rw [show r + r = 2 * r by ring, pow_mul]; norm_num
        rw [hneg, one_mul]; exact hmaass_pm
      · have hneg : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hneg]; rcases hmaass_pm with h1 | h1 <;> simp [h1]
  · -- multiplicativity
    intro M N lam hcop hmult
    unfold maassRootNum
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      hmult.map_mul_of_coprime hcop, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    push_cast; ring
  · -- Atkin-Lehner sign η
    intro k N eta lam hN _ hlam
    have hsq_ne : (Real.sqrt N : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
    have hm : maassRootNum N lam = (ArithmeticFunction.moebius N : ℂ) * eta := by
      unfold maassRootNum; rw [hlam]; field_simp [hsq_ne]
    exact ⟨hm, by calc rootNum k N lam = Complex.I ^ k * maassRootNum N lam := by unfold rootNum maassRootNum; ring
      _ = Complex.I ^ k * ((ArithmeticFunction.moebius N : ℂ) * eta) := by rw [hm]
      _ = Complex.I ^ k * (ArithmeticFunction.moebius N : ℂ) * eta := by ring⟩
  · -- non-squarefree failure
    intro k N lam hnsq
    have hmu0 : ArithmeticFunction.moebius N = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
    refine ⟨by simp [rootNum, hmu0], by simp [maassRootNum, hmu0], by simp [rootNum, hmu0], by simp [rootNum, hmu0]⟩
  · -- p^2 ∣ N failure (Humphries comment [4](1))
    intro p N lam hp hN hdvd hlp
    have hnsq : ¬ Squarefree N := fun hsq ↦
      hp.not_isUnit (hsq p (by simpa [sq] using hdvd))
    have hmu0 : ArithmeticFunction.moebius N = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
    refine ⟨hnsq, by simp [maassRootNum, hmu0], ?_⟩
    have hmem : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hdvd, by omega⟩
    exact Finset.prod_eq_zero hmem (by simp [hlp])
  · -- N = 1
    intro k; simp [rootNum, maassRootNum]
  · -- concrete witnesses
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq6 : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmu2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hmu6 : ArithmeticFunction.moebius 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by norm_num),
        ArithmeticFunction.moebius_apply_prime Nat.prime_two,
        ArithmeticFunction.moebius_apply_prime Nat.prime_three]
      norm_num
    have hnsq4 : ¬ Squarefree 4 := fun h ↦ Nat.prime_two.not_isUnit (h 2 (by norm_num))
    refine ⟨?_, ?_, ?_, fun k lam ↦ ?_⟩
    · unfold rootNum; rw [Complex.I_sq, hmu2]; push_cast; field_simp [hsq2]
    · unfold maassRootNum; rw [hmu2]; push_cast; field_simp [hsq2]
    · unfold maassRootNum; rw [hmu6]; push_cast; field_simp [hsq6]
    · simp [rootNum, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq4]
