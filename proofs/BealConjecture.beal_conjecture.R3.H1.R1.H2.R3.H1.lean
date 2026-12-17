import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3
import Mathlib

/-! Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3.H1 := by
  intro N r hp
  exact ⟨BealLayers.LocalGlobal.power_iff_factorization hp,
    BealLayers.LocalGlobal.power_iff_precision_roots hp⟩
