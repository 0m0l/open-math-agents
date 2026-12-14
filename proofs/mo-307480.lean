import OMAStatements.S_mo_307480
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_307480

open NumberField
open scoped nonZeroDivisors

private abbrev Integers (d : ℤ) [Fact (¬ IsSquare d)] := RingOfIntegers (Quadratic d)

section QuadraticArithmetic

variable {d : ℤ} [Fact (¬ IsSquare d)]

private def conjugation (d : ℤ) [Fact (¬ IsSquare d)] :
    Quadratic d ≃ₐ[ℚ] Quadratic d where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := by
    ext <;> simp

omit [Fact (¬ IsSquare d)] in
private lemma quadraticRank : Module.finrank ℚ (Quadratic d) = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

private instance quadraticExtension : Algebra.IsQuadraticExtension ℚ (Quadratic d) :=
  ⟨quadraticRank⟩

private lemma conjugation_ne_one : conjugation d ≠ 1 := by
  intro h
  have h' := congrArg (fun f : Quadratic d ≃ₐ[ℚ] Quadratic d =>
    (f QuadraticAlgebra.omega).im) h
  change (star (QuadraticAlgebra.omega : Quadratic d)).im = 1 at h'
  norm_num at h'

private lemma conjugation_cases (f : Quadratic d ≃ₐ[ℚ] Quadratic d) :
    f = 1 ∨ f = conjugation d := by
  have hcard : Nat.card (Quadratic d ≃ₐ[ℚ] Quadratic d) = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ (Quadratic d)).trans quadraticRank
  let := Fintype.ofFinite (Quadratic d ≃ₐ[ℚ] Quadratic d)
  classical
  have huniv : Finset.univ = ({1, conjugation d} :
      Finset (Quadratic d ≃ₐ[ℚ] Quadratic d)) := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    simp [Ne.symm (conjugation_ne_one (d := d))]
  have hf : f ∈ ({1, conjugation d} : Finset (Quadratic d ≃ₐ[ℚ] Quadratic d)) :=
    huniv ▸ Finset.mem_univ f
  simpa using hf

private noncomputable def conjugationInt (d : ℤ) [Fact (¬ IsSquare d)] :
    Integers d ≃ₐ[ℤ] Integers d :=
  galRestrict ℤ ℚ (Quadratic d) (Integers d) (conjugation d)

@[simp] private lemma coe_conjugationInt (x : Integers d) :
    ((conjugationInt d x : Integers d) : Quadratic d) = star (x : Quadratic d) :=
  algebraMap_galRestrict_apply ℤ (conjugation d) x

@[simp] private lemma conjugationInt_conjugationInt (x : Integers d) :
    conjugationInt d (conjugationInt d x) = x := by
  apply RingOfIntegers.coe_injective
  simp [← RingOfIntegers.coe_eq_algebraMap]

private lemma norm_eq_quadraticNorm (x : Quadratic d) :
    Algebra.norm ℚ x = x.norm :=
  QuadraticAlgebra.det_toLinearMap_eq_norm x

private lemma quadraticNorm (x : Quadratic d) :
    Algebra.norm ℚ x = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := by
  rw [norm_eq_quadraticNorm]
  simp [QuadraticAlgebra.norm_def, pow_two, mul_assoc]

private lemma quadraticTrace (x : Quadratic d) :
    Algebra.trace ℚ (Quadratic d) x = 2 * x.re := by
  classical
  have huniv : Finset.univ = ({1, conjugation d} :
      Finset (Quadratic d ≃ₐ[ℚ] Quadratic d)) := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact conjugation_cases f
  have he := trace_eq_sum_automorphisms (K := ℚ) (L := Quadratic d) x
  rw [huniv, Finset.sum_pair (Ne.symm (conjugation_ne_one (d := d)))] at he
  apply_fun QuadraticAlgebra.re at he
  simpa [conjugation, two_mul, QuadraticAlgebra.re_star] using he

private noncomputable def integralRoot (d : ℤ) [Fact (¬ IsSquare d)] : Integers d :=
  ⟨QuadraticAlgebra.omega, IsIntegral.of_pow (n := 2) (by decide) (by
    simpa [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap] using
      (isIntegral_algebraMap (R := ℤ) (A := Quadratic d) (x := d)))⟩

@[simp] private lemma coe_integralRoot :
    ((integralRoot d : Integers d) : Quadratic d) = QuadraticAlgebra.omega := rfl

private lemma integralRoot_sq : (integralRoot d) ^ 2 = (d : Integers d) := by
  apply RingOfIntegers.coe_injective
  simp [← RingOfIntegers.coe_eq_algebraMap, pow_two,
    QuadraticAlgebra.omega_mul_omega_eq_algebraMap]

private lemma principalNorm (x : Integers d) :
    (Ideal.span {x}).absNorm = (Algebra.norm ℤ x).natAbs :=
  Ideal.absNorm_span_singleton _

end QuadraticArithmetic

section ClassGroupFiniteness

variable {d : ℤ} [Fact (¬ IsSquare d)]

private lemma quadratic_coordinates (a b : ℤ) :
    (((a : Integers d) + (b : Integers d) * integralRoot d : Integers d) : Quadratic d) =
      ⟨(a : ℚ), (b : ℚ)⟩ := by
  change algebraMap (Integers d) (Quadratic d) _ = _
  rw [map_add, map_mul, map_intCast, map_intCast, ← RingOfIntegers.coe_eq_algebraMap,
    coe_integralRoot]
  ext <;> simp

private lemma small_element_in_ideal (I : Ideal (Integers d)) (hI : I ≠ ⊥) :
    ∃ z : Integers d, z ∈ I ∧ z ≠ 0 ∧
      (Algebra.norm ℤ z).natAbs ≤ (1 + d.natAbs) * I.absNorm := by
  let R := Integers d
  let N := I.absNorm
  let m := N.sqrt
  -- The grid has more points than the quotient, so two of them differ by an element of I.
  let grid (i : Fin (m + 1) × Fin (m + 1)) : R :=
    ((i.1 : ℕ) : R) + ((i.2 : ℕ) : R) * integralRoot d
  let f := (Ideal.Quotient.mk I) ∘ grid
  have : Finite (R ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hni : ¬ Function.Injective f := by
    intro hf
    have hcard := Nat.card_le_card_of_injective f hf
    simp only [Nat.card_prod, Nat.card_fin] at hcard
    change (m + 1) * (m + 1) ≤ N at hcard
    exact (not_le_of_gt (Nat.lt_succ_sqrt N)) hcard
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hni
  let a : ℤ := ((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ)
  let b : ℤ := ((i.2 : ℕ) : ℤ) - ((j.2 : ℕ) : ℤ)
  let z : R := (a : R) + (b : R) * integralRoot d
  have hz : z = grid i - grid j := by
    dsimp [z, grid, a, b]
    push_cast
    ring
  have hzI : z ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hz, map_sub, sub_eq_zero]
    exact hij
  have hzcoords : (z : Quadratic d) = ⟨(a : ℚ), (b : ℚ)⟩ := quadratic_coordinates a b
  have hz0 : z ≠ 0 := by
    intro h
    have he : (⟨(a : ℚ), (b : ℚ)⟩ : Quadratic d) = 0 := by simpa [h] using hzcoords.symm
    have hea : (a : ℚ) = 0 := congrArg QuadraticAlgebra.re he
    have heb : (b : ℚ) = 0 := congrArg QuadraticAlgebra.im he
    have ha0 : a = 0 := by exact_mod_cast hea
    have hb0 : b = 0 := by exact_mod_cast heb
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · dsimp [a] at ha0
      omega
    · dsimp [b] at hb0
      omega
  refine ⟨z, hzI, hz0, ?_⟩
  have hza : Algebra.norm ℤ z = a ^ 2 - d * b ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, quadraticNorm, hzcoords]
    push_cast
    rfl
  have ham : a.natAbs ≤ m := by
    have hi := i.1.isLt
    have hj := j.1.isLt
    dsimp [a]
    omega
  have hbm : b.natAbs ≤ m := by
    have hi := i.2.isLt
    have hj := j.2.isLt
    dsimp [b]
    omega
  rw [hza]
  calc
    _ ≤ (a ^ 2).natAbs + (d * b ^ 2).natAbs := Int.natAbs_sub_le _ _
    _ = a.natAbs ^ 2 + d.natAbs * b.natAbs ^ 2 := by rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    _ ≤ N + d.natAbs * N :=
      Nat.add_le_add ((Nat.pow_le_pow_left ham 2).trans (Nat.sqrt_le' N))
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbm 2).trans (Nat.sqrt_le' N)))
    _ = _ := by change N + d.natAbs * N = (1 + d.natAbs) * N; rw [add_mul, one_mul]

private instance finiteQuadraticClassGroup (d : ℤ) [Fact (¬ IsSquare d)] :
    Finite (ClassGroup (Integers d)) := by
  let R := Integers d
  let M := 1 + d.natAbs
  -- Every class has a representative of norm at most M, which contains (M!).
  let B : Ideal R := Ideal.span {((M.factorial : ℕ) : R)}
  have hB0 : B ≠ ⊥ := by
    intro h
    have he : ((M.factorial : ℕ) : R) = 0 := Ideal.span_singleton_eq_bot.mp h
    exact Nat.factorial_ne_zero M (by exact_mod_cast he)
  have : Finite (R ⧸ B) :=
    (Ideal.absNorm_ne_zero_iff B).mp (mt Ideal.absNorm_eq_zero_iff.mp hB0)
  have : Finite (Ideal (R ⧸ B)) :=
    Finite.of_injective (fun I : Ideal (R ⧸ B) => (I : Set (R ⧸ B))) SetLike.coe_injective
  have : Finite {I : Ideal R // B ≤ I} := by
    refine Finite.of_injective (fun I : {I : Ideal R // B ≤ I} => I.1.map (Ideal.Quotient.mk B)) ?_
    intro I J h
    have hh := congrArg (Ideal.comap (Ideal.Quotient.mk B)) h
    rw [Ideal.comap_map_mk I.2, Ideal.comap_map_mk J.2] at hh
    exact Subtype.ext hh
  let f (I : {I : Ideal R // B ≤ I}) : ClassGroup R :=
    ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun h => hB0 (le_bot_iff.mp (I.2.trans h.le)))⟩
  apply Finite.of_surjective f
  intro C
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C⁻¹
  have hI0 : (I : Ideal R) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  obtain ⟨z, hz, hz0, hzN⟩ := small_element_in_ideal (I : Ideal R) hI0
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  have hJ0 : J ≠ ⊥ := by
    intro h
    exact hz0 ((Ideal.span_singleton_eq_bot).mp (by simpa [h] using hJ))
  have hJnorm : J.absNorm ≤ M := by
    rw [← principalNorm, hJ, map_mul] at hzN
    exact Nat.le_of_mul_le_mul_left (hzN.trans_eq (mul_comm _ _))
      (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hJpos : 0 < J.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)
  have hBJ : B ≤ J := by
    change Ideal.span {((M.factorial : ℕ) : R)} ≤ J
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨s, hs⟩ := Nat.dvd_factorial hJpos hJnorm
    rw [hs, Nat.cast_mul]
    exact J.mul_mem_right _ (Ideal.absNorm_mem J)
  refine ⟨⟨J, hBJ⟩, ?_⟩
  have hC : f ⟨J, hBJ⟩ = (ClassGroup.mk0 I)⁻¹ := by
    apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
    exact ⟨z, hz0, (mul_comm _ _).trans hJ.symm⟩
  rwa [hI, inv_inv] at hC

end ClassGroupFiniteness


private lemma square_of_coprime_mul {a b c : ℤ} (hab : IsCoprime a b) (ha : 0 ≤ a)
    (h : a * b = c ^ 2) : ∃ t : ℤ, a = t ^ 2 := by
  obtain ⟨t, ht⟩ := exists_associated_pow_of_mul_eq_pow' hab h
  refine ⟨t, ?_⟩
  have ht' := Int.associated_iff_natAbs.mp ht
  have := sq_nonneg t
  omega

private lemma split_pell_factors {p a b c : ℤ} (hp : p ≠ 0)
    (hb : 0 < b) (hab : IsCoprime a b)
    (h : a * b = p * c ^ 2) (hpa : p ∣ a) :
    ∃ u v : ℤ, a = p * u ^ 2 ∧ b = v ^ 2 := by
  obtain ⟨d, hd⟩ := hpa
  have hdb : IsCoprime d b := by
    obtain ⟨m, n, hmn⟩ := hab
    refine ⟨m * p, n, ?_⟩
    simpa only [hd, mul_assoc] using hmn
  have heq : d * b = c ^ 2 := by
    apply mul_left_cancel₀ hp
    rwa [← mul_assoc, ← hd]
  have hd0 : 0 ≤ d := by
    have hb' : 0 ≤ c ^ 2 := sq_nonneg _
    by_contra! hd'
    have := mul_neg_of_neg_of_pos hd' hb
    omega
  obtain ⟨u, hu⟩ := square_of_coprime_mul hdb hd0 heq
  obtain ⟨v, hv⟩ := square_of_coprime_mul hdb.symm hb.le (by rwa [mul_comm])
  exact ⟨u, v, hd.trans (by rw [hu]), hv⟩

private lemma negative_pell {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    ∃ a b : ℤ, a ^ 2 - (p : ℤ) * b ^ 2 = -1 := by
  classical
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨x₀, hx₀, hx_min⟩ := Nat.findX (show ∃ n : ℕ,
      ∃ y : ℤ, 1 < n ∧ 0 < y ∧ (n : ℤ) ^ 2 - (p : ℤ) * y ^ 2 = 1 from by
    obtain ⟨a, ha, hb⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hp0 hpz.not_isSquare
    exact ⟨a.x.toNat, a.y, by omega, hb, by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ a.x)]
      using a.prop⟩)
  obtain ⟨y, hx, hy, hxy⟩ := hx₀
  let x : ℤ := x₀
  change x ^ 2 - (p : ℤ) * y ^ 2 = 1 at hxy
  have hx' : 1 < x := by dsimp [x]; exact_mod_cast hx
  have hz4 : (p : ℤ) % 4 = 1 := by exact_mod_cast hm
  have hx4 : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by simpa only [pow_two] using Int.mul_emod _ _ 4
  have hy4 : y ^ 2 % 4 = (y % 4) ^ 2 % 4 := by simpa only [pow_two] using Int.mul_emod _ _ 4
  have hpy : ((p : ℤ) * y ^ 2) % 4 = (y % 4) ^ 2 % 4 := by
    rw [Int.mul_emod, hz4, one_mul, Int.emod_emod, hy4]
  have hmod : (x % 4) ^ 2 % 4 = ((y % 4) ^ 2 % 4 + 1) % 4 := by
    rw [← hx4, ← hpy]
    have he : (x ^ 2) = (p : ℤ) * y ^ 2 + 1 := by omega
    rw [he]
    simpa only [show (1 : ℤ) % 4 = 1 by decide] using Int.add_emod ((p : ℤ) * y ^ 2) 1 4
  have hpar : x % 2 = 1 ∧ y % 2 = 0 := by
    have hx0 : 0 ≤ x % 4 := by omega
    have hx4 : x % 4 < 4 := by omega
    have hy0 : 0 ≤ y % 4 := by omega
    have hy4 : y % 4 < 4 := by omega
    interval_cases he₁ : x % 4 <;> interval_cases he₂ : y % 4 <;>
      norm_num [he₁, he₂] at hmod <;> omega
  let a := (x + 1) / 2
  let b := (x - 1) / 2
  let c := y / 2
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hab : a = b + 1 := by dsimp [a, b]; omega
  have hax : 2 * a = x + 1 := by dsimp [a]; omega
  have hbx : 2 * b = x - 1 := by dsimp [b]; omega
  have hcy : 2 * c = y := by dsimp [c]; omega
  have hcop : IsCoprime a b := ⟨1, -1, by rw [hab]; ring⟩
  have hf : a * b = (p : ℤ) * c ^ 2 := by
    have hfour : 4 * (a * b) = 4 * ((p : ℤ) * c ^ 2) := calc
      _ = (2 * a) * (2 * b) := by ring
      _ = (p : ℤ) * y ^ 2 := by rw [hax, hbx]; nlinarith only [hxy]
      _ = _ := by rw [← hcy]; ring
    omega
  have hdvd : (p : ℤ) ∣ a * b := ⟨c ^ 2, hf⟩
  rcases hpz.dvd_mul.mp hdvd with hpa | hpb
  · obtain ⟨u, v, hu, hv⟩ := split_pell_factors hpz.ne_zero hb hcop hf hpa
    exact ⟨v, u, by omega⟩
  · obtain ⟨u, v, hu, hv⟩ := split_pell_factors hpz.ne_zero ha hcop.symm
      (mul_comm a b ▸ hf) hpb
    have hu0 : 0 < |u| := abs_pos.mpr (by rintro rfl; simp at hu; omega)
    have hv0 : 1 < |v| := by
      have hvabs : |v| ^ 2 = v ^ 2 := sq_abs _
      have hav : 1 < a := by omega
      by_contra! hh
      have : |v| = 0 ∨ |v| = 1 := by have := abs_nonneg v; omega
      rcases this with h | h <;> simp [h] at hvabs <;> omega
    have hvlt : |v| < x := by
      have hvabs : |v| ^ 2 = v ^ 2 := sq_abs _
      have hmul := mul_pos (by omega : 0 < |v|) (by omega : 0 < |v| - 1)
      nlinarith only [hvabs, hmul, hv, hax, hx', hv0]
    have hsolution : |v| ^ 2 - (p : ℤ) * |u| ^ 2 = 1 := by
      rw [sq_abs, sq_abs]
      omega
    exact False.elim (hx_min |v|.toNat (by omega) ⟨|u|, by omega, hu0,
      by simpa [Int.toNat_of_nonneg (abs_nonneg v)] using hsolution⟩)

private lemma rational_coeff_integral {p : ℕ} (hp : p.Prime) {q : ℚ} {n : ℤ}
    (hq : (p : ℚ) * q ^ 2 = n) : ∃ b : ℤ, q = b := by
  have hq' : (p : ℚ) * (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have he : q * q.den = q.num := by
      calc
        _ = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) :=
          congrArg (fun t : ℚ => t * (q.den : ℚ)) (Rat.num_div_den q).symm
        _ = _ := div_mul_cancel₀ _ (show (q.den : ℚ) ≠ 0 by positivity)
    calc
      _ = (p : ℚ) * (q * q.den) ^ 2 := by rw [he]
      _ = ((p : ℚ) * q ^ 2) * (q.den : ℚ) ^ 2 := by ring
      _ = _ := by rw [hq]
  have hi : (p : ℤ) * q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by exact_mod_cast hq'
  have hn := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn
  have hdvd : q.den ^ 2 ∣ p := by
    apply ((q.reduced.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    exact ⟨n.natAbs, by rwa [mul_comm (q.den ^ 2)]⟩
  have hu := hp.squarefree q.den (by simpa [pow_two] using hdvd)
  have hden : q.den = 1 := Nat.isUnit_iff.mp hu
  exact ⟨q.num, by conv_lhs => rw [← Rat.num_div_den q]; simp [hden]⟩

private lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod (x : ℤ) x 4]
  have h₀ : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have h₄ : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases x % 4 <;> decide

private lemma even_of_sq_mod_four {x : ℤ} (h : x ^ 2 % 4 = 0) : x % 2 = 0 := by
  rw [pow_two, Int.mul_emod (x : ℤ) x 4] at h
  have h₀ : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have h₄ : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases hx : x % 4 <;> norm_num [hx] at h <;> omega

private lemma imaginary_no_norm_two {p : ℕ} [Fact (¬ IsSquare (-(p : ℤ)))]
    (hp : p.Prime) (hm : p % 4 = 1) (z : Integers (-(p : ℤ))) :
    (Algebra.norm ℤ z).natAbs ≠ 2 := by
  intro hz
  let x : Quadratic (-(p : ℤ)) := z
  let a := Algebra.trace ℤ (Integers (-(p : ℤ))) z
  have ha : (a : ℚ) = 2 * x.re := by
    rw [Algebra.coe_trace_int, quadraticTrace]
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have hnorm : (Algebra.norm ℤ z : ℚ) = x.re ^ 2 + (p : ℚ) * x.im ^ 2 := by
    rw [Algebra.coe_norm_int, quadraticNorm]
    push_cast
    ring
  have hnonneg : 0 ≤ Algebra.norm ℤ z := by
    exact_mod_cast hnorm.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg hpq.le (sq_nonneg _))
  have htwo : Algebra.norm ℤ z = 2 := by omega
  have hb : (p : ℚ) * (2 * x.im) ^ 2 = ((8 - a ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [ha]
    rw [htwo] at hnorm
    norm_num at hnorm
    nlinarith only [hnorm]
  obtain ⟨b, hb'⟩ := rational_coeff_integral hp hb
  rw [hb'] at hb
  have hsum : a ^ 2 + (p : ℤ) * b ^ 2 = 8 := by
    have hb'' : (p : ℤ) * b ^ 2 = 8 - a ^ 2 := by exact_mod_cast hb
    omega
  have hm' : (p : ℤ) % 4 = 1 := by exact_mod_cast hm
  have hs4 := congrArg (fun t : ℤ => t % 4) hsum
  rw [Int.add_emod, Int.mul_emod (p : ℤ), hm', one_mul, Int.emod_emod] at hs4
  have hbez : b % 2 = 0 := by
    rcases sq_mod_four a with ha' | ha' <;> rcases sq_mod_four b with hb'' | hb'' <;>
      norm_num [ha', hb''] at hs4
    exact even_of_sq_mod_four hb''
  have hp5 : (5 : ℤ) ≤ p := by have := hp.two_le; omega
  have hb0 : b = 0 := by
    by_contra hb0
    have h4 : 4 ≤ b ^ 2 := by
      have hb' : b ≤ -2 ∨ 2 ≤ b := by omega
      rcases hb' with h | h
      · nlinarith only [mul_nonneg (show 0 ≤ -b - 2 by omega) (show 0 ≤ -b + 2 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ b - 2 by omega) (show 0 ≤ b + 2 by omega)]
    have hp4 := mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ p by omega)
    nlinarith only [hsum, hp5, hp4, sq_nonneg a]
  rw [hb0] at hsum
  norm_num at hsum
  have ha' : a ≤ -3 ∨ -2 ≤ a ∧ a ≤ 2 ∨ 3 ≤ a := by omega
  rcases ha' with h | ⟨h₁, h₂⟩ | h
  · nlinarith only [hsum, mul_nonneg (show 0 ≤ -a - 3 by omega) (show 0 ≤ -a + 3 by omega)]
  · nlinarith only [hsum, mul_nonneg (show 0 ≤ 2 - a by omega) (show 0 ≤ 2 + a by omega)]
  · nlinarith only [hsum, mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a + 3 by omega)]

private lemma imaginary_class_even {p : ℕ} [Fact (¬ IsSquare (-(p : ℤ)))]
    (hp : p.Prime) (hm : p % 4 = 1) :
    2 ∣ Nat.card (ClassGroup (Integers (-(p : ℤ)))) := by
  let R := Integers (-(p : ℤ))
  let t : R := 1 + integralRoot (-(p : ℤ))
  -- The ideal above 2 has square (2) and has no generator of norm 2.
  let J : Ideal R := Ideal.span {(2 : R), t}
  let D : Ideal R := Ideal.span {(2 : R)}
  have hm' : (p : ℤ) % 4 = 1 := by exact_mod_cast hm
  let k : ℤ := (p : ℤ) / 4
  have hp' : (p : ℤ) = 4 * k + 1 := by dsimp [k]; omega
  have hroot : (integralRoot (-(p : ℤ))) ^ 2 = (-(p : R)) := by
    simpa using (integralRoot_sq (d := -(p : ℤ)))
  have ht : t * t = 2 * (t - (2 * (k : R) + 1)) := by
    have hp'' : (p : R) = 4 * (k : R) + 1 := by
      simpa [algebraMap_int_eq] using congrArg (algebraMap ℤ R) hp'
    dsimp [t]
    linear_combination hroot - hp''
  have h2J : (2 : R) ∈ J := Ideal.subset_span (by simp)
  have htJ : t ∈ J := Ideal.subset_span (by simp)
  have hJD : J * J = D := by
    apply le_antisymm
    · rw [show J = Ideal.span {(2 : R)} ⊔ Ideal.span {t} by
        exact Ideal.span_insert _ _]
      simp only [Ideal.mul_sup, Ideal.sup_mul, Ideal.span_singleton_mul_span_singleton, sup_le_iff]
      simp only [D, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨⟨dvd_mul_right _ _, dvd_mul_left _ _⟩,
        ⟨dvd_mul_right _ _, ⟨_, ht⟩⟩⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h4 := Ideal.mul_mem_mul h2J h2J
      have h2t := Ideal.mul_mem_mul h2J htJ
      have htt := Ideal.mul_mem_mul htJ htJ
      have he := (J * J).sub_mem ((J * J).sub_mem h2t htt)
        ((J * J).mul_mem_left (k : R) h4)
      convert he using 1
      rw [ht]
      ring
  have hDnorm : D.absNorm = 4 := by
    change (Ideal.span {((2 : ℕ) : R)}).absNorm = 4
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, quadraticRank]
    decide
  have hJnorm : J.absNorm = 2 := by
    have h := congrArg Ideal.absNorm hJD
    rw [map_mul, hDnorm] at h
    exact (mul_self_inj (Nat.zero_le J.absNorm) (Nat.zero_le 2)).mp h
  have hJ0 : J ∈ (Ideal R)⁰ := by
    rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, hJnorm]
    decide
  let v : ClassGroup R := ClassGroup.mk0 ⟨J, hJ0⟩
  have hv : v ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := (ClassGroup.mk0_eq_one_iff hJ0).mp h
    have hn := hJnorm
    rw [hz, principalNorm] at hn
    exact imaginary_no_norm_two hp hm z hn
  have hv2 : v ^ 2 = 1 := by
    change (ClassGroup.mk0 (⟨J, hJ0⟩ : (Ideal R)⁰)) ^ 2 = 1
    rw [← map_pow]
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    change Submodule.IsPrincipal (J ^ 2)
    rw [pow_two, hJD]
    exact ⟨2, rfl⟩
  have ho : orderOf v = 2 := by
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hv2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact False.elim (hv (orderOf_eq_one_iff.mp h))
    · exact h
  rw [← ho]
  exact orderOf_dvd_natCard _

section RealPrimes

variable {d : ℤ} [Fact (¬ IsSquare d)]

private abbrev Automorphisms (d : ℤ) [Fact (¬ IsSquare d)] :=
  Quadratic d ≃ₐ[ℚ] Quadratic d

noncomputable local instance : MulSemiringAction (Automorphisms d) (Integers d) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ (Quadratic d) (Integers d)

noncomputable local instance : IsGaloisGroup (Automorphisms d) ℤ (Integers d) :=
  IsGaloisGroup.of_isFractionRing (Automorphisms d) ℤ (Integers d) ℚ (Quadratic d)

private noncomputable def conjugateIdeal (d : ℤ) [Fact (¬ IsSquare d)] :
    Ideal (Integers d) →+* Ideal (Integers d) :=
  Ideal.mapHom (conjugationInt d).toRingHom

@[simp] private lemma conjugateIdeal_span (x : Integers d) :
    conjugateIdeal d (Ideal.span {x}) = Ideal.span {conjugationInt d x} := by
  change Ideal.map _ _ = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

@[simp] private lemma conjugateIdeal_involution (I : Ideal (Integers d)) :
    conjugateIdeal d (conjugateIdeal d I) = I := by
  change Ideal.map _ (Ideal.map _ I) = I
  rw [Ideal.map_map, show (conjugationInt d).toRingHom.comp (conjugationInt d).toRingHom =
      RingHom.id _ by
        apply RingHom.ext
        intro x
        exact conjugationInt_conjugationInt x, Ideal.map_id]

private lemma primes_over_pair {P : Ideal (Integers d)} [P.IsPrime] :
    (P.under ℤ).primesOver (Integers d) = {P, conjugateIdeal d P} := by
  let Q := P.under ℤ
  have hP : P ∈ Q.primesOver (Integers d) := ⟨inferInstance, inferInstance⟩
  ext T
  change T ∈ Q.primesOver (Integers d) ↔ T ∈ ({P, conjugateIdeal d P} : Set _)
  constructor
  · intro ht
    have := ht.1
    have := ht.2
    obtain ⟨f, hf⟩ := Ideal.exists_smul_eq_of_isGaloisGroup Q P T (Automorphisms d)
    rcases conjugation_cases f with rfl | rfl
    · simp only [one_smul] at hf
      simp [← hf]
    · change conjugateIdeal d P = T at hf
      exact Or.inr hf.symm
  · rintro (rfl | ⟨rfl⟩)
    · exact hP
    · exact (((conjugation d : Automorphisms d)) •
        (⟨P, hP⟩ : Q.primesOver (Integers d))).property

private lemma conjugate_primes_principal {p : ℕ} [Fact (¬ IsSquare (p : ℤ))]
    (hp : p.Prime) (hm : p % 4 = 1)
    (P : Ideal (Integers (p : ℤ))) [P.IsPrime] (hP0 : P ≠ ⊥) :
    Submodule.IsPrincipal (P * conjugateIdeal (p : ℤ) P) ∧
      (conjugateIdeal (p : ℤ) P = P → Submodule.IsPrincipal P) := by
  classical
  let R := Integers (p : ℤ)
  let Q := P.under ℤ
  let G := Automorphisms (p : ℤ)
  have : Q.IsPrime := inferInstance
  have hQ0 : Q ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot hP0
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ0
  have : P.LiesOver Q := inferInstance
  have hcard : Nat.card G = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ (Quadratic (p : ℤ))).trans quadraticRank
  have he_pos := P.ramificationIdx_pos ℤ
  have hf_pos := P.inertiaDeg_pos ℤ
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn Q R G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx Q P G,
    Ideal.inertiaDegIn_eq_inertiaDeg Q P G, hcard, primes_over_pair] at hfund
  obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal Q
  have hQmap : (Q.map (algebraMap ℤ R)).IsPrincipal := by
    refine ⟨(q : R), ?_⟩
    rw [hq, Ideal.map_span, Set.image_singleton]
    rfl
  by_cases heq : conjugateIdeal (p : ℤ) P = P
  · have hP : Submodule.IsPrincipal P := by
      by_cases he : P.ramificationIdx ℤ = 1
      · have hmap := Ideal.map_algebraMap_eq_finsetProd_pow (R := R) (p := Q)
          (show Q ≠ 0 by exact hQ0)
        have hfinset : (Q.primesOver R).toFinset = {P} := by
          ext T
          simp only [Set.mem_toFinset, Finset.mem_singleton]
          change T ∈ (P.under ℤ).primesOver (Integers (p : ℤ)) ↔ T = P
          rw [primes_over_pair (P := P), heq]
          simp
        rw [hfinset, Finset.prod_singleton, he, pow_one] at hmap
        rwa [← hmap]
      · have he₂ : P.ramificationIdx ℤ = 2 := by
          simp [heq] at hfund
          have hdvd : P.ramificationIdx ℤ ∣ 2 := ⟨P.inertiaDeg ℤ, hfund.symm⟩
          exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left he
        have : Finite (ℤ ⧸ Q) :=
          (Ideal.absNorm_ne_zero_iff Q).mp (mt Ideal.absNorm_eq_zero_iff.mp hQ0)
        have hcardI := Ideal.card_inertia_eq_ramificationIdxIn (G := G) Q P
        rw [Ideal.ramificationIdxIn_eq_ramificationIdx Q P G, he₂] at hcardI
        have hmem : conjugation (p : ℤ) ∈ P.inertia G := by
          by_contra h
          have hall (g : P.inertia G) : (g : G) = 1 := by
            rcases conjugation_cases (g : G) with hh | hh
            · exact hh
            · exact False.elim (h (hh ▸ g.property))
          have hsub : Subsingleton (P.inertia G) :=
            ⟨fun a b => Subtype.ext ((hall a).trans (hall b).symm)⟩
          have := Finite.card_le_one_iff_subsingleton.mpr hsub
          omega
        -- Conjugation changes the integral element (1 + √p)/2 by −√p.
        let k : ℤ := (p : ℤ) / 4
        have hm' : (p : ℤ) % 4 = 1 := by exact_mod_cast hm
        have hk : (p : ℤ) = 4 * k + 1 := by dsimp [k]; omega
        let w : Quadratic (p : ℤ) := ⟨1 / 2, 1 / 2⟩
        have hwi : IsIntegral ℤ w := by
          let f : Polynomial ℤ := Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C k)
          refine ⟨f, Polynomial.monic_X_pow_sub ?_, ?_⟩
          · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
            rw [Polynomial.degree_X]
            exact max_lt (by decide) (Polynomial.degree_C_le.trans_lt (by decide))
          · have hkq : (p : ℚ) = 4 * (k : ℚ) + 1 := by exact_mod_cast hk
            change Polynomial.aeval w (Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C k)) = 0
            rw [map_sub, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
            change w ^ 2 - (w + (k : Quadratic (p : ℤ))) = 0
            ext <;> norm_num [w, pow_two]
            linarith
        let W : R := ⟨w, hwi⟩
        have hdiff : conjugation (p : ℤ) • W - W = -(integralRoot (p : ℤ)) := by
          apply RingOfIntegers.coe_injective
          change ((conjugationInt (p : ℤ) W - W : R) : Quadratic (p : ℤ)) = _
          simp only [map_sub, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
            coe_conjugationInt, coe_integralRoot]
          ext <;> norm_num [W, w, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
        have hs := (AddSubgroup.mem_inertia.mp hmem) W
        change conjugation (p : ℤ) • W - W ∈ P at hs
        rw [hdiff, Ideal.neg_mem_iff] at hs
        have hle : Ideal.span {integralRoot (p : ℤ)} ≤ P := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact hs
        have hNorm : (Ideal.span {integralRoot (p : ℤ)}).absNorm = p := by
          rw [principalNorm]
          have hN : Algebra.norm ℤ (integralRoot (p : ℤ)) = -(p : ℤ) := by
            apply Int.cast_injective (α := ℚ)
            rw [Algebra.coe_norm_int, coe_integralRoot, quadraticNorm]
            simp
          simp [hN]
        have hprime := Ideal.isPrime_of_irreducible_absNorm (I :=
          Ideal.span {integralRoot (p : ℤ)})
          (by rw [hNorm]; exact (Nat.irreducible_iff_nat_prime _).mpr hp)
        have hs0 : Ideal.span {integralRoot (p : ℤ)} ≠ ⊥ := by
          intro h
          rw [h, Ideal.absNorm_bot] at hNorm
          exact hp.ne_zero hNorm.symm
        have hP_eq := (hprime.isMaximal hs0).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
        exact ⟨integralRoot (p : ℤ), hP_eq.symm⟩
    refine ⟨?_, fun _ => hP⟩
    obtain ⟨a, ha⟩ := hP
    rw [heq, ha, Ideal.span_singleton_mul_span_singleton]
    exact ⟨a * a, rfl⟩
  · have hne : P ≠ conjugateIdeal (p : ℤ) P := Ne.symm heq
    rw [Set.ncard_pair hne] at hfund
    have he : P.ramificationIdx ℤ = 1 := by nlinarith
    have he' : (conjugateIdeal (p : ℤ) P).ramificationIdx ℤ = 1 := by
      have hmem : conjugateIdeal (p : ℤ) P ∈ Q.primesOver R := by
        change _ ∈ (P.under ℤ).primesOver (Integers (p : ℤ))
        rw [primes_over_pair (P := P)]
        simp
      have := hmem.1
      have := hmem.2
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q (conjugateIdeal (p : ℤ) P) G,
        Ideal.ramificationIdxIn_eq_ramificationIdx Q P G, he]
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow (R := R) (p := Q)
      (show Q ≠ 0 by exact hQ0)
    have hfinset : (Q.primesOver R).toFinset = {P, conjugateIdeal (p : ℤ) P} := by
      ext T
      simp only [Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      change T ∈ (P.under ℤ).primesOver (Integers (p : ℤ)) ↔ _
      rw [primes_over_pair (P := P)]
      rfl
    rw [hfinset, Finset.prod_pair hne, he, he', pow_one, pow_one] at hmap
    exact ⟨hmap ▸ hQmap, fun heq' => (heq heq').elim⟩

end RealPrimes

section RealClassGroup

private lemma principal_mul {R : Type*} [CommRing R] {I J : Ideal R}
    (hI : Submodule.IsPrincipal I) (hJ : Submodule.IsPrincipal J) :
    Submodule.IsPrincipal (I * J) := by
  obtain ⟨x, rfl⟩ := hI
  obtain ⟨y, rfl⟩ := hJ
  rw [Ideal.span_singleton_mul_span_singleton]
  exact ⟨x * y, rfl⟩

private lemma conjugate_product_principal {p : ℕ} [Fact (¬ IsSquare (p : ℤ))]
    (hp : p.Prime) (hm : p % 4 = 1) (I : Ideal (Integers (p : ℤ))) :
    Submodule.IsPrincipal (I * conjugateIdeal (p : ℤ) I) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [zero_mul]
    exact ⟨0, Ideal.span_singleton_zero.symm⟩
  | h₂ I hI =>
    rw [Ideal.isUnit_iff.mp hI, ← Ideal.one_eq_top, map_one, mul_one, Ideal.one_eq_top]
    exact ⟨1, Ideal.span_singleton_one.symm⟩
  | h₃ I P _ hP ih =>
    have : P.IsPrime := Ideal.isPrime_of_prime hP
    rw [map_mul, mul_mul_mul_comm]
    exact principal_mul (conjugate_primes_principal hp hm P hP.ne_zero).1 ih

private lemma fixed_ideal_principal {p : ℕ} [Fact (¬ IsSquare (p : ℤ))]
    (hp : p.Prime) (hm : p % 4 = 1) (I : Ideal (Integers (p : ℤ))) (hI0 : I ≠ 0)
    (hI : conjugateIdeal (p : ℤ) I = I) : Submodule.IsPrincipal I := by
  let R := Integers (p : ℤ)
  let σ := conjugateIdeal (p : ℤ)
  induction hn : I.absNorm using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases htop : I = 1
    · rw [htop, Ideal.one_eq_top]
      exact ⟨1, Ideal.span_singleton_one.symm⟩
    obtain ⟨P, hPirred, hPd⟩ := WfDvdMonoid.exists_irreducible_factor (a := I)
      (by simpa [Ideal.isUnit_iff, ← Ideal.one_eq_top] using htop) hI0
    have hPprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirred
    have : P.IsPrime := Ideal.isPrime_of_prime hPprime
    have hσPd : σ P ∣ I := hI ▸ map_dvd σ hPd
    obtain ⟨D, hD, hDne, hDfixed, hDd⟩ :
        ∃ D : Ideal R, Submodule.IsPrincipal D ∧ D ≠ 1 ∧ σ D = D ∧ D ∣ I := by
      by_cases heq : σ P = P
      · exact ⟨P, (conjugate_primes_principal hp hm P hPprime.ne_zero).2 heq,
          fun h => hPprime.not_isUnit (h ▸ isUnit_one), heq, hPd⟩
      · have hP0 : P ≠ ⊥ := hPprime.ne_zero
        have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
        have hσPmax : (σ P).IsMaximal := by
          change (P.map (conjugationInt (p : ℤ)).toRingHom).IsMaximal
          exact hPmax.map_bijective _ (conjugationInt (p : ℤ)).bijective
        have hcop : IsCoprime P (σ P) := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra ht
          have h1 := hPmax.eq_of_le ht le_sup_left
          have h2 := hσPmax.eq_of_le ht le_sup_right
          exact heq (h2.trans h1.symm)
        refine ⟨P * σ P, (conjugate_primes_principal hp hm P hP0).1, ?_, ?_, ?_⟩
        · intro h
          exact hPprime.not_isUnit (IsUnit.of_mul_eq_one _ h)
        · simp [σ, mul_comm]
        · rw [Ideal.mul_eq_inf_of_isCoprime hcop, Ideal.dvd_iff_le]
          exact le_inf (Ideal.dvd_iff_le.mp hPd) (Ideal.dvd_iff_le.mp hσPd)
    obtain ⟨J, hDJ⟩ := hDd
    have hJ0 : J ≠ 0 := by
      intro h; exact hI0 (by simp [hDJ, h])
    have hD0 : D ≠ 0 := ne_zero_of_dvd_ne_zero hI0 ⟨J, hDJ⟩
    have hJfixed : σ J = J := by
      apply mul_left_cancel₀ hD0
      calc
        D * σ J = σ (D * J) := by rw [map_mul, hDfixed]
        _ = σ I := congrArg σ hDJ.symm
        _ = I := hI
        _ = D * J := hDJ
    have hDnorm : 1 < D.absNorm := by
      have h₀ : D.absNorm ≠ 0 := by
        exact fun h => hD0 ((Ideal.absNorm_eq_zero_iff.mp h))
      have h₁ : D.absNorm ≠ 1 := by
        exact fun h => hDne ((Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm)
      omega
    have hJnorm : 0 < J.absNorm := by
      exact Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hJ0)
    have hlt : J.absNorm < n := by
      rw [← hn, hDJ, map_mul]
      simpa using (Nat.mul_lt_mul_of_pos_right hDnorm hJnorm)
    rw [hDJ]
    exact principal_mul hD (ih J.absNorm hlt J hJ0 hJfixed rfl)

private lemma norm_times_conjugation {d : ℤ} [Fact (¬ IsSquare d)] (x : Integers d) :
    x * conjugationInt d x = (Algebra.norm ℤ x : Integers d) := by
  apply RingOfIntegers.coe_injective
  rw [map_mul]
  simp only [← RingOfIntegers.coe_eq_algebraMap, coe_conjugationInt, map_intCast]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  change algebraMap ℚ (Quadratic d) _ = _
  rw [← norm_eq_quadraticNorm, ← Algebra.coe_norm_int]
  exact map_intCast _ _


private lemma negative_unit {p : ℕ} [Fact (¬ IsSquare (p : ℤ))]
    (hp : p.Prime) (hm : p % 4 = 1) :
    ∃ u : (Integers (p : ℤ))ˣ, Algebra.norm ℤ (u : Integers (p : ℤ)) = -1 := by
  let R := Integers (p : ℤ)
  obtain ⟨a, b, hab⟩ := negative_pell hp hm
  let u : R := (a : R) + (b : R) * integralRoot (p : ℤ)
  have hconj : conjugationInt (p : ℤ) (integralRoot (p : ℤ)) =
      -(integralRoot (p : ℤ)) := by
    apply RingOfIntegers.coe_injective
    simp only [← RingOfIntegers.coe_eq_algebraMap, coe_conjugationInt, map_neg,
      coe_integralRoot]
    ext <;> simp [QuadraticAlgebra.re_star]
  have hu : u * conjugationInt (p : ℤ) u = -1 := by
    have he : (a : R) ^ 2 - (p : R) * (b : R) ^ 2 = -1 := by
      simpa [algebraMap_int_eq] using congrArg (algebraMap ℤ R) hab
    dsimp [u]
    simp only [map_add, map_mul, map_intCast, hconj]
    have hr : (integralRoot (p : ℤ)) ^ 2 = (p : R) := by
      simpa using (integralRoot_sq (d := (p : ℤ)))
    linear_combination he - (b : R) ^ 2 * hr
  have hNu : Algebra.norm ℤ u = -1 := by
    have h := (norm_times_conjugation u).symm.trans hu
    exact Int.cast_injective (by simpa using h)
  refine ⟨⟨u, -(conjugationInt (p : ℤ) u), ?_, ?_⟩, hNu⟩
  · rw [mul_neg, hu, neg_neg]
  · rw [mul_comm, mul_neg, hu, neg_neg]

set_option maxHeartbeats 1600000 in
private lemma fixed_class_principal {p : ℕ} [Fact (¬ IsSquare (p : ℤ))]
    (hp : p.Prime) (hm : p % 4 = 1) (I : (Ideal (Integers (p : ℤ)))⁰)
    (h : (ClassGroup.mk0 I) ^ 2 = 1) :
    ClassGroup.mk0 I = 1 := by
  let R := Integers (p : ℤ)
  let σ := conjugationInt (p : ℤ)
  let C := conjugateIdeal (p : ℤ)
  let J : Ideal R := C I
  have hI0 : (I : Ideal R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hJ0 : J ≠ 0 := by
    intro hJ
    have h' := congrArg C hJ
    change C (C I) = C 0 at h'
    rw [map_zero] at h'
    exact hI0 (by simpa only [C, conjugateIdeal_involution] using h')
  let J₀ : (Ideal R)⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
  have hprod : ClassGroup.mk0 I * ClassGroup.mk0 J₀ = 1 := by
    rw [← map_mul]
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    exact conjugate_product_principal hp hm I
  have hsame : ClassGroup.mk0 I = ClassGroup.mk0 J₀ :=
    mul_left_cancel ((by simpa [pow_two] using h : ClassGroup.mk0 I * ClassGroup.mk0 I = 1).trans
      hprod.symm)
  obtain ⟨a, b, ha, hb, hab⟩ := ClassGroup.mk0_eq_mk0_iff.mp hsame
  change Ideal.span {a} * (I : Ideal R) = Ideal.span {b} * J at hab
  have hconj := congrArg C hab
  change C (Ideal.span {a} * (I : Ideal R)) = C (Ideal.span {b} * J) at hconj
  simp only [C, map_mul, conjugateIdeal_span, J, conjugateIdeal_involution] at hconj
  change Ideal.span {σ a} * J = Ideal.span {σ b} * (I : Ideal R) at hconj
  -- Conjugating and multiplying shows that the two generators have equal absolute norms.
  have hs : Ideal.span {a * σ a} = Ideal.span {b * σ b} := by
    apply mul_right_cancel₀ (mul_ne_zero hI0 hJ0)
    calc
      Ideal.span {a * σ a} * ((I : Ideal R) * J) =
          (Ideal.span {a} * I) * (Ideal.span {σ a} * J) := by
        rw [← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm]
      _ = (Ideal.span {b} * J) * (Ideal.span {σ b} * I) := by rw [hab, hconj]
      _ = Ideal.span {b * σ b} * ((I : Ideal R) * J) := by
        rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (I : Ideal R) J,
          mul_mul_mul_comm]
  have hn : (Algebra.norm ℤ a).natAbs = (Algebra.norm ℤ b).natAbs := by
    have hn' (x : R) : Algebra.norm ℤ (σ x) = Algebra.norm ℤ x := by
      apply Int.cast_injective (α := ℚ)
      change (Algebra.norm ℤ (conjugationInt (p : ℤ) x) : ℚ) = _
      rw [Algebra.coe_norm_int, Algebra.coe_norm_int, coe_conjugationInt]
      simp only [norm_eq_quadraticNorm, QuadraticAlgebra.norm_star]
    have hsq := congrArg Ideal.absNorm hs
    rw [principalNorm, principalNorm, map_mul, map_mul, hn' a, hn' b,
      Int.natAbs_mul, Int.natAbs_mul] at hsq
    exact (mul_self_inj (Nat.zero_le _) (Nat.zero_le _)).mp hsq
  obtain ⟨b', hb', hnorm, hab'⟩ : ∃ b' : R, b' ≠ 0 ∧
      Algebra.norm ℤ a = Algebra.norm ℤ b' ∧
      Ideal.span {a} * (I : Ideal R) = Ideal.span {b'} * J := by
    rcases Int.natAbs_eq_natAbs_iff.mp hn with h | h
    · exact ⟨b, hb, h, hab⟩
    · obtain ⟨u, hu⟩ := negative_unit hp hm
      refine ⟨b * (u : R), mul_ne_zero hb u.ne_zero, ?_, ?_⟩
      · rw [map_mul, hu, mul_neg_one]
        omega
      · rw [← show Ideal.span {b} = Ideal.span {b * (u : R)} from
          (Ideal.span_singleton_eq_span_singleton).mpr ⟨u, rfl⟩]
        exact hab
  have hprodEq : a * σ a = b' * σ b' := by
    change a * conjugationInt (p : ℤ) a = b' * conjugationInt (p : ℤ) b'
    rw [norm_times_conjugation, norm_times_conjugation, hnorm]
  -- A norm-one quotient allows a representative fixed by conjugation.
  by_cases hneg : a = -b'
  · rw [hneg, Ideal.span_singleton_neg] at hab'
    have hfixed : C I = (I : Ideal R) := by
      change J = (I : Ideal R)
      symm
      exact (Ideal.span_singleton_mul_right_inj (I := (I : Ideal R)) (J := J) hb').mp hab'
    exact (ClassGroup.mk0_eq_one_iff I.property).mpr (fixed_ideal_principal hp hm I hI0 hfixed)
  · let t := (b' + a) * σ b'
    have ht0 : t ≠ 0 := mul_ne_zero (by
      intro h
      exact hneg (by linear_combination h)) (by simpa using hb')
    have hrel : b' * t = σ t * a := by
      simp only [t, map_mul, map_add, σ, conjugationInt_conjugationInt]
      linear_combination b' * (show a * conjugationInt (p : ℤ) a =
        b' * conjugationInt (p : ℤ) b' from hprodEq).symm
    let L : Ideal R := Ideal.span {t} * I
    have hL0 : L ≠ 0 := mul_ne_zero (by simpa [Ideal.span_singleton_eq_bot] using ht0) hI0
    have hL : C L = L := by
      apply (Ideal.span_singleton_mul_right_inj (I := C L) (J := L) hb').mp
      symm
      calc
        Ideal.span {b'} * L = Ideal.span {b' * t} * I := by
          change Ideal.span {b'} * (Ideal.span {t} * (I : Ideal R)) = _
          rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton]
        _ = Ideal.span {σ t} * (Ideal.span {a} * I) := by
          rw [hrel, ← Ideal.span_singleton_mul_span_singleton, mul_assoc]
        _ = Ideal.span {b'} * C L := by
          rw [hab']
          change Ideal.span {σ t} * (Ideal.span {b'} * J) =
            Ideal.span {b'} * C (Ideal.span {t} * (I : Ideal R))
          rw [map_mul C (Ideal.span {t}) (I : Ideal R),
            show C (Ideal.span {t}) = Ideal.span {σ t} from conjugateIdeal_span t]
          exact mul_left_comm _ _ _
    let L₀ : (Ideal R)⁰ := ⟨L, mem_nonZeroDivisors_iff_ne_zero.mpr hL0⟩
    have hL₀ : ClassGroup.mk0 L₀ = 1 :=
      (ClassGroup.mk0_eq_one_iff L₀.property).mpr (fixed_ideal_principal hp hm L hL0 hL)
    refine (ClassGroup.mk0_eq_mk0_iff.mpr ⟨t, 1, ht0, one_ne_zero, ?_⟩).trans hL₀
    change L = Ideal.span {(1 : R)} * L
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top]

private lemma real_class_odd {p : ℕ} [Fact (¬ IsSquare (p : ℤ))] (hp : p.Prime)
    (hm : p % 4 = 1) : ¬ 2 ∣ Nat.card (ClassGroup (Integers (p : ℤ))) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := ClassGroup (Integers (p : ℤ))) 2 h
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hc' : (ClassGroup.mk0 I) ^ 2 = 1 := hc ▸ pow_orderOf_eq_one _
  have he := fixed_class_principal hp hm I hc'
  simp [he] at hc

end RealClassGroup


end OMA.S_mo_307480

open OMA.S_mo_307480 in
theorem OMA.solution : type_of% @OMA.S_mo_307480.main := by
  intro p hp hm
  have : Fact (¬ IsSquare (p : ℤ)) :=
    ⟨(Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isSquare⟩
  have : Fact (¬ IsSquare (-(p : ℤ))) :=
    ⟨(Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isSquare⟩
  have hreal := real_class_odd hp hm
  have himag := imaginary_class_even hp hm
  change Nat.card (ClassGroup (Integers (p : ℤ))) % 2 =
    (Nat.card (ClassGroup (Integers (-(p : ℤ)))) + 1) % 2
  omega
