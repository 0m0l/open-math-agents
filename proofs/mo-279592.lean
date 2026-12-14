import OMAStatements.S_mo_279592
import Mathlib

namespace OMA.RadixEuclidean

open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R]

/-- For coprime a and b, correcting a by a multiple of b can make it a unit. -/
theorem unitLift {ι : Type*} [Fintype ι] (p : ι → R)
    (hp : ∀ i, Prime (p i)) (hne : ∀ i j, i ≠ j → ¬ p i ∣ p j)
    (hunit : ∀ r : R, (∀ i, ¬ p i ∣ r) → IsUnit r)
    (a b : R) (hab : IsCoprime a b) : ∃ c : R, IsUnit (a + b * c) := by
  classical
  let t : Finset ι := Finset.univ.filter (fun i => ¬ p i ∣ a)
  let c := ∏ i ∈ t, p i
  refine ⟨c, hunit _ ?_⟩
  intro i hsum
  by_cases ha : p i ∣ a
  · have hc : ¬ p i ∣ c := by
      intro h
      obtain ⟨j, hj, hdiv⟩ := ((hp i).dvd_finsetProd_iff p).mp h
      have hja := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := by
        rintro rfl
        exact hja ha
      exact hne i j hij hdiv
    have hproduct : p i ∣ b*c := by
      simpa only [add_sub_cancel_left] using dvd_sub hsum ha
    have hb : p i ∣ b := ((hp i).dvd_mul.mp hproduct).resolve_right hc
    obtain ⟨x,y,hxy⟩ := hab
    have hone : p i ∣ (1 : R) := hxy ▸ dvd_add
      (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
    exact (hp i).not_isUnit (isUnit_of_dvd_one hone)
  · have iht : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hc : p i ∣ c := Finset.dvd_prod_of_mem p iht
    have hproduct : p i ∣ b*c := dvd_mul_of_dvd_right hc b
    have h'a : p i ∣ a := by
      simpa only [add_sub_cancel_right] using dvd_sub hsum hproduct
    exact ha h'a

variable [UniqueFactorizationMonoid R]

/-- Units have degree one. The zero element has degree zero. -/
noncomputable def degree (a : R) : ℕ := by
  classical
  exact if a = 0 then 0 else (factors a).card + 1

@[simp] theorem degree_zero : degree (0 : R) = 0 := by simp [degree]

theorem lowDegree {a : R} (ha : degree a < 2) : a = 0 ∨ IsUnit a := by
  classical
  by_cases hz : a = 0
  · exact Or.inl hz
  right
  apply (factors_eq_zero hz).mp
  apply Multiset.card_eq_zero.mp
  simp only [degree, if_neg hz] at ha
  omega

theorem degreePositive {a : R} (ha : a ≠ 0) : 0 < degree a := by
  simp [degree, ha]

variable [IsDomain R]

theorem degreePrime {a : R} (ha : Prime a) : degree a = 2 := by
  simp [degree, ha.ne_zero, card_factors_of_irreducible ha.irreducible]

theorem degreeMul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    degree (a * b) = degree a + (factors b).card := by
  have hh := Multiset.card_eq_card_of_rel (factors_mul ha hb)
  simp only [Multiset.card_add] at hh
  simp only [degree, if_neg ha, if_neg (mul_ne_zero ha hb), hh]
  omega

variable [IsBezout R]

private theorem quotientExists
    (lift : ∀ a b : R, IsCoprime a b → ∃ c, IsUnit (a + b*c))
    (a b : R) (hb : b ≠ 0) : ∃ q, degree (a - b*q) < degree b := by
  classical
  by_cases hdvd : b ∣ a
  · obtain ⟨q,hq⟩ := hdvd
    refine ⟨q, ?_⟩
    rw [hq, sub_self, degree_zero]
    exact degreePositive hb
  let g := IsBezout.gcd a b
  obtain ⟨a', ha'⟩ : g ∣ a := IsBezout.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ : g ∣ b := IsBezout.gcd_dvd_right a b
  have hprod : g*b' ≠ 0 := hb' ▸ hb
  have hg : g ≠ 0 := left_ne_zero_of_mul hprod
  have hbn : b' ≠ 0 := right_ne_zero_of_mul hprod
  have hcop : IsCoprime a' b' := by
    obtain ⟨x,y,hxy⟩ := IsBezout.gcd_eq_sum a b
    refine ⟨x,y, mul_left_cancel₀ hg ?_⟩
    rw [mul_one, mul_add]
    calc
      g * (x * a') + g * (y * b') = x * a + y * b := by
        rw [ha',hb']
        ring
      _ = g := hxy
  obtain ⟨c,hc⟩ := lift a' b' hcop
  have hnu : ¬ IsUnit b' := by
    rintro ⟨u, hu⟩
    apply hdvd
    refine ⟨(↑u⁻¹ : R) * a', ?_⟩
    rw [ha',hb', ← hu]
    simp [mul_assoc]
  have hcount : 0 < (factors b').card := by
    have hne : factors b' ≠ 0 := fun hz => hnu ((factors_eq_zero hbn).mp hz)
    exact Nat.pos_of_ne_zero (fun h => hne (Multiset.card_eq_zero.mp h))
  refine ⟨-c, ?_⟩
  have hr : a - b * (-c) = g * (a' + b' * c) := by
    rw [ha',hb']
    ring
  rw [hr, degreeMul hg hc.ne_zero, factors_of_isUnit hc, Multiset.card_zero, add_zero]
  conv_rhs => rw [hb', degreeMul hg hbn]
  omega

private noncomputable def quotient
    (lift : ∀ a b : R, IsCoprime a b → ∃ c, IsUnit (a + b*c))
    (a b : R) : R := by
  classical
  exact if h : b = 0 then 0 else (quotientExists lift a b h).choose

/-- A Bézout UFD with this unit-lifting property admits the prime-count Euclidean function. -/
noncomputable abbrev structureOn
    (lift : ∀ a b : R, IsCoprime a b → ∃ c, IsUnit (a + b*c)) : EuclideanDomain R where
  toCommRing := inferInstance
  toNontrivial := inferInstance
  quotient := quotient lift
  quotient_zero := by
    intro a
    simp [quotient]
  remainder := fun a b => a - b * quotient lift a b
  quotient_mul_add_remainder_eq := by intro a b; ring
  r := fun x y => degree x < degree y
  r_wellFounded := InvImage.wf degree Nat.lt_wfRel.wf
  remainder_lt := by
    intro a b hb
    unfold quotient
    rw [dif_neg hb]
    exact (quotientExists lift a b hb).choose_spec
  mul_left_not_lt := by
    intro a b hb
    by_cases ha : a = 0
    · simp [ha]
    · rw [degreeMul ha hb]
      omega

end OMA.RadixEuclidean

open Polynomial

namespace OMA.RadixLocalization

noncomputable section

abbrev P := Polynomial (ZMod 2)

def p0 : P := X
def p1 : P := X + 1
def p2 : P := X ^ 2 + X + 1

def polyPrimes : Fin 3 → P := ![p0, p1, p2]

private theorem p2_natDegree : p2.natDegree = 2 := by
  rw [p2, add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h : (X + 1 : P).natDegree ≤ 1 := by
      simpa using (natDegree_add_le (X : P) 1)
    simpa using (lt_of_le_of_lt h (by decide : 1 < 2))

private theorem p2_eval (x : ZMod 2) : p2.eval x = 1 := by
  simp only [p2, eval_add, eval_pow, eval_X, eval_one]
  fin_cases x <;> decide

private theorem p2_irreducible : Irreducible p2 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by simp [p2_natDegree])
    (by simp [p2_natDegree])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hp2 : p2 ≠ 0 := by
    intro h
    simpa [h] using p2_natDegree
  rw [mem_roots hp2, IsRoot.def, p2_eval] at hx
  exact one_ne_zero hx

theorem polyPrimes_prime (i : Fin 3) : Prime (polyPrimes i) := by
  fin_cases i
  · exact Polynomial.prime_X
  · change Prime (X + 1 : P)
    simpa only [C_neg, C_1, sub_neg_eq_add] using
      (Polynomial.prime_X_sub_C (-(1 : ZMod 2)))
  · exact p2_irreducible.prime

def primeIdeal (i : Fin 3) : Ideal P := Ideal.span {polyPrimes i}

instance primeIdeal_isPrime (i : Fin 3) : (primeIdeal i).IsPrime :=
  (Ideal.span_singleton_prime (polyPrimes_prime i).ne_zero).mpr (polyPrimes_prime i)

def denominators : Submonoid P := ⨅ i : Fin 3, (primeIdeal i).primeCompl

abbrev R := Localization denominators

theorem mem_denominators (f : P) :
    f ∈ denominators ↔ ∀ i : Fin 3, ¬ polyPrimes i ∣ f := by
  simp [denominators, primeIdeal, Ideal.mem_span_singleton]

theorem denominators_nonZeroDivisors : denominators ≤ nonZeroDivisors P := by
  intro f hf
  exact mem_nonZeroDivisors_of_ne_zero (fun hf0 =>
    (mem_denominators f).mp hf 0 (hf0 ▸ dvd_zero _))

instance localizedDomain : IsDomain R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R denominators_nonZeroDivisors

def primes (i : Fin 3) : R := algebraMap P R (polyPrimes i)
def base : R := primes 2
def target : R := primes 0

private theorem denominators_disjoint (i : Fin 3) :
    Disjoint (denominators : Set P) (primeIdeal i) := by
  refine Set.disjoint_left.mpr (fun f hf hpi => ?_)
  exact (mem_denominators f).mp hf i (Ideal.mem_span_singleton.mp hpi)

private theorem primeIdeal_map (i : Fin 3) :
    (primeIdeal i).map (algebraMap P R) = Ideal.span {primes i} := by
  simp [primeIdeal, Ideal.map_span, primes]

theorem primesPrime (i : Fin 3) : Prime (primes i) := by
  have hn : primes i ≠ 0 := by
    rw [primes, ← map_zero (algebraMap P R)]
    exact fun H => (polyPrimes_prime i).ne_zero
      (IsLocalization.injective R denominators_nonZeroDivisors H)
  apply (Ideal.span_singleton_prime hn).mp
  rw [← primeIdeal_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint denominators R (primeIdeal i) inferInstance
    (denominators_disjoint i)

private theorem polyPrimes_degree (i : Fin 3) :
    (polyPrimes i).natDegree = if i = 2 then 2 else 1 := by
  fin_cases i
  · simp [polyPrimes, p0]
  · simpa [polyPrimes, p1] using (natDegree_X_add_C (1 : ZMod 2))
  · simpa [polyPrimes] using p2_natDegree

private theorem polyPrimes_nodvd (i j : Fin 3) (hij : i ≠ j) :
    ¬ polyPrimes i ∣ polyPrimes j := by
  intro h
  have hd := natDegree_le_of_dvd h (polyPrimes_prime j).ne_zero
  have heq := (polyPrimes_prime i).irreducible.associated_of_dvd
    (polyPrimes_prime j).irreducible h
  have hdr := natDegree_le_of_dvd heq.dvd' (polyPrimes_prime i).ne_zero
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals simp [polyPrimes_degree] at hd hdr
  · have hf := _root_.map_dvd (evalRingHom (0 : ZMod 2)) h
    simp [polyPrimes, p0, p1, coe_evalRingHom] at hf
  · have hf := _root_.map_dvd (evalRingHom (1 : ZMod 2)) h
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [polyPrimes, p0, p1, coe_evalRingHom, h11] at hf

theorem primesDistinct (i j : Fin 3) (hij : i ≠ j) : ¬ primes i ∣ primes j := by
  intro h
  have hmem : primes j ∈ (primeIdeal i).map (algebraMap P R) := by
    rwa [primeIdeal_map, Ideal.mem_span_singleton]
  have hc := IsLocalization.under_map_of_isPrime_disjoint denominators R
    (primeIdeal_isPrime i) (denominators_disjoint i)
  have hm : polyPrimes j ∈ ((primeIdeal i).map (algebraMap P R)).under P := hmem
  rw [hc] at hm
  exact polyPrimes_nodvd i j hij (Ideal.mem_span_singleton.mp hm)

theorem unitOfAvoid (r : R) (hr : ∀ i, ¬ primes i ∣ r) : IsUnit r := by
  obtain ⟨⟨f, s⟩, h⟩ := IsLocalization.surj denominators r
  have hs := IsLocalization.map_units R s
  have hf : f ∈ denominators := (mem_denominators f).mpr <| by
    intro i hdiv
    have hdiv' := _root_.map_dvd (algebraMap P R) hdiv
    change primes i ∣ algebraMap P R f at hdiv'
    rw [← h] at hdiv'
    exact hr i ((hs.dvd_mul_right).mp hdiv')
  have hu := IsLocalization.map_units R ⟨f, hf⟩
  rw [← h, IsUnit.mul_iff] at hu
  exact hu.1

private theorem eval_unit (x : ZMod 2) (s : denominators) :
    IsUnit (evalRingHom x s.1) := by
  apply isUnit_iff_ne_zero.mpr
  change s.1.eval x ≠ 0
  intro hz
  have hx : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases hx x with rfl | rfl
  · have h := dvd_iff_isRoot.mpr hz
    exact (mem_denominators _).mp s.2 0 (by simpa [polyPrimes, p0] using h)
  · have h := dvd_iff_isRoot.mpr hz
    have h11 : -(1 : ZMod 2) = 1 := by decide
    rw [sub_eq_add_neg, ← C_neg, h11, C_1] at h
    exact (mem_denominators _).mp s.2 1 h

def residue0 : R →+* ZMod 2 := IsLocalization.lift (eval_unit 0)
def residue1 : R →+* ZMod 2 := IsLocalization.lift (eval_unit 1)

theorem base_residue0 : residue0 base = 1 := by
  rw [base, primes, residue0, IsLocalization.lift_eq]
  exact p2_eval 0

theorem base_residue1 : residue1 base = 1 := by
  rw [base, primes, residue1, IsLocalization.lift_eq]
  exact p2_eval 1

theorem target_residue0 : residue0 target = 0 := by
  rw [target, primes, residue0, IsLocalization.lift_eq]
  simp [polyPrimes, p0]

theorem target_residue1 : residue1 target = 1 := by
  rw [target, primes, residue1, IsLocalization.lift_eq]
  simp [polyPrimes, p0]

theorem base_prime : Prime base := primesPrime 2
theorem target_prime : Prime target := primesPrime 0

private theorem residue_agree (r : R) (hr : r = 0 ∨ IsUnit r) :
    residue0 r = residue1 r := by
  rcases hr with rfl | hr
  · simp
  have h0 := (hr.map residue0).ne_zero
  have h1 := (hr.map residue1).ne_zero
  have aux : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact (aux _ h0).trans (aux _ h1).symm

theorem noExpansion (n : ℕ) (r : Fin (n + 1) → R)
    (hr : ∀ i, r i = 0 ∨ IsUnit (r i)) :
    target ≠ ∑ i, r i * base ^ (i : ℕ) := by
  intro hall
  have hs : residue0 (∑ i, r i * base ^ (i : ℕ)) =
      residue1 (∑ i, r i * base ^ (i : ℕ)) := by
    simp only [map_sum, map_mul, map_pow, base_residue0, base_residue1, one_pow, mul_one]
    exact Finset.sum_congr rfl (fun i _ => residue_agree _ (hr i))
  rw [← hall, target_residue0, target_residue1] at hs
  exact zero_ne_one hs

end

end OMA.RadixLocalization

open OMA.RadixEuclidean OMA.RadixLocalization

theorem OMA.solution : type_of% @OMA.S_mo_279592.main := by
  classical
  let : IsPrincipalIdealRing R := ⟨fun J => by
    let I : Ideal P := J.under P
    have hJ : I.map (algebraMap P R) = J :=
      IsLocalization.map_under denominators R J
    rw [← hJ, ← Ideal.span_singleton_generator I, Ideal.map_span, Set.image_singleton]
    infer_instance⟩
  let E : EuclideanDomain R := structureOn (unitLift primes primesPrime primesDistinct unitOfAvoid)
  refine ⟨R, E, degree, fun _ _ => Iff.rfl,
    target, base, target_prime.ne_zero, target_prime.not_isUnit,
    base_prime.ne_zero, base_prime.not_isUnit, ?_⟩
  rintro ⟨n,r,hr,heq⟩
  apply noExpansion n r _ heq
  intro i
  apply lowDegree
  simpa only [degreePrime base_prime] using hr i

