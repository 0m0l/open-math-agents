import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1

-- Step KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H2.R1.H1: hypothesis H1 of reduction KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H2.R1
-- Credit: @pankajarm

namespace OMA.KarpenkoSeed

open scoped BigOperators

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ
private abbrev RatF (n : ℕ) := FractionRing (Poly n)

private noncomputable def gen (n : ℕ) (i : Fin n) : RatF n :=
  algebraMap (Poly n) (RatF n) (MvPolynomial.X i)

private lemma countable_ratF (n : ℕ) : Countable (RatF n) := by
  have : Countable (Poly n) := by
    let g : Poly n → ((Fin n →₀ ℕ) →₀ ℚ) := fun p =>
      Finsupp.onFinset p.support (fun m => MvPolynomial.coeff m p)
        (fun _ hm => MvPolynomial.mem_support_iff.mpr hm)
    have hg : Function.Injective g := fun p q h => by
      apply MvPolynomial.ext; intro m
      simpa [g] using DFunLike.congr_fun h m
    exact hg.countable
  let f : Poly n × nonZeroDivisors (Poly n) → RatF n :=
    fun p => Localization.mk p.1 p.2
  have hf : Function.Surjective f := fun x => by
    rcases IsLocalization.surj (nonZeroDivisors (Poly n)) x with ⟨⟨a, b⟩, h⟩
    refine ⟨⟨a, b⟩, ?_⟩
    dsimp [f]
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    simpa [mul_comm] using h.symm
  exact hf.countable

private def bxor {n : ℕ} (s t : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (s i) (t i)

private lemma bxor_comm {n : ℕ} (s t : Fin n → Bool) : bxor s t = bxor t s := by
  funext i; exact Bool.xor_comm (s i) (t i)

private lemma bxor_assoc {n : ℕ} (s t w : Fin n → Bool) :
    bxor (bxor s t) w = bxor s (bxor t w) := by
  funext i; exact Bool.xor_assoc (s i) (t i) (w i)

private lemma bxor_self {n : ℕ} (s : Fin n → Bool) : bxor s s = fun _ => false := by
  funext i; exact Bool.xor_self (s i)

private lemma bxor_false_left {n : ℕ} (s : Fin n → Bool) : bxor (fun _ => false) s = s := by
  funext i; exact Bool.false_xor (s i)

private lemma bxor_false_right {n : ℕ} (s : Fin n → Bool) : bxor s (fun _ => false) = s := by
  funext i; exact Bool.xor_false (s i)

private lemma bxor_left_cancel {n : ℕ} (s t : Fin n → Bool) : bxor s (bxor s t) = t := by
  rw [← bxor_assoc, bxor_self, bxor_false_left]

private lemma bxor_right_cancel {n : ℕ} (s t : Fin n → Bool) : bxor (bxor s t) t = s := by
  rw [bxor_assoc, bxor_self, bxor_false_right]

private def eVec {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

private def signExp {n : ℕ} (s t : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j < i ∧ s i = true ∧ t j = true then 1 else 0

private def cSign {n : ℕ} (R : Type) [Ring R] (s t : Fin n → Bool) : R :=
  (-1 : R) ^ signExp s t

private def cWt {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (s t : Fin n → Bool) : R :=
  ∏ i : Fin n, if s i && t i then a i else 1

private def cFac {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (s t : Fin n → Bool) : R :=
  cSign R s t * cWt a s t

private lemma neg_one_pow_eq_of_mod_two {R : Type} [Ring R] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

private lemma signExp_cocycle {n : ℕ} (s t w : Fin n → Bool) :
    (signExp s t + signExp (bxor s t) w) % 2 =
    (signExp t w + signExp s (bxor t w)) % 2 := by
  have hterm : ∀ i j : Fin n,
      ((if j < i ∧ s i = true ∧ t j = true then 1 else 0) +
       (if j < i ∧ bxor s t i = true ∧ w j = true then 1 else 0)) % 2 =
      ((if j < i ∧ t i = true ∧ w j = true then 1 else 0) +
       (if j < i ∧ s i = true ∧ bxor t w j = true then 1 else 0)) % 2 := by
    intro i j
    by_cases hij : j < i
    · simp only [hij, true_and, bxor]
      cases s i <;> cases t i <;> cases t j <;> cases w j <;> decide
    · simp [hij]
  have hsum : ∀ (S : Finset (Fin n)) (f g : Fin n → ℕ),
      (∀ x ∈ S, f x % 2 = g x % 2) → (∑ x ∈ S, f x) % 2 = (∑ x ∈ S, g x) % 2 := by
    intro S f g hfg
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, Nat.add_mod (g a)]
      rw [hfg a (Finset.mem_cons_self a s), ih (fun x hx => hfg x (Finset.mem_cons_of_mem hx))]
  dsimp [signExp]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply hsum; intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply hsum; intro j _
  exact hterm i j

private lemma cSign_cocycle {n : ℕ} (R : Type) [Ring R] (s t w : Fin n → Bool) :
    cSign R s t * cSign R (bxor s t) w = cSign R t w * cSign R s (bxor t w) := by
  dsimp [cSign]
  rw [← pow_add, ← pow_add]
  exact neg_one_pow_eq_of_mod_two (signExp_cocycle s t w)

private lemma cWt_factor {R : Type} [CommRing R] (r : R) (x y z : Bool) :
    (if x && y then r else 1) * (if xor x y && z then r else 1) =
    (if y && z then r else 1) * (if x && xor y z then r else 1) := by
  cases x <;> cases y <;> cases z <;> simp

private lemma cWt_cocycle {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (s t w : Fin n → Bool) :
    cWt a s t * cWt a (bxor s t) w = cWt a t w * cWt a s (bxor t w) := by
  dsimp [cWt]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact cWt_factor (a i) (s i) (t i) (w i)

private lemma cFac_cocycle {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (s t w : Fin n → Bool) :
    cFac a s t * cFac a (bxor s t) w = cFac a t w * cFac a s (bxor t w) := by
  dsimp [cFac]
  calc
    cSign R s t * cWt a s t * (cSign R (bxor s t) w * cWt a (bxor s t) w)
      = (cSign R s t * cSign R (bxor s t) w) * (cWt a s t * cWt a (bxor s t) w) := by ring
    _ = (cSign R t w * cSign R s (bxor t w)) * (cWt a t w * cWt a s (bxor t w)) := by
      rw [cSign_cocycle, cWt_cocycle]
    _ = cSign R t w * cWt a t w * (cSign R s (bxor t w) * cWt a s (bxor t w)) := by ring

private lemma signExp_false_left {n : ℕ} (t : Fin n → Bool) : signExp (fun _ => false) t = 0 := by
  simp [signExp]

private lemma signExp_false_right {n : ℕ} (s : Fin n → Bool) : signExp s (fun _ => false) = 0 := by
  simp [signExp]

private lemma cFac_false_left {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (t : Fin n → Bool) :
    cFac a (fun _ => false) t = 1 := by
  simp [cFac, cSign, cWt, signExp_false_left]

private lemma cFac_false_right {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (s : Fin n → Bool) :
    cFac a s (fun _ => false) = 1 := by
  simp [cFac, cSign, cWt, signExp_false_right]

private structure ClModel (n : ℕ) (R : Type) [CommRing R] (a : Fin n → R) where
  coeff : (Fin n → Bool) → R

private lemma ClModel.ext' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R}
    {x y : ClModel n R a} (h : ∀ u, x.coeff u = y.coeff u) : x = y := by
  cases x; cases y; congr; funext u; exact h u

private def ClModel.zero' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R} : ClModel n R a :=
  ⟨fun _ => 0⟩

private def ClModel.one' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R} : ClModel n R a :=
  ⟨fun u => if u = fun _ => false then 1 else 0⟩

private def ClModel.add' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R}
    (x y : ClModel n R a) : ClModel n R a :=
  ⟨fun u => x.coeff u + y.coeff u⟩

private def ClModel.neg' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R}
    (x : ClModel n R a) : ClModel n R a :=
  ⟨fun u => -x.coeff u⟩

private def ClModel.smul' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R}
    (r : R) (x : ClModel n R a) : ClModel n R a :=
  ⟨fun u => r * x.coeff u⟩

private def ClModel.mul' {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R}
    (x y : ClModel n R a) : ClModel n R a :=
  ⟨fun u => ∑ s : Fin n → Bool, cFac a s (bxor s u) * x.coeff s * y.coeff (bxor s u)⟩

private instance instRingClModel {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R} :
    Ring (ClModel n R a) where
  zero := ClModel.zero'
  one := ClModel.one'
  add := ClModel.add'
  neg := ClModel.neg'
  mul := ClModel.mul'
  add_assoc x y z := ClModel.ext' fun u => add_assoc _ _ _
  zero_add x := ClModel.ext' fun u => zero_add _
  add_zero x := ClModel.ext' fun u => add_zero _
  nsmul k x := ⟨fun u => k • x.coeff u⟩
  nsmul_zero x := ClModel.ext' fun u => zero_nsmul _
  nsmul_succ k x := ClModel.ext' fun u => succ_nsmul _ _
  zsmul k x := ⟨fun u => k • x.coeff u⟩
  zsmul_zero' x := ClModel.ext' fun u => zero_zsmul _
  zsmul_succ' k x := ClModel.ext' fun u => by
    change (↑(k + 1) : ℤ) • x.coeff u = (k : ℤ) • x.coeff u + x.coeff u
    rw [Int.natCast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k x := ClModel.ext' fun u => by
    change (Int.negSucc k) • x.coeff u = -((↑(k + 1) : ℤ) • x.coeff u)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := ClModel.ext' fun u => neg_add_cancel _
  add_comm x y := ClModel.ext' fun u => add_comm _ _
  left_distrib x y z := ClModel.ext' fun u => by
    change ∑ s, cFac a s (bxor s u) * x.coeff s * (y.coeff (bxor s u) + z.coeff (bxor s u)) =
      (∑ s, cFac a s (bxor s u) * x.coeff s * y.coeff (bxor s u)) +
      (∑ s, cFac a s (bxor s u) * x.coeff s * z.coeff (bxor s u))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  right_distrib x y z := ClModel.ext' fun u => by
    change ∑ s, cFac a s (bxor s u) * (x.coeff s + y.coeff s) * z.coeff (bxor s u) =
      (∑ s, cFac a s (bxor s u) * x.coeff s * z.coeff (bxor s u)) +
      (∑ s, cFac a s (bxor s u) * y.coeff s * z.coeff (bxor s u))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  zero_mul x := ClModel.ext' fun u => by
    change ∑ s, cFac a s (bxor s u) * 0 * x.coeff (bxor s u) = 0
    simp
  mul_zero x := ClModel.ext' fun u => by
    change ∑ s, cFac a s (bxor s u) * x.coeff s * 0 = 0
    simp
  one_mul x := ClModel.ext' fun u => by
    change ∑ s, cFac a s (bxor s u) * (if s = fun _ => false then 1 else 0) * x.coeff (bxor s u) = x.coeff u
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [cFac_false_left, bxor_false_left]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one x := ClModel.ext' fun u => by
    change ∑ s, cFac a s (bxor s u) * x.coeff s * (if bxor s u = fun _ => false then 1 else 0) = x.coeff u
    rw [Finset.sum_eq_single u]
    · simp [bxor_self, cFac_false_right]
    · intro s _ hs
      have hne : bxor s u ≠ fun _ => false := by
        intro h
        apply hs
        have := congrArg (fun v => bxor v u) h
        simpa [bxor_right_cancel, bxor_false_left] using this
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_assoc x y z := ClModel.ext' fun u => by
    change ∑ r, cFac a r (bxor r u) *
        (∑ s, cFac a s (bxor s r) * x.coeff s * y.coeff (bxor s r)) * z.coeff (bxor r u) =
      ∑ s, cFac a s (bxor s u) * x.coeff s *
        (∑ t, cFac a t (bxor t (bxor s u)) * y.coeff t * z.coeff (bxor t (bxor s u)))
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    refine Fintype.sum_equiv ⟨bxor s, bxor s, bxor_left_cancel s, bxor_left_cancel s⟩ _ _ ?_
    intro r
    dsimp
    have h1 : bxor (bxor s r) (bxor s u) = bxor r u := by
      rw [bxor_comm s r, bxor_assoc, bxor_left_cancel]
    have h2 : bxor r u = bxor (bxor s r) (bxor s u) := h1.symm
    have hcoc := cFac_cocycle a s (bxor s r) (bxor r u)
    rw [bxor_left_cancel] at hcoc
    have h3 : bxor (bxor s r) (bxor r u) = bxor s u := by
      rw [bxor_assoc, bxor_left_cancel]
    rw [h3] at hcoc
    rw [h1]
    calc
      cFac a r (bxor r u) * (cFac a s (bxor s r) * x.coeff s * y.coeff (bxor s r)) * z.coeff (bxor r u)
        = (cFac a s (bxor s r) * cFac a r (bxor r u)) * x.coeff s * y.coeff (bxor s r) * z.coeff (bxor r u) := by ring
      _ = (cFac a (bxor s r) (bxor r u) * cFac a s (bxor s u)) * x.coeff s * y.coeff (bxor s r) * z.coeff (bxor r u) := by rw [hcoc]
      _ = cFac a s (bxor s u) * x.coeff s * (cFac a (bxor s r) (bxor r u) * y.coeff (bxor s r) * z.coeff (bxor r u)) := by ring

private def clAlgMap {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) :
    R →+* ClModel n R a where
  toFun r := ⟨fun u => if u = fun _ => false then r else 0⟩
  map_one' := rfl
  map_zero' := ClModel.ext' fun u => by
    change (if u = fun _ => false then (0 : R) else 0) = 0
    simp
  map_add' r₁ r₂ := ClModel.ext' fun u => by
    change (if u = fun _ => false then r₁ + r₂ else 0) =
      (if u = fun _ => false then r₁ else 0) + (if u = fun _ => false then r₂ else 0)
    split_ifs <;> simp
  map_mul' r₁ r₂ := ClModel.ext' fun u => by
    change (if u = fun _ => false then r₁ * r₂ else 0) =
      ∑ s, cFac a s (bxor s u) * (if s = fun _ => false then r₁ else 0) *
        (if bxor s u = fun _ => false then r₂ else 0)
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [cFac_false_left, bxor_false_left]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h

private instance instAlgebraClModel {n : ℕ} {R : Type} [CommRing R] {a : Fin n → R} :
    Algebra R (ClModel n R a) where
  algebraMap := clAlgMap a
  smul := ClModel.smul'
  commutes' r x := ClModel.ext' fun u => by
    change (∑ s, cFac a s (bxor s u) * (if s = fun _ => false then r else 0) * x.coeff (bxor s u)) =
      (∑ s, cFac a s (bxor s u) * x.coeff s * (if bxor s u = fun _ => false then r else 0))
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [Finset.sum_eq_single u]
      · simp [cFac_false_left, cFac_false_right, bxor_false_left, bxor_self, mul_comm]
      · intro s _ hs
        have hne : bxor s u ≠ fun _ => false := by
          intro h; apply hs
          have := congrArg (fun v => bxor v u) h
          simpa [bxor_right_cancel, bxor_false_left] using this
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  smul_def' r x := ClModel.ext' fun u => by
    change r * x.coeff u =
      ∑ s, cFac a s (bxor s u) * (if s = fun _ => false then r else 0) * x.coeff (bxor s u)
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [cFac_false_left, bxor_false_left]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h

private def clBasis {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (s : Fin n → Bool) :
    ClModel n R a :=
  ⟨fun u => if u = s then 1 else 0⟩

private lemma clBasis_mul {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (s t : Fin n → Bool) :
    clBasis a s * clBasis a t = cFac a s t • clBasis a (bxor s t) := by
  apply ClModel.ext'
  intro u
  change (∑ r, cFac a r (bxor r u) * (if r = s then 1 else 0) * (if bxor r u = t then 1 else 0)) =
    cFac a s t * (if u = bxor s t then 1 else 0)
  rw [Finset.sum_eq_single s]
  · by_cases hu : u = bxor s t
    · subst hu; simp [bxor_left_cancel]
    · have hne : bxor s u ≠ t := by
        intro h; apply hu
        have := congrArg (bxor s) h
        simpa [bxor_left_cancel] using this
      simp [hu, hne]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma signExp_eVec_self {n : ℕ} (i : Fin n) : signExp (eVec i) (eVec i) = 0 := by
  dsimp [signExp]
  apply Finset.sum_eq_zero; intro x _
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have hx : x = i := by simpa [eVec] using h2
  have hy : y = i := by simpa [eVec] using h3
  subst hx; subst hy; exact absurd h1 (lt_irrefl _)

private lemma signExp_eVec_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    signExp (eVec i) (eVec j) = 0 := by
  dsimp [signExp]
  apply Finset.sum_eq_zero; intro x _
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have hx : x = i := by simpa [eVec] using h2
  have hy : y = j := by simpa [eVec] using h3
  subst hx; subst hy; exact absurd (lt_trans hij h1) (lt_irrefl _)

private lemma signExp_eVec_gt {n : ℕ} {i j : Fin n} (hij : j < i) :
    signExp (eVec i) (eVec j) = 1 := by
  dsimp [signExp, eVec]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hij]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    apply Finset.sum_eq_zero; intro y _
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cWt_eVec_self {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (i : Fin n) :
    cWt a (eVec i) (eVec i) = a i := by
  dsimp [cWt, eVec]
  rw [Finset.prod_eq_single i]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cWt_eVec_ne {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) {i j : Fin n}
    (hij : i ≠ j) : cWt a (eVec i) (eVec j) = 1 := by
  dsimp [cWt, eVec]
  apply Finset.prod_eq_one; intro x _
  by_cases hx : x = i
  · subst hx; simp [hij]
  · simp [hx]

private lemma clBasis_eVec_sq {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (i : Fin n) :
    clBasis a (eVec i) * clBasis a (eVec i) = algebraMap R (ClModel n R a) (a i) := by
  rw [clBasis_mul, bxor_self]
  dsimp [cFac, cSign]
  rw [signExp_eVec_self, pow_zero, one_mul, cWt_eVec_self]
  apply ClModel.ext'
  intro u
  change a i * (if u = fun _ => false then 1 else 0) =
    if u = fun _ => false then a i else 0
  split_ifs <;> simp

private lemma clBasis_eVec_anticomm {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    {i j : Fin n} (hij : i ≠ j) :
    clBasis a (eVec i) * clBasis a (eVec j) + clBasis a (eVec j) * clBasis a (eVec i) = 0 := by
  rw [clBasis_mul, clBasis_mul, bxor_comm (eVec j) (eVec i), ← add_smul]
  have hfac : cFac a (eVec i) (eVec j) + cFac a (eVec j) (eVec i) = 0 := by
    dsimp [cFac, cSign]
    rw [cWt_eVec_ne a hij, cWt_eVec_ne a hij.symm]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [signExp_eVec_lt hlt, signExp_eVec_gt hlt]; ring
    · rw [signExp_eVec_gt hgt, signExp_eVec_lt hgt]; ring
  rw [hfac, zero_smul]

private def clLinMap {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) :
    (Fin n → R) →ₗ[R] ClModel n R a where
  toFun v := ∑ i : Fin n, v i • clBasis a (eVec i)
  map_add' v w := by
    simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rfl

private lemma clLinMap_sq {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (v : Fin n → R) :
    clLinMap a v * clLinMap a v =
      algebraMap R (ClModel n R a) (QuadraticMap.weightedSumSquares R a v) := by
  dsimp [clLinMap]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, (v i * v j) • (clBasis a (eVec i) * clBasis a (eVec j))) =
      (∑ i : Fin n, (v i * v i) • (clBasis a (eVec i) * clBasis a (eVec i))) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        (v p.1 * v p.2) • (clBasis a (eVec p.1) * clBasis a (eVec p.2) +
          clBasis a (eVec p.2) * clBasis a (eVec p.1))) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    conv_lhs => rw [hpart]
    have hd1 : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h2 h1
    have hd2 : Disjoint
        ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) ∪
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h2 h1,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr (le_of_lt h1) h2⟩
    rw [Finset.sum_union hd2, Finset.sum_union hd1, add_assoc]
    congr 1
    · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        dsimp at heq
        exact Prod.ext heq (h₁.symm.trans (heq.trans h₂))
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
      · intro ⟨i, j⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        subst h; rfl
    · have hswap :
          (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
            (v p.1 * v p.2) • (clBasis a (eVec p.1) * clBasis a (eVec p.2))) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (v p.1 * v p.2) • (clBasis a (eVec p.2) * clBasis a (eVec p.1)) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ h; simpa using h
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          ext <;> simp [h]
        · intro ⟨i, j⟩ h
          exact ⟨(j, i), by simpa using h, rfl⟩
        · intro ⟨i, j⟩ _; simp [mul_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => (smul_add _ _ _).symm
  rw [hsplit]
  have hzero :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        (v p.1 * v p.2) • (clBasis a (eVec p.1) * clBasis a (eVec p.2) +
          clBasis a (eVec p.2) * clBasis a (eVec p.1))) = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [clBasis_eVec_anticomm a (ne_of_lt hp), smul_zero]
  rw [hzero, add_zero]
  simp_rw [clBasis_eVec_sq]
  rw [QuadraticMap.weightedSumSquares_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, smul_eq_mul]
  congr 1; ring

private noncomputable def clPhi {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares R a) →ₐ[R] ClModel n R a :=
  CliffordAlgebra.lift (QuadraticMap.weightedSumSquares R a) ⟨clLinMap a, clLinMap_sq a⟩

private lemma clPhi_ι_single {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (i : Fin n) :
    clPhi a (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1)) =
      clBasis a (eVec i) := by
  rw [clPhi, CliffordAlgebra.lift_ι_apply]
  dsimp [clLinMap]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def ordProdList {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (L : List (Fin n)) (s : Fin n → Bool) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares R a) :=
  L.foldl (fun acc i =>
    if s i then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1)
    else acc) 1

private noncomputable def ordProd {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (s : Fin n → Bool) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares R a) :=
  ordProdList a (List.finRange n) s

private lemma clPhi_ordProd_aux {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (L : List (Fin n)) (hL : L.Pairwise (· < ·)) (s : Fin n → Bool)
    (acc : CliffordAlgebra (QuadraticMap.weightedSumSquares R a))
    (accS : Fin n → Bool) (hphi : clPhi a acc = clBasis a accS)
    (hacc : ∀ j, accS j = true → ∀ i ∈ L, j < i) :
    clPhi a (L.foldl (fun acc i =>
      if s i then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1)
      else acc) acc) =
      clBasis a (fun j => if j ∈ L then s j else accS j) := by
  induction L generalizing acc accS with
  | nil =>
    simpa using hphi
  | cons i rest ih =>
    rw [List.pairwise_cons] at hL
    rcases hL with ⟨hi_lt, hrest⟩
    dsimp [List.foldl]
    have hacc_rest : ∀ j, accS j = true → ∀ k ∈ rest, j < k :=
      fun j hj k hk => hacc j hj k (List.mem_cons_of_mem i hk)
    by_cases hsi : s i = true
    · simp only [hsi, ite_true]
      let accS' : Fin n → Bool := bxor accS (eVec i)
      have hphi' : clPhi a (acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1)) =
          clBasis a accS' := by
        rw [map_mul, hphi, clPhi_ι_single, clBasis_mul]
        have hsign : signExp accS (eVec i) = 0 := by
          dsimp [signExp]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          rw [if_neg]
          rintro ⟨h1, h2, h3⟩
          have hy : y = i := by simpa [eVec] using h3
          subst hy
          have hxlt : x < y := hacc x h2 y (List.mem_cons_self ..)
          exact absurd (lt_trans hxlt h1) (lt_irrefl _)
        have hwt : cWt a accS (eVec i) = 1 := by
          dsimp [cWt, eVec]
          apply Finset.prod_eq_one; intro x _
          by_cases hx : x = i
          · subst hx
            have hfalse : accS x = false := by
              by_contra hne
              have ht : accS x = true := by cases h : accS x <;> simp_all
              exact lt_irrefl x (hacc x ht x (List.mem_cons_self ..))
            simp [hfalse]
          · simp [hx]
        simp [cFac, cSign, hsign, hwt, accS']
      have hacc' : ∀ j, accS' j = true → ∀ k ∈ rest, j < k := by
        intro j hj k hk
        by_cases hji : j = i
        · subst hji; exact hi_lt k hk
        · have hj0 : accS j = true := by
            dsimp [accS', bxor, eVec] at hj
            simpa [hji] using hj
          exact hacc_rest j hj0 k hk
      rw [ih hrest _ accS' hphi' hacc']
      congr 1; funext j
      by_cases hjr : j ∈ rest
      · simp [hjr]
      · by_cases hji : j = i
        · subst hji
          have hfalse : accS j = false := by
            by_contra hne
            have ht : accS j = true := by cases h : accS j <;> simp_all
            exact lt_irrefl j (hacc j ht j (List.mem_cons_self ..))
          simp [hjr, hsi, accS', bxor, eVec, hfalse]
        · simp [hjr, hji, accS', bxor, eVec]
    · have hsf : s i = false := by cases h : s i <;> simp_all
      simp only [hsf, Bool.false_eq_true, ite_false]
      rw [ih hrest acc accS hphi hacc_rest]
      congr 1; funext j
      by_cases hjr : j ∈ rest
      · simp [hjr]
      · by_cases hji : j = i
        · subst hji
          have hfalse : accS j = false := by
            by_contra hne
            have ht : accS j = true := by cases h : accS j <;> simp_all
            exact lt_irrefl j (hacc j ht j (List.mem_cons_self ..))
          simp [hjr, hsf, hfalse]
        · simp [hjr, hji]

private lemma clPhi_ordProd {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (s : Fin n → Bool) :
    clPhi a (ordProd a s) = clBasis a s := by
  have hL : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
  have h1 : clPhi a (1 : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)) =
      clBasis a (fun _ => false) := by
    rw [map_one]; rfl
  have h := clPhi_ordProd_aux a (List.finRange n) hL s 1 (fun _ => false) h1 (by simp)
  simpa [ordProd, ordProdList] using h

private lemma ι_single_sq {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) (i : Fin n) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1) *
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1) =
      algebraMap R _ (a i) := by
  rw [CliffordAlgebra.ι_sq_scalar, QuadraticMap.weightedSumSquares_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma ι_single_anticomm {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    {i j : Fin n} (hij : i ≠ j) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1) *
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single j 1) =
    -(CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single j 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := QuadraticMap.weightedSumSquares R a)
    (Pi.single i 1) (Pi.single j 1)
  have hpol : QuadraticMap.polar (QuadraticMap.weightedSumSquares R a)
      (Pi.single i 1) (Pi.single j 1) = 0 := by
    let ui : Fin n → R := Pi.single i 1
    let uj : Fin n → R := Pi.single j 1
    change QuadraticMap.polar (QuadraticMap.weightedSumSquares R a) ui uj = 0
    rw [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply,
      QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply]
    have hsum : ∀ x : Fin n,
        a x • ((ui + uj) x * (ui + uj) x) =
        a x • (ui x * ui x) + a x • (uj x * uj x) := by
      intro x
      dsimp [ui, uj]
      by_cases hxi : x = i
      · subst hxi; simp [Pi.single_eq_of_ne hij]
      · by_cases hxj : x = j
        · subst hxj; simp [Pi.single_eq_of_ne hxi]
        · simp [Pi.single_eq_of_ne hxi, Pi.single_eq_of_ne hxj]
    simp_rw [hsum, Finset.sum_add_distrib]
    ring
  rw [hpol, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ordProdList_mul_ι {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (L : List (Fin n)) (hL : L.Nodup) (s : Fin n → Bool) (i : Fin n) (hi : i ∈ L) :
    ∃ r : R, ordProdList a L s *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1) =
      r • ordProdList a L (bxor s (eVec i)) := by
  -- Use foldl_append decomposition L = L1 ++ [i] ++ L2
  have hfold_append : ∀ (A B : List (Fin n)) (f : Fin n → Bool) (x : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)),
      (A ++ B).foldl (fun acc k => if f k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc) x =
      B.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc)
        (A.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc) x) :=
    fun A B f x => List.foldl_append
  have hfold_mul_left : ∀ (B : List (Fin n)) (f : Fin n → Bool) (x y : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)),
      B.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc) (x * y) =
      x * B.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc) y := by
    intro B f x y
    induction B generalizing y with
    | nil => rfl
    | cons k rest ih =>
      dsimp [List.foldl]
      by_cases hfk : f k = true
      · simp only [hfk, ite_true, mul_assoc]
        exact ih _
      · have hff : f k = false := by cases h : f k <;> simp_all
        simp only [hff, Bool.false_eq_true, ite_false]
        exact ih y
  have hfold_congr : ∀ (B : List (Fin n)) (f g : Fin n → Bool) (x : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)),
      (∀ k ∈ B, f k = g k) →
      B.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc) x =
      B.foldl (fun acc k => if g k then acc * CliffordAlgebra.ι _ (Pi.single k 1) else acc) x := by
    intro B f g x hfg
    induction B generalizing x with
    | nil => rfl
    | cons k rest ih =>
      dsimp [List.foldl]
      rw [hfg k (List.mem_cons_self ..)]
      exact ih _ (fun m hm => hfg m (List.mem_cons_of_mem k hm))
  have hcomm_list : ∀ (B : List (Fin n)) (f : Fin n → Bool),
      i ∉ B → ∃ c : R,
      (B.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) 1) *
        CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1) =
      c • (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single i 1) *
        B.foldl (fun acc k => if f k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) 1) := by
    intro B f hiB
    induction B with
    | nil => exact ⟨1, by simp⟩
    | cons k rest ih =>
      have hki : k ≠ i := fun h => hiB (h ▸ List.mem_cons_self ..)
      have hirest : i ∉ rest := fun h => hiB (List.mem_cons_of_mem k h)
      rcases ih hirest with ⟨c, hc⟩
      dsimp [List.foldl]
      by_cases hfk : f k = true
      · simp only [hfk, ite_true, one_mul]
        have hk1 :
            rest.foldl (fun acc m => if f m then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single m 1) else acc)
              (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1)) =
            CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) *
            rest.foldl (fun acc m => if f m then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single m 1) else acc) 1 := by
          simpa using hfold_mul_left rest f (CliffordAlgebra.ι _ (Pi.single k 1)) 1
        refine ⟨-c, ?_⟩
        rw [hk1, mul_assoc, hc, mul_smul_comm, ← mul_assoc, ι_single_anticomm a hki, neg_mul,
          mul_assoc, smul_neg, neg_smul]
      · have hff : f k = false := by cases h : f k <;> simp_all
        simp only [hff, Bool.false_eq_true, ite_false]
        exact ⟨c, hc⟩
  rcases List.append_of_mem hi with ⟨L1, L2, rfl⟩
  rw [List.nodup_append] at hL
  rcases hL with ⟨_, hL2_nodup, hdisj⟩
  rw [List.nodup_cons] at hL2_nodup
  rcases hL2_nodup with ⟨hiL2, _⟩
  have hiL1 : i ∉ L1 := fun h => hdisj i h i (List.mem_cons_self ..) rfl
  dsimp [ordProdList]
  rw [hfold_append L1 (i :: L2) s 1, hfold_append L1 (i :: L2) (bxor s (eVec i)) 1]
  have hL1eq : L1.foldl (fun acc k => if s k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) 1 =
      L1.foldl (fun acc k => if bxor s (eVec i) k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) 1 := by
    apply hfold_congr; intro k hk
    have hki : k ≠ i := fun h => hiL1 (h ▸ hk)
    simp [bxor, eVec, hki]
  set P1 := L1.foldl (fun acc k => if s k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) 1
  rw [← hL1eq]
  dsimp [List.foldl]
  have hL2eq : ∀ x,
      L2.foldl (fun acc k => if s k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) x =
      L2.foldl (fun acc k => if bxor s (eVec i) k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) x := by
    intro x; apply hfold_congr; intro k hk
    have hki : k ≠ i := fun h => hiL2 (h ▸ hk)
    simp [bxor, eVec, hki]
  rw [← hL2eq]
  rcases hcomm_list L2 s hiL2 with ⟨c, hc⟩
  set P2 := L2.foldl (fun acc k => if s k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) 1
  have hfoldP2 : ∀ x, L2.foldl (fun acc k => if s k then acc * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) (Pi.single k 1) else acc) x = x * P2 := by
    intro x
    have := hfold_mul_left L2 s x 1
    simpa [P2] using this
  rw [hfoldP2, hfoldP2]
  by_cases hsi : s i = true
  · have hbi : bxor s (eVec i) i = false := by simp [bxor, eVec, hsi]
    simp only [hsi, ite_true, hbi, Bool.false_eq_true, ite_false]
    refine ⟨c * a i, ?_⟩
    rw [mul_assoc, hc, mul_smul_comm, ← mul_assoc, mul_assoc P1, ι_single_sq,
      mul_assoc P1, ← Algebra.smul_def, mul_smul_comm, smul_smul]
  · have hsf : s i = false := by cases h : s i <;> simp_all
    have hbi : bxor s (eVec i) i = true := by simp [bxor, eVec, hsf]
    simp only [hsf, Bool.false_eq_true, ite_false, hbi, ite_true]
    refine ⟨c, ?_⟩
    rw [mul_assoc, hc, mul_smul_comm, ← mul_assoc]

private lemma mem_span_ordProd {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R)
    (z : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)) :
    z ∈ Submodule.span R (Set.range (ordProd a)) := by
  let M : Submodule R (CliffordAlgebra (QuadraticMap.weightedSumSquares R a)) :=
    Submodule.span R (Set.range (ordProd a))
  have h1 : (1 : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)) ∈ M := by
    apply Submodule.subset_span
    refine ⟨fun _ => false, ?_⟩
    dsimp [ordProd, ordProdList]
    have hfold : ∀ (L : List (Fin n)) (x : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)),
        L.foldl (fun acc _ => acc) x = x := by
      intro L x; induction L generalizing x <;> simp [*]
    simpa using hfold (List.finRange n) 1
  have hmul_ι : ∀ x ∈ M, ∀ v : Fin n → R,
      x * CliffordAlgebra.ι (QuadraticMap.weightedSumSquares R a) v ∈ M := by
    intro x hx v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, Finset.mul_sum]
    apply Submodule.sum_mem; intro i _
    rw [map_smul, mul_smul_comm]
    apply Submodule.smul_mem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩
      rcases ordProdList_mul_ι a (List.finRange n) (List.nodup_finRange n) s i
          (List.mem_finRange i) with ⟨r, hr⟩
      change ordProdList a (List.finRange n) s * _ ∈ M
      rw [hr]
      exact Submodule.smul_mem M r (Submodule.subset_span ⟨bxor s (eVec i), rfl⟩)
    · simp [M.zero_mem]
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [add_mul]; exact M.add_mem hx₁ hx₂
    · intro r x₁ _ hx₁
      rw [smul_mul_assoc]; exact M.smul_mem r hx₁
  have hall : ∀ y : CliffordAlgebra (QuadraticMap.weightedSumSquares R a),
      ∀ x ∈ M, x * y ∈ M := by
    intro y
    refine CliffordAlgebra.induction
      (C := fun y => ∀ x ∈ M, x * y ∈ M) ?_ ?_ ?_ ?_ y
    · intro r x hx
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact M.smul_mem r hx
    · intro v x hx
      exact hmul_ι x hx v
    · intro y₁ y₂ hy₁ hy₂ x hx
      rw [← mul_assoc]
      exact hy₂ (x * y₁) (hy₁ x hx)
    · intro y₁ y₂ hy₁ hy₂ x hx
      rw [mul_add]
      exact M.add_mem (hy₁ x hx) (hy₂ x hx)
  simpa using hall z 1 h1

private lemma clPhi_injective {n : ℕ} {R : Type} [CommRing R] (a : Fin n → R) :
    Function.Injective (clPhi a) := by
  intro x y hxy
  suffices h0 : ∀ z, clPhi a z = 0 → z = 0 by
    have := h0 (x - y) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  intro z hz
  have hmem := mem_span_ordProd a z
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, rfl⟩
  have hc : ∀ s, c s = 0 := by
    intro s
    have h1 : (clPhi a (c.sum fun s r => r • ordProd a s)).coeff s = 0 := by
      rw [hz]; rfl
    rw [Finsupp.sum, map_sum] at h1
    have h2 : (∑ t ∈ c.support, clPhi a (c t • ordProd a t)).coeff s =
        ∑ t ∈ c.support, (clPhi a (c t • ordProd a t)).coeff s := by
      induction c.support using Finset.cons_induction with
      | empty => rfl
      | cons t S ht ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg ((clPhi a (c t • ordProd a t)).coeff s + ·) ih
    rw [h2] at h1
    have h3 : ∀ t, (clPhi a (c t • ordProd a t)).coeff s = if s = t then c t else 0 := by
      intro t
      rw [map_smul, clPhi_ordProd]
      change c t * (if s = t then 1 else 0) = if s = t then c t else 0
      split_ifs <;> simp
    simp_rw [h3] at h1
    by_cases hs : s ∈ c.support
    · rw [Finset.sum_eq_single s] at h1
      · simpa using h1
      · intro t _ hts; simp [Ne.symm hts]
      · intro h; exact absurd hs h
    · exact Finsupp.notMem_support_iff.mp hs
  simp [Finsupp.sum, hc]

private lemma clear_denoms {n : ℕ} {α : Type} [Fintype α] (f : α → RatF n) :
    ∃ (d : Poly n) (p : α → Poly n),
      d ≠ 0 ∧ ∀ x, algebraMap (Poly n) (RatF n) d * f x = algebraMap (Poly n) (RatF n) (p x) := by
  classical
  have hsurj : ∀ x : α, ∃ ab : Poly n × nonZeroDivisors (Poly n),
      f x * algebraMap (Poly n) (RatF n) (ab.2 : Poly n) = algebraMap (Poly n) (RatF n) ab.1 :=
    fun x => IsLocalization.surj (nonZeroDivisors (Poly n)) (f x)
  choose ab hab using hsurj
  let d : Poly n := ∏ x : α, ((ab x).2 : Poly n)
  have hd : d ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x _
    exact nonZeroDivisors.ne_zero (ab x).2.2
  let p : α → Poly n := fun x =>
    (∏ y ∈ Finset.univ.erase x, ((ab y).2 : Poly n)) * (ab x).1
  refine ⟨d, p, hd, fun x => ?_⟩
  have hd_split : d = (∏ y ∈ Finset.univ.erase x, ((ab y).2 : Poly n)) * ((ab x).2 : Poly n) :=
    (Finset.prod_erase_mul Finset.univ (fun y => ((ab y).2 : Poly n)) (Finset.mem_univ x)).symm
  rw [hd_split, map_mul, mul_assoc, mul_comm (algebraMap _ _ ((ab x).2 : Poly n)), hab x, ← map_mul]

private noncomputable def carry {n : ℕ} (s t : Fin n → Bool) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if s i && t i then 1 else 0)

private lemma cWt_X_eq_monomial {n : ℕ} (s t : Fin n → Bool) :
    cWt (MvPolynomial.X : Fin n → Poly n) s t = MvPolynomial.monomial (carry s t) (1 : ℚ) := by
  dsimp [cWt]
  have h1 : ∀ i : Fin n,
      (if s i && t i then (MvPolynomial.X i : Poly n) else 1) =
      MvPolynomial.monomial (Finsupp.single i (if s i && t i then 1 else 0)) (1 : ℚ) := by
    intro i
    cases s i <;> cases t i <;> simp [MvPolynomial.X]
  simp_rw [h1]
  have hprod : ∀ S : Finset (Fin n),
      ∏ i ∈ S, MvPolynomial.monomial (Finsupp.single i (if s i && t i then 1 else 0)) (1 : ℚ) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i (if s i && t i then 1 else 0)) (1 : ℚ) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a T ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.monomial_mul, one_mul]
  rw [hprod]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℚ)) ?_
  ext i
  simp [carry, Finsupp.finset_sum_apply, Finsupp.single_apply]

private def mdeg {n : ℕ} (s : Fin n → Bool) (α : Fin n →₀ ℕ) : Lex (Fin n → ℕ) :=
  toLex (fun i => 2 * α i + if s i then 1 else 0)

private lemma mdeg_injective {n : ℕ} {s₁ s₂ : Fin n → Bool} {α₁ α₂ : Fin n →₀ ℕ}
    (h : mdeg s₁ α₁ = mdeg s₂ α₂) : s₁ = s₂ ∧ α₁ = α₂ := by
  have hfun : ∀ i : Fin n,
      2 * α₁ i + (if s₁ i then 1 else 0) = 2 * α₂ i + (if s₂ i then 1 else 0) :=
    fun i => congrFun (congrArg ofLex h) i
  constructor
  · funext i
    have hi := hfun i
    cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2] at hi ⊢ <;> omega
  · ext i
    have hi := hfun i
    cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2] at hi ⊢ <;> omega

private lemma mdeg_add {n : ℕ} (s t : Fin n → Bool) (α β : Fin n →₀ ℕ) :
    mdeg (bxor s t) (α + β + carry s t) = mdeg s α + mdeg t β := by
  apply (Equiv.injective ofLex)
  funext i
  change 2 * (α i + β i + (if s i && t i then 1 else 0)) + (if xor (s i) (t i) then 1 else 0) =
    (2 * α i + (if s i then 1 else 0)) + (2 * β i + (if t i then 1 else 0))
  cases s i <;> cases t i <;> simp <;> ring

private lemma lex_add_eq_cancel {n : ℕ} {a a₀ b b₀ : Lex (Fin n → ℕ)}
    (ha : a ≤ a₀) (hb : b ≤ b₀) (heq : a + b = a₀ + b₀) : a = a₀ ∧ b = b₀ := by
  constructor
  · by_contra hne
    have hlt : a < a₀ := lt_of_le_of_ne ha hne
    have : a + b < a₀ + b₀ := add_lt_add_of_lt_of_le hlt hb
    exact ne_of_lt this heq
  · by_contra hne
    have hlt : b < b₀ := lt_of_le_of_ne hb hne
    have : a + b < a₀ + b₀ := add_lt_add_of_le_of_lt ha hlt
    exact ne_of_lt this heq

private lemma clModel_poly_noZeroDivisors {n : ℕ}
    (x y : ClModel n (Poly n) MvPolynomial.X)
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  classical
  have hx' : ∃ s, x.coeff s ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (ClModel.ext' hall)
  have hy' : ∃ t, y.coeff t ≠ 0 := by
    by_contra hall; push Not at hall
    exact hy (ClModel.ext' hall)
  let Sx : Finset (Σ _ : Fin n → Bool, Fin n →₀ ℕ) :=
    Finset.univ.sigma (fun s => (x.coeff s).support)
  let Sy : Finset (Σ _ : Fin n → Bool, Fin n →₀ ℕ) :=
    Finset.univ.sigma (fun t => (y.coeff t).support)
  have hSx : Sx.Nonempty := by
    rcases hx' with ⟨s, hs⟩
    rcases Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hs) with ⟨α, hα⟩
    exact ⟨⟨s, α⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ s, hα⟩⟩
  have hSy : Sy.Nonempty := by
    rcases hy' with ⟨t, ht⟩
    rcases Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr ht) with ⟨β, hβ⟩
    exact ⟨⟨t, β⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ t, hβ⟩⟩
  rcases Finset.exists_max_image Sx (fun p => mdeg p.1 p.2) hSx with ⟨⟨s₀, α₀⟩, h0x, hmax_x⟩
  rcases Finset.exists_max_image Sy (fun p => mdeg p.1 p.2) hSy with ⟨⟨t₀, β₀⟩, h0y, hmax_y⟩
  have hα₀ : MvPolynomial.coeff α₀ (x.coeff s₀) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (Finset.mem_sigma.mp h0x).2
  have hβ₀ : MvPolynomial.coeff β₀ (y.coeff t₀) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (Finset.mem_sigma.mp h0y).2
  let u₀ : Fin n → Bool := bxor s₀ t₀
  let γ₀ : Fin n →₀ ℕ := α₀ + β₀ + carry s₀ t₀
  intro hxy
  have hcoeff0 : MvPolynomial.coeff γ₀ ((x * y).coeff u₀) = 0 := by
    rw [hxy]
    change MvPolynomial.coeff γ₀ (0 : Poly n) = 0
    exact MvPolynomial.coeff_zero γ₀
  change MvPolynomial.coeff γ₀
      (∑ s : Fin n → Bool, cFac MvPolynomial.X s (bxor s u₀) * x.coeff s * y.coeff (bxor s u₀)) = 0
    at hcoeff0
  rw [MvPolynomial.coeff_sum] at hcoeff0
  have hterm : ∀ s : Fin n → Bool,
      MvPolynomial.coeff γ₀ (cFac MvPolynomial.X s (bxor s u₀) * x.coeff s * y.coeff (bxor s u₀)) =
      if s = s₀ then
        cSign ℚ s₀ t₀ * MvPolynomial.coeff α₀ (x.coeff s₀) * MvPolynomial.coeff β₀ (y.coeff t₀)
      else 0 := by
    intro s
    let t := bxor s u₀
    have hst : bxor s t = u₀ := bxor_left_cancel s u₀
    have hsignC : cSign (Poly n) s t = MvPolynomial.C (cSign ℚ s t) := by
      dsimp [cSign]; rw [map_pow, map_neg, map_one]
    have hfac : cFac MvPolynomial.X s t * x.coeff s * y.coeff t =
        MvPolynomial.C (cSign ℚ s t) * (MvPolynomial.monomial (carry s t) (1 : ℚ) * (x.coeff s * y.coeff t)) := by
      dsimp [cFac]
      rw [hsignC, cWt_X_eq_monomial]
      ring
    rw [hfac, MvPolynomial.coeff_C_mul]
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases hle : carry s t ≤ γ₀
    · simp only [hle, ite_true, one_mul]
      rw [MvPolynomial.coeff_mul]
      have huniq : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (γ₀ - carry s t),
          MvPolynomial.coeff p.1 (x.coeff s) * MvPolynomial.coeff p.2 (y.coeff t) =
          if s = s₀ ∧ p.1 = α₀ ∧ p.2 = β₀ then
            MvPolynomial.coeff α₀ (x.coeff s₀) * MvPolynomial.coeff β₀ (y.coeff t₀)
          else 0 := by
        intro ⟨α, β⟩ hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hnz : MvPolynomial.coeff α (x.coeff s) ≠ 0 ∧ MvPolynomial.coeff β (y.coeff t) ≠ 0
        · have hmemx : (⟨s, α⟩ : Σ _ : Fin n → Bool, Fin n →₀ ℕ) ∈ Sx :=
            Finset.mem_sigma.mpr ⟨Finset.mem_univ s, MvPolynomial.mem_support_iff.mpr hnz.1⟩
          have hmemy : (⟨t, β⟩ : Σ _ : Fin n → Bool, Fin n →₀ ℕ) ∈ Sy :=
            Finset.mem_sigma.mpr ⟨Finset.mem_univ t, MvPolynomial.mem_support_iff.mpr hnz.2⟩
          have hle_x : mdeg s α ≤ mdeg s₀ α₀ := hmax_x ⟨s, α⟩ hmemx
          have hle_y : mdeg t β ≤ mdeg t₀ β₀ := hmax_y ⟨t, β⟩ hmemy
          have hadd_eq : α + β + carry s t = γ₀ := by
            rw [hp, tsub_add_cancel_of_le hle]
          have hdeg_eq : mdeg s α + mdeg t β = mdeg s₀ α₀ + mdeg t₀ β₀ := by
            rw [← mdeg_add, ← mdeg_add, hst, hadd_eq]
          rcases lex_add_eq_cancel hle_x hle_y hdeg_eq with ⟨hmx, hmy⟩
          rcases mdeg_injective hmx with ⟨rfl, rfl⟩
          rcases mdeg_injective hmy with ⟨hteq, rfl⟩
          have ht0 : t = t₀ := hteq
          simp [ht0]
        · push Not at hnz
          have hprod0 : MvPolynomial.coeff α (x.coeff s) * MvPolynomial.coeff β (y.coeff t) = 0 := by
            by_cases h1 : MvPolynomial.coeff α (x.coeff s) = 0
            · simp [h1]
            · simp [hnz h1]
          rw [hprod0]
          split_ifs with hcond
          · rcases hcond with ⟨rfl, rfl, rfl⟩
            have ht0 : t = t₀ := bxor_left_cancel s t₀
            rw [ht0] at hprod0
            exact absurd hprod0 (mul_ne_zero hα₀ hβ₀)
          · rfl
      by_cases hs : s = s₀
      · subst hs
        have ht0 : t = t₀ := bxor_left_cancel s t₀
        simp only [ite_true]
        rw [Finset.sum_congr rfl huniq]
        rw [Finset.sum_eq_single (α₀, β₀)]
        · simp [ht0, mul_assoc]
        · intro ⟨α, β⟩ _ hne
          have : ¬ (α = α₀ ∧ β = β₀) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp [this]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          dsimp [γ₀]
          rw [ht0, add_tsub_cancel_right]
      · simp only [hs, ite_false]
        have hzero_sum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (γ₀ - carry s t),
            MvPolynomial.coeff p.1 (x.coeff s) * MvPolynomial.coeff p.2 (y.coeff t)) = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          rw [huniq p hp]; simp [hs]
        rw [hzero_sum, mul_zero]
    · simp only [hle, ite_false, mul_zero]
      split_ifs with hs
      · subst hs
        have ht0 : t = t₀ := bxor_left_cancel s t₀
        exfalso; apply hle
        dsimp [γ₀]; rw [ht0]; exact le_add_self
      · rfl
  rw [Finset.sum_congr rfl (fun s _ => hterm s)] at hcoeff0
  rw [Finset.sum_eq_single s₀] at hcoeff0
  · simp only [ite_true] at hcoeff0
    have hsign_ne : cSign ℚ s₀ t₀ ≠ 0 := by
      dsimp [cSign]; exact pow_ne_zero _ (by norm_num)
    exact mul_ne_zero (mul_ne_zero hsign_ne hα₀) hβ₀ hcoeff0
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma clModel_ratF_noZeroDivisors (n : ℕ) :
    NoZeroDivisors (ClModel n (RatF n) (gen n)) := by
  constructor
  intro x y hxy
  by_contra hne
  push_neg at hne
  rcases hne with ⟨hx, hy⟩
  rcases clear_denoms x.coeff with ⟨d₁, p, hd₁, hp⟩
  rcases clear_denoms y.coeff with ⟨d₂, q, hd₂, hq⟩
  let px : ClModel n (Poly n) MvPolynomial.X := ⟨p⟩
  let qy : ClModel n (Poly n) MvPolynomial.X := ⟨q⟩
  have hpx : px ≠ 0 := by
    intro h0; apply hx; apply ClModel.ext'; intro s
    have hps : p s = 0 := congrArg (fun z => z.coeff s) h0
    have h1 := hp s
    rw [hps, map_zero] at h1
    have hd1k : algebraMap (Poly n) (RatF n) d₁ ≠ 0 := by
      intro h; exact hd₁ ((IsFractionRing.injective (Poly n) (RatF n)) (by simpa using h))
    exact (mul_eq_zero.mp h1).resolve_left hd1k
  have hqy : qy ≠ 0 := by
    intro h0; apply hy; apply ClModel.ext'; intro t
    have hqt : q t = 0 := congrArg (fun z => z.coeff t) h0
    have h1 := hq t
    rw [hqt, map_zero] at h1
    have hd2k : algebraMap (Poly n) (RatF n) d₂ ≠ 0 := by
      intro h; exact hd₂ ((IsFractionRing.injective (Poly n) (RatF n)) (by simpa using h))
    exact (mul_eq_zero.mp h1).resolve_left hd2k
  have hprod0 : px * qy = 0 := by
    apply ClModel.ext'; intro u
    apply IsFractionRing.injective (Poly n) (RatF n)
    change algebraMap (Poly n) (RatF n) ((px * qy).coeff u) = algebraMap (Poly n) (RatF n) 0
    rw [map_zero]
    have hmap_cFac : ∀ s t,
        algebraMap (Poly n) (RatF n) (cFac MvPolynomial.X s t) = cFac (gen n) s t := by
      intro s t
      dsimp [cFac, cSign, cWt, gen]
      rw [map_mul, map_pow, map_neg, map_one, map_prod]
      congr 1; apply Finset.prod_congr rfl; intro i _
      split_ifs <;> simp
    change algebraMap (Poly n) (RatF n)
        (∑ s, cFac MvPolynomial.X s (bxor s u) * p s * q (bxor s u)) = 0
    rw [map_sum]
    have hterm : ∀ s,
        algebraMap (Poly n) (RatF n) (cFac MvPolynomial.X s (bxor s u) * p s * q (bxor s u)) =
        algebraMap (Poly n) (RatF n) (d₁ * d₂) *
          (cFac (gen n) s (bxor s u) * x.coeff s * y.coeff (bxor s u)) := by
      intro s
      rw [map_mul, map_mul, hmap_cFac, ← hp s, ← hq (bxor s u), map_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hxyu : (x * y).coeff u = 0 := by rw [hxy]; rfl
    change algebraMap (Poly n) (RatF n) (d₁ * d₂) * (x * y).coeff u = 0
    rw [hxyu, mul_zero]
  exact clModel_poly_noZeroDivisors px qy hpx hqy hprod0

private lemma clifford_noZeroDivisors (n : ℕ) :
    NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares (RatF n) (gen n))) := by
  haveI : NoZeroDivisors (ClModel n (RatF n) (gen n)) := clModel_ratF_noZeroDivisors n
  constructor
  intro x y hxy
  have h1 : clPhi (gen n) x * clPhi (gen n) y = 0 := by
    rw [← map_mul, hxy, map_zero]
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with hx | hy
  · left; exact clPhi_injective (gen n) (by simpa using hx)
  · right; exact clPhi_injective (gen n) (by simpa using hy)

private lemma clifford_even_noZeroDivisors (n : ℕ) :
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (RatF n) (gen n))) := by
  haveI : NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares (RatF n) (gen n))) :=
    clifford_noZeroDivisors n
  constructor
  intro x y hxy
  have h1 : x.val * y.val = 0 := by
    simpa using congrArg Subtype.val hxy
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with hx | hy
  · left; exact Subtype.ext hx
  · right; exact Subtype.ext hy

private lemma gen_ne_zero (n : ℕ) (i : Fin n) : gen n i ≠ 0 := by
  intro h
  have h0 : (MvPolynomial.X i : Poly n) = 0 :=
    IsFractionRing.injective (Poly n) (RatF n) (by simpa [gen] using h)
  exact MvPolynomial.X_ne_zero i h0

private lemma gen_anisotropic (n : ℕ) (x : Fin n → RatF n)
    (hx : (∑ i : Fin n, gen n i * x i ^ 2) = 0) : x = 0 := by
  haveI : NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares (RatF n) (gen n))) :=
    clifford_noZeroDivisors n
  have hsq :
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (RatF n) (gen n)) x *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (RatF n) (gen n)) x = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, QuadraticMap.weightedSumSquares_apply]
    have hq : (∑ i : Fin n, gen n i • (x i * x i)) = 0 := by
      simpa [smul_eq_mul, sq] using hx
    rw [hq, map_zero]
  have hi0 : CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (RatF n) (gen n)) x = 0 :=
    (eq_zero_or_eq_zero_of_mul_eq_zero hsq).elim id id
  have hphi0 : clPhi (gen n)
      (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (RatF n) (gen n)) x) = 0 := by
    rw [hi0, map_zero]
  funext i
  have hcoeff : (clPhi (gen n)
      (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (RatF n) (gen n)) x)).coeff (eVec i) = 0 := by
    rw [hphi0]; rfl
  have hcl : clPhi (gen n)
      (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (RatF n) (gen n)) x) =
      clLinMap (gen n) x :=
    CliffordAlgebra.lift_ι_apply _ _ x
  rw [hcl] at hcoeff
  change (∑ j : Fin n, x j • clBasis (gen n) (eVec j)).coeff (eVec i) = 0 at hcoeff
  have hsum : (∑ j : Fin n, x j • clBasis (gen n) (eVec j)).coeff (eVec i) =
      ∑ j : Fin n, (x j • clBasis (gen n) (eVec j)).coeff (eVec i) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons j S hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((x j • clBasis (gen n) (eVec j)).coeff (eVec i) + ·) ih
  rw [hsum] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · change x i * (if eVec i = eVec i then 1 else 0) = 0 at hcoeff
    simpa using hcoeff
  · intro j _ hji
    change x j * (if eVec i = eVec j then 1 else 0) = 0
    have hne : eVec i ≠ eVec j := fun h => by
      have := congrFun h i
      simp [eVec, Ne.symm hji] at this
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end OMA.KarpenkoSeed

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1.H1 := by
  intro k _ _ _ _
  refine ⟨OMA.KarpenkoSeed.RatF (k + 1), inferInstance, inferInstance,
    OMA.KarpenkoSeed.countable_ratF (k + 1), OMA.KarpenkoSeed.gen (k + 1),
    OMA.KarpenkoSeed.gen_ne_zero (k + 1),
    OMA.KarpenkoSeed.gen_anisotropic (k + 1),
    OMA.KarpenkoSeed.clifford_even_noZeroDivisors (k + 1)⟩
