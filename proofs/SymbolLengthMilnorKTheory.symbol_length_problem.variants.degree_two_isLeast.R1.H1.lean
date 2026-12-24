import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1

-- Credit: @longvvy

/-! # Degree-two symbols over the complex rational function field in two variables

The height argument and a count of coefficients prove the system version of the
C₂ property for the field in the statement. A ternary form per symbol then suffices
modulo two. Modulo three we construct a quadratic and a cubic on seven variables
per symbol, so that matching the two values costs only 2² + 3² < 14 variables.

For matched values t and r the polynomial P(X) = X² - r X + t³ is common to both
symbols. The key is to write each symbol as {A,P(A)}. We first do the calculation
over the splitting field of a quadratic, then descend via an explicit transfer
proved from the Steinberg relation. The lemma common_polynomial combines the
two resulting symbols without using a Brauer group comparison theorem.
-/

noncomputable section

namespace AstraMilnorK

open MvPolynomial MilnorK

/-- A system over ℂ with fewer equations than unknowns and vanishing at the origin
has a second solution.  The successive coordinate subspaces give the height bound. -/
theorem secondZero {I J : Type} [Fintype I] [Fintype J]
    (q : J → MvPolynomial I ℂ) (hq : ∀ j, eval 0 (q j) = 0)
    (hc : Fintype.card J < Fintype.card I) :
    ∃ x : I → ℂ, x ≠ 0 ∧ ∀ j, eval x (q j) = 0 := by
  classical
  by_contra! h
  let A := Ideal.span (Set.range q)
  have hz : zeroLocus ℂ A = {0} := by
    unfold A
    rw [zeroLocus_span]
    ext x
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval, Set.mem_singleton_iff]
    exact ⟨fun hx => by
      by_contra ne
      obtain ⟨j, hj⟩ := h x ne
      exact hj (hx j), fun e => e.symm ▸ hq⟩
  let f (S : Finset I) := aeval (R := ℂ)
    (fun i : I => if i ∈ S then 0 else (X i : MvPolynomial I ℂ))
  have prime (S : Finset I) : (RingHom.ker (f S)).IsPrime := RingHom.ker_isPrime _
  have bound (S : Finset I) : (S.card : ℕ∞) ≤ (RingHom.ker (f S)).height := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have := prime S
      have := prime (insert i S)
      refine le_trans (add_le_add_left ih 1)
        (Ideal.height_add_one_le_of_lt_of_isPrime ?_)
      refine lt_of_le_not_ge ?_ ?_
      · have comp : (f (insert i S)).comp (f S) = f (insert i S) := by
          ext j
          by_cases hj : j ∈ S <;> simp [f, hj]
        intro p hp
        rw [RingHom.mem_ker] at hp ⊢
        rw [← comp, AlgHom.comp_apply, hp, map_zero]
      · intro he
        have := he (show X i ∈ RingHom.ker (f (insert i S)) by
          simp [RingHom.mem_ker, f])
        simp [RingHom.mem_ker, f, hi] at this
  have he : A.radical = RingHom.ker (f Finset.univ) := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A, hz]
    have e : f Finset.univ = (Algebra.ofId ℂ (MvPolynomial I ℂ)).comp
        (aeval (0 : I → ℂ)) := by
      ext i
      simp [f]
    rw [e]
    ext p
    rw [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, AlgHom.comp_apply]
    change _ ↔ C _ = (0 : MvPolynomial I ℂ)
    simp
  have hm : RingHom.ker (f Finset.univ) ∈ A.minimalPrimes := by
    refine ⟨⟨prime _, he ▸ Ideal.le_radical⟩, ?_⟩
    intro P hP _
    rw [← he]
    exact (Ideal.radical_mono hP.2).trans hP.1.radical.le
  have hle := (bound Finset.univ).trans
    (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range q) hm)
  rw [Finset.card_univ] at hle
  have hle' : Fintype.card I ≤ (Set.range q).ncard := by exact_mod_cast hle
  exact hc.not_ge (hle'.trans (by
    simpa using (Set.ncard_image_le (s := Set.univ) (f := q))))

abbrev Plane := MvPolynomial (Fin 2) ℂ
abbrev K := MvRatFunc (Fin 2) ℂ
abbrev Box (n : ℕ) := Fin 2 → Fin n

def idx {n : ℕ} (i : Box n) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k => (i k).val)

lemma idx_val {n : ℕ} (i : Box n) (k : Fin 2) : idx i k = (i k).val := by
  simp [idx]

lemma idx_inj {n : ℕ} : Function.Injective (idx (n := n)) := by
  intro i j h
  funext k
  apply Fin.ext
  rw [← idx_val, ← idx_val, h]

/-- Substitute bivariate polynomials with independent coefficients as the unknowns. -/
def template {I : Type} (n : ℕ) (i : I) :
    MvPolynomial (Fin 2) (MvPolynomial (I × Box n) ℂ) :=
  ∑ b : Box n, monomial (idx b) (X (i, b))

lemma template_deg {I : Type} (n : ℕ) (i : I) (k : Fin 2) :
    degreeOf k (template n i) ≤ n := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  rw [degreeOf_monomial_eq _ _ (X_ne_zero _), idx_val]
  exact (b k).isLt.le

lemma template_coeff {I : Type} {n : ℕ} (i : I) (b : Box n) :
    coeff (idx b) (template n i) = X (i, b) := by
  classical
  simp [template, coeff_sum, coeff_monomial, idx_inj.eq_iff]

lemma template_zero {I : Type} (n : ℕ) (i : I) :
    MvPolynomial.map (eval (0 : I × Box n → ℂ)) (template n i) = 0 := by
  simp [template, map_monomial]

lemma box_zero {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin 2) R) (hp : ∀ k, degreeOf k p ≤ n)
    (h : ∀ b : Box (n + 1), coeff (idx b) p = 0) : p = 0 := by
  ext m
  rw [coeff_zero]
  by_contra hn
  have hb (k : Fin 2) := (degreeOf_le_iff.mp (hp k)) m (mem_support_iff.mpr hn)
  let b : Box (n + 1) := fun k => ⟨m k, Nat.lt_succ_of_le (hb k)⟩
  have e : idx b = m := by ext k; rw [idx_val]
  exact hn (e ▸ h b)

def specialize {I : Type} {N : ℕ} (x : I × Box N → ℂ) (i : I) : Plane :=
  MvPolynomial.map (eval x) (template N i)

lemma specialize_ne {I : Type} {N : ℕ} {x : I × Box N → ℂ} (hx : x ≠ 0) :
    specialize x ≠ 0 := by
  intro h
  apply hx
  funext ⟨i, b⟩
  have he := congrArg (coeff (idx b)) (congrFun h i)
  change coeff (idx b) (MvPolynomial.map (eval x) (template N i)) =
    coeff (idx b) (0 : Plane) at he
  rw [coeff_map, template_coeff, eval_X, coeff_zero] at he
  exact he

/-- A homogeneous equation of degree d becomes at most (B + dN + 1)² equations
in the coefficients of the substituted bivariate polynomials. -/
lemma constraints {I T : Type} [Fintype T] {d : ℕ}
    (hd : 0 < d) (a : T → Plane) (v : T → Fin d → I) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ q : Box (B + d * N + 1) → MvPolynomial (I × Box N) ℂ,
      (∀ b, eval 0 (q b) = 0) ∧ ∀ x : I × Box N → ℂ, (∀ b, eval x (q b) = 0) →
        ∑ t, a t * ∏ j, specialize x (v t j) = 0 := by
  classical
  let B := Finset.univ.sup fun z : T × Fin 2 => degreeOf z.2 (a z.1)
  refine ⟨B, fun N => ?_⟩
  let U := I × Box N
  let P : MvPolynomial (Fin 2) (MvPolynomial U ℂ) :=
    ∑ t, MvPolynomial.map C (a t) * ∏ j, template N (v t j)
  have deg (k : Fin 2) : degreeOf k P ≤ B + d * N := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ ?_)
    · have hb : degreeOf k (a t) ≤ B := Finset.le_sup
        (f := fun z : T × Fin 2 => degreeOf z.2 (a z.1)) (Finset.mem_univ (t, k))
      refine degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp hb m ?_
      simp only [mem_support_iff, coeff_map] at hm
      exact mem_support_iff.mpr (fun h => hm (by rw [h, map_zero]))
    · refine (degreeOf_prod_le _ _ _).trans ?_
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => template_deg N (v t j) k))
  have ev (x : U → ℂ) : MvPolynomial.map (eval x) P =
      ∑ t, a t * ∏ j, MvPolynomial.map (eval x) (template N (v t j)) := by
    have hid : (eval x).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext z
      simp
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.map_map, hid, MvPolynomial.map_id]
  let q (b : Box (B + d * N + 1)) := coeff (idx b) P
  have hq (b) : eval (0 : U → ℂ) (q b) = 0 := by
    have he : MvPolynomial.map (eval (0 : U → ℂ)) P = 0 := by
      rw [ev]
      refine Finset.sum_eq_zero fun t _ => ?_
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d))
        (template_zero N (v t ⟨0, hd⟩))
    unfold q
    rw [← coeff_map, he, coeff_zero]
  refine ⟨q, hq, fun x hxq => ?_⟩
  unfold specialize
  rw [← ev]
  refine box_zero (n := B + d * N) _ (fun k => ?_) (fun b => ?_)
  · refine degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp (deg k) m ?_
    simp only [mem_support_iff, coeff_map] at hm
    exact mem_support_iff.mpr (fun h => hm (by rw [h, map_zero]))
  · rw [coeff_map]
    exact hxq b

lemma constraints_K {I T : Type} [Fintype T] {d : ℕ}
    (hd : 0 < d) (a : T → K) (v : T → Fin d → I) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ q : Box (B + d * N + 1) → MvPolynomial (I × Box N) ℂ,
      (∀ b, eval 0 (q b) = 0) ∧ ∀ x : I × Box N → ℂ, (∀ b, eval x (q b) = 0) →
        ∑ t, a t * ∏ j, algebraMap Plane K (specialize x (v t j)) = 0 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Plane) a
  let f := algebraMap Plane K
  have h (t) : ∃ z, f z = f b * a t := by
    rw [← Algebra.smul_def]
    exact hb t
  choose z hz using h
  obtain ⟨B, hB⟩ := constraints hd z v
  refine ⟨B, fun N => ?_⟩
  obtain ⟨q, hq, he⟩ := hB N
  refine ⟨q, hq, fun x hx => ?_⟩
  have hinj : Function.Injective f := IsFractionRing.injective _ _
  apply (mul_eq_zero.mp (show f b * (∑ t, a t * ∏ j, f (specialize x (v t j))) = 0
    from ?_)).resolve_left ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero b.2))
  rw [Finset.mul_sum]
  simpa only [map_sum, map_zero, map_mul, map_prod, hz, mul_assoc] using congrArg f (he x hx)

lemma count_bounds {J : Type} [Fintype J] (d B : J → ℕ) (n : ℕ)
    (h : ∑ j, d j ^ 2 < n) :
    ∃ N : ℕ, ∑ j, (B j + d j * N + 1) ^ 2 < n * N ^ 2 := by
  let M (j : J) := 2 * d j * (B j + 1) + (B j + 1) ^ 2
  let N := (∑ j, M j) + 1
  have hn : 0 < N := Nat.succ_pos _
  have bound (j : J) : (B j + d j * N + 1) ^ 2 ≤ d j ^ 2 * N ^ 2 + M j * N := by
    have h1 := Nat.mul_le_mul_left ((B j + 1) ^ 2) (show 1 ≤ N from hn)
    unfold M
    linarith only [h1]
  refine ⟨N, lt_of_le_of_lt (Finset.sum_le_sum fun j _ => bound j) ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (N ^ 2) h)
  change _ < ((∑ j, d j ^ 2) + 1) * N ^ 2
  rw [add_mul, one_mul, add_lt_add_iff_left, sq]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn

/-- Tsen–Lang for simultaneous forms. Each monomial is given by its list of
variable indices, so repeated indices and arbitrary mixed terms are allowed. -/
theorem c2_system {I J : Type} [Fintype I] [Fintype J]
    {T : J → Type} [∀ j, Fintype (T j)] (d : J → ℕ)
    (hd : ∀ j, 0 < d j) (hc : ∑ j, d j ^ 2 < Fintype.card I)
    (a : ∀ j, T j → K) (v : ∀ j, T j → Fin (d j) → I) :
    ∃ y : I → K, y ≠ 0 ∧ ∀ j, ∑ t, a j t * ∏ k, y (v j t k) = 0 := by
  classical
  choose B hB using fun j => constraints_K (hd j) (a j) (v j)
  obtain ⟨N, hN⟩ := count_bounds d B _ hc
  choose q hq he using fun j => hB j N
  let Y := Σ j : J, Box (B j + d j * N + 1)
  have hcard : Fintype.card Y < Fintype.card (I × Box N) := by
    simpa [Y, Box, Fintype.card_sigma, Fintype.card_fun] using hN
  obtain ⟨x, hx, hxq⟩ := secondZero (fun b : Y => q b.1 b.2) (fun b => hq b.1 b.2) hcard
  refine ⟨fun i => algebraMap Plane K (specialize x i), ?_, fun j => he j x
    (fun b => hxq ⟨j, b⟩)⟩
  intro h0
  apply specialize_ne hx
  funext i
  apply IsFractionRing.injective Plane K
  rw [Pi.zero_apply, map_zero]
  exact congrFun h0 i

/-- Every degree d form in more than d² variables over ℂ(x,y) is isotropic. -/
theorem c2 {I T : Type} [Fintype I] [Fintype T] {d : ℕ}
    (hd : 0 < d) (hc : d ^ 2 < Fintype.card I) (a : T → K) (v : T → Fin d → I) :
    ∃ y : I → K, y ≠ 0 ∧ ∑ t, a t * ∏ j, y (v t j) = 0 := by
  obtain ⟨y, hy, he⟩ := c2_system (T := fun _ : Unit => T) (fun _ => d)
    (fun _ => hd) (I := I) (by simpa using hc) (fun _ => a) (fun _ => v)
  exact ⟨y, hy, he ()⟩

section Symbols

variable {p : ℕ}

lemma pow_triv (p : ℕ) (a : Kˣ) : of p (a ^ p) = 0 := by
  rw [of_pow, nsmul_eq_mul, natCast_eq_zero, zero_mul]

lemma minus_one (hp : 0 < p) : of p (-1 : Kˣ) = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hp
  let f : ℂ →+* K := (algebraMap Plane K).comp C
  have he : f z ^ p = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hn : f z ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne'] at he
    exact neg_ne_zero.mpr one_ne_zero he.symm
  have e : (-1 : Kˣ) = Units.mk0 _ hn ^ p := Units.ext (by simp [he])
  rw [e, pow_triv]

lemma sign_triv (hp : 0 < p) (a : Kˣ) : of p (-a) = of p a := by
  rw [← neg_one_mul a, of_mul, minus_one hp, zero_add]

lemma quot_of (p : ℕ) (a b : Kˣ) : of p (a / b) = of p a - of p b := by
  rw [div_eq_mul_inv, of_mul, of_inv, sub_eq_add_neg]

lemma alt (hp : 0 < p) (a : Kˣ) : of p a * of p a = 0 := by
  by_cases h : (a : K) = 1
  · have e : a = 1 := Units.ext h
    simp [e]
  let b := Units.mk0 (1 - (a : K)) (sub_ne_zero.mpr (Ne.symm h))
  have st := of_mul_of_eq_zero p a b (by simp [b])
  have st' := of_mul_of_eq_zero p a⁻¹ (-b / a) (by
    have ha := a.ne_zero
    simp only [b, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val, Units.val_neg,
      Units.val_mk0]
    field_simp
    ring)
  rw [of_inv, quot_of, sign_triv hp] at st'
  have h' := OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1.kof_neg_mul _ _ st'
  rw [mul_sub, st, zero_sub, neg_eq_zero] at h'
  exact h'

lemma skew (hp : 0 < p) (a b : Kˣ) :
    of p a * of p b = -(of p b * of p a) := by
  have h := alt hp (a * b)
  rw [of_mul, add_mul, mul_add, mul_add, alt hp, alt hp, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma sum_slots (hp : 0 < p) (a b e : Kˣ) (he : (a : K) + b = e) :
    of p a * of p b = of p e * of p (b / a) := by
  have h := of_mul_of_eq_zero p (a / e) (b / e) (by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, he,
      div_self e.ne_zero])
  rw [quot_of, quot_of, sub_mul, mul_sub, mul_sub, alt hp, sub_zero, skew hp a e] at h
  rw [quot_of, mul_sub]
  rw [sub_neg_eq_add, sub_eq_zero] at h
  exact eq_sub_iff_add_eq.mpr h

/-- The two-variable norm relation, also when a coordinate is zero. -/
lemma bin_norm (hp : 0 < p) (a e : Kˣ) (x y : K)
    (he : x ^ p + a.val * y ^ p = e.val) : of p a * of p e = 0 := by
  by_cases hy : y = 0
  · rw [hy, zero_pow hp.ne', mul_zero, add_zero] at he
    have hx : x ≠ 0 := fun h => e.ne_zero (by rw [← he, h, zero_pow hp.ne'])
    have h : e = Units.mk0 x hx ^ p := Units.ext (by simp [he])
    rw [h, pow_triv, mul_zero]
  let v := Units.mk0 y hy
  by_cases hx : x = 0
  · rw [hx, zero_pow hp.ne', zero_add] at he
    have h : e = a * v ^ p := Units.ext (by simp [v, he])
    rw [h, of_mul, pow_triv, add_zero, alt hp]
  let u := Units.mk0 x hx
  have h := sum_slots hp (u ^ p) (a * v ^ p) e (by simpa [u, v] using he)
  rw [quot_of, of_mul, pow_triv, pow_triv, add_zero, sub_zero, zero_mul] at h
  rw [skew hp, ← h, neg_zero]

end Symbols

variable {p : ℕ}

/-- A vanishing binary form with a nonzero coordinate makes the two slots dependent. -/
lemma bin_zero (hp : 0 < p) (a b : Kˣ) (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
    (he : a.val * x ^ p + b.val * y ^ p = 0) : of p a = of p b := by
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow hp.ne', mul_zero, zero_add] at he
    exact mul_ne_zero b.ne_zero (pow_ne_zero _ (hxy.resolve_left (not_not.mpr hx))) he
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, zero_pow hp.ne', mul_zero, add_zero] at he
    exact mul_ne_zero a.ne_zero (pow_ne_zero _ hx) he
  have hu : a * Units.mk0 x hx ^ p = -(b * Units.mk0 y hy ^ p) :=
    Units.ext (by simpa using eq_neg_of_add_eq_zero_left he)
  have h := congrArg (of p) hu
  rw [sign_triv hp, of_mul, of_mul, pow_triv, pow_triv, add_zero, add_zero] at h
  exact h

/-- Any nonzero represented value of the slot form gives a new first slot.
For a nonzero symbol the represented value cannot vanish. -/
lemma slot (hp : 0 < p) (a b : Kˣ) (hs : of p a * of p b ≠ 0) (x t : K)
    (hnt : x ≠ 0 ∨ t ≠ 0)
    (ht : ∀ e : Kˣ, e.val = t → of p a * of p e = 0) :
    ∃ e f : Kˣ, e.val = a.val * x ^ p + b.val * t ∧ of p a * of p b = of p e * of p f := by
  by_cases h : t = 0
  · have hx := hnt.resolve_right (not_not.mpr h)
    refine ⟨a * Units.mk0 x hx ^ p, b, by simp [h], ?_⟩
    rw [of_mul, pow_triv, add_zero]
  let B := b * Units.mk0 t h
  have hB : of p a * of p B = of p a * of p b := by
    unfold B
    rw [of_mul, mul_add, ht (Units.mk0 t h) rfl, add_zero]
  have eB : B.val = b.val * t := rfl
  rw [← eB, ← hB]
  by_cases hx : x = 0
  · refine ⟨B, a⁻¹, by simp [hx, zero_pow hp.ne'], ?_⟩
    rw [← one_div, quot_of, of_one, mul_sub, mul_zero, zero_sub, skew hp a B]
  let A := a * Units.mk0 x hx ^ p
  have hA : of p A = of p a := by unfold A; rw [of_mul, pow_triv, add_zero]
  have hn : A.val + B.val ≠ 0 := by
    intro he
    have e : A = -B := Units.ext (eq_neg_of_add_eq_zero_left he)
    apply hs
    rw [← hB, ← hA, e, sign_triv hp, alt hp]
  refine ⟨Units.mk0 _ hn, B / A, rfl, ?_⟩
  rw [← hA]
  exact sum_slots hp A B _ rfl

lemma quadratic_slot (a b : Kˣ) (hs : of 2 a * of 2 b ≠ 0) (x y z : K)
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ e f : Kˣ, e.val = a.val * x ^ 2 + b.val * (y ^ 2 + a.val * z ^ 2) ∧
      of 2 a * of 2 b = of 2 e * of 2 f := by
  apply slot (by decide) a b hs
  · rcases h with hx | hyz
    · exact Or.inl hx
    right
    intro he
    have e := bin_zero (p := 2) (by decide) 1 a y z hyz (by simpa using he)
    exact hs (by rw [← e, of_one, zero_mul])
  · intro e he
    exact bin_norm (by decide) a e y z he.symm

/-- Closure under addition of symbols is enough, since taking inverses in the
first slot gives additive inverses in Milnor K-theory. -/
lemma length_one (hp : 0 < p)
    (h : ∀ a b c d : Kˣ, of p a * of p b ≠ 0 → of p c * of p d ≠ 0 →
      ∃ u v : Kˣ, of p a * of p b + of p c * of p d = of p u * of p v) :
    1 ∈ symbolLengthBounds K p 2 := by
  let G : AddSubgroup (MilnorK K p) :=
    { carrier := {x | ∃ a b : Kˣ, x = of p a * of p b}
      zero_mem' := ⟨1, 1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        by_cases hab : of p a * of p b = 0
        · exact ⟨c, d, by rw [hab, zero_add]⟩
        by_cases hcd : of p c * of p d = 0
        · exact ⟨a, b, by rw [hcd, add_zero]⟩
        exact h a b c d hab hcd
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨b, a, (skew hp b a).symm⟩ }
  have hg : MilnorK.grade K p 2 ≤ G := by
    rw [MilnorK.grade, AddSubgroup.closure_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨v 0, v 1, by rw [symbol_succ, symbol_one]; rfl⟩
  intro z hz
  obtain ⟨a, b, he⟩ := hg hz
  exact ⟨1, le_rfl, fun _ => ![a, b], by rw [he]; simp [symbol_pair]⟩

/-- The six-variable Albert form produces a common first slot for two nonzero
symbols. Each three-variable part is anisotropic by the slot lemma. -/
theorem quadratic : 1 ∈ symbolLengthBounds K 2 2 := by
  refine length_one (by decide) ?_
  intro a b c d hab hcd
  obtain ⟨v, hv, he⟩ := c2 (I := Fin 6) (d := 2) (by decide) (by decide)
    ![a.val, b.val, b.val * a.val, -c.val, -d.val, -(d.val * c.val)]
    (fun i _ => i)
  have eq : a.val * v 0 ^ 2 + b.val * (v 1 ^ 2 + a.val * v 2 ^ 2) =
      c.val * v 3 ^ 2 + d.val * (v 4 ^ 2 + c.val * v 5 ^ 2) := by
    simp [Fin.sum_univ_succ] at he
    linear_combination he
  have hl : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! hz
    obtain ⟨h0, h1, h2⟩ := hz
    have hr : v 3 ≠ 0 ∨ v 4 ≠ 0 ∨ v 5 ≠ 0 := by
      by_contra! h
      obtain ⟨h3, h4, h5⟩ := h
      exact hv (by funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])
    obtain ⟨e, _, he', _⟩ := quadratic_slot c d hcd _ _ _ hr
    exact e.ne_zero (by rw [he', ← eq]; simp [h0, h1, h2])
  obtain ⟨e, f, he', hf⟩ := quadratic_slot a b hab _ _ _ hl
  have hr : v 3 ≠ 0 ∨ v 4 ≠ 0 ∨ v 5 ≠ 0 := by
    by_contra! h
    obtain ⟨h3, h4, h5⟩ := h
    exact e.ne_zero (by rw [he', eq]; simp [h3, h4, h5])
  obtain ⟨e', g, he'', hg⟩ := quadratic_slot c d hcd _ _ _ hr
  have h : e = e' := Units.ext (he'.trans (eq.trans he''.symm))
  exact ⟨e, f * g, by rw [hf, hg, ← h, of_mul, mul_add]⟩

/-- Cubic norm for the basis 1, α, α² with α³ = a. -/
def norm3 (a x y z : K) : K :=
  x ^ 3 + a * y ^ 3 + a ^ 2 * z ^ 3 - 3 * a * x * y * z

/-- Multiplication by zα − y removes the quadratic term in α. -/
lemma norm3_identity (a x y z : K) :
    norm3 a x y z * ((-y) ^ 3 + a * z ^ 3) =
    (a * z ^ 2 - x * y) ^ 3 + a * (x * z - y ^ 2) ^ 3 := by
  unfold norm3
  ring

lemma bin_aniso (a : Kˣ) (ha : of 3 a ≠ 0) (x y : K)
    (h : x ^ 3 + a.val * y ^ 3 = 0) : x = 0 ∧ y = 0 := by
  by_contra! hn
  have he := bin_zero (p := 3) (by decide) 1 a x y
    (or_iff_not_imp_left.mpr (fun hx => hn (not_not.mp hx))) (by simpa using h)
  exact ha (he.symm.trans (of_one _))

lemma norm3_aniso (a : Kˣ) (ha : of 3 a ≠ 0) (x y z : K)
    (h : norm3 a.val x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have he := norm3_identity a.val x y z
  rw [h, zero_mul] at he
  obtain ⟨h1, h2⟩ := bin_aniso a ha _ _ he.symm
  have h3 : (-y) ^ 3 + a.val * z ^ 3 = 0 := by
    linear_combination z * h1 + y * h2
  obtain ⟨hy, hz⟩ := bin_aniso a ha _ _ h3
  rw [neg_eq_zero] at hy
  exact ⟨by simpa [norm3, hy, hz] using h, hy, hz⟩

/-- The full cubic norm is killed by the Steinberg relation modulo three. -/
theorem cubic_norm (a e : Kˣ) (x y z : K) (h : norm3 a.val x y z = e.val) :
    of 3 a * of 3 e = 0 := by
  by_cases ha : of 3 a = 0
  · rw [ha, zero_mul]
  by_cases ht : (-y) ^ 3 + a.val * z ^ 3 = 0
  · obtain ⟨hy, hz⟩ := bin_aniso a ha _ _ ht
    rw [neg_eq_zero] at hy
    exact bin_norm (by decide) a e x y (by simpa [norm3, hz] using h)
  let t := Units.mk0 _ ht
  have h1 := bin_norm (p := 3) (by decide) a t (-y) z rfl
  have h2 := bin_norm (p := 3) (by decide) a (e * t)
    (a.val * z ^ 2 - x * y) (x * z - y ^ 2) (by
      rw [Units.val_mul, ← h]
      exact (norm3_identity _ _ _ _).symm)
  rw [of_mul, mul_add, h1, add_zero] at h2
  exact h2

theorem cubic_slot (a b : Kˣ) (hs : of 3 a * of 3 b ≠ 0) (u x y z : K)
    (h : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ e f : Kˣ, e.val = a.val * u ^ 3 + b.val * norm3 a.val x y z ∧
      of 3 a * of 3 b = of 3 e * of 3 f := by
  apply slot (by decide) a b hs
  · rcases h with hu | hxyz
    · exact Or.inl hu
    right
    intro he
    have ha : of 3 a ≠ 0 := fun hz => hs (by rw [hz, zero_mul])
    obtain ⟨hx, hy, hz⟩ := norm3_aniso a ha _ _ _ he
    simp [hx, hy, hz] at hxyz
  · intro e he
    exact cubic_norm a e x y z he.symm

abbrev sym3 (a b : Kˣ) := of 3 a * of 3 b

/- A Steinberg identity for two symbols attached to a common quadratic polynomial.
For P(X) = X² - rX + s³ put T = A+B-r, C = (AB-s³)/T.
Then P(A) = (A-C)T and P(B) = (B-C)T. -/
lemma split_factor (A C T U : Kˣ)
    (h : U.val = (A.val - C.val) * T.val) :
    sym3 A U = sym3 C ((U / T) / A) + sym3 A T := by
  have e : A.val + (-(U / T)).val = C.val := by
    rw [Units.val_neg, Units.val_div_eq_div_val, h, mul_div_cancel_right₀ _ T.ne_zero]
    ring
  have h' := sum_slots (p := 3) (by decide) A (-(U / T)) C e
  rw [quot_of, sign_triv (by decide), ← quot_of] at h'
  unfold sym3
  rw [← h', quot_of, mul_sub, sub_add_cancel]

theorem common_polynomial (A B U V : Kˣ) (r s : K)
    (hu : U.val = A.val ^ 2 - r * A.val + s ^ 3)
    (hv : V.val = B.val ^ 2 - r * B.val + s ^ 3) :
    ∃ e f : Kˣ, sym3 A U + sym3 B V = sym3 e f := by
  by_cases ht : A.val + B.val - r = 0
  · have hr := sub_eq_zero.mp ht
    rw [← hr] at hu hv
    have he : V = U := Units.ext (by rw [hu, hv]; ring)
    have hb := bin_norm (p := 3) (by decide) (A * B) U s (-1)
      (by rw [hu, Units.val_mul]; ring)
    refine ⟨1, 1, ?_⟩
    unfold sym3
    rw [he, ← add_mul, ← of_mul, hb, of_one, mul_zero]
  let T := Units.mk0 _ ht
  by_cases hc : A.val * B.val - s ^ 3 = 0
  · have hab : A * B = Units.mk0 s (show s ≠ 0 from by
      intro h
      rw [h, zero_pow (by decide : 3 ≠ 0), sub_zero] at hc
      exact mul_ne_zero A.ne_zero B.ne_zero hc) ^ 3 :=
      Units.ext (by simpa using sub_eq_zero.mp hc)
    have h1 : U = A * T := Units.ext (by
      rw [hu, Units.val_mul, ← sub_eq_zero.mp hc]
      unfold T
      rw [Units.val_mk0]
      ring)
    have h2 : V = B * T := Units.ext (by
      rw [hv, Units.val_mul, ← sub_eq_zero.mp hc]
      unfold T
      rw [Units.val_mk0]
      ring)
    refine ⟨1, 1, ?_⟩
    unfold sym3
    rw [h1, h2, of_mul, of_mul, mul_add, mul_add, alt (by decide), alt (by decide),
      zero_add, zero_add, ← add_mul, ← of_mul, hab, pow_triv, of_one, zero_mul, zero_mul]
  let C := Units.mk0 _ hc / T
  have ec : C.val * T.val = A.val * B.val - s ^ 3 := by
    unfold C
    rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ T.ne_zero]
    rfl
  have et : T.val = A.val + B.val - r := rfl
  have h1 : U.val = (A.val - C.val) * T.val := by
    rw [hu, sub_mul, ec, et]
    ring
  have h2 : V.val = (B.val - C.val) * T.val := by
    rw [hv, sub_mul, ec, et]
    ring
  have hb := bin_norm (p := 3) (by decide) (A * B) (C * T) (-s) 1 (by
    rw [Units.val_mul, Units.val_mul, ec]
    ring)
  rw [of_mul 3 C T, mul_add, skew (by decide) (A * B) C, neg_add_eq_zero] at hb
  refine ⟨C, ((U / T) / A * ((V / T) / B)) * (A * B), ?_⟩
  rw [split_factor A C T U h1, split_factor B C T V h2, add_add_add_comm]
  unfold sym3
  rw [← add_mul, ← of_mul, ← hb, ← mul_add, ← of_mul, ← mul_add, ← of_mul]

/- A sufficient condition for the remaining cubic case.  The first form has
degree two and the second has degree three. Two copies of seven variables
suffice since 14 > 4 + 9. -/
abbrev Words (j : Fin 2) := Fin (j.val + 2) → Fin 7
abbrev Forms := ∀ j : Fin 2, Words j → K

def value (F : Forms) (x : Fin 7 → K) (j : Fin 2) : K :=
  ∑ t, F j t * ∏ k, x (t k)

lemma value_zero (F : Forms) (j : Fin 2) : value F 0 j = 0 := by
  unfold value
  refine Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (j.val + 2))) rfl

lemma match_forms (F G : Forms) :
    ∃ x y : Fin 7 → K, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ j, value F x j = value G y j := by
  let a (j : Fin 2) : Words j ⊕ Words j → K := Sum.elim (F j) (fun t => -G j t)
  let v (j : Fin 2) : Words j ⊕ Words j → Fin (j.val + 2) → Fin 7 ⊕ Fin 7 :=
    Sum.elim (fun t k => Sum.inl (t k)) (fun t k => Sum.inr (t k))
  obtain ⟨z, hz, he⟩ := c2_system (T := fun j => Words j ⊕ Words j)
    (fun j => j.val + 2) (fun _ => by omega) (by decide) a v
  refine ⟨fun i => z (.inl i), fun i => z (.inr i), ?_, fun j => ?_⟩
  · by_contra! h
    apply hz
    funext i
    cases i with
    | inl i => exact congrFun h.1 i
    | inr i => exact congrFun h.2 i
  · have hj := he j
    rw [Fintype.sum_sum_type] at hj
    simp only [a, v, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, sub_eq_zero] at hj
    exact hj

def Represents (F : Forms) (X : MilnorK K 3) : Prop :=
  ∀ x : Fin 7 → K, x ≠ 0 → ∃ A U : Kˣ, X = sym3 A U ∧
    U.val = A.val ^ 2 - value F x 1 * A.val + value F x 0 ^ 3

lemma forms_nonzero {F : Forms} {X : MilnorK K 3} (hF : Represents F X) (hX : X ≠ 0)
    (x : Fin 7 → K) (hx : x ≠ 0) (h : ∀ j, value F x j = 0) : False := by
  obtain ⟨A, U, rfl, hu⟩ := hF x hx
  have he : U = A * A := Units.ext (by simpa [h, pow_two] using hu)
  apply hX
  unfold sym3
  rw [he, of_mul, mul_add, alt (by decide), add_zero]

/-- It suffices to construct two representing forms on seven variables for each
nonzero cubic symbol. The system of differences uses fourteen variables. -/
theorem of_representing_forms
    (rep : ∀ a b : Kˣ, sym3 a b ≠ 0 → ∃ F, Represents F (sym3 a b)) :
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1.H1 := by
  intro p hp hp3
  have := hp.two_le
  rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
  · exact quadratic
  refine length_one (by decide) ?_
  intro a b c d hab hcd
  obtain ⟨F, hF⟩ := rep a b hab
  obtain ⟨G, hG⟩ := rep c d hcd
  obtain ⟨x, y, hxy, he⟩ := match_forms F G
  have hx : x ≠ 0 := by
    intro hx
    subst x
    exact forms_nonzero hG hcd y (hxy.resolve_left (by simp))
      (fun j => (he j).symm.trans (value_zero F j))
  have hy : y ≠ 0 := by
    intro hy
    subst y
    exact forms_nonzero hF hab x hx (fun j => (he j).trans (value_zero G j))
  obtain ⟨A, U, ha, hu⟩ := hF x hx
  obtain ⟨B, V, hb, hv⟩ := hG y hy
  rw [he, he] at hu
  change ∃ e f, sym3 a b + sym3 c d = sym3 e f
  rw [ha, hb]
  exact common_polynomial A B U V _ _ hu hv

end AstraMilnorK

end

noncomputable section
namespace AstraMilnorK
open MilnorK

/- ## Transfer of degree-two symbols from a quadratic field

Write S for the base symbol extended by zero at either zero argument. This
convention keeps the additive Steinberg identity Sa valid even at a zero. -/
abbrev M := MilnorK K 3

lemma triple (w : M) : w + w + w = 0 := by
  have h := congrArg (fun t : M => t * w) (natCast_eq_zero (F := K) 3)
  simpa [show (3 : M) = 1 + 1 + 1 by norm_num, add_mul] using h

def lg (x : K) : M := if h : x = 0 then 0 else of 3 (Units.mk0 x h)
def S (x y : K) := lg x * lg y

lemma Su (a b : Kˣ) : S a.val b.val = sym3 a b := by
  simp [S, lg, a.ne_zero, b.ne_zero, sym3]

@[simp] lemma Sz (x : K) : S 0 x = 0 := by simp [S, lg]
@[simp] lemma Sz' (x : K) : S x 0 = 0 := by simp [S, lg]
@[simp] lemma So (x : K) : S 1 x = 0 := by simp [S, lg]
@[simp] lemma So' (x : K) : S x 1 = 0 := by simp [S, lg]
@[simp] lemma Sn (x y : K) : S (-x) y = S x y := by
  by_cases h : x = 0
  · simp [h]
  have e : Units.mk0 (-x) (neg_ne_zero.mpr h) = -Units.mk0 x h := Units.ext rfl
  simp only [S, lg, dif_neg h, dif_neg (neg_ne_zero.mpr h), e, sign_triv (by decide : 0 < 3)]

lemma Ss (x y : K) : S x y = -S y x := by
  by_cases h : x = 0
  · simp [h]
  by_cases k : y = 0
  · simp [k]
  exact (show S (Units.mk0 _ h).val (Units.mk0 _ k).val = -S (Units.mk0 _ k).val
    (Units.mk0 _ h).val by rw [Su, Su]; exact skew (by decide) _ _)

@[simp] lemma Sself (x : K) : S x x = 0 := by
  by_cases h : x = 0
  · simp [h]
  rw [show S x x = sym3 (Units.mk0 _ h) (Units.mk0 _ h) from Su (Units.mk0 _ h) (Units.mk0 _ h)]
  exact alt (by decide) _

lemma Sm (x y z : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    S (x*y) z = S x z + S y z := by
  have e : Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
  simp only [S, lg, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy), e, of_mul, add_mul]

lemma Sm' (x y z : K) (hy : y ≠ 0) (hz : z ≠ 0) :
    S x (y*z) = S x y + S x z := by
  rw [Ss, Sm _ _ _ hy hz, neg_add, ← Ss, ← Ss]

lemma Sa (x y : K) : S x y = S (x+y) y - S (x+y) x := by
  by_cases h : x = 0
  · simp [h]
  by_cases k : y = 0
  · simp [k]
  by_cases l : x+y = 0
  · rw [l, eq_neg_of_add_eq_zero_left l]; simp
  have e := sum_slots (p := 3) (by decide) (Units.mk0 x h) (Units.mk0 y k)
    (Units.mk0 _ l) rfl
  rw [quot_of, mul_sub] at e
  simpa only [S, lg, dif_neg h, dif_neg k, dif_neg l] using e

@[simp] lemma Sn' (x y : K) : S x (-y) = S x y := by rw [Ss, Sn, ← Ss]

lemma Srel (c d n h : K) (e : h = c*d-n) :
    S n h - S n c - S n d = S c h + S d h := by
  by_cases hc : c = 0
  · subst c; simp [e, Ss n d]
  by_cases hd : d = 0
  · subst d; simp [e, Ss n c]
  have u := Sa (c*d) (-n)
  rw [← sub_eq_add_neg, ← e, Ss _ (-n), Sn, Ss h (-n), Sn, Ss h (c*d),
    Sm _ _ _ hc hd, Sm' _ _ _ hc hd] at u
  have v : S n h = S n c + S n d + (S c h + S d h) := by
    apply neg_injective
    rw [neg_add, u]
    abel
  rw [v]
  abel

/-- For y = k x + c, set n = N(x), m = N(y). Expanding the Steinberg identity
for k x and c gives this expression for the transfer of {x,y}. -/
def trExpr (n m k c : K) := S n c - S m c + S m k + S k c + S k c

/-- With n = N(x), write (x+c)(x+d) = j x + h. Then h = cd - n,
Y = N(x+c) = cj - h and Z = N(x+d) = dj - h. Applying Srel to all three
equalities proves the product rule for two factors with leading coefficient one. -/
lemma trProd (n Y Z c d j h : K) (hh : h = c*d-n)
    (hy : Y = c*j-h) (hz : Z = d*j-h) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    trExpr n (Y*Z) j h = trExpr n Y 1 c + trExpr n Z 1 d := by
  have h1 := Srel c d n h hh
  have h2 := Srel c j h Y hy
  have h3 := Srel d j h Z hz
  rw [Ss h Y, Ss h c, Ss h j, Ss c Y, Ss j Y] at h2
  rw [Ss h Z, Ss h d, Ss h j, Ss d Z, Ss j Z] at h3
  simp only [trExpr, Sm _ _ _ hY hZ, So, So']
  rw [show S n h = S c h + S d h + S n d + S n c by rw [← h1]; abel,
    show S c h = -S Y c + -S Y j + S Y h - S j h by rw [← h2]; abel,
    show S d h = -S Z d + -S Z j + S Z h - S j h by rw [← h3]; abel]
  abel

lemma Si (x y : K) : S x⁻¹ y = - S x y := by
  by_cases h : x = 0
  · simp [h]
  apply eq_neg_of_add_eq_zero_left
  rw [← Sm _ _ _ (inv_ne_zero h) h, inv_mul_cancel₀ h, So]

lemma Si' (x y : K) : S x y⁻¹ = - S x y := by
  rw [Ss, Si, ← Ss]

lemma trSwap (n m k c : K) (hk : k ≠ 0) (hn : n ≠ 0) (h : c = 0 → m = k^2*n) :
    trExpr n m k c = -trExpr m n k⁻¹ (-(k⁻¹*c)) := by
  have sn (x y : K) : S x (-y) = S x y := by rw [Ss, Sn, ← Ss]
  by_cases hc : c = 0
  · rw [h hc, hc]
    simp only [mul_zero, neg_zero, trExpr, Sz', Si', Sm _ _ _ (mul_ne_zero hk hk) hn,
      pow_two, Sm _ _ _ hk hk, Sself]
    abel
  simp only [trExpr, sn, Sm' _ _ _ (inv_ne_zero hk) hc, Si', Si, Sself]
  abel

lemma trScale (n m k c t : K) (ht : t ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : c = 0 → m = k^2*n) :
    trExpr n (t^2*m) (t*k) (t*c) = S n t + trExpr n m k c := by
  have ht' := pow_ne_zero 2 ht
  have sq (z : K) : S (t^2) z = S t z + S t z := by rw [pow_two, Sm _ _ _ ht ht]
  by_cases hc : c = 0
  · have e : S m t = S k t + S k t + S n t := by
      rw [h hc, Sm _ _ _ (pow_ne_zero 2 hk) hn, pow_two, Sm _ _ _ hk hk]
    subst c
    simp only [trExpr, mul_zero, Sz', Sm _ _ _ ht' hm, sq,
       Sm' _ _ _ ht hk, Sself, e, Ss k t]
    abel
  simp only [trExpr, Sm _ _ _ ht' hm, sq,  Sm _ _ _ ht hk,
    Sm' _ _ _ ht hk, Sm' _ _ _ ht hc, Sself, Ss k t]
  abel

abbrev qi (a b : K) := algebraMap K (QuadraticAlgebra K a b)

section Transfer
open QuadraticAlgebra
variable {a b : K}

def T (x y : (QuadraticAlgebra K a b)) : M :=
  if x.im = 0 then S x.re (QuadraticAlgebra.norm y)
  else let k := y.im / x.im
       trExpr (QuadraticAlgebra.norm x) (QuadraticAlgebra.norm y) k (y.re-k*x.re)

lemma scalarQ (x : (QuadraticAlgebra K a b)) (h : x.im = 0) : x = qi a b x.re := by
  ext <;> simp [h]

lemma Tleft (c : K) (y : (QuadraticAlgebra K a b)) : T (qi a b c) y = S c (QuadraticAlgebra.norm y) := by
  simp [T]

lemma Tcalc (x y : (QuadraticAlgebra K a b)) (hx : x.im ≠ 0) (k c : K) (e : y = qi a b k*x+qi a b c) :
    T x y = trExpr (QuadraticAlgebra.norm x) (QuadraticAlgebra.norm y) k c := by
  have ei : y.im = k*x.im := by rw [e]; simp
  have er : y.re = k*x.re+c := by rw [e]; simp
  simp only [T, if_neg hx, ei, er, mul_div_cancel_right₀ _ hx, add_sub_cancel_left]

lemma Tsq (x y : K) : S (x^2) y = S x y + S x y := by
  by_cases h : x = 0
  · simp [h]
  rw [pow_two, Sm _ _ _ h h]

lemma Tright (x : (QuadraticAlgebra K a b)) (c : K) : T x (qi a b c) = S (QuadraticAlgebra.norm x) c := by
  by_cases h : x.im = 0
  · rw [scalarQ x h, Tleft, QuadraticAlgebra.norm_algebraMap, QuadraticAlgebra.norm_algebraMap, Ss _ (c^2), Tsq, Tsq, Ss c]
    abel
  rw [Tcalc x _ h 0 c (by simp), QuadraticAlgebra.norm_algebraMap]
  simp [trExpr, Tsq]

lemma Tcoord (x y : (QuadraticAlgebra K a b)) (hx : x.im ≠ 0) (hy : y.im ≠ 0) :
    ∃ k c : K, k ≠ 0 ∧ y = qi a b k*x+qi a b c := by
  refine ⟨y.im / x.im, y.re - y.im / x.im * x.re, div_ne_zero hy hx, ?_⟩
  ext <;> simp
  field_simp

variable [Fact (∀ r, r^2 ≠ a+b*r)]

lemma Nnz {x : (QuadraticAlgebra K a b)} (h : x ≠ 0) : QuadraticAlgebra.norm x ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp h

omit [Fact (∀ r, r^2 ≠ a+b*r)] in
lemma inz {x : (QuadraticAlgebra K a b)} (h : x.im ≠ 0) : x ≠ 0 := by rintro rfl; exact h rfl

lemma Tswap (x y : (QuadraticAlgebra K a b)) : T x y = -T y x := by
  by_cases hx : x.im = 0
  · rw [scalarQ x hx, Tleft, Tright, Ss]
  by_cases hy : y.im = 0
  · rw [scalarQ y hy, Tright, Tleft, Ss]
  obtain ⟨k,c,hk,e⟩ := Tcoord x y hx hy
  have f : x = qi a b k⁻¹*y + qi a b (-(k⁻¹*c)) := by
    rw [e, map_neg, map_mul, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one]
    ring
  rw [Tcalc x y hx k c e, Tcalc y x hy _ _ f]
  apply trSwap _ _ _ _ hk (Nnz (inz hx))
  rintro rfl
  rw [e, map_zero, add_zero, map_mul, QuadraticAlgebra.norm_algebraMap]

lemma Tscale (x y : (QuadraticAlgebra K a b)) (t : K) (ht : t ≠ 0) (hy : y ≠ 0) :
    T x (qi a b t*y) = S (QuadraticAlgebra.norm x) t + T x y := by
  by_cases h : y.im = 0
  · rw [scalarQ y h, ← map_mul, Tright, Tright, Sm' _ _ _ ht]
    intro e
    exact hy (by rw [scalarQ y h, e, map_zero])
  by_cases hx : x.im = 0
  · rw [scalarQ x hx, Tleft, Tleft, map_mul, QuadraticAlgebra.norm_algebraMap, QuadraticAlgebra.norm_algebraMap,
      Sm' _ _ _ (pow_ne_zero _ ht) (Nnz hy), Tsq, Ss _ (t^2), Tsq, Ss t]
    abel
  obtain ⟨k,c,hk,e⟩ := Tcoord x y hx h
  rw [Tcalc x y hx k c e, Tcalc x _ hx (t*k) (t*c) (by rw [e, map_mul, map_mul]; ring),
    map_mul, QuadraticAlgebra.norm_algebraMap]
  apply trScale _ _ _ _ _ ht (Nnz hy) (Nnz (inz hx)) hk
  rintro rfl
  rw [e, map_zero, add_zero, map_mul, QuadraticAlgebra.norm_algebraMap]

lemma Tmul (x y z : (QuadraticAlgebra K a b)) (hy : y ≠ 0) (hz : z ≠ 0) :
    T x (y*z) = T x y + T x z := by
  by_cases hx : x.im = 0
  · rw [scalarQ x hx, Tleft, Tleft, Tleft, map_mul, Sm' _ _ _ (Nnz hy) (Nnz hz)]
  by_cases ey : y.im = 0
  · have r : y.re ≠ 0 := fun e => hy (by rw [scalarQ y ey, e, map_zero])
    rw [scalarQ y ey, Tscale _ _ _ r hz, Tright]
  by_cases ez : z.im = 0
  · have r : z.re ≠ 0 := fun e => hz (by rw [scalarQ z ez, e, map_zero])
    rw [mul_comm y z, scalarQ z ez, Tscale _ _ _ r hy, Tright, add_comm]
  have coord (w : (QuadraticAlgebra K a b)) (hw : w.im ≠ 0) :
      ∃ k c : K, k ≠ 0 ∧ w = qi a b k*(x+qi a b c) := by
    obtain ⟨k,c,hk,e⟩ := Tcoord x w hx hw
    exact ⟨k,c/k,hk,by rw [e, mul_add, ← map_mul, mul_div_cancel₀ _ hk]⟩
  obtain ⟨k,c,hk,e⟩ := coord y ey
  obtain ⟨l,d,hl,f⟩ := coord z ez
  have hc : x+qi a b c ≠ 0 := right_ne_zero_of_mul (e ▸ hy : qi a b k*(x+qi a b c) ≠ 0)
  have hd : x+qi a b d ≠ 0 := right_ne_zero_of_mul (f ▸ hz : qi a b l*(x+qi a b d) ≠ 0)
  rw [e, f, mul_mul_mul_comm (qi a b k) _ (qi a b l) _, ← map_mul,
    Tscale _ _ _ (mul_ne_zero hk hl) (mul_ne_zero hc hd),
    Tscale _ _ _ hk hc, Tscale _ _ _ hl hd, Sm' _ _ _ hk hl,
    add_add_add_comm (S (QuadraticAlgebra.norm x) k) (T x (x+qi a b c))]
  congr 1
  let j := trace x+c+d
  let h := c*d-QuadraticAlgebra.norm x
  have ep : (x+qi a b c)*(x+qi a b d) = qi a b j*x+qi a b h := by
    dsimp [j,h]
    rw [map_add, map_add, map_sub, map_mul, algebraMap_trace_eq_add_star,
      algebraMap_norm_eq_mul_star]
    ring
  rw [Tcalc x _ hx _ _ ep, Tcalc x (x+qi a b c) hx 1 c (by simp),
    Tcalc x (x+qi a b d) hx 1 d (by simp), map_mul]
  apply trProd _ _ _ _ _ _ _ rfl _ _ (Nnz hc) (Nnz hd)
  · simp [j,QuadraticAlgebra.norm_def,trace_def]; ring
  · simp [j,QuadraticAlgebra.norm_def,trace_def]; ring

omit [Fact (∀ r, r^2 ≠ a+b*r)] in
lemma Tstein (x y : (QuadraticAlgebra K a b)) (e : x+y = 1) : T x y = 0 := by
  by_cases hx : x.im = 0
  · rw [scalarQ x hx] at e ⊢
    have f : y = qi a b (1-x.re) := by rw [map_sub, map_one, ← e]; ring
    rw [f, Tleft, QuadraticAlgebra.norm_algebraMap, Ss, Tsq, neg_eq_zero,
      Sa (1-x.re) x.re, sub_add_cancel, So, So, sub_zero, add_zero]
  rw [Tcalc x y hx (-1) 1 (by rw [map_neg, map_one, neg_mul, one_mul, ← e]; ring)]
  simp [trExpr]

end Transfer

/-- The cubic norm calculation works both for the base symbol and for its
quadratic transfer. Only these four identities and exponent three are needed. -/
structure Br (F : Type) [Field F] where
  f : F → F → M
  sw : ∀ x y, f x y = - f y x
  mul : ∀ x y z, y ≠ 0 → z ≠ 0 → f x (y*z) = f x y + f x z
  st : ∀ x y, x+y = 1 → f x y = 0
  zero : ∀ x, f x 0 = 0

namespace Br
variable {F : Type} [Field F] (B : Br F)
lemma same (x : F) : B.f x x = 0 := by
  have h := triple (B.f x x)
  rw [eq_neg_iff_add_eq_zero.mp (B.sw x x), zero_add] at h
  exact h

lemma cube (x y : F) : B.f x (y^3) = 0 := by
  by_cases h : y = 0
  · simp [h, B.zero]
  rw [pow_succ, B.mul _ _ _ (pow_ne_zero _ h) h, pow_two, B.mul _ _ _ h h, triple]

lemma neg (x y : F) : B.f x (-y) = B.f x y := by
  by_cases h : y = 0
  · simp [h]
  have e := B.cube x (-1)
  rw [show (-1 : F)^3 = -1 by ring] at e
  rw [← neg_one_mul y, B.mul _ _ _ (neg_ne_zero.mpr one_ne_zero) h, e, zero_add]

lemma div (x y z : F) (hy : y ≠ 0) (hz : z ≠ 0) :
    B.f x (y/z) = B.f x y - B.f x z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← B.mul _ _ _ (div_ne_zero hy hz) hz, div_mul_cancel₀ _ hz]

lemma add (x y : F) : B.f x y = B.f (x+y) y - B.f (x+y) x := by
  by_cases hx : x = 0
  · rw [hx, zero_add, B.sw 0, B.zero, B.same]; abel
  by_cases hy : y = 0
  · rw [hy, add_zero, B.zero, B.same]; abel
  by_cases h : x+y = 0
  · rw [h, eq_neg_of_add_eq_zero_left h, B.sw (-y), B.neg, B.same,
      B.sw 0 y, B.sw 0 (-y), B.zero, B.zero]; abel
  have e := B.st (x/(x+y)) (y/(x+y)) (by rw [← add_div, div_self h])
  rw [B.div _ _ _ hy h, B.sw _ y, B.div _ _ _ hx h, B.sw (x/(x+y)) (x+y),
    B.div _ _ _ hx h, B.same, B.sw y x, B.sw y (x+y)] at e
  apply sub_eq_zero.mp
  convert e using 1
  abel

lemma bin (a x y : F) (ha : a ≠ 0) : B.f a (x^3+a*y^3) = 0 := by
  by_cases hy : y = 0
  · simp [hy,B.cube]
  have h := B.add (x^3) (a*y^3)
  rw [B.sw (x^3), B.cube, B.cube, B.mul _ _ _ ha (pow_ne_zero _ hy),
    B.cube, add_zero, sub_zero, neg_zero, B.sw _ a, eq_neg_iff_add_eq_zero, zero_add] at h
  exact h

lemma noCube (a b x y : F) (hab : B.f a b ≠ 0) (h : x^3+a*y^3 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨by simpa [hy] using h, hy⟩
  have e : a = -(x/y)^3 := by
    field_simp
    linear_combination h
  exact (hab (by rw [e, B.sw, B.neg, B.cube, neg_zero])).elim

def cub (a x y z : F) := x^3+a*y^3+a^2*z^3-3*a*x*y*z

lemma norm (a b x y z : F) (hab : B.f a b ≠ 0) (h : y ≠ 0 ∨ z ≠ 0) :
    cub a x y z ≠ 0 ∧ B.f a (cub a x y z) = 0 := by
  have ha : a ≠ 0 := fun e => hab (by rw [e, B.sw, B.zero, neg_zero])
  have ht : (-y)^3+a*z^3 ≠ 0 := by
    intro e
    obtain ⟨ey,ez⟩ := B.noCube _ _ _ _ hab e
    simp [neg_eq_zero.mp ey,ez] at h
  have eq : cub a x y z * ((-y)^3+a*z^3) =
      (a*z^2-x*y)^3+a*(x*z-y^2)^3 := by unfold cub; ring
  have hc : cub a x y z ≠ 0 := by
    intro e
    rw [e, zero_mul] at eq
    obtain ⟨h1,h2⟩ := B.noCube _ _ _ _ hab eq.symm
    apply ht
    linear_combination z * h1 + y * h2
  refine ⟨hc, ?_⟩
  have h1 := B.bin a (a*z^2-x*y) (x*z-y^2) ha
  rw [← eq, B.mul _ _ _ hc ht, B.bin _ _ _ ha, add_zero] at h1
  exact h1

/-- Put A = b + a l³. When l+m = u and lm = q we have l³+m³ = u³-3qu.
The decisive factorization is P(A) = -(a/b) N_A(t l, p, m). Its norm factor
contributes zero to the symbol, and the remaining factor gives -{a,b}. -/
lemma liftPair (a b t p l m r : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : B.f a b ≠ 0) (h : p ≠ 0 ∨ m ≠ 0)
    (hr : r*b = b^2+cub a t p (l*m)+b*a*(l^3+m^3)) :
    let A := b+a*l^3
    A ≠ 0 ∧ A^2-r*A+t^3 ≠ 0 ∧ B.f A (A^2-r*A+t^3) = -B.f a b := by
  let A := b+a*l^3
  have hs : B.f A (a/b) = -B.f a b := by
    by_cases hl : l = 0
    · simp only [A, hl, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
      rw [B.div _ _ _ ha hb, B.same, sub_zero, B.sw]
    have e := B.add b (a*l^3)
    rw [B.mul _ _ _ ha (pow_ne_zero _ hl), B.mul _ _ _ ha (pow_ne_zero _ hl),
      B.cube, B.cube, add_zero, add_zero, B.sw b a] at e
    rw [B.div _ _ _ ha hb]
    exact e.symm
  have hn : B.f A (a/b) ≠ 0 := by rw [hs]; exact neg_ne_zero.mpr hab
  have hA : A ≠ 0 := fun e => hn (by rw [e,B.sw,B.zero,neg_zero])
  obtain ⟨hc,he⟩ := B.norm _ _ (t*l) p m hn h
  have eq : A^2-r*A+t^3 = -(a/b)*cub A (t*l) p m := by
    field_simp
    unfold A
    unfold cub at hr ⊢
    linear_combination -(b+a*l^3)*hr
  change A ≠ 0 ∧ A^2-r*A+t^3 ≠ 0 ∧ B.f A (A^2-r*A+t^3) = -B.f a b
  rw [eq, B.mul _ _ _ (neg_ne_zero.mpr (div_ne_zero ha hb)) hc, B.neg, he, add_zero, hs]
  exact ⟨hA, mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ha hb)) hc, rfl⟩
end Br

def baseBr : Br K where
  f := S
  sw := Ss
  mul := Sm'
  st := by intro x y e; rw [Sa, e, So, So, sub_zero]
  zero := Sz'

section
open QuadraticAlgebra
variable {a b : K} [Fact (∀ r, r^2 ≠ a+b*r)]

def extBr : Br (QuadraticAlgebra K a b) where
  f := T
  sw := Tswap
  mul := Tmul
  st := Tstein
  zero := by intro x; simpa using Tright x 0
end
/- ## Descent for the polynomial X² - r X + t³ -/
def Enc (X : M) (t r : K) : Prop :=
  ∃ A U : Kˣ, X = sym3 A U ∧ U.val = A.val ^ 2 - r * A.val + t ^ 3

lemma encS (t r A : K) (hn : S A (A^2-r*A+t^3) ≠ 0) :
    Enc (S A (A^2-r*A+t^3)) t r := by
  have ha : A ≠ 0 := fun h => hn (by rw [h,Sz])
  have hu : A^2-r*A+t^3 ≠ 0 := fun h => hn (by rw [h,Sz'])
  exact ⟨Units.mk0 _ ha, Units.mk0 _ hu, Su (Units.mk0 _ ha) (Units.mk0 _ hu), rfl⟩

lemma Scube (x y : K) : S x (y^3) = 0 := baseBr.cube _ _

lemma trConst (x k c : K) (hx : x ≠ 0) :
    trExpr (x^2) ((k*x+c)^2) k c = S x (k*x+c) + S x (k*x+c) := by
  by_cases hk : k = 0
  · simp [hk,trExpr,Tsq]
  have h := Sa (k*x) c
  rw [Sm _ _ _ hk hx, Sm' _ _ _ hk hx, Ss _ x] at h
  have e : S x (k*x+c) = S k c + S x c - S (k*x+c) c + S (k*x+c) k := by
    rw [h]; abel
  simp only [trExpr, Tsq, e]
  abel

/-- In the quadratic field P(x) = k x + c where k = Tr(x)-r and c = t³-N(x).
For k nonzero the norm of P(x) is k² P(-c/k). As {N(x),c} vanishes, the transfer
simplifies to the required symbol at -c/k. -/
lemma descendExpr (n m k t r : K) (hm0 : m ≠ 0)
    (hm : m = (t^3-n)^2 + (r+k)*k*(t^3-n) + n*k^2)
    (hne : trExpr n m k (t^3-n) ≠ 0) :
    Enc (trExpr n m k (t^3-n)) t r := by
  let c := t^3-n
  have hc0 : S n c = 0 := by
    rw [Sa, show n+c = t^3 by unfold c; ring, Ss (t^3) c, Ss (t^3) n, Scube, Scube]
    abel
  change m = c^2 + (r+k)*k*c + n*k^2 at hm
  change trExpr n m k c ≠ 0 at hne
  change Enc (trExpr n m k c) t r
  by_cases hk : k = 0
  · exact (hne (by simp [trExpr,hc0,hm,hk,Tsq])).elim
  by_cases hc : c = 0
  · have en : n = t^3 := (sub_eq_zero.mp hc).symm
    have sk : S (n*k^2) k = 0 := by
      by_cases hn : n = 0
      · simp [hn]
      rw [Sm _ _ _ hn (pow_ne_zero _ hk), Tsq, Sself, en, Ss, Scube]; abel
    exact (hne (by simp [trExpr, hm, hc, sk])).elim
  let A := -(c/k)
  let U := A^2-r*A+t^3
  have em : m = k^2*U := by
    rw [hm]
    unfold U A
    rw [show t^3 = c+n by unfold c; ring]
    field_simp
    ring
  have hu : U ≠ 0 := by
    intro h
    have ez : m = 0 := by rw [em,h,mul_zero]
    exact hm0 ez
  have e : trExpr n m k c = S A U := by
    unfold trExpr A
    rw [hc0, em, Sm _ _ _ (pow_ne_zero _ hk) hu, Sm _ _ _ (pow_ne_zero _ hk) hu,
      Tsq, Tsq, Sself, Sn, Ss _ U, show S U (c/k) = S U c - S U k from baseBr.div _ _ _ hc hk]
    abel
  rw [e] at hne ⊢
  exact encS _ _ _ hne

lemma doubleEnc (x t r : K) (hx : x ≠ 0) (hy : x^2-r*x+t^3 ≠ 0)
    (hn : S x (x^2-r*x+t^3) + S x (x^2-r*x+t^3) ≠ 0) :
    Enc (S x (x^2-r*x+t^3) + S x (x^2-r*x+t^3)) t r := by
  have h := trConst x (2*x-r) (t^3-x^2) hx
  rw [show (2*x-r)*x+(t^3-x^2) = x^2-r*x+t^3 by ring] at h
  rw [← h] at hn ⊢
  exact descendExpr _ _ _ _ _ (pow_ne_zero _ hy) (by ring) hn

section
open QuadraticAlgebra
variable {a b : K} [Fact (∀ r, r^2 ≠ a+b*r)]

lemma descendQ (x : (QuadraticAlgebra K a b)) (t r : K) (hx : x ≠ 0)
    (hy : x^2-qi a b r*x+qi a b t^3 ≠ 0)
    (hn : T x (x^2-qi a b r*x+qi a b t^3) ≠ 0) :
    Enc (T x (x^2-qi a b r*x+qi a b t^3)) t r := by
  by_cases h : x.im = 0
  · have he : T x (x^2-qi a b r*x+qi a b t^3) =
        S x.re (x.re^2-r*x.re+t^3) + S x.re (x.re^2-r*x.re+t^3) := by
      conv_lhs => rw [scalarQ x h, ← map_pow, ← map_mul, ← map_sub, ← map_pow, ← map_add,
        Tright, QuadraticAlgebra.norm_algebraMap, Tsq]
    rw [he] at hn ⊢
    apply doubleEnc _ _ _ _ _ hn
    · exact fun e => hx (by rw [scalarQ x h, e, map_zero])
    · exact fun e => hy (by rw [scalarQ x h, ← map_pow, ← map_mul, ← map_sub,
                           ← map_pow, ← map_add, e, map_zero])
  let k := trace x-r
  let c := t^3-QuadraticAlgebra.norm x
  let y := x^2-qi a b r*x+qi a b t^3
  have e : y = qi a b k*x+qi a b c := by
    unfold y k c
    rw [map_sub,map_sub,map_pow, algebraMap_trace_eq_add_star, algebraMap_norm_eq_mul_star]
    ring
  have em : QuadraticAlgebra.norm y = c^2+(r+k)*k*c + QuadraticAlgebra.norm x*k^2 := by
    rw [e, show r+k = trace x by unfold k; ring]
    simp [QuadraticAlgebra.norm_def,trace_def]
    ring
  rw [Tcalc x _ h _ _ e] at hn ⊢
  exact descendExpr _ _ _ _ _ (Nnz hy) em hn
end

lemma negEnc {X : M} {t r : K} (h : Enc X t r) (hn : X ≠ 0) : Enc (-X) t r := by
  obtain ⟨x,y,e,ey⟩ := h
  have f : S x.val (x.val^2-r*x.val+t^3) = X := by rw [← ey, Su,e]
  rw [← eq_neg_of_add_eq_zero_left (triple X)]
  apply (show Enc (S x.val (x.val^2-r*x.val+t^3) + S x.val (x.val^2-r*x.val+t^3)) t r →
    Enc (X+X) t r by rw [f]; exact id)
  apply doubleEnc _ _ _ x.ne_zero (by rw [← ey]; exact y.ne_zero)
  rw [f,eq_neg_of_add_eq_zero_left (triple X)]
  exact neg_ne_zero.mpr hn

/-- When P has a root B, recover {B,v} by solving (A-B)/(A-D) = v,
where D is the other root. -/
lemma encRoot (B v t r : K) (hn : S B v ≠ 0) (e : r*B=B^2+t^3) :
    Enc (S B v) t r := by
  have hb : B ≠ 0 := fun h => hn (by rw [h,Sz])
  have hv : v ≠ 0 := fun h => hn (by rw [h,Sz'])
  have hv1 : 1-v ≠ 0 := fun h => hn (by rw [← sub_eq_zero.mp h,So'])
  let D := r-B
  have ed : B*D = t^3 := by unfold D; linear_combination e
  have ez (w : K) : S D w = - S B w ∨ D = 0 := by
    by_cases hd : D = 0
    · exact Or.inr hd
    left
    apply eq_neg_of_add_eq_zero_right
    rw [← Sm _ _ _ hb hd, ed, Ss, Scube, neg_zero]
  have hbd : B ≠ D := by
    intro h
    rcases ez v with he | he
    · have g := triple (S B v)
      rw [← h] at he
      rw [eq_neg_iff_add_eq_zero.mp he,zero_add] at g
      exact hn g
    exact hb (h.trans he)
  let A := (B-v*D)/(1-v)
  have ha : A ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hv1)
    have hd : D ≠ 0 := right_ne_zero_of_mul (h' ▸ hb : v*D ≠ 0)
    have s := (ez v).resolve_right hd
    have f : S B v = S D v := by rw [h',Sm _ _ _ hv hd,Sself,zero_add]
    have g := triple (S B v)
    rw [eq_neg_iff_add_eq_zero.mp (f.trans s),zero_add] at g
    exact hn g
  have he : A-B = v*(A-D) := by unfold A; field_simp; ring
  have hd : A-D ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact hbd ((sub_eq_zero.mp he).symm.trans (sub_eq_zero.mp h))
  have hf : A^2-r*A+t^3 = (A-B)*(A-D) := by rw [← ed]; unfold D; ring
  have eq (w : K) : S A (A-w) = S w (A-w) - S w A := by
    have h := Sa A (-(A-w))
    rw [Sn', Sn',show A + -(A-w) = w by ring] at h
    exact h
  have g : S A (A^2-r*A+t^3) = S B v := by
    rw [hf,Sm' _ _ _ (by rw [he]; exact mul_ne_zero hv hd) hd, eq B, he,
      Sm' _ _ _ hv hd]
    by_cases hz : D = 0
    · rw [hz, sub_zero,Sself]; abel
    rw [eq D,(ez (A-D)).resolve_right hz,(ez A).resolve_right hz]
    abel
  rw [← g] at hn ⊢
  exact encS _ _ _ hn

/- Split X² - u X + q. In the split case we double the negative symbol over K.
In the irreducible case the transfer already doubles a base symbol. Both
computations recover the desired sign since the exponent is three. -/
open QuadraticAlgebra in
lemma encCore (a b t p q u r : K) (hn : S a b ≠ 0)
    (hr : r*b = b^2+norm3 a t p q + b*a*(u^3-3*q*u)) :
    Enc (S a b) t r := by
  have ha : a ≠ 0 := fun h => hn (by rw [h,Sz])
  have hb : b ≠ 0 := fun h => hn (by rw [h,Sz'])
  by_cases hz : p = 0 ∧ q = 0 ∧ u = 0
  · obtain ⟨rfl,rfl,rfl⟩ := hz
    have e : r*b=b^2+t^3 := by simpa [norm3] using hr
    rw [Ss] at hn ⊢
    exact negEnc (encRoot _ _ _ _ (neg_ne_zero.mp hn) e) (neg_ne_zero.mp hn)
  by_cases h : ∃ x : K, x^2 = -q + u*x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨l,m,hq,hu,hm⟩ : ∃ l m : K, q = l*m ∧ u = l+m ∧ (p ≠ 0 ∨ m ≠ 0) := by
      by_cases he : x = 0
      · have hq : q = 0 := by simpa [he] using hx.symm
        exact ⟨0,u,by simp [hq],by simp,by by_contra! H; exact hz ⟨H.1,hq,H.2⟩⟩
      exact ⟨u-x,x,by linear_combination hx,by ring,Or.inr he⟩
    obtain ⟨hA,hU,hs⟩ := baseBr.liftPair a b t p l m r ha hb hn hm (by
      rw [hr,hq,hu]; unfold norm3 Br.cub; ring)
    change S _ _ = -S a b at hs
    have H := doubleEnc (b+a*l^3) t r hA hU (by
      rw [hs,← neg_add,eq_neg_of_add_eq_zero_left (triple (S a b)),neg_neg]; exact hn)
    rw [hs,← neg_add,eq_neg_of_add_eq_zero_left (triple (S a b)),neg_neg] at H
    exact H
  push Not at h
  let _ : Fact (∀ x : K, x^2 ≠ -q + u*x) := ⟨h⟩
  let L := QuadraticAlgebra K (-q) u
  let i := algebraMap K L
  let m : L := QuadraticAlgebra.omega
  let l := i u-m
  have hm : m ≠ 0 := inz (show m.im ≠ 0 from one_ne_zero)
  have hq : i q = l*m := by
    have e : m*m = i (-q) + i u*m := omega_mul_omega_eq_algebraMap
    rw [map_neg] at e
    unfold l
    rw [sub_mul,e]; ring
  have hu : i u = l+m := by unfold l; ring
  have hne : T (i a) (i b) = -S a b := by
    rw [Tright,QuadraticAlgebra.norm_algebraMap,Tsq,eq_neg_of_add_eq_zero_left (triple _)]
  obtain ⟨hA,hU,hs⟩ := extBr.liftPair (i a) (i b) (i t) (i p) l m (i r)
    ((map_ne_zero_iff i QuadraticAlgebra.algebraMap_injective).mpr ha)
    ((map_ne_zero_iff i QuadraticAlgebra.algebraMap_injective).mpr hb)
    (show T (i a) (i b) ≠ 0 by rw [hne]; exact neg_ne_zero.mpr hn) (Or.inr hm) (by
      rw [← map_mul,hr]; unfold norm3 Br.cub
      simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,hq,hu]; ring)
  change T _ _ = -T (i a) (i b) at hs
  rw [hne,neg_neg] at hs
  rw [← hs] at hn ⊢
  exact descendQ _ _ _ hA hU hn

/-- Multiplication in the cubic algebra, in coefficient form. -/
def part0 (a x y z i j k : K) := x*i + a*y*k + a*z*j
def part1 (a x y z i j k : K) := x*j + y*i + a*z*k
def part2 (_a x y z i j k : K) := x*k + y*j + z*i

set_option maxHeartbeats 1200000 in
lemma normProduct (a x y z i j k : K) :
    norm3 a (part0 a x y z i j k) (part1 a x y z i j k) (part2 a x y z i j k) =
    norm3 a x y z * norm3 a i j k := by
  unfold part0 part1 part2 norm3
  ring

def tracePair (a b : Kˣ) (u x y z i j k : K) :=
  b.val * norm3 a.val x y z + (b⁻¹).val * norm3 a.val i j k +
    a.val * (u^3 - 3*part2 a.val x y z i j k*u)

/-- Take the coefficients (t,p,q) of the product of the two cubic-algebra
vectors. Multiplicativity of the norm lets us replace b by b N(x,y,z) and
apply encCore. If the first vector vanishes, use the cubic slot identity. -/
lemma representVec (a b : Kˣ) (hn : sym3 a b ≠ 0) (u x y z i j k : K)
    (hne : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) :
    Enc (sym3 a b) (part0 a.val x y z i j k) (tracePair a b u x y z i j k) := by
  by_cases h : norm3 a.val x y z = 0
  · have ha : of 3 a ≠ 0 := fun e => hn (by unfold sym3; rw [e,zero_mul])
    obtain ⟨rfl,rfl,rfl⟩ := norm3_aniso a ha x y z h
    have hs : sym3 a b⁻¹ = -sym3 a b := by
      unfold sym3
      rw [← one_div,quot_of,of_one,mul_sub,mul_zero,zero_sub]
    have hs' : sym3 a b⁻¹ ≠ 0 := by rw [hs]; exact neg_ne_zero.mpr hn
    obtain ⟨e,f,he,hf⟩ := cubic_slot a b⁻¹ hs' u i j k (by simpa using hne)
    change sym3 a b⁻¹ = sym3 e f at hf
    have eq : tracePair a b u 0 0 0 i j k = e.val := by
      rw [he]
      simp [tracePair,norm3,part2,add_comm]
    have hv : S e.val f.val = -sym3 a b := by rw [Su,← hf,hs]
    rw [eq,show part0 a.val 0 0 0 i j k = 0 by simp [part0],
      ← neg_neg (sym3 a b),← hv]
    have hne' : S e.val f.val ≠ 0 := by rw [hv]; exact neg_ne_zero.mpr hn
    exact negEnc (encRoot _ _ _ _ hne' (by ring)) hne'
  let B := b * Units.mk0 _ h
  have eq : S a.val B.val = sym3 a b := by
    rw [Su]
    unfold B sym3
    rw [of_mul,mul_add,cubic_norm a (Units.mk0 _ h) x y z rfl,add_zero]
  rw [← eq] at hn ⊢
  apply encCore _ _ _ (part1 a.val x y z i j k) (part2 a.val x y z i j k) u _ hn
  rw [normProduct]
  unfold tracePair B
  rw [Units.val_mul,Units.val_mk0,Units.val_inv_eq_inv_val]
  have hb := b.ne_zero
  field_simp

lemma pack {d n : ℕ} (w : Fin n → Fin d → Fin 7) (c : Fin n → K) :
    ∃ f : (Fin d → Fin 7) → K, ∀ x : Fin 7 → K,
      (∑ t, f t * ∏ j, x (t j)) = ∑ i, c i * ∏ j, x (w i j) := by
  classical
  refine ⟨fun t => ∑ i, if t = w i then c i else 0, fun x => ?_⟩
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

set_option maxHeartbeats 1600000 in
lemma makeForms (a b : Kˣ) :
    ∃ F : Forms, ∀ v : Fin 7 → K,
      value F v 0 = part0 a.val (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∧
      value F v 1 = tracePair a b (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  obtain ⟨f,hf⟩ := pack (d := 2) (n := 3) ![![1,4],![2,6],![3,5]] ![1,a.val,a.val]
  let A := a.val
  let B := b.val
  let D := (b⁻¹).val
  let w : Fin 12 → Fin 3 → Fin 7 :=
    ![fun _ => 1,fun _ => 2,fun _ => 3,![1,2,3],fun _ => 4,fun _ => 5,fun _ => 6,
      ![4,5,6],fun _ => 0,![1,6,0],![2,5,0],![3,4,0]]
  let c : Fin 12 → K :=
    ![B,B*A,B*A^2,-3*B*A,D,D*A,D*A^2,-3*D*A,A,-3*A,-3*A,-3*A]
  obtain ⟨g,hg⟩ := pack w c
  let F : Forms := fun j => Fin.cases (motive := fun j : Fin 2 => Words j → K)
    f (fun k => Fin.cases (motive := fun k : Fin 1 => Words k.succ → K) g
      (fun i => Fin.elim0 i) k) j
  refine ⟨F, fun v => ⟨?_,?_⟩⟩
  · change (∑ t, f t * ∏ j, v (t j)) = _
    rw [hf]
    simp [part0,Fin.sum_univ_succ,Fin.prod_univ_succ]
    ring
  · change (∑ t, g t * ∏ j, v (t j)) = _
    rw [hg]
    simp [tracePair,part2,norm3,w,c,A,B,D,Fin.sum_univ_succ,Fin.prod_univ_succ]
    ring

theorem representations (a b : Kˣ) (hn : sym3 a b ≠ 0) : ∃ F, Represents F (sym3 a b) := by
  obtain ⟨F,hF⟩ := makeForms a b
  refine ⟨F, fun v hv => ?_⟩
  rw [(hF v).1,(hF v).2]
  apply representVec a b hn
  by_contra! h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  exact hv (by funext i; fin_cases i <;> simp [h0,h1,h2,h3,h4,h5,h6])

end AstraMilnorK
end

theorem OMA.solution :
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1.H1 := by
  exact AstraMilnorK.of_representing_forms AstraMilnorK.representations
