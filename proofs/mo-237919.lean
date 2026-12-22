import OMAStatements.S_mo_237919
import Mathlib

namespace OMA.S_mo_237919

open Cardinal in
/-- A two-step tower with enough independent poles, still of cardinality continuum. -/
theorem field_exists : ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Algebra ℂ F)
    (_ : Algebra F K) (_ : IsAlgClosed K) (X : F) (Y : K),
    Transcendental ℂ X ∧ Transcendental F Y ∧ Nonempty (Kˣ ↪ ℂ) := by
  let F := RatFunc ℂ
  let K := AlgebraicClosure (RatFunc F)
  have inj (M : Type) [Field M] : Function.Injective (algebraMap M (AlgebraicClosure M)) :=
    (algebraMap M (AlgebraicClosure M)).injective
  refine ⟨F, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    RatFunc.X, algebraMap (RatFunc F) K RatFunc.X, RatFunc.transcendental_X, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff (inj (RatFunc F))).mpr
      RatFunc.transcendental_X
  · have rat (L : Type) [Field L] [Infinite L] : Cardinal.mk (RatFunc L) ≤ Cardinal.mk L := by
      rw [IsFractionRing.cardinalMk (Polynomial L) (RatFunc L)]
      exact Polynomial.cardinalMk_le_max.trans (max_le le_rfl (aleph0_le_mk L))
    have ac (M : Type) [Field M] : Cardinal.mk (AlgebraicClosure M) ≤ max (Cardinal.mk M) aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max M (AlgebraicClosure M)
    have h : Cardinal.mk K ≤ Cardinal.mk ℂ := by
      apply (ac (RatFunc F)).trans
      exact max_le ((rat F).trans (rat ℂ)) (aleph0_le_mk ℂ)
    exact (mk_le_of_injective (Units.val_injective (α := K))).trans h


/-- Any prescribed value at one extends to a character, since the unit group
of an algebraically closed field is divisible. -/
theorem char_exists {F K : Type} [Field F] [CharZero F] [Field K] [IsAlgClosed K]
    (v : Kˣ) : ∃ L : F →+ Additive Kˣ, L 1 = Additive.ofMul v := by
  let _ : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : K) (Nat.pos_of_ne_zero hn)
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zero_pow hn] at hx
      exact a.toMul.ne_zero hx.symm
    refine ⟨Additive.ofMul (Units.mk0 x hx0), ?_⟩
    apply Additive.toMul.injective
    change (Units.mk0 x hx0) ^ n = a.toMul
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hx)
  let _ : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨L, hL⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    (Int.castAddHom F) Int.cast_injective (zmultiplesHom _ (Additive.ofMul v))
  refine ⟨L, ?_⟩
  simpa using DFunLike.congr_fun hL (1 : ℤ)

/-- Split the linear combination map of the independent simple fractions.
The resulting coordinate projection lets the prescribed characters act on
each summand, after dividing the input by the common numerator. -/
theorem char_lift {F K : Type} [Field F] [Field K] [Algebra F K]
    (Y : K) (hY : Transcendental F Y) (L : F → F →+ Additive Kˣ) :
    ∃ E : K →+ Additive Kˣ, ∀ b c : F,
      E (algebraMap F K c * (Y / (Y - algebraMap F K b))) = L b c := by
  have hne : Y ≠ 0 := fun h => hY (by rw [h]; exact isAlgebraic_zero)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp hY.linearIndependent_sub_inv)
  refine ⟨(Finsupp.liftAddHom L).comp (g.toAddMonoidHom.comp (AddMonoidHom.mulLeft Y⁻¹)), ?_⟩
  intro b c
  have coord := DFunLike.congr_fun hg (Finsupp.single b c)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, Algebra.smul_def,
    LinearMap.id_apply] at coord
  change Finsupp.liftAddHom L (g (Y⁻¹ * (algebraMap F K c * (Y / (Y - algebraMap F K b))))) = _
  rw [div_eq_mul_inv, mul_left_comm, inv_mul_cancel_left₀ hne, coord,
    Finsupp.liftAddHom_apply_single]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/mo-306413.lean#L1885-L1893 (via LTS Wiki)
lemma transcendental_affine {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (htr : Transcendental K x) {c d : K} (hc : c ≠ 0) :
    Transcendental K (algebraMap K L c * x + algebraMap K L d) := by
  intro halg
  apply htr
  have hx : x = algebraMap K L c⁻¹ * ((algebraMap K L c * x + algebraMap K L d) - algebraMap K L d) := by
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [hx]
  exact (isAlgebraic_algebraMap _).mul (halg.sub (isAlgebraic_algebraMap _))

theorem poles_inj {F : Type} [Field F] [CharZero F] [Algebra ℂ F] (X : F)
    (hX : Transcendental ℂ X) :
    Function.Injective (fun p : ℕ × ℂ => (p.1 : F) * X + algebraMap ℂ F p.2) := by
  rintro ⟨m, a⟩ ⟨n, b⟩ h
  change (m : F) * X + algebraMap ℂ F a = (n : F) * X + algebraMap ℂ F b at h
  have hmn : m = n := by
    by_contra hne
    have hc : (m : ℂ) - n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    apply transcendental_affine hX (d := a - b) hc
    rw [map_sub, map_natCast, map_natCast, map_sub,
      show ((m : F) - n) * X + (algebraMap ℂ F a - algebraMap ℂ F b) = 0 by
        linear_combination h]
    exact isAlgebraic_zero
  subst n
  have hab := (algebraMap ℂ F).injective (add_left_cancel h)
  exact Prod.ext rfl hab

theorem poles_ne {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F]
    (Y : K) (hY : Transcendental F Y) :
    (∀ c, Y - algebraMap F K c ≠ 0) ∧
    (∀ c d, 2 * (Y - algebraMap F K c) ≠ algebraMap F K d) ∧
    (∀ c d, 2 * (Y - algebraMap F K c) ≠ Y - algebraMap F K d) := by
  have outside (c : F) : Y ≠ algebraMap F K c := by
    intro he
    apply hY
    rw [he]
    exact isAlgebraic_algebraMap c
  refine ⟨fun c => sub_ne_zero.mpr (outside c), ?_, ?_⟩
  · intro c d h
    apply transcendental_affine hY (d := -(2*c)) (two_ne_zero (α := F))
    rw [map_neg, map_mul, map_ofNat, ← sub_eq_add_neg, ← mul_sub, h]
    exact isAlgebraic_algebraMap d
  · intro c d h
    apply outside (2*c - d)
    rw [map_sub, map_mul, map_ofNat]
    linear_combination h


/-- Choose logarithms on the whole field, fixing the complex branch first.
The doubled arguments are disjoint from both the complex field and the
original arguments, so their logarithms can be shifted independently. -/
theorem log_exists {K : Type} [Field K] [CharZero K] {ι : Type}
    (j : ℂ →+* K) (E : K → K) (hE : ∀ x y, E (x + y) = E x * E y)
    (he : ∀ z, E (j z) = j (Complex.exp z))
    (hs : ∀ y, y ≠ 0 → ∃ x, E x = y) (w : K) (hw : ∀ z, E (w * j z) = 1)
    (a : ι → K) (ha : Function.Injective a) (h0 : ∀ i, a i ≠ 0)
    (h1 : ∀ i z, 2 * a i ≠ j z) (h2 : ∀ i i', 2 * a i ≠ a i') (f : ι → ℂ) :
    ∃ L : K → K, (∀ z, L (j z) = j (Complex.log z)) ∧
      (∀ y, y ≠ 0 → E (L y) = y) ∧
      ∀ i, L (2 * a i) = L (a i) + j (Complex.log 2) + w * j (f i) := by
  classical
  choose! R hR using hs
  let B := Function.extend j (fun z => j (Complex.log z)) R
  have base (y : K) (hy : y ≠ 0) : E (B y) = y := by
    by_cases h : ∃ z, j z = y
    · obtain ⟨z, rfl⟩ := h
      have hz : z ≠ 0 := fun e => hy (e ▸ map_zero j)
      rw [show B (j z) = j (Complex.log z) from j.injective.extend_apply _ _ z,
          he, Complex.exp_log hz]
    · rw [show B y = R y from Function.extend_apply' _ _ _ h]
      exact hR y hy
  let d := fun i => 2 * a i
  have hd : Function.Injective d :=
    fun _ _ h => ha (mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) h)
  let g := fun i => B (a i) + j (Complex.log 2) + w * j (f i)
  refine ⟨Function.extend d g B, ?_, ?_, ?_⟩
  · intro z
    rw [Function.extend_apply' _ _ _ (fun ⟨i,e⟩ => h1 i z e)]
    exact j.injective.extend_apply _ _ z
  · intro y hy
    by_cases h : ∃ i, d i = y
    · obtain ⟨i, rfl⟩ := h
      rw [hd.extend_apply]
      unfold g d
      rw [hE, hw, mul_one, hE, base _ (h0 i), he, Complex.exp_log (by norm_num)]
      rw [map_ofNat, mul_comm]
    · rw [Function.extend_apply' _ _ _ h]
      exact base y hy
  · intro i
    rw [show 2 * a i = d i from rfl, hd.extend_apply,
        Function.extend_apply' _ _ _ (fun ⟨k,e⟩ => h2 k i e)]

/-- On the summand for the pole zero, the character is complex exponential
after projecting the coefficient field onto its line of constants.
The kernel of this projection also supplies a complex line of periods. -/
theorem base_character {F K : Type} [Field F] [Field K] [Algebra ℂ F]
    (X : F) (hX : Transcendental ℂ X) (j : ℂ →+* K) :
    ∃ (L : F →+ Additive Kˣ) (w : F), w ≠ 0 ∧
      (∀ z, ((L (algebraMap ℂ F z)).toMul : K) = j (Complex.exp z)) ∧
      ∀ z, ((L (w * algebraMap ℂ F z)).toMul : K) = 1 := by
  let m := Algebra.linearMap ℂ F
  obtain ⟨p, hp⟩ := m.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℂ F).injective)
  have hpm (z : ℂ) : p (algebraMap ℂ F z) = z := DFunLike.congr_fun hp z
  let L : F →+ Additive Kˣ :=
    { toFun := fun x => Additive.ofMul (Units.mk0 (j (Complex.exp (p x)))
        ((map_ne_zero_iff j j.injective).mpr (Complex.exp_ne_zero _)))
      map_zero' := by
        apply Additive.toMul.injective
        apply Units.ext
        change j (Complex.exp (p 0)) = 1
        simp
      map_add' := by
        intro x y
        apply Additive.toMul.injective
        apply Units.ext
        change j (Complex.exp (p (x+y))) = j (Complex.exp (p x)) * j (Complex.exp (p y))
        simp [Complex.exp_add] }
  let w := X - algebraMap ℂ F (p X)
  have hw : w ≠ 0 := by
    intro h
    exact hX ((sub_eq_zero.mp h).symm ▸ isAlgebraic_algebraMap (p X))
  refine ⟨L, w, hw, ?_, ?_⟩
  · intro z
    change j (Complex.exp (p (algebraMap ℂ F z))) = _
    rw [hpm]
  · intro z
    change j (Complex.exp (p (w * algebraMap ℂ F z))) = 1
    rw [mul_comm, ← Algebra.smul_def, map_smul]
    simp [w, hpm]

/-- Interpolate arbitrary nonzero values at distinct nonconstant simple
fractions. Multiplication by the common numerator makes the pole at zero
represent the line of constants. -/
theorem interpolate {F K : Type} [Field F] [CharZero F] [Field K] [Algebra ℂ F]
    [Algebra F K] [IsAlgClosed K] {I : Type} (X : F) (hX : Transcendental ℂ X)
    (Y : K) (hY : Transcendental F Y) (b : I → F) (hb : Function.Injective b)
    (h0 : ∀ i, b i ≠ 0) (v : I → Kˣ) :
    let j := (algebraMap F K).comp (algebraMap ℂ F)
    ∃ (E : K → K) (w : K), w ≠ 0 ∧
      (∀ x y, E (x + y) = E x * E y) ∧ (∀ x, E x ≠ 0) ∧
      (∀ z, E (j z) = j (Complex.exp z)) ∧
      (∀ z, E (w * j z) = 1) ∧
      ∀ i, E (Y / (Y - algebraMap F K (b i))) = (v i : K) := by
  classical
  intro j
  obtain ⟨M, t, ht, hM, hMt⟩ := base_character X hX j
  choose C hC using fun i => char_exists (F := F) (v i)
  let A := Function.extend b C (fun _ => M)
  obtain ⟨T, hT⟩ := char_lift Y hY A
  have hY0 : Y ≠ 0 := fun h => hY (by rw [h]; exact isAlgebraic_zero)
  have hbase (c : F) : T (algebraMap F K c) = M c := by
    have he : A 0 = M := Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => h0 i hi)
    simpa only [he, map_zero, sub_zero, div_self hY0, mul_one] using hT 0 c
  refine ⟨fun x => ((T x).toMul : K), algebraMap F K t,
    (map_ne_zero_iff _ (algebraMap F K).injective).mpr ht, ?_, fun x => (T x).toMul.ne_zero,
    ?_, ?_, ?_⟩
  · intro x y
    exact congrArg (fun a : Additive Kˣ => (a.toMul : K)) (map_add T x y)
  · intro z
    dsimp only [j, RingHom.comp_apply]
    rw [hbase]
    exact hM z
  · intro z
    dsimp only [j, RingHom.comp_apply]
    rw [← map_mul, hbase]
    exact hMt z
  · intro i
    have hi : T (Y / (Y - algebraMap F K (b i))) = Additive.ofMul (v i) := by
      simpa only [A, map_one, one_mul, hb.extend_apply, hC] using hT (b i) 1
    exact congrArg (fun a : Additive Kˣ => (a.toMul : K)) hi

/-- The same field supports any two specified countable families. Write
a(n,z) = Y - ((n+1)X + z). Reserve n = 0 to make the exponential onto the
unit group. The forward expression is Y - E(Y / a(n+1,z)). In the reverse
direction the difference L(2a(n,z)) - L(a(n,z)) - log 2 is a known nonzero
period times the requested value. -/
theorem encode (f g : ℕ → ℂ → ℂ) :
    ∃ (K : Type) (_ : Field K) (j : ℂ →+* K) (E L : K → K),
      (∀ x y, E (x + y) = E x * E y) ∧
      (∀ x, E x ≠ 0) ∧ (∀ y, y ≠ 0 → E (L y) = y) ∧
      (∀ z, E (j z) = j (Complex.exp z)) ∧
      (∀ z, L (j z) = j (Complex.log z)) ∧
      (∀ n D, ClosedForm j E Set.univ D (f n)) ∧
      (∀ n D, ClosedForm j L {x | x ≠ 0} D (g n)) := by
  classical
  obtain ⟨F, K, hF, hK, hCF, hFK, hAC, X, Y, hX, hY, ⟨u⟩⟩ := field_exists
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let j := (algebraMap F K).comp (algebraMap ℂ F)
  let b : ℕ × ℂ → F := fun i => ((i.1 + 1 : ℕ) : F) * X + algebraMap ℂ F i.2
  have hb : Function.Injective b := by
    rintro ⟨n, z⟩ ⟨m, t⟩ h
    have eq : (n+1, z) = (m+1, t) := poles_inj X hX h
    simpa using eq
  have hb0 (i) : b i ≠ 0 := by
    intro h
    have eq : (i.1+1, i.2) = (0, (0 : ℂ)) := by
      apply poles_inj X hX
      simpa [b] using h
    exact Nat.succ_ne_zero i.1 (congrArg Prod.fst eq)
  obtain ⟨hz, hd, hd'⟩ := poles_ne Y hY
  let a := fun i => Y - algebraMap F K (b i)
  have ha : Function.Injective a :=
    fun _ _ h => hb ((algebraMap F K).injective (sub_right_injective h))
  have ha0 (i) : a i ≠ 0 := hz (b i)
  have form (op : K → K) (S : Set K) (D : Set ℂ) (n : ℕ) :
      Formula j op S D (fun z => a (n, z)) := by
    let c := algebraMap F K (((n + 1 : ℕ) : F) * X)
    have eq : (fun z => a (n, z)) = (fun z => Y - (c + j z)) := by
      funext z
      simp only [a, b, c, j, map_add, RingHom.comp_apply]
    rw [eq]
    exact .sub (.const Y) (.add (.const c) .input)
  let v : ℕ × ℂ → Kˣ := fun i => match i.1 with
    | 0 => Function.invFun u i.2
    | n+1 => Units.mk0 (Y - j (f n i.2)) (hz _)
  obtain ⟨E, w, hw, hE, hE0, he, hwE, hv⟩ := interpolate X hX Y hY b hb hb0 v
  have onto (y : K) (hy : y ≠ 0) : ∃ x, E x = y := by
    let t := Units.mk0 y hy
    refine ⟨Y / a (0, u t), (hv (0, u t)).trans ?_⟩
    exact congrArg Units.val (Function.leftInverse_invFun u.injective t)
  obtain ⟨L, hL, hinv, hvalue⟩ := log_exists j E hE he onto w hwE a ha ha0
    (fun i z => hd (b i) (algebraMap ℂ F z)) (fun i k => hd' (b i) (b k))
    (fun i => g i.1 i.2)
  refine ⟨K, hK, j, E, L, hE, hE0, hinv, he, hL, ?_, ?_⟩
  · intro n D
    refine ⟨fun z => Y - E (Y / a (n+1, z)), ?_, ?_⟩
    · exact .sub (.const Y)
        (.apply (.div (.const Y) (form E _ D (n+1)) (fun z _ => ha0 _))
          (fun _ _ => Set.mem_univ _))
    · intro z _
      have H : E (Y / a (n+1, z)) = Y - j (f n z) := hv (n+1, z)
      dsimp only
      rw [H, sub_sub_cancel]
  · intro n D
    refine ⟨fun z => (L (2 * a (n,z)) - (L (a (n,z)) + j (Complex.log 2))) / w, ?_, ?_⟩
    · have A := form L {x | x ≠ 0} D n
      exact .div (.sub (.apply (.mul (.const 2) A)
        (fun z _ => mul_ne_zero two_ne_zero (ha0 _)))
        (.add (.apply A (fun z _ => ha0 _)) (.const _))) (.const w) (fun _ _ => hw)
    · intro z _
      dsimp only
      rw [hvalue, add_sub_cancel_left, mul_div_cancel_left₀ _ hw]

end OMA.S_mo_237919

open OMA.S_mo_237919

theorem OMA.solution : type_of% @OMA.S_mo_237919.main := by
  let f : ℕ → ℂ → ℂ
    | 0 => Complex.log
    | 1 => arcSin
    | 2 => arcCos
    | _ => Complex.arctan
  let g : ℕ → ℂ → ℂ
    | 0 => Complex.exp
    | 1 => Complex.sin
    | 2 => Complex.cos
    | _ => Complex.tan
  obtain ⟨K, hK, j, E, L, ha, hn, hi, he, hl, hf, hg⟩ := encode f g
  exact ⟨K, hK, j, E, L, ha, hn, hi, he, fun z _ => hl z,
    hf 0 _, hf 1 _, hf 2 _, hf 3 _, hg 0 _, hg 1 _, hg 2 _, hg 3 _⟩
