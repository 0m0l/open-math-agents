import OMAStatements.S_mo_256318

open scoped TensorProduct
open OMA.S_mo_256318

namespace OMA.P_mo_256318

universe u v

/-! ### Part 1: Every field of finite type over `ℤ` is finite of prime characteristic -/

section FiniteFieldOfFiniteType

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ hJ => Or.inl hJ, ?_⟩
    symm
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    let M : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hM_max : M.IsMaximal := by
      have : Fact (Nat.Prime p) := ⟨hp⟩
      exact PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hxM : x ∈ M := (sInf_le hM_max : sInf {J : Ideal ℤ | J.IsMaximal} ≤ M) hx
    rw [Ideal.mem_span_singleton] at hxM
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hxM
    have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hne
    have hple : p ≤ x.natAbs := Nat.le_of_dvd hpos hdvd
    omega
  · have hmax : P.IsMaximal := hP.isMaximal h0
    exact ⟨{P}, by rintro J rfl; exact Or.inl hmax, by simp⟩

private lemma not_charZero_of_isIntegral_int (F : Type*) [Field F] [Algebra ℤ F]
    (hint : Algebra.IsIntegral ℤ F) :
    ¬ CharZero F := by
  intro hcz
  obtain ⟨P, hP_monic, hP_eval⟩ := hint.isIntegral ((2 : F)⁻¹)
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have h2mul : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  let m := P.natDegree
  have hP_eq : Polynomial.eval₂ (algebraMap ℤ F) ((2 : F)⁻¹) P =
      ((2 : F)⁻¹) ^ m + ∑ i ∈ Finset.range m, (P.coeff i : F) * ((2 : F)⁻¹) ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
    · simp [m, hP_monic.leadingCoeff]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_intCast]
  rw [hP_eq] at hP_eval
  have hmul : (2 : F) ^ m * (((2 : F)⁻¹) ^ m +
      ∑ i ∈ Finset.range m, (P.coeff i : F) * ((2 : F)⁻¹) ^ i) = 0 := by
    rw [hP_eval, mul_zero]
  rw [mul_add, ← mul_pow, h2mul, one_pow, Finset.mul_sum] at hmul
  have hsum : ∑ i ∈ Finset.range m, (2 : F) ^ m * ((P.coeff i : F) * ((2 : F)⁻¹) ^ i) =
      (2 : F) * ((∑ i ∈ Finset.range m, P.coeff i * (2 : ℤ) ^ (m - i - 1) : ℤ) : F) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hsplit : m = (m - i - 1) + 1 + i := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_add, pow_one]
    push_cast
    have hpow : (2 : F) ^ i * ((2 : F)⁻¹) ^ i = 1 := by
      rw [← mul_pow, h2mul, one_pow]
    calc ((2 : F) ^ (m - i - 1) * 2 * (2 : F) ^ i) * ((P.coeff i : F) * ((2 : F)⁻¹) ^ i)
        = (2 : F) * ((P.coeff i : F) * (2 : F) ^ (m - i - 1)) * ((2 : F) ^ i * ((2 : F)⁻¹) ^ i) := by
          ring
      _ = (2 : F) * ((P.coeff i : F) * (2 : F) ^ (m - i - 1)) := by rw [hpow, mul_one]
  rw [hsum] at hmul
  let N : ℤ := ∑ i ∈ Finset.range m, P.coeff i * (2 : ℤ) ^ (m - i - 1)
  have hcast : ((1 + 2 * N : ℤ) : F) = 0 := by
    push_cast
    exact hmul
  have hzero : (1 + 2 * N : ℤ) = 0 := by
    exact_mod_cast hcast
  omega

private lemma finite_and_charP_of_finiteType_int (F : Type*) [Field F] [Algebra ℤ F]
    [Algebra.FiniteType ℤ F] :
    Finite F ∧ ∃ p : ℕ, Nat.Prime p ∧ CharP F p := by
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hfinZ : @Module.Finite ℤ F _ _ Algebra.toModule :=
    finite_of_finite_type_of_isJacobsonRing ℤ F
  have hintZ : Algebra.IsIntegral ℤ F := @Algebra.IsIntegral.of_finite ℤ F _ _ _ hfinZ
  have hncz : ¬ CharZero F := not_charZero_of_isIntegral_int F hintZ
  let p := ringChar F
  have hp_char : CharP F p := ringChar.charP F
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hncz
    have : CharP F 0 := h0 ▸ hp_char
    exact CharP.charP_to_charZero F
  have hp_prime : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero F p with hp | h0
    · exact hp
    · exact (hp_ne h0).elim
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨T, hT⟩ := @Module.Finite.fg_top ℤ F _ _ Algebra.toModule hfinZ
  let f : (T → ZMod p) → F := fun c => ∑ t : T, c t • (t : F)
  have hf_surj : Function.Surjective f := by
    intro x
    have hx : x ∈ @Submodule.span ℤ F _ _ Algebra.toModule (T : Set F) := by rw [hT]; trivial
    rw [@Submodule.mem_span_finset ℤ F _ _ Algebra.toModule] at hx
    obtain ⟨g, -, hg⟩ := hx
    refine ⟨fun t => (g t : ZMod p), ?_⟩
    simp only [f, ← hg]
    rw [← Finset.sum_attach T (fun t => @HSMul.hSMul ℤ F F (@instHSMul ℤ F (@Algebra.toSMul ℤ F _ _ _)) (g t) t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.smul_def, map_intCast, @Algebra.smul_def ℤ F _ _ _, eq_intCast]
  exact ⟨Finite.of_surjective f hf_surj, p, hp_prime, hp_char⟩

end FiniteFieldOfFiniteType

/-! ### Part 2: Serre's finite-field unipotency theorem for polynomial group actions -/

section Unipotency

private noncomputable def liftMvPoly {k : Type u} [Field k] {σ : Type*}
    (A : Subalgebra ℤ k) (p : MvPolynomial σ k)
    (hp : ∀ m ∈ p.support, p.coeff m ∈ A) : MvPolynomial σ A :=
  ∑ m ∈ p.support.attach, MvPolynomial.monomial m.1 ⟨p.coeff m.1, hp m.1 m.2⟩

private lemma map_liftMvPoly {k : Type u} [Field k] {σ : Type*}
    (A : Subalgebra ℤ k) (p : MvPolynomial σ k)
    (hp : ∀ m ∈ p.support, p.coeff m ∈ A) :
    MvPolynomial.map (algebraMap A k) (liftMvPoly A p hp) = p := by
  unfold liftMvPoly
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  rw [← Finset.sum_attach p.support (fun m => MvPolynomial.monomial m (p.coeff m))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private structure PolyGroup (n : ℕ) (F : Type*) where
  val : Fin n → F

private lemma eval₂_bind₁ {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : τ → S) (h : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ f g (MvPolynomial.bind₁ h p) =
    MvPolynomial.eval₂ f (fun i => MvPolynomial.eval₂ f g (h i)) p :=
  MvPolynomial.eval₂Hom_bind₁ f g h p

private lemma hom_eval {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : σ → R) (p : MvPolynomial σ R) :
    f (MvPolynomial.eval g p) = MvPolynomial.eval₂ f (f ∘ g) p :=
  (MvPolynomial.hom_eval₂ p (RingHom.id R) f g).trans (by rw [RingHom.comp_id]; rfl)

private lemma false_of_poly_rep_over_finite_field
    {A F : Type*} [CommRing A] [Field F] [Finite F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {n d : ℕ} (π : A →+* F)
    (μA : Fin n → MvPolynomial (Fin n ⊕ Fin n) A)
    (εA : Fin n → A)
    (ιA : Fin n → MvPolynomial (Fin n) A)
    (MA : Fin d → Fin d → MvPolynomial (Fin n) A)
    (gA : Fin n → A) (vA : Fin d → A) (lamA invLamA invV0A : A) (j₀ : Fin d)
    (hinv_lamA : invLamA * (lamA - 1) = 1)
    (hinv_v0A : invV0A * vA j₀ = 1)
    (heigA : ∀ r : Fin d, ∑ s : Fin d, MvPolynomial.eval gA (MA r s) * vA s = lamA * vA r)
    (hMA_one : ∀ r s : Fin d, MvPolynomial.eval εA (MA r s) = if r = s then 1 else 0)
    (hassocA : ∀ i : Fin n,
      MvPolynomial.bind₁
        (Sum.elim (fun j => MvPolynomial.rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (μA j))
                  (fun j => MvPolynomial.X (Sum.inr (Sum.inr j)))) (μA i) =
      MvPolynomial.bind₁
        (Sum.elim (fun j => MvPolynomial.X (Sum.inl j))
                  (fun j => MvPolynomial.rename Sum.inr (μA j))) (μA i))
    (hone_mulA : ∀ i : Fin n,
      MvPolynomial.bind₁ (Sum.elim (fun j => MvPolynomial.C (εA j)) MvPolynomial.X) (μA i) =
      MvPolynomial.X i)
    (hmul_oneA : ∀ i : Fin n,
      MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (εA j))) (μA i) =
      MvPolynomial.X i)
    (hinv_mulA : ∀ i : Fin n,
      MvPolynomial.bind₁ (Sum.elim ιA MvPolynomial.X) (μA i) = MvPolynomial.C (εA i))
    (hMA_mul : ∀ r t : Fin d,
      MvPolynomial.bind₁ μA (MA r t) =
      ∑ s : Fin d, MvPolynomial.rename Sum.inl (MA r s) * MvPolynomial.rename Sum.inr (MA s t)) :
    False := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let mulF : PolyGroup n F → PolyGroup n F → PolyGroup n F := fun x y =>
    ⟨fun i => MvPolynomial.eval₂ π (Sum.elim x.val y.val) (μA i)⟩
  let oneF : PolyGroup n F := ⟨fun i => π (εA i)⟩
  let invF : PolyGroup n F → PolyGroup n F := fun x =>
    ⟨fun i => MvPolynomial.eval₂ π x.val (ιA i)⟩
  have hmulF_assoc : ∀ x y z : PolyGroup n F, mulF (mulF x y) z = mulF x (mulF y z) := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    simp only [mulF, PolyGroup.mk.injEq]
    funext i
    have h := congrArg (MvPolynomial.eval₂ π (Sum.elim x (Sum.elim y z))) (hassocA i)
    simp only [eval₂_bind₁] at h
    convert h using 2 <;> funext t <;> rcases t with j | j
    · simp only [Sum.elim_inl, MvPolynomial.eval₂_rename]
      congr 1; funext u; rcases u with l | l <;> rfl
    · simp
    · simp
    · simp only [Sum.elim_inr, MvPolynomial.eval₂_rename]
      rfl
  have hone_mulF : ∀ x : PolyGroup n F, mulF oneF x = x := by
    rintro ⟨x⟩
    simp only [mulF, oneF, PolyGroup.mk.injEq]
    funext i
    have h := congrArg (MvPolynomial.eval₂ π x) (hone_mulA i)
    simp only [eval₂_bind₁, MvPolynomial.eval₂_X] at h
    convert h using 2
    funext t; rcases t with j | j <;> simp
  have hmul_oneF : ∀ x : PolyGroup n F, mulF x oneF = x := by
    rintro ⟨x⟩
    simp only [mulF, oneF, PolyGroup.mk.injEq]
    funext i
    have h := congrArg (MvPolynomial.eval₂ π x) (hmul_oneA i)
    simp only [eval₂_bind₁, MvPolynomial.eval₂_X] at h
    convert h using 2
    funext t; rcases t with j | j <;> simp
  have hinv_mulF : ∀ x : PolyGroup n F, mulF (invF x) x = oneF := by
    rintro ⟨x⟩
    simp only [mulF, invF, oneF, PolyGroup.mk.injEq]
    funext i
    have h := congrArg (MvPolynomial.eval₂ π x) (hinv_mulA i)
    simp only [eval₂_bind₁, MvPolynomial.eval₂_C] at h
    convert h using 2
    funext t; rcases t with j | j <;> simp
  let _ : Group (PolyGroup n F) :=
    { mul := mulF
      mul_assoc := hmulF_assoc
      one := oneF
      one_mul := hone_mulF
      mul_one := hmul_oneF
      inv := invF
      inv_mul_cancel := hinv_mulF }
  let _ : Fintype (PolyGroup n F) :=
    Fintype.ofEquiv (Fin n → F)
      { toFun := PolyGroup.mk
        invFun := PolyGroup.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨_⟩ => rfl }
  let r : ℕ := Module.finrank (ZMod p) F
  have hcardF : Fintype.card F = p ^ r := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    simpa [r, ZMod.card] using this
  have hcardG : Fintype.card (PolyGroup n F) = p ^ (r * n) := by
    rw [Fintype.card_of_bijective (f := PolyGroup.val)
      ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg PolyGroup.mk h, fun x => ⟨⟨x⟩, rfl⟩⟩]
    rw [Fintype.card_fun, hcardF, Fintype.card_fin, ← pow_mul]
  let matF : PolyGroup n F →* Matrix (Fin d) (Fin d) F :=
    { toFun := fun x => Matrix.of fun a b => MvPolynomial.eval₂ π x.val (MA a b)
      map_one' := by
        ext a b
        have h := congrArg π (hMA_one a b)
        rw [hom_eval] at h
        change MvPolynomial.eval₂ π (fun i => π (εA i)) (MA a b) = (1 : Matrix (Fin d) (Fin d) F) a b
        simpa [Matrix.one_apply, Function.comp_def] using h
      map_mul' := fun x y => by
        ext a b
        have h := congrArg (MvPolynomial.eval₂Hom π (Sum.elim x.val y.val)) (hMA_mul a b)
        rw [MvPolynomial.eval₂Hom_bind₁, map_sum] at h
        change MvPolynomial.eval₂ π (fun i => MvPolynomial.eval₂ π (Sum.elim x.val y.val) (μA i))
          (MA a b) = ∑ s : Fin d, MvPolynomial.eval₂ π x.val (MA a s) *
            MvPolynomial.eval₂ π y.val (MA s b)
        change MvPolynomial.eval₂ π (fun i => MvPolynomial.eval₂ π (Sum.elim x.val y.val) (μA i))
          (MA a b) = ∑ s : Fin d, MvPolynomial.eval₂Hom π (Sum.elim x.val y.val)
            (MvPolynomial.rename Sum.inl (MA a s) * MvPolynomial.rename Sum.inr (MA s b)) at h
        rw [h]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename]
        rfl }
  let gF : PolyGroup n F := ⟨fun i => π (gA i)⟩
  have hgF_pow : gF ^ (p ^ (r * n)) = 1 := by
    rw [← hcardG]
    exact pow_card_eq_one
  have hmat_pow : (matF gF) ^ (p ^ (r * n)) = 1 := by
    rw [← map_pow, hgF_pow, map_one]
  let vF : Fin d → F := fun a => π (vA a)
  have heigF : Matrix.mulVec (matF gF) vF = (π lamA) • vF := by
    funext a
    simp only [Matrix.mulVec, dotProduct, matF, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, vF, gF]
    have h := congrArg π (heigA a)
    simp only [map_sum, map_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hom_eval]
    rfl
  have heigF_pow : ∀ m : ℕ, Matrix.mulVec ((matF gF) ^ m) vF = (π lamA) ^ m • vF := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heigF, smul_smul, ← pow_succ]
  have h1 : vF = (π lamA) ^ (p ^ (r * n)) • vF := by
    have := heigF_pow (p ^ (r * n))
    rw [hmat_pow, Matrix.one_mulVec] at this
    exact this
  have hv0_ne : vF j₀ ≠ 0 := by
    intro h0
    have h := congrArg π hinv_v0A
    simp only [map_mul, map_one] at h
    change π invV0A * vF j₀ = 1 at h
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have hlam_pow : (π lamA) ^ (p ^ (r * n)) = 1 := by
    have hj := congrFun h1 j₀
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_right_cancel₀ hv0_ne (by rw [one_mul]; exact hj.symm)
  have hsub_pow : (π lamA - 1) ^ (p ^ (r * n)) = 0 := by
    rw [sub_pow_char_pow, hlam_pow, one_pow, sub_self]
  have hsub_zero : π lamA - 1 = 0 := eq_zero_of_pow_eq_zero hsub_pow
  have hcontra := congrArg π hinv_lamA
  simp only [map_mul, map_sub, map_one] at hcontra
  rw [hsub_zero, mul_zero] at hcontra
  exact zero_ne_one hcontra

private lemma poly_rep_eigenvalue_eq_one
    {k : Type u} [Field k] [Infinite k] {n d : ℕ}
    (μ : Fin n → MvPolynomial (Fin n ⊕ Fin n) k)
    (ε : Fin n → k)
    (ι : Fin n → MvPolynomial (Fin n) k)
    (M : Fin d → Fin d → MvPolynomial (Fin n) k)
    (h_assoc : ∀ x y z : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim (fun j => MvPolynomial.eval (Sum.elim x y) (μ j)) z) (μ i) =
      MvPolynomial.eval (Sum.elim x (fun j => MvPolynomial.eval (Sum.elim y z) (μ j))) (μ i))
    (h_one_mul : ∀ x : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim ε x) (μ i) = x i)
    (h_mul_one : ∀ x : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim x ε) (μ i) = x i)
    (h_inv_mul : ∀ x : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim (fun j => MvPolynomial.eval x (ι j)) x) (μ i) = ε i)
    (h_M_mul : ∀ x y : Fin n → k, ∀ r t : Fin d,
      MvPolynomial.eval (fun i => MvPolynomial.eval (Sum.elim x y) (μ i)) (M r t) =
      ∑ s : Fin d, MvPolynomial.eval x (M r s) * MvPolynomial.eval y (M s t))
    (h_M_one : ∀ r s : Fin d, MvPolynomial.eval ε (M r s) = if r = s then 1 else 0)
    (g : Fin n → k) (lam : k) (v : Fin d → k) (j₀ : Fin d) (hv₀ : v j₀ ≠ 0)
    (heig : ∀ r : Fin d, ∑ s : Fin d, MvPolynomial.eval g (M r s) * v s = lam * v r) :
    lam = 1 := by
  classical
  by_contra hlam
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  let Sμ : Finset k := Finset.univ.biUnion fun i => (μ i).support.image (μ i).coeff
  let Sε : Finset k := Finset.univ.image ε
  let Sι : Finset k := Finset.univ.biUnion fun i => (ι i).support.image (ι i).coeff
  let SM : Finset k := Finset.univ.biUnion fun r => Finset.univ.biUnion fun s =>
    (M r s).support.image (M r s).coeff
  let Sg : Finset k := Finset.univ.image g
  let Sv : Finset k := Finset.univ.image v
  let S : Finset k := Sμ ∪ Sε ∪ Sι ∪ SM ∪ Sg ∪ Sv ∪ {lam, (lam - 1)⁻¹, (v j₀)⁻¹}
  let A : Subalgebra ℤ k := Algebra.adjoin ℤ (S : Set k)
  have hS_sub : ∀ x ∈ S, x ∈ A := fun x hx => Algebra.subset_adjoin hx
  have hμ_mem : ∀ i m, m ∈ (μ i).support → (μ i).coeff m ∈ A := fun i m hm => by
    apply hS_sub
    have : (μ i).coeff m ∈ Sμ :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩
    simp only [S, Finset.mem_union]
    tauto
  have hε_mem : ∀ i, ε i ∈ A := fun i => by
    apply hS_sub
    have : ε i ∈ Sε := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [S, Finset.mem_union]
    tauto
  have hι_mem : ∀ i m, m ∈ (ι i).support → (ι i).coeff m ∈ A := fun i m hm => by
    apply hS_sub
    have : (ι i).coeff m ∈ Sι :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩
    simp only [S, Finset.mem_union]
    tauto
  have hM_mem : ∀ r s m, m ∈ (M r s).support → (M r s).coeff m ∈ A := fun r s m hm => by
    apply hS_sub
    have : (M r s).coeff m ∈ SM :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩⟩
    simp only [S, Finset.mem_union]
    tauto
  have hg_mem : ∀ i, g i ∈ A := fun i => by
    apply hS_sub
    have : g i ∈ Sg := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [S, Finset.mem_union]
    tauto
  have hv_mem : ∀ r, v r ∈ A := fun r => by
    apply hS_sub
    have : v r ∈ Sv := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [S, Finset.mem_union]
    tauto
  have hlam_mem : lam ∈ A := by apply hS_sub; simp [S]
  have hinv_lam_mem : (lam - 1)⁻¹ ∈ A := by apply hS_sub; simp [S]
  have hinv_v0_mem : (v j₀)⁻¹ ∈ A := by apply hS_sub; simp [S]
  let μA : Fin n → MvPolynomial (Fin n ⊕ Fin n) A := fun i => liftMvPoly A (μ i) (hμ_mem i)
  let εA : Fin n → A := fun i => ⟨ε i, hε_mem i⟩
  let ιA : Fin n → MvPolynomial (Fin n) A := fun i => liftMvPoly A (ι i) (hι_mem i)
  let MA : Fin d → Fin d → MvPolynomial (Fin n) A := fun r s => liftMvPoly A (M r s) (hM_mem r s)
  let gA : Fin n → A := fun i => ⟨g i, hg_mem i⟩
  let vA : Fin d → A := fun r => ⟨v r, hv_mem r⟩
  let lamA : A := ⟨lam, hlam_mem⟩
  let invLamA : A := ⟨(lam - 1)⁻¹, hinv_lam_mem⟩
  let invV0A : A := ⟨(v j₀)⁻¹, hinv_v0_mem⟩
  have hμA_map : ∀ i, MvPolynomial.map (algebraMap A k) (μA i) = μ i := fun i => map_liftMvPoly ..
  have hιA_map : ∀ i, MvPolynomial.map (algebraMap A k) (ιA i) = ι i := fun i => map_liftMvPoly ..
  have hMA_map : ∀ r s, MvPolynomial.map (algebraMap A k) (MA r s) = M r s :=
    fun r s => map_liftMvPoly ..
  have hinj : Function.Injective (algebraMap A k) := Subtype.val_injective
  have hinv_lamA : invLamA * (lamA - 1) = 1 := hinj (by
    change (lam - 1)⁻¹ * (lam - 1) = 1
    exact inv_mul_cancel₀ hlam_sub)
  have hinv_v0A : invV0A * vA j₀ = 1 := hinj (by
    change (v j₀)⁻¹ * v j₀ = 1
    exact inv_mul_cancel₀ hv₀)
  have heigA : ∀ r : Fin d, ∑ s : Fin d, MvPolynomial.eval gA (MA r s) * vA s = lamA * vA r := by
    intro r
    apply hinj
    simp only [map_sum, map_mul]
    have h1 : ∀ s, (algebraMap A k) (MvPolynomial.eval gA (MA r s)) = MvPolynomial.eval g (M r s) := by
      intro s
      rw [hom_eval, ← hMA_map r s, MvPolynomial.eval_map]
      rfl
    simp_rw [h1]
    exact heig r
  have hMA_one : ∀ r s : Fin d, MvPolynomial.eval εA (MA r s) = if r = s then 1 else 0 := by
    intro r s
    apply hinj
    have h1 : (algebraMap A k) (MvPolynomial.eval εA (MA r s)) = MvPolynomial.eval ε (M r s) := by
      rw [hom_eval, ← hMA_map r s, MvPolynomial.eval_map]
      rfl
    rw [h1, h_M_one r s]
    split_ifs <;> simp
  let fL : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ (Fin n ⊕ Fin n)) A :=
    Sum.elim (fun j => MvPolynomial.rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (μA j))
             (fun j => MvPolynomial.X (Sum.inr (Sum.inr j)))
  let fR : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ (Fin n ⊕ Fin n)) A :=
    Sum.elim (fun j => MvPolynomial.X (Sum.inl j))
             (fun j => MvPolynomial.rename Sum.inr (μA j))
  have hassocA : ∀ i : Fin n, MvPolynomial.bind₁ fL (μA i) = MvPolynomial.bind₁ fR (μA i) := by
    intro i
    apply MvPolynomial.map_injective (algebraMap A k) hinj
    apply MvPolynomial.funext
    intro xyz
    let x : Fin n → k := fun j => xyz (Sum.inl j)
    let y : Fin n → k := fun j => xyz (Sum.inr (Sum.inl j))
    let z : Fin n → k := fun j => xyz (Sum.inr (Sum.inr j))
    have hxyz : xyz = Sum.elim x (Sum.elim y z) := by
      funext t; rcases t with j | (j | j) <;> rfl
    rw [hxyz]
    simp only [MvPolynomial.eval_map, eval₂_bind₁, fL, fR]
    have hL : (fun j => MvPolynomial.eval₂ (algebraMap A k) (Sum.elim x (Sum.elim y z))
        (Sum.elim (fun j => MvPolynomial.rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (μA j))
          (fun j => MvPolynomial.X (Sum.inr (Sum.inr j))) j)) =
        Sum.elim (fun j => MvPolynomial.eval (Sum.elim x y) (μ j)) z := by
      funext t
      rcases t with j | j
      · simp only [Sum.elim_inl, MvPolynomial.eval₂_rename, ← hμA_map j, MvPolynomial.eval_map]
        congr 1; funext u; rcases u with l | l <;> rfl
      · simp
    have hR : (fun j => MvPolynomial.eval₂ (algebraMap A k) (Sum.elim x (Sum.elim y z))
        (Sum.elim (fun j => MvPolynomial.X (Sum.inl j))
          (fun j => MvPolynomial.rename Sum.inr (μA j)) j)) =
        Sum.elim x (fun j => MvPolynomial.eval (Sum.elim y z) (μ j)) := by
      funext t
      rcases t with j | j
      · simp
      · simp only [Sum.elim_inr, MvPolynomial.eval₂_rename, ← hμA_map j, MvPolynomial.eval_map]
        rfl
    rw [hL, hR]
    simp only [← MvPolynomial.eval_map, hμA_map i]
    exact h_assoc x y z i
  have hone_mulA : ∀ i : Fin n,
      MvPolynomial.bind₁ (Sum.elim (fun j => MvPolynomial.C (εA j)) MvPolynomial.X) (μA i) =
      MvPolynomial.X i := by
    intro i
    apply MvPolynomial.map_injective (algebraMap A k) hinj
    apply MvPolynomial.funext
    intro x
    simp only [MvPolynomial.eval_map, eval₂_bind₁, MvPolynomial.eval₂_X]
    have heq : (fun t => MvPolynomial.eval₂ (algebraMap A k) x
        (Sum.elim (fun j => MvPolynomial.C (εA j)) MvPolynomial.X t)) = Sum.elim ε x := by
      funext t; rcases t with j | j <;> simp [εA]
    rw [heq, ← MvPolynomial.eval_map, hμA_map i]
    exact h_one_mul x i
  have hmul_oneA : ∀ i : Fin n,
      MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (εA j))) (μA i) =
      MvPolynomial.X i := by
    intro i
    apply MvPolynomial.map_injective (algebraMap A k) hinj
    apply MvPolynomial.funext
    intro x
    simp only [MvPolynomial.eval_map, eval₂_bind₁, MvPolynomial.eval₂_X]
    have heq : (fun t => MvPolynomial.eval₂ (algebraMap A k) x
        (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (εA j)) t)) = Sum.elim x ε := by
      funext t; rcases t with j | j <;> simp [εA]
    rw [heq, ← MvPolynomial.eval_map, hμA_map i]
    exact h_mul_one x i
  have hinv_mulA : ∀ i : Fin n,
      MvPolynomial.bind₁ (Sum.elim ιA MvPolynomial.X) (μA i) = MvPolynomial.C (εA i) := by
    intro i
    apply MvPolynomial.map_injective (algebraMap A k) hinj
    apply MvPolynomial.funext
    intro x
    simp only [MvPolynomial.eval_map, eval₂_bind₁, MvPolynomial.eval₂_C]
    have heq : (fun t => MvPolynomial.eval₂ (algebraMap A k) x
        (Sum.elim ιA MvPolynomial.X t)) =
        Sum.elim (fun j => MvPolynomial.eval x (ι j)) x := by
      funext t; rcases t with j | j
      · simp [← MvPolynomial.eval_map, hιA_map j]
      · simp
    rw [heq, ← MvPolynomial.eval_map, hμA_map i]
    exact h_inv_mul x i
  have hMA_mul : ∀ r t : Fin d,
      MvPolynomial.bind₁ μA (MA r t) =
      ∑ s : Fin d, MvPolynomial.rename Sum.inl (MA r s) * MvPolynomial.rename Sum.inr (MA s t) := by
    intro r t
    apply MvPolynomial.map_injective (algebraMap A k) hinj
    apply MvPolynomial.funext
    intro xy
    let x : Fin n → k := fun j => xy (Sum.inl j)
    let y : Fin n → k := fun j => xy (Sum.inr j)
    have hxy : xy = Sum.elim x y := by funext u; rcases u with j | j <;> rfl
    rw [hxy]
    simp only [MvPolynomial.eval_map, eval₂_bind₁, map_sum, map_mul, MvPolynomial.eval₂_rename]
    have h1 : (fun i => MvPolynomial.eval₂ (algebraMap A k) (Sum.elim x y) (μA i)) =
        fun i => MvPolynomial.eval (Sum.elim x y) (μ i) := by
      funext i; rw [← MvPolynomial.eval_map, hμA_map i]
    rw [h1, ← MvPolynomial.eval_map, hMA_map r t, h_M_mul x y r t]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    · rw [← MvPolynomial.eval_map, hMA_map r s]; rfl
    · rw [← MvPolynomial.eval_map, hMA_map s t]; rfl
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have : m.IsMaximal := hm
  let hFieldF : Field (A ⧸ m) := Ideal.Quotient.field m
  have hF_ft : @Algebra.FiniteType ℤ (A ⧸ m) _ _ (Ideal.Quotient.algebra ℤ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  obtain ⟨hF_fin, p, hp_prime, hp_char⟩ :=
    @finite_and_charP_of_finiteType_int (A ⧸ m) hFieldF (Ideal.Quotient.algebra ℤ) hF_ft
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  exact @false_of_poly_rep_over_finite_field A (A ⧸ m) _ hFieldF hF_fin p ⟨hp_prime⟩ hp_char
    n d (Ideal.Quotient.mk m) μA εA ιA MA gA vA lamA invLamA invV0A j₀
    hinv_lamA hinv_v0A heigA hMA_one hassocA hone_mulA hmul_oneA hinv_mulA hMA_mul

end Unipotency

/-! ### Part 3: Fundamental Theorem of Coalgebras (simple subcoalgebras are finite-dimensional) -/

section CoalgebraFiniteness

variable {k : Type u} {H : Type v} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]

private noncomputable def lhit (f : Module.Dual k H) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul

private noncomputable def rhit (f : Module.Dual k H) : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H ∘ₗ Coalgebra.comul

private lemma lhit_counit (x : H) : lhit (Coalgebra.counit (R := k)) x = x := by
  simp [lhit, Coalgebra.lTensor_counit_comul]

private lemma rhit_counit (x : H) : rhit (Coalgebra.counit (R := k)) x = x := by
  simp [rhit, Coalgebra.rTensor_counit_comul]

private lemma lhit_repr (f : Module.Dual k H) (x : H) {ι : Type*} (𝓡 : Coalgebra.Repr k x ι) :
    lhit f x = ∑ i ∈ 𝓡.index, f (𝓡.right i) • 𝓡.left i := by
  simp [lhit, ← 𝓡.eq, map_sum]

private lemma rhit_repr (f : Module.Dual k H) (x : H) {ι : Type*} (𝓡 : Coalgebra.Repr k x ι) :
    rhit f x = ∑ i ∈ 𝓡.index, f (𝓡.left i) • 𝓡.right i := by
  simp [rhit, ← 𝓡.eq, map_sum]

private lemma counit_lhit (f : Module.Dual k H) (x : H) :
    Coalgebra.counit (R := k) (lhit f x) = f x := by
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  rw [lhit_repr f x 𝓡, map_sum]
  calc ∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (f (𝓡.right i) • 𝓡.left i)
      = ∑ i ∈ 𝓡.index, f (Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm]
    _ = f (∑ i ∈ 𝓡.index, Coalgebra.counit (R := k) (𝓡.left i) • 𝓡.right i) := by rw [map_sum]
    _ = f x := by rw [Coalgebra.sum_counit_smul 𝓡]

private lemma lhit_lhit (f g : Module.Dual k H) (x : H) :
    lhit f (lhit g x) = lhit (WithConv.ofConv (WithConv.toConv f * WithConv.toConv g)) x := by
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  let 𝓡₁ : ∀ i, Coalgebra.Repr k (𝓡.left i) (H × H) := fun i => Coalgebra.Repr.arbitrary k (𝓡.left i)
  let 𝓡₂ : ∀ i, Coalgebra.Repr k (𝓡.right i) (H × H) := fun i => Coalgebra.Repr.arbitrary k (𝓡.right i)
  have hco := Coalgebra.sum_tmul_tmul_eq 𝓡 𝓡₁ 𝓡₂
  let φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ
      (LinearMap.mul' k k ∘ₗ TensorProduct.map f g).lTensor H
  have hφ := congrArg φ hco
  simp only [map_sum] at hφ
  have hLHS : ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₁ i).index,
      φ ((𝓡₁ i).left j ⊗ₜ[k] ((𝓡₁ i).right j ⊗ₜ[k] 𝓡.right i)) = lhit f (lhit g x) := by
    rw [lhit_repr g x 𝓡, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, lhit_repr f (𝓡.left i) (𝓡₁ i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [φ, smul_smul, mul_comm]
  have hRHS : ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₂ i).index,
      φ (𝓡.left i ⊗ₜ[k] ((𝓡₂ i).left j ⊗ₜ[k] (𝓡₂ i).right j)) =
      lhit (WithConv.ofConv (WithConv.toConv f * WithConv.toConv g)) x := by
    rw [lhit_repr _ x 𝓡]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconv : (WithConv.toConv f * WithConv.toConv g) (𝓡.right i) =
        ∑ j ∈ (𝓡₂ i).index, f ((𝓡₂ i).left j) * g ((𝓡₂ i).right j) :=
      (𝓡₂ i).convMul_apply (WithConv.toConv f) (WithConv.toConv g)
    change ∑ j ∈ (𝓡₂ i).index, (f ((𝓡₂ i).left j) * g ((𝓡₂ i).right j)) • 𝓡.left i = _
    rw [← Finset.sum_smul]
    congr 1
    exact hconv.symm
  rw [← hLHS, ← hRHS, hφ]

private lemma rhit_rhit (f g : Module.Dual k H) (x : H) :
    rhit f (rhit g x) = rhit (WithConv.ofConv (WithConv.toConv g * WithConv.toConv f)) x := by
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  let 𝓡₁ : ∀ i, Coalgebra.Repr k (𝓡.left i) (H × H) := fun i => Coalgebra.Repr.arbitrary k (𝓡.left i)
  let 𝓡₂ : ∀ i, Coalgebra.Repr k (𝓡.right i) (H × H) := fun i => Coalgebra.Repr.arbitrary k (𝓡.right i)
  have hco := Coalgebra.sum_tmul_tmul_eq 𝓡 𝓡₁ 𝓡₂
  let ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ
      TensorProduct.map g ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H)
  have hψ := congrArg ψ hco
  simp only [map_sum] at hψ
  have hLHS : ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₁ i).index,
      ψ ((𝓡₁ i).left j ⊗ₜ[k] ((𝓡₁ i).right j ⊗ₜ[k] 𝓡.right i)) =
      rhit (WithConv.ofConv (WithConv.toConv g * WithConv.toConv f)) x := by
    rw [rhit_repr _ x 𝓡]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconv : (WithConv.toConv g * WithConv.toConv f) (𝓡.left i) =
        ∑ j ∈ (𝓡₁ i).index, g ((𝓡₁ i).left j) * f ((𝓡₁ i).right j) :=
      (𝓡₁ i).convMul_apply (WithConv.toConv g) (WithConv.toConv f)
    change ∑ j ∈ (𝓡₁ i).index, g ((𝓡₁ i).left j) • (f ((𝓡₁ i).right j) • 𝓡.right i) = _
    simp_rw [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    exact hconv.symm
  have hRHS : ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₂ i).index,
      ψ (𝓡.left i ⊗ₜ[k] ((𝓡₂ i).left j ⊗ₜ[k] (𝓡₂ i).right j)) = rhit f (rhit g x) := by
    rw [rhit_repr g x 𝓡, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, rhit_repr f (𝓡.right i) (𝓡₂ i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ψ, TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_smul,
      mul_comm]
  rw [← hRHS, ← hLHS, hψ]

private lemma lhit_rhit_comm (f g : Module.Dual k H) (x : H) :
    lhit f (rhit g x) = rhit g (lhit f x) := by
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  let 𝓡₁ : ∀ i, Coalgebra.Repr k (𝓡.left i) (H × H) := fun i => Coalgebra.Repr.arbitrary k (𝓡.left i)
  let 𝓡₂ : ∀ i, Coalgebra.Repr k (𝓡.right i) (H × H) := fun i => Coalgebra.Repr.arbitrary k (𝓡.right i)
  have hco := Coalgebra.sum_tmul_tmul_eq 𝓡 𝓡₁ 𝓡₂
  let ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ
      TensorProduct.map g ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H)
  have hψ := congrArg ψ hco
  simp only [map_sum] at hψ
  have hLHS : ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₁ i).index,
      ψ ((𝓡₁ i).left j ⊗ₜ[k] ((𝓡₁ i).right j ⊗ₜ[k] 𝓡.right i)) = rhit g (lhit f x) := by
    rw [lhit_repr f x 𝓡, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, rhit_repr g (𝓡.left i) (𝓡₁ i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ψ, TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.lid_tmul, smul_smul]
  have hRHS : ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₂ i).index,
      ψ (𝓡.left i ⊗ₜ[k] ((𝓡₂ i).left j ⊗ₜ[k] (𝓡₂ i).right j)) = lhit f (rhit g x) := by
    rw [rhit_repr g x 𝓡, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, lhit_repr f (𝓡.right i) (𝓡₂ i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ψ, TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.lid_tmul, smul_smul, mul_comm]
  rw [← hRHS, ← hLHS, hψ]

private lemma lhit_mem_of_isSubcoalgebra {D : Submodule k H} (hD : IsSubcoalgebra D)
    (f : Module.Dual k H) {x : H} (hx : x ∈ D) : lhit f x ∈ D := by
  obtain ⟨t, ht⟩ := hD x hx
  have h : lhit f x = ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H)
      (TensorProduct.map D.subtype D.subtype t) := by
    simp [lhit, ht]
  rw [h]
  clear ht h
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      Submodule.coe_subtype]
    exact D.smul_mem _ a.2
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact D.add_mem ih₁ ih₂

private lemma rhit_mem_of_isSubcoalgebra {D : Submodule k H} (hD : IsSubcoalgebra D)
    (f : Module.Dual k H) {x : H} (hx : x ∈ D) : rhit f x ∈ D := by
  obtain ⟨t, ht⟩ := hD x hx
  have h : rhit f x = ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H)
      (TensorProduct.map D.subtype D.subtype t) := by
    simp [rhit, ht]
  rw [h]
  clear ht h
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      Submodule.coe_subtype]
    exact D.smul_mem _ b.2
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact D.add_mem ih₁ ih₂

omit [Coalgebra k H] in
private lemma tensor_eq_zero_of_forall_lTensor_eq_zero (t : H ⊗[k] H)
    (ht : ∀ f : Module.Dual k H, ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H) t = 0) :
    t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k H
  let e : H ⊗[k] H ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k H →₀ H ⊗[k] k) :=
    (TensorProduct.congr (LinearEquiv.refl k H) b.repr).trans (TensorProduct.finsuppRight k k H k _)
  apply e.injective
  rw [map_zero]
  ext i
  apply (TensorProduct.rid k H).injective
  rw [Finsupp.coe_zero, Pi.zero_apply, map_zero]
  have heq : (TensorProduct.rid k H).toLinearMap ∘ₗ
      (Finsupp.lapply i : (Module.Basis.ofVectorSpaceIndex k H →₀ H ⊗[k] k) →ₗ[k] H ⊗[k] k) ∘ₗ
      e.toLinearMap = (TensorProduct.rid k H).toLinearMap ∘ₗ (b.coord i).lTensor H := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, e, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.finsuppRight_apply_tmul,
      Finsupp.lapply_apply, Finsupp.sum_apply, Finsupp.single_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, Module.Basis.coord_apply]
    rw [Finsupp.sum]
    simp only [Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq]
    by_cases hi : (b.repr y) i = 0
    · simp [hi]
    · simp [hi]
  have hi := LinearMap.congr_fun heq t
  change (TensorProduct.rid k H) (e t i) =
    ((TensorProduct.rid k H).toLinearMap ∘ₗ (b.coord i).lTensor H) t at hi
  rw [hi, ht (b.coord i)]

omit [Coalgebra k H] in
private lemma tensor_eq_zero_of_forall_rTensor_eq_zero (t : H ⊗[k] H)
    (ht : ∀ f : Module.Dual k H, ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H) t = 0) :
    t = 0 := by
  have hcomm : TensorProduct.comm k H H t = 0 := by
    apply tensor_eq_zero_of_forall_lTensor_eq_zero
    intro f
    have heq : ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap =
        (TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H := by
      apply TensorProduct.ext'
      intro x y
      simp
    exact (LinearMap.congr_fun heq t).trans (ht f)
  exact (TensorProduct.comm k H H).injective (by rw [map_zero]; exact hcomm)

private lemma isSubcoalgebra_of_closed_lhit_rhit (M : Submodule k H)
    (hl : ∀ (f : Module.Dual k H), ∀ x ∈ M, lhit f x ∈ M)
    (hr : ∀ (f : Module.Dual k H), ∀ x ∈ M, rhit f x ∈ M) :
    IsSubcoalgebra M := by
  obtain ⟨p, hp⟩ := M.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P : H →ₗ[k] H := M.subtype.comp p
  let Q : H →ₗ[k] H := P - LinearMap.id
  have hP_id : ∀ x ∈ M, P x = x := fun x hx => by
    have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
    simpa [P] using congrArg Subtype.val h1
  intro x hx
  have h1 : (P.rTensor H) (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x := by
    rw [← sub_eq_zero]
    have hsub : (P.rTensor H) (Coalgebra.comul (R := k) x) - Coalgebra.comul (R := k) x =
        (Q.rTensor H) (Coalgebra.comul (R := k) x) := by
      simp [Q]
    rw [hsub]
    apply tensor_eq_zero_of_forall_lTensor_eq_zero
    intro f
    have heq : ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H) ∘ₗ Q.rTensor H =
        Q ∘ₗ ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H) := by
      apply TensorProduct.ext'
      intro a b
      simp
    have h2 := LinearMap.congr_fun heq (Coalgebra.comul (R := k) x)
    change ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H)
      ((Q.rTensor H) (Coalgebra.comul (R := k) x)) =
      Q (lhit f x) at h2
    rw [h2]
    change P (lhit f x) - lhit f x = 0
    rw [hP_id _ (hl f x hx), sub_self]
  have h2 : (P.lTensor H) (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x := by
    rw [← sub_eq_zero]
    have hsub : (P.lTensor H) (Coalgebra.comul (R := k) x) - Coalgebra.comul (R := k) x =
        (Q.lTensor H) (Coalgebra.comul (R := k) x) := by
      simp [Q]
    rw [hsub]
    apply tensor_eq_zero_of_forall_rTensor_eq_zero
    intro f
    have heq : ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H) ∘ₗ Q.lTensor H =
        Q ∘ₗ ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H) := by
      apply TensorProduct.ext'
      intro a b
      simp
    have h3 := LinearMap.congr_fun heq (Coalgebra.comul (R := k) x)
    change ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H)
      ((Q.lTensor H) (Coalgebra.comul (R := k) x)) =
      Q (rhit f x) at h3
    rw [h3]
    change P (rhit f x) - rhit f x = 0
    rw [hP_id _ (hr f x hx), sub_self]
  refine ⟨TensorProduct.map p p (Coalgebra.comul (R := k) x), ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  have hcomp : TensorProduct.map P P = P.rTensor H ∘ₗ P.lTensor H := by
    apply TensorProduct.ext'
    intro a b
    simp
  change TensorProduct.map P P (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x
  rw [hcomp, LinearMap.comp_apply, h2, h1]

private lemma finiteDimensional_of_isSimpleSubcoalgebra {D : Submodule k H}
    (hD : IsSimpleSubcoalgebra D) : FiniteDimensional k D := by
  classical
  obtain ⟨hD_sub, hD_ne, hD_min⟩ := hD
  obtain ⟨x, hxD, hx0⟩ : ∃ x ∈ D, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hD_ne
    ext y
    simp only [Submodule.mem_bot]
    exact ⟨fun hy => h y hy, fun hy => hy ▸ D.zero_mem⟩
  let S : Set H := {y | ∃ f g : Module.Dual k H, y = rhit g (lhit f x)}
  let D₀ : Submodule k H := Submodule.span k S
  have hxD₀ : x ∈ D₀ := Submodule.subset_span ⟨Coalgebra.counit, Coalgebra.counit, by
    rw [lhit_counit, rhit_counit]⟩
  have hD₀_ne : D₀ ≠ ⊥ := fun h => hx0 (by rw [h] at hxD₀; exact hxD₀)
  have hD₀_le : D₀ ≤ D := by
    rw [Submodule.span_le]
    rintro y ⟨f, g, rfl⟩
    exact rhit_mem_of_isSubcoalgebra hD_sub g (lhit_mem_of_isSubcoalgebra hD_sub f hxD)
  have hD₀_lhit : ∀ (h : Module.Dual k H), ∀ y ∈ D₀, lhit h y ∈ D₀ := by
    intro h y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact D₀.add_mem ha hb)
      (fun c a _ ha => by rw [map_smul]; exact D₀.smul_mem c ha) hy
    rintro _ ⟨f, g, rfl⟩
    rw [lhit_rhit_comm, lhit_lhit]
    exact Submodule.subset_span ⟨WithConv.ofConv (WithConv.toConv h * WithConv.toConv f), g, rfl⟩
  have hD₀_rhit : ∀ (h : Module.Dual k H), ∀ y ∈ D₀, rhit h y ∈ D₀ := by
    intro h y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact D₀.add_mem ha hb)
      (fun c a _ ha => by rw [map_smul]; exact D₀.smul_mem c ha) hy
    rintro _ ⟨f, g, rfl⟩
    rw [rhit_rhit]
    exact Submodule.subset_span ⟨f, WithConv.ofConv (WithConv.toConv g * WithConv.toConv h), rfl⟩
  have hD₀_sub : IsSubcoalgebra D₀ := isSubcoalgebra_of_closed_lhit_rhit D₀ hD₀_lhit hD₀_rhit
  have hD₀_eq : D₀ = D := (hD_min D₀ hD₀_sub hD₀_le).resolve_left hD₀_ne
  rw [← hD₀_eq]
  let 𝓡 := Coalgebra.Repr.arbitrary k x
  let T : Finset H := 𝓡.index.biUnion fun i =>
    (Coalgebra.Repr.arbitrary k (𝓡.left i)).index.image
      (Coalgebra.Repr.arbitrary k (𝓡.left i)).right
  have hD₀_le_span : D₀ ≤ Submodule.span k (T : Set H) := by
    rw [Submodule.span_le]
    rintro _ ⟨f, g, rfl⟩
    rw [lhit_repr f x 𝓡, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [rhit_repr g (𝓡.left i) (Coalgebra.Repr.arbitrary k (𝓡.left i))]
    refine Submodule.sum_mem _ fun j hj => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hj⟩)
  have : FiniteDimensional k (Submodule.span k (T : Set H)) :=
    FiniteDimensional.span_of_finite k T.finite_toSet
  exact Submodule.finiteDimensional_of_le hD₀_le_span

end CoalgebraFiniteness

/-! ### Part 4: Burnside's theorem and Kolchin's fixed-vector theorem -/

section Kolchin

variable {k : Type u} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]

private lemma isNilpotent_sub_one_of_eigenvalues_eq_one [FiniteDimensional k V]
    (T : Module.End k V) (heig : ∀ lam : k, T.HasEigenvalue lam → lam = 1) :
    IsNilpotent (T - 1) := by
  suffices ∀ (n : ℕ) (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      Module.finrank k W ≤ n →
      ∀ (L : Module.End k W), (∀ lam : k, L.HasEigenvalue lam → lam = 1) →
      IsNilpotent (L - 1) from
    this (Module.finrank k V) V le_rfl T heig
  intro n
  induction n with
  | zero =>
    intro W _ _ _ hfin L _
    have h0 : Module.finrank k W = 0 := Nat.eq_zero_of_le_zero hfin
    have : Subsingleton W := Module.finrank_zero_iff.mp h0
    have hL : L - 1 = 0 := by ext w; exact Subsingleton.elim _ _
    rw [hL]
    exact IsNilpotent.zero
  | succ n ih =>
    intro W _ _ _ hfin L hLeig
    by_cases h0 : Module.finrank k W = 0
    · exact ih W (by omega) L hLeig
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨μ, hμ⟩ := L.exists_eigenvalue
      have hμ1 : μ = 1 := hLeig μ hμ
      subst hμ1
      let K : Submodule k W := LinearMap.ker (L - 1)
      have hK_ne : K ≠ ⊥ := by
        obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
        intro hbot
        have hvK : v ∈ K := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
          simpa using hv.apply_eq_smul
        rw [hbot, Submodule.mem_bot] at hvK
        exact hv.2 hvK
      have hK_inv : ∀ w ∈ K, L w ∈ K := by
        intro w hw
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hw ⊢
        rw [hw, hw]
      let Lbar : Module.End k (W ⧸ K) := Submodule.mapQ K K L (fun w hw => hK_inv w hw)
      have hLbar_eig : ∀ lam : k, Lbar.HasEigenvalue lam → lam = 1 := by
        intro lam hlam
        obtain ⟨q, hq⟩ := hlam.exists_hasEigenvector
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective K q
        have hw_not_K : w ∉ K := fun hw => hq.2 ((Submodule.Quotient.mk_eq_zero K).mpr hw)
        have hLw : L w - lam • w ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K]
          have h1 : Lbar (Submodule.Quotient.mk w) = lam • Submodule.Quotient.mk w :=
            hq.apply_eq_smul
          have h2 : Lbar (Submodule.Quotient.mk w) = Submodule.Quotient.mk (L w) := rfl
          have h3 : (Submodule.Quotient.mk (L w - lam • w) : W ⧸ K) =
              Submodule.Quotient.mk (L w) - lam • Submodule.Quotient.mk w := rfl
          rw [h3, ← h2, h1, sub_self]
        let u : W := (L - 1) w
        have hu_ne : u ≠ 0 := fun hu => hw_not_K (LinearMap.mem_ker.mpr hu)
        have hu_eig : L u = lam • u := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hLw
          simp only [map_sub, map_smul] at hLw
          have : L (L w - w) = lam • (L w - w) := by
            rw [map_sub, smul_sub]
            exact sub_eq_iff_eq_add.mpr (by
              have hLw' := sub_eq_iff_eq_add.mp hLw
              rw [hLw']
              abel)
          simpa [u] using this
        apply hLeig lam
        exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
          rw [Module.End.mem_eigenspace_iff]
          exact hu_eig, hu_ne⟩
      have hfin_K : 0 < Module.finrank k K := by
        have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK_ne
        exact Module.finrank_pos
      have hfin_Q : Module.finrank k (W ⧸ K) ≤ n := by
        have hsum := Submodule.finrank_quotient_add_finrank K
        omega
      obtain ⟨m, hm⟩ := ih (W ⧸ K) hfin_Q Lbar hLbar_eig
      have hmk_pow : ∀ (j : ℕ) (w : W),
          (Submodule.Quotient.mk (((L - 1) ^ j) w) : W ⧸ K) =
            ((Lbar - 1) ^ j) (Submodule.Quotient.mk w) := by
        intro j
        induction j with
        | zero => intro w; simp
        | succ j ihj =>
          intro w
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ihj]
          rfl
      refine ⟨m + 1, ?_⟩
      ext w
      rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply]
      have hmem : ((L - 1) ^ m) w ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero K, hmk_pow m w, hm, LinearMap.zero_apply]
      exact LinearMap.mem_ker.mp hmem

private lemma schur_lemma [FiniteDimensional k V] [Nontrivial V]
    (A : Subalgebra k (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (L : Module.End k V) (hcomm : ∀ a ∈ A, L * a = a * L) :
    ∃ c : k, L = c • 1 := by
  obtain ⟨c, hc⟩ := L.exists_eigenvalue
  refine ⟨c, ?_⟩
  let W : Submodule k V := LinearMap.ker (L - c • 1)
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro hbot
    have hvW : v ∈ W := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero]
      exact hv.apply_eq_smul
    rw [hbot, Submodule.mem_bot] at hvW
    exact hv.2 hvW
  have hW_inv : ∀ a ∈ A, ∀ w ∈ W, a w ∈ W := by
    intro a ha w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hw ⊢
    have hc' := LinearMap.congr_fun (hcomm a ha) w
    change L (a w) = a (L w) at hc'
    rw [hc', hw, map_smul]
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
  ext v
  have hv : v ∈ W := by rw [hW_top]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
  exact hv

private lemma burnside_density [FiniteDimensional k V] [Nontrivial V]
    (A : Subalgebra k (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ (m : ℕ) (v : Fin m → V), LinearIndependent k v →
      ∀ (w : Fin m → V), ∃ a ∈ A, ∀ i : Fin m, a (v i) = w i := by
  intro m
  induction m with
  | zero =>
    intro v _ w
    exact ⟨0, A.zero_mem, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro v hv w
    have hsep : ∀ j : Fin (m + 1), ∃ a ∈ A, a (v j) ≠ 0 ∧ ∀ i ≠ j, a (v i) = 0 := by
      intro j
      by_contra hno
      push Not at hno
      let v' : Fin m → V := v ∘ j.succAbove
      have hv' : LinearIndependent k v' := hv.comp _ (Fin.succAbove_right_injective)
      have hkill : ∀ a ∈ A, (∀ i : Fin m, a (v' i) = 0) → a (v j) = 0 := by
        intro a ha hzero
        by_contra hne
        obtain ⟨i, hij, hi⟩ := hno a ha hne
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        exact hi (hzero r)
      have hex : ∀ (i : Fin m) (u : V), ∃ a ∈ A,
          ∀ r : Fin m, a (v' r) = if r = i then u else 0 := fun i u =>
        ih v' hv' (fun r => if r = i then u else 0)
      let T : Fin m → V → V := fun i u => (hex i u).choose (v j)
      have hT_spec : ∀ (i : Fin m) (u : V) (a : Module.End k V), a ∈ A →
          (∀ r : Fin m, a (v' r) = if r = i then u else 0) → T i u = a (v j) := by
        intro i u a ha ha_eq
        let a₀ := (hex i u).choose
        have ha₀ : a₀ ∈ A := (hex i u).choose_spec.1
        have ha₀_eq : ∀ r : Fin m, a₀ (v' r) = if r = i then u else 0 := (hex i u).choose_spec.2
        have hdiff : (a₀ - a) (v j) = 0 := hkill (a₀ - a) (A.sub_mem ha₀ ha) (fun r => by
          rw [LinearMap.sub_apply, ha₀_eq r, ha_eq r, sub_self])
        rw [LinearMap.sub_apply, sub_eq_zero] at hdiff
        exact hdiff
      let L : Fin m → Module.End k V := fun i =>
        { toFun := T i
          map_add' := fun u₁ u₂ => by
            obtain ⟨a₁, ha₁, h₁⟩ := hex i u₁
            obtain ⟨a₂, ha₂, h₂⟩ := hex i u₂
            rw [hT_spec i u₁ a₁ ha₁ h₁, hT_spec i u₂ a₂ ha₂ h₂,
              hT_spec i (u₁ + u₂) (a₁ + a₂) (A.add_mem ha₁ ha₂) (fun r => by
                rw [LinearMap.add_apply, h₁ r, h₂ r]; split_ifs <;> simp)]
            rfl
          map_smul' := fun c u => by
            obtain ⟨a, ha, h⟩ := hex i u
            rw [hT_spec i u a ha h, hT_spec i (c • u) (c • a) (A.smul_mem ha c) (fun r => by
              rw [LinearMap.smul_apply, h r]; split_ifs <;> simp)]
            rfl }
      have hL_comm : ∀ (i : Fin m) (b : Module.End k V), b ∈ A → L i * b = b * L i := by
        intro i b hb
        ext u
        obtain ⟨a, ha, h⟩ := hex i u
        change T i (b u) = b (T i u)
        rw [hT_spec i u a ha h, hT_spec i (b u) (b * a) (A.mul_mem hb ha) (fun r => by
          rw [Module.End.mul_apply, h r]; split_ifs <;> simp)]
        rfl
      have hc : ∀ i : Fin m, ∃ c : k, L i = c • 1 := fun i =>
        schur_lemma A hirr (L i) (hL_comm i)
      choose c hc_eq using hc
      choose a haA ha_eq using fun i : Fin m => hex i (v' i)
      have hsum_kill : (1 - ∑ i : Fin m, a i) (v j) = 0 := by
        apply hkill _ (A.sub_mem A.one_mem (A.sum_mem fun i _ => haA i))
        intro r
        rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply]
        simp_rw [ha_eq]
        rw [Finset.sum_ite_eq Finset.univ r (fun i => v' i)]
        simp
      rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply, sub_eq_zero] at hsum_kill
      have hvj : v j = ∑ i : Fin m, c i • v' i := by
        rw [hsum_kill]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : T i (v' i) = a i (v j) := hT_spec i (v' i) (a i) (haA i) (ha_eq i)
        have h2 : L i (v' i) = c i • v' i := by rw [hc_eq i]; rfl
        exact h1.symm.trans h2
      have hmem : v j ∈ Submodule.span k (Set.range v') := by
        rw [hvj]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hnot : v j ∉ Submodule.span k (v '' ({j}ᶜ : Set (Fin (m + 1)))) :=
        hv.notMem_span_image (by simp)
      apply hnot
      have hrange : Set.range v' ⊆ v '' ({j}ᶜ : Set (Fin (m + 1))) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨j.succAbove i, Fin.succAbove_ne j i, rfl⟩
      exact Submodule.span_mono hrange hmem
    have hsingle : ∀ j : Fin (m + 1), ∃ b ∈ A, b (v j) = w j ∧ ∀ i ≠ j, b (v i) = 0 := by
      intro j
      obtain ⟨a, haA, havj, havi⟩ := hsep j
      let W : Submodule k V :=
        { carrier := {u | ∃ b ∈ A, b (a (v j)) = u}
          add_mem' := by
            rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
            exact ⟨b₁ + b₂, A.add_mem hb₁ hb₂, rfl⟩
          zero_mem' := ⟨0, A.zero_mem, rfl⟩
          smul_mem' := by
            rintro c _ ⟨b, hb, rfl⟩
            exact ⟨c • b, A.smul_mem hb c, rfl⟩ }
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        have hmem : a (v j) ∈ W := ⟨1, A.one_mem, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact havj hmem
      have hW_inv : ∀ c ∈ A, ∀ u ∈ W, c u ∈ W := by
        rintro c hc _ ⟨b, hb, rfl⟩
        exact ⟨c * b, A.mul_mem hc hb, rfl⟩
      have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
      have hwj : w j ∈ W := by rw [hW_top]; trivial
      obtain ⟨b, hbA, hbwj⟩ := hwj
      refine ⟨b * a, A.mul_mem hbA haA, hbwj, fun i hij => ?_⟩
      rw [Module.End.mul_apply, havi i hij, map_zero]
    choose b hbA hbj hbi using hsingle
    refine ⟨∑ j : Fin (m + 1), b j, A.sum_mem fun j _ => hbA j, fun i => ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · exact hbj i
    · intro j _ hji; exact hbi j i (Ne.symm hji)
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma burnside_eq_top [FiniteDimensional k V] [Nontrivial V]
    (A : Subalgebra k (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) :
    A = ⊤ := by
  let b := Module.finBasis k V
  rw [eq_top_iff]
  intro L _
  obtain ⟨a, haA, ha_eq⟩ := burnside_density A hirr _ b b.linearIndependent (fun i => L (b i))
  have hEq : a = L := b.ext ha_eq
  rwa [← hEq]

private lemma kolchin_fixed_vector [FiniteDimensional k V] [Nontrivial V]
    (S : Set (Module.End k V))
    (h1 : (1 : Module.End k V) ∈ S)
    (hmul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S)
    (hunip : ∀ g ∈ S, IsNilpotent (g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, g v = v := by
  suffices ∀ (n : ℕ) (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W],
      Module.finrank k W ≤ n →
      ∀ (T : Set (Module.End k W)),
        (1 : Module.End k W) ∈ T →
        (∀ g ∈ T, ∀ h ∈ T, g * h ∈ T) →
        (∀ g ∈ T, IsNilpotent (g - 1)) →
        ∃ v : W, v ≠ 0 ∧ ∀ g ∈ T, g v = v from
    this (Module.finrank k V) V le_rfl S h1 hmul hunip
  intro n
  induction n with
  | zero =>
    intro W _ _ _ _ hfin
    have hpos : 0 < Module.finrank k W := Module.finrank_pos
    omega
  | succ n ih =>
    intro W _ _ _ _ hfin T hT1 hTmul hTunip
    let A : Subalgebra k (Module.End k W) := Algebra.adjoin k T
    by_cases hirr : ∀ U : Submodule k W, (∀ a ∈ A, ∀ w ∈ U, a w ∈ U) → U = ⊥ ∨ U = ⊤
    · have hAtop : A = ⊤ := burnside_eq_top A hirr
      have hA_span : ∀ a ∈ A, a ∈ Submodule.span k T := by
        intro a ha
        refine Algebra.adjoin_induction
          (fun x hx => Submodule.subset_span hx)
          (fun c => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span hT1))
          (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
          (fun x y _ _ hx hy => by
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
              (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
            intro x₀ hx₀
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
            intro y₀ hy₀
            exact Submodule.subset_span (hTmul x₀ hx₀ y₀ hy₀)) ha
      have htr : ∀ g ∈ T, ∀ L : Module.End k W, LinearMap.trace k W ((g - 1) * L) = 0 := by
        intro g hg L
        have hLspan : L ∈ Submodule.span k T := hA_span L (by rw [hAtop]; trivial)
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hLspan
        intro h hh
        have h1 : LinearMap.trace k W (g * h - 1) = 0 :=
          (LinearMap.isNilpotent_trace_of_isNilpotent (hTunip (g * h) (hTmul g hg h hh))).eq_zero
        have h2 : LinearMap.trace k W (h - 1) = 0 :=
          (LinearMap.isNilpotent_trace_of_isNilpotent (hTunip h hh)).eq_zero
        have h3 : (g - 1) * h = (g * h - 1) - (h - 1) := by
          rw [sub_mul, one_mul, sub_sub_sub_cancel_right]
        rw [h3, map_sub, h1, h2, sub_self]
      have hT_eq_one : ∀ g ∈ T, g = 1 := by
        intro g hg
        rw [← sub_eq_zero]
        let b := Module.finBasis k W
        apply (LinearMap.toMatrix b b).injective
        rw [map_zero]
        ext i j
        have htr0 := htr g hg ((LinearMap.toMatrix b b).symm (Matrix.single j i (1 : k)))
        rw [LinearMap.trace_eq_matrix_trace k b] at htr0
        rw [LinearMap.toMatrix_mul, LinearEquiv.apply_symm_apply] at htr0
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply,
          mul_ite, mul_one, mul_zero] at htr0
        rw [Finset.sum_eq_single i] at htr0
        · rw [Finset.sum_eq_single j] at htr0
          · simpa using htr0
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ => ?_
          simp [Ne.symm hi']
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      exact ⟨v, hv, fun g hg => by rw [hT_eq_one g hg]; rfl⟩
    · push Not at hirr
      obtain ⟨U, hU_inv, hU_ne, hU_ntop⟩ := hirr
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU_ne
      have hU_lt : Module.finrank k U < Module.finrank k W := by
        have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU_ntop)
        rwa [finrank_top] at h
      have hT_inv : ∀ g ∈ T, ∀ u ∈ U, g u ∈ U := fun g hg => hU_inv g (Algebra.subset_adjoin hg)
      let T' : Set (Module.End k U) :=
        {f | ∃ (g : Module.End k W) (hg : g ∈ T), f = g.restrict (hT_inv g hg)}
      have hT'1 : (1 : Module.End k U) ∈ T' :=
        ⟨1, hT1, by ext u; rfl⟩
      have hT'mul : ∀ f₁ ∈ T', ∀ f₂ ∈ T', f₁ * f₂ ∈ T' := by
        rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
        exact ⟨g₁ * g₂, hTmul g₁ hg₁ g₂ hg₂, by ext u; rfl⟩
      have hT'unip : ∀ f ∈ T', IsNilpotent (f - 1) := by
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨m, hm⟩ := hTunip g hg
        refine ⟨m, ?_⟩
        ext u
        have hpow : ∀ (j : ℕ) (w : U), (((g.restrict (hT_inv g hg) - 1) ^ j) w : W) = ((g - 1) ^ j) w.1 := by
          intro j
          induction j with
          | zero => intro w; rfl
          | succ j ihj =>
            intro w
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
            change g (((g.restrict (hT_inv g hg) - 1) ^ j) w).1 - (((g.restrict (hT_inv g hg) - 1) ^ j) w).1 =
              g (((g - 1) ^ j) w.1) - ((g - 1) ^ j) w.1
            rw [ihj]
        rw [hpow m u, hm, LinearMap.zero_apply]
        rfl
      obtain ⟨u, hu0, hufix⟩ := ih U (by omega) T' hT'1 hT'mul hT'unip
      refine ⟨u.1, Subtype.coe_ne_coe.mpr hu0, fun g hg => ?_⟩
      have := congrArg Subtype.val (hufix (g.restrict (hT_inv g hg)) ⟨g, hg, rfl⟩)
      exact this

end Kolchin

/-! ### Part 5: Main proof of Lazard's theorem in Hopf-algebraic form -/

section MainProof

private lemma main_proof
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type v) [Ring H] [HopfAlgebra k H]
    (n : ℕ) (he : Nonempty (H ≃ₐ[k] MvPolynomial (Fin n) k)) :
    coradical k H = LinearMap.range (Algebra.linearMap k H) := by
  classical
  obtain ⟨e⟩ := he
  let _ : CommRing H :=
    { ‹Ring H› with
      mul_comm := fun a b => e.injective (by simp [mul_comm]) }
  let K : Submodule k H := LinearMap.range (Algebra.linearMap k H)
  have h1K : (1 : H) ∈ K := ⟨1, by simp⟩
  have hK_sub : IsSubcoalgebra K := by
    intro x hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c • (⟨(1 : H), h1K⟩ ⊗ₜ[k] ⟨(1 : H), h1K⟩), ?_⟩
    simp [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have h1 : (1 : H) ∈ K := h1K
    rw [hbot, Submodule.mem_bot] at h1
    have h1' : e 1 = e 0 := congrArg e h1
    rw [map_one, map_zero] at h1'
    exact one_ne_zero h1'
  have hK_simple : IsSimpleSubcoalgebra K := by
    refine ⟨hK_sub, hK_ne, fun D' _ hD'le => ?_⟩
    by_cases h0 : D' = ⊥
    · exact Or.inl h0
    · right
      refine le_antisymm hD'le ?_
      obtain ⟨x, hxD', hx0⟩ : ∃ x ∈ D', x ≠ 0 := by
        by_contra h
        push Not at h
        apply h0
        ext y
        simp only [Submodule.mem_bot]
        exact ⟨fun hy => h y hy, fun hy => hy ▸ D'.zero_mem⟩
      obtain ⟨c, rfl⟩ := hD'le hxD'
      have hc : c ≠ 0 := fun hc0 => hx0 (by simp [hc0])
      have h1D' : (1 : H) ∈ D' := by
        have := D'.smul_mem c⁻¹ hxD'
        simpa [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_smul,
          inv_mul_cancel₀ hc] using this
      rintro _ ⟨r, rfl⟩
      rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact D'.smul_mem r h1D'
  refine le_antisymm ?_ (le_sSup hK_simple)
  refine sSup_le ?_
  intro D hD
  have : FiniteDimensional k D := finiteDimensional_of_isSimpleSubcoalgebra hD
  have : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hD.2.1
  let d := Module.finrank k D
  let b : Module.Basis (Fin d) k D := Module.finBasis k D
  -- Polynomial group law on k^n induced by H ≃ₐ[k] MvPolynomial (Fin n) k
  let tensorToSum : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₐ[k]
      MvPolynomial (Fin n ⊕ Fin n) k :=
    Algebra.TensorProduct.lift (MvPolynomial.rename Sum.inl) (MvPolynomial.rename Sum.inr)
      (fun _ _ => Commute.all _ _)
  let μ : Fin n → MvPolynomial (Fin n ⊕ Fin n) k := fun i =>
    tensorToSum ((Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)
      (Bialgebra.comulAlgHom k H (e.symm (MvPolynomial.X i))))
  let ε : Fin n → k := fun i => Coalgebra.counit (R := k) (e.symm (MvPolynomial.X i))
  let ι : Fin n → MvPolynomial (Fin n) k := fun i =>
    e (HopfAlgebra.antipode k (e.symm (MvPolynomial.X i)))
  let pt : (Fin n → k) → WithConv (H →ₐ[k] k) := fun x =>
    WithConv.toConv ((MvPolynomial.aeval x).comp e.toAlgHom)
  have hpt_X : ∀ (x : Fin n → k) (i : Fin n),
      (pt x).ofConv (e.symm (MvPolynomial.X i)) = x i := by
    intro x i; simp [pt]
  have hpt_bij : ∀ g : H →ₐ[k] k,
      WithConv.toConv g = pt (fun i => g (e.symm (MvPolynomial.X i))) := by
    intro g
    apply WithConv.ofConv_injective
    have hcomp : g.comp e.symm.toAlgHom = MvPolynomial.aeval (fun i => g (e.symm (MvPolynomial.X i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    ext h
    have h1 := AlgHom.congr_fun hcomp (e h)
    simpa [pt] using h1
  have hpt_mul : ∀ x y : Fin n → k,
      pt x * pt y = pt (fun i => MvPolynomial.eval (Sum.elim x y) (μ i)) := by
    intro x y
    rw [← WithConv.toConv_ofConv (pt x * pt y), hpt_bij]
    congr 1
    funext i
    have hlift : (MvPolynomial.aeval (Sum.elim x y)).comp
        (tensorToSum.comp (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)) =
        Algebra.TensorProduct.lift (pt x).ofConv (pt y).ofConv (fun _ _ => Commute.all _ _) := by
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro a b
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        tensorToSum, Algebra.TensorProduct.lift_tmul,
        map_mul, MvPolynomial.aeval_eq_eval, pt]
      rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
      rfl
    have h1 := AlgHom.congr_fun hlift (Bialgebra.comulAlgHom k H (e.symm (MvPolynomial.X i)))
    have h2 : (pt x * pt y).ofConv (e.symm (MvPolynomial.X i)) =
        Algebra.TensorProduct.lift (pt x).ofConv (pt y).ofConv (fun _ _ => Commute.all _ _)
          (Bialgebra.comulAlgHom k H (e.symm (MvPolynomial.X i))) := by
      change (LinearMap.mul' k k ∘ₗ TensorProduct.map (pt x).ofConv.toLinearMap (pt y).ofConv.toLinearMap ∘ₗ
        Coalgebra.comul) (e.symm (MvPolynomial.X i)) = _
      have heq : LinearMap.mul' k k ∘ₗ TensorProduct.map (pt x).ofConv.toLinearMap (pt y).ofConv.toLinearMap =
          (Algebra.TensorProduct.lift (pt x).ofConv (pt y).ofConv (fun _ _ => Commute.all _ _)).toLinearMap := by
        apply TensorProduct.ext'
        intro a b
        simp
      exact LinearMap.congr_fun heq (Coalgebra.comul (R := k) (e.symm (MvPolynomial.X i)))
    rw [h2, ← h1]
    rfl
  have hpt_one : (1 : WithConv (H →ₐ[k] k)) = pt ε := by
    rw [← WithConv.toConv_ofConv (1 : WithConv (H →ₐ[k] k)), hpt_bij]
    rfl
  have hpt_inv : ∀ x : Fin n → k, (pt x)⁻¹ = pt (fun i => MvPolynomial.eval x (ι i)) := by
    intro x
    rw [← WithConv.toConv_ofConv (pt x)⁻¹, hpt_bij]
    rfl
  have hpt_inj : Function.Injective pt := by
    intro x y hxy
    funext i
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv hxy) (e.symm (MvPolynomial.X i))
    simpa [pt] using h
  -- Left-hit representation ρ of WithConv (H →ₐ[k] k) on D
  let ρ : WithConv (H →ₐ[k] k) →* Module.End k D :=
    { toFun := fun g =>
        (lhit g.ofConv.toLinearMap).restrict (fun x hx => lhit_mem_of_isSubcoalgebra hD.1 _ hx)
      map_one' := by
        ext ⟨x, hx⟩
        exact lhit_counit x
      map_mul' := fun g₁ g₂ => by
        ext ⟨x, hx⟩
        change lhit (g₁ * g₂).ofConv.toLinearMap x =
          lhit g₁.ofConv.toLinearMap (lhit g₂.ofConv.toLinearMap x)
        rw [lhit_lhit]
        rfl }
  -- Matrix entries of ρ(pt x) in basis b are polynomials M r s
  have hD_comul : ∀ s : Fin d, ∃ t : D ⊗[k] D,
      TensorProduct.map D.subtype D.subtype t = Coalgebra.comul (R := k) (b s).1 :=
    fun s => hD.1 (b s).1 (b s).2
  let hmat : Fin d → Fin d → H := fun r s =>
    (((TensorProduct.lid k D).toLinearMap ∘ₗ (b.coord r).rTensor D) (hD_comul s).choose).1
  let M : Fin d → Fin d → MvPolynomial (Fin n) k := fun r s => e (hmat r s)
  have hmat_entry : ∀ (g : H →ₐ[k] k) (r s : Fin d),
      b.coord r (ρ (WithConv.toConv g) (b s)) = g (hmat r s) := by
    intro g r s
    let t : D ⊗[k] D := (hD_comul s).choose
    have ht : TensorProduct.map D.subtype D.subtype t = Coalgebra.comul (R := k) (b s).1 :=
      (hD_comul s).choose_spec
    have hρt : (ρ (WithConv.toConv g) (b s)) =
        ((TensorProduct.rid k D).toLinearMap ∘ₗ (g.toLinearMap ∘ₗ D.subtype).lTensor D) t := by
      apply Subtype.ext
      change lhit g.toLinearMap (b s).1 = _
      rw [lhit, LinearMap.comp_apply, LinearMap.comp_apply, ← ht]
      have heq : ((TensorProduct.rid k H).toLinearMap ∘ₗ g.toLinearMap.lTensor H) ∘ₗ
          TensorProduct.map D.subtype D.subtype =
          D.subtype ∘ₗ ((TensorProduct.rid k D).toLinearMap ∘ₗ (g.toLinearMap ∘ₗ D.subtype).lTensor D) := by
        apply TensorProduct.ext'
        intro u w
        simp
      exact LinearMap.congr_fun heq t
    rw [hρt]
    change b.coord r (((TensorProduct.rid k D).toLinearMap ∘ₗ (g.toLinearMap ∘ₗ D.subtype).lTensor D) t) =
      g (((TensorProduct.lid k D).toLinearMap ∘ₗ (b.coord r).rTensor D) t).1
    have heq : b.coord r ∘ₗ (TensorProduct.rid k D).toLinearMap ∘ₗ (g.toLinearMap ∘ₗ D.subtype).lTensor D =
        (g.toLinearMap ∘ₗ D.subtype) ∘ₗ (TensorProduct.lid k D).toLinearMap ∘ₗ (b.coord r).rTensor D := by
      apply TensorProduct.ext'
      intro u w
      simp [mul_comm]
    exact LinearMap.congr_fun heq t
  have hM_eval : ∀ (x : Fin n → k) (r s : Fin d),
      b.coord r (ρ (pt x) (b s)) = MvPolynomial.eval x (M r s) := by
    intro x r s
    rw [hmat_entry]
    rfl
  have h_assoc : ∀ x y z : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim (fun j => MvPolynomial.eval (Sum.elim x y) (μ j)) z) (μ i) =
      MvPolynomial.eval (Sum.elim x (fun j => MvPolynomial.eval (Sum.elim y z) (μ j))) (μ i) := by
    intro x y z i
    have h1 := mul_assoc (pt x) (pt y) (pt z)
    rw [hpt_mul x y, hpt_mul _ z, hpt_mul y z, hpt_mul x _] at h1
    exact congrFun (hpt_inj h1) i
  have h_one_mul : ∀ x : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim ε x) (μ i) = x i := by
    intro x i
    have h1 := one_mul (pt x)
    rw [hpt_one, hpt_mul ε x] at h1
    exact congrFun (hpt_inj h1) i
  have h_mul_one : ∀ x : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim x ε) (μ i) = x i := by
    intro x i
    have h1 := mul_one (pt x)
    rw [hpt_one, hpt_mul x ε] at h1
    exact congrFun (hpt_inj h1) i
  have h_inv_mul : ∀ x : Fin n → k, ∀ i : Fin n,
      MvPolynomial.eval (Sum.elim (fun j => MvPolynomial.eval x (ι j)) x) (μ i) = ε i := by
    intro x i
    have h1 := inv_mul_cancel (pt x)
    rw [hpt_inv x, hpt_mul _ x, hpt_one] at h1
    exact congrFun (hpt_inj h1) i
  have h_M_mul : ∀ x y : Fin n → k, ∀ r t : Fin d,
      MvPolynomial.eval (fun i => MvPolynomial.eval (Sum.elim x y) (μ i)) (M r t) =
      ∑ s : Fin d, MvPolynomial.eval x (M r s) * MvPolynomial.eval y (M s t) := by
    intro x y r t
    rw [← hM_eval, ← hpt_mul, map_mul, Module.End.mul_apply]
    conv_lhs => rw [← b.sum_repr (ρ (pt y) (b t))]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    congr 1
    · exact hM_eval x r s
    · exact hM_eval y s t
  have h_M_one : ∀ r s : Fin d, MvPolynomial.eval ε (M r s) = if r = s then 1 else 0 := by
    intro r s
    rw [← hM_eval, ← hpt_one, map_one, Module.End.one_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : s = r
    · simp [h]
    · simp [h, Ne.symm h]
  -- Every ρ g is unipotent
  have hρ_unip : ∀ g : WithConv (H →ₐ[k] k), IsNilpotent (ρ g - 1) := by
    intro g
    apply isNilpotent_sub_one_of_eigenvalues_eq_one
    intro lam hlam
    obtain ⟨w, hw⟩ := hlam.exists_hasEigenvector
    let gx : Fin n → k := fun i => g.ofConv (e.symm (MvPolynomial.X i))
    have hg_eq : g = pt gx := by
      rw [← WithConv.toConv_ofConv g]
      exact hpt_bij g.ofConv
    let v : Fin d → k := fun r => b.coord r w
    have hv_ne : ∃ j₀ : Fin d, v j₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hw.2
      rw [← b.sum_repr w]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : b.repr w r = 0 := h0 r
      simp [this]
    obtain ⟨j₀, hv₀⟩ := hv_ne
    have heig : ∀ r : Fin d, ∑ s : Fin d, MvPolynomial.eval gx (M r s) * v s = lam * v r := by
      intro r
      have h1 : b.coord r (ρ g w) = lam * v r := by
        rw [hw.apply_eq_smul, map_smul, smul_eq_mul]
      rw [← h1, hg_eq]
      conv_rhs => rw [← b.sum_repr w]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, hM_eval gx r s, mul_comm]
      rfl
    exact poly_rep_eigenvalue_eq_one μ ε ι M h_assoc h_one_mul h_mul_one h_inv_mul h_M_mul h_M_one
      gx lam v j₀ hv₀ heig
  -- Apply Kolchin's theorem to S = Set.range ρ
  obtain ⟨fD, hfD_ne, hfD_fix⟩ := kolchin_fixed_vector (Set.range ρ)
    ⟨1, map_one ρ⟩
    (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, map_mul ρ g₁ g₂⟩)
    (by rintro _ ⟨g, rfl⟩; exact hρ_unip g)
  let c : k := Coalgebra.counit (R := k) fD.1
  have heval_const : ∀ x : Fin n → k,
      MvPolynomial.eval x (e fD.1) = MvPolynomial.eval x (MvPolynomial.C c) := by
    intro x
    have hfix := congrArg Subtype.val (hfD_fix (ρ (pt x)) ⟨pt x, rfl⟩)
    change lhit (pt x).ofConv.toLinearMap fD.1 = fD.1 at hfix
    have h1 := congrArg (Coalgebra.counit (R := k)) hfix
    rw [counit_lhit] at h1
    rw [MvPolynomial.eval_C]
    exact h1
  have hefD : e fD.1 = MvPolynomial.C c := MvPolynomial.funext heval_const
  have hfD_eq : fD.1 = algebraMap k H c := e.injective (by rw [hefD, AlgEquiv.commutes]; rfl)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hfD_ne
    apply Subtype.ext
    rw [hfD_eq, hc0, map_zero]
    rfl
  have h1D : (1 : H) ∈ D := by
    have hmem : c⁻¹ • fD.1 ∈ D := D.smul_mem c⁻¹ fD.2
    rw [hfD_eq, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem
    exact hmem
  have hKleD : K ≤ D := by
    rintro _ ⟨r, rfl⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact D.smul_mem r h1D
  have hKD : K = D := (hD.2.2 K hK_sub hKleD).resolve_left hK_ne
  exact hKD ▸ le_rfl

end MainProof

end OMA.P_mo_256318

theorem OMA.solution : type_of% @OMA.S_mo_256318.main := by
  intro k _ _ _ H _ _ n he
  exact OMA.P_mo_256318.main_proof k H n he
