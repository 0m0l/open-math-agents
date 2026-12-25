import OMAStatements.S_mo_409626

/-!
# Proof of Conditions for a minimal derived A∞-algebra to be bounded

We prove `OMA.S_mo_409626.main`: a `ℤ`-graded dg-algebra `A` over a commutative ring `R` admits a
minimal, projective, bounded derived `A∞`-model concentrated in vertical degree `0` and horizontal
degrees `{0, 1}` if and only if its homology is concentrated in degree `0`, `Z₀(A) →ₐ[R] H₀(A)`
admits a unital `R`-algebra section, and `H₀(A)` has projective dimension at most `1`.
-/

universe u

namespace OMA.S_mo_409626

section Schanuel

variable {R : Type u} [CommRing R]

/-- Schanuel's lemma (direct retraction form): if `0 → I → P → S → 0` and `0 → K → Q → S → 0`
are short exact sequences of `R`-modules with `P`, `Q`, and `K` projective, then `I` is
projective. -/
private lemma projective_of_schanuel
    {I P K Q S : Type u}
    [AddCommGroup I] [Module R I]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup K] [Module R K] [Module.Projective R K]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    [AddCommGroup S] [Module R S]
    (ι : I →ₗ[R] P) (ε : P →ₗ[R] S)
    (hι : Function.Injective ι) (hε : Function.Surjective ε)
    (hkerI : LinearMap.range ι = LinearMap.ker ε)
    (j : K →ₗ[R] Q) (π : Q →ₗ[R] S)
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hkerK : LinearMap.range j = LinearMap.ker π) :
    Module.Projective R I := by
  obtain ⟨f, hπf⟩ := Module.projective_lifting_property π ε hπ
  obtain ⟨g, hεg⟩ := Module.projective_lifting_property ε π hε
  have hπf_app : ∀ p, π (f p) = ε p := fun p => LinearMap.congr_fun hπf p
  have hεg_app : ∀ q, ε (g q) = π q := fun q => LinearMap.congr_fun hεg q
  have hεi : ∀ x, ε (ι x) = 0 := fun x =>
    LinearMap.mem_ker.mp (hkerI ▸ LinearMap.mem_range_self ι x)
  have hπj : ∀ k, π (j k) = 0 := fun k =>
    LinearMap.mem_ker.mp (hkerK ▸ LinearMap.mem_range_self j k)
  let jEquiv : K ≃ₗ[R] LinearMap.ker π :=
    (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hkerK)
  let ιEquiv : I ≃ₗ[R] LinearMap.ker ε :=
    (LinearEquiv.ofInjective ι hι).trans (LinearEquiv.ofEq _ _ hkerI)
  let W : Submodule R (P × Q) :=
    LinearMap.ker (ε.comp (LinearMap.fst R P Q) - π.comp (LinearMap.snd R P Q))
  have hW_mem : ∀ {p : P} {q : Q}, (p, q) ∈ W ↔ ε p = π q := by
    intro p q
    simp [W, sub_eq_zero]
  let e : W ≃ₗ[R] K × P :=
    { toFun := fun w =>
        (jEquiv.symm ⟨w.1.2 - f w.1.1, by
          simp only [LinearMap.mem_ker, map_sub, hπf_app]
          exact sub_eq_zero.mpr (hW_mem.mp w.2).symm⟩, w.1.1)
      invFun := fun kp =>
        ⟨(kp.2, f kp.2 + j kp.1), hW_mem.mpr (by simp [hπf_app, hπj])⟩
      map_add' := fun w₁ w₂ => by
        apply Prod.ext
        · change jEquiv.symm _ = jEquiv.symm _ + jEquiv.symm _
          rw [← map_add]
          congr 1
          apply Subtype.ext
          change (w₁.1.2 + w₂.1.2) - f (w₁.1.1 + w₂.1.1) =
            (w₁.1.2 - f w₁.1.1) + (w₂.1.2 - f w₂.1.1)
          rw [map_add]; abel
        · rfl
      map_smul' := fun r w => by
        apply Prod.ext
        · change jEquiv.symm _ = r • jEquiv.symm _
          rw [← map_smul]
          congr 1
          apply Subtype.ext
          change r • w.1.2 - f (r • w.1.1) = r • (w.1.2 - f w.1.1)
          rw [map_smul, smul_sub]
        · rfl
      left_inv := fun w => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change f w.1.1 + j (jEquiv.symm _) = w.1.2
          have hj_inv : j (jEquiv.symm ⟨w.1.2 - f w.1.1, by
              simp only [LinearMap.mem_ker, map_sub, hπf_app]
              exact sub_eq_zero.mpr (hW_mem.mp w.2).symm⟩) = w.1.2 - f w.1.1 :=
            congrArg Subtype.val (jEquiv.apply_symm_apply _)
          rw [hj_inv]; abel
      right_inv := fun kp => by
        apply Prod.ext
        · change jEquiv.symm ⟨(f kp.2 + j kp.1) - f kp.2, _⟩ = kp.1
          apply jEquiv.injective
          rw [jEquiv.apply_symm_apply]
          apply Subtype.ext
          change (f kp.2 + j kp.1) - f kp.2 = j kp.1
          abel
        · rfl }
  have : Module.Projective R W := Module.Projective.of_equiv e.symm
  let iW : I →ₗ[R] W :=
    { toFun := fun x => ⟨(ι x, 0), hW_mem.mpr (by simp [hεi])⟩
      map_add' := fun x y => by apply Subtype.ext; apply Prod.ext <;> simp
      map_smul' := fun r x => by apply Subtype.ext; apply Prod.ext <;> simp }
  let sW : W →ₗ[R] I :=
    { toFun := fun w => ιEquiv.symm ⟨w.1.1 - g w.1.2, by
        simp only [LinearMap.mem_ker, map_sub, hεg_app]
        exact sub_eq_zero.mpr (hW_mem.mp w.2)⟩
      map_add' := fun w₁ w₂ => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change (w₁.1.1 + w₂.1.1) - g (w₁.1.2 + w₂.1.2) =
          (w₁.1.1 - g w₁.1.2) + (w₂.1.1 - g w₂.1.2)
        rw [map_add]; abel
      map_smul' := fun r w => by
        rw [← map_smul]
        congr 1
        apply Subtype.ext
        change r • w.1.1 - g (r • w.1.2) = r • (w.1.1 - g w.1.2)
        rw [map_smul, smul_sub] }
  refine Module.Projective.of_split iW sW ?_
  ext x
  change ιEquiv.symm ⟨ι x - g 0, _⟩ = x
  apply ιEquiv.injective
  rw [ιEquiv.apply_symm_apply]
  apply Subtype.ext
  change ι x - g 0 = ι x
  simp

end Schanuel

section Forward

variable {R : Type u} [CommRing R]

/-- The bigraded carrier supported in bidegrees `(0, 0)` (with `P`) and `(1, 0)` (with `I`). -/
private def modelCarrier (P I : Type u) : ℤ → ℤ → Type u
  | 0, 0 => P
  | 1, 0 => I
  | _, _ => PUnit.{u + 1}

private abbrev modelAddCommGroup (P I : Type u) [AddCommGroup P] [AddCommGroup I] :
    ∀ p q : ℤ, AddCommGroup (modelCarrier P I p q)
  | 0, 0 => inferInstanceAs (AddCommGroup P)
  | 1, 0 => inferInstanceAs (AddCommGroup I)
  | Int.ofNat 0, Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | Int.ofNat 0, Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | Int.ofNat 1, Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | Int.ofNat 1, Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | Int.ofNat (_ + 2), _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | Int.negSucc _, _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})

private abbrev punitModule (R : Type u) [CommRing R] : Module R PUnit.{u + 1} :=
  inferInstance

private abbrev modelModule (P I : Type u) [AddCommGroup P] [Module R P] [AddCommGroup I] [Module R I] :
    ∀ p q : ℤ, @Module R (modelCarrier P I p q) _ (modelAddCommGroup P I p q).toAddCommMonoid
  | 0, 0 => inferInstanceAs (Module R P)
  | 1, 0 => inferInstanceAs (Module R I)
  | Int.ofNat 0, Int.ofNat (_ + 1) => punitModule R
  | Int.ofNat 0, Int.negSucc _ => punitModule R
  | Int.ofNat 1, Int.ofNat (_ + 1) => punitModule R
  | Int.ofNat 1, Int.negSucc _ => punitModule R
  | Int.ofNat (_ + 2), _ => punitModule R
  | Int.negSucc _, _ => punitModule R

private lemma punitProjective (R : Type u) [CommRing R] : Module.Projective R PUnit.{u + 1} :=
  inferInstance

private lemma modelProjective (P I : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup I] [Module R I] [Module.Projective R I] :
    ∀ p q : ℤ, @Module.Projective R _ (modelCarrier P I p q)
      (modelAddCommGroup P I p q).toAddCommMonoid (modelModule P I p q)
  | 0, 0 => inferInstanceAs (Module.Projective R P)
  | 1, 0 => inferInstanceAs (Module.Projective R I)
  | Int.ofNat 0, Int.ofNat (_ + 1) => punitProjective R
  | Int.ofNat 0, Int.negSucc _ => punitProjective R
  | Int.ofNat 1, Int.ofNat (_ + 1) => punitProjective R
  | Int.ofNat 1, Int.negSucc _ => punitProjective R
  | Int.ofNat (_ + 2), _ => punitProjective R
  | Int.negSucc _, _ => punitProjective R

private lemma model_horiz_support (P I : Type u) :
    ∀ p q : ℤ, p ≠ 0 → p ≠ 1 → Subsingleton (modelCarrier P I p q)
  | 0, _, h0, _ => absurd rfl h0
  | 1, _, _, h1 => absurd rfl h1
  | Int.ofNat (_ + 2), _, _, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | Int.negSucc _, _, _, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})

private lemma model_vert_support (P I : Type u) :
    ∀ p q : ℤ, q ≠ 0 → Subsingleton (modelCarrier P I p q)
  | 0, 0, hq => absurd rfl hq
  | 1, 0, hq => absurd rfl hq
  | Int.ofNat 0, Int.ofNat (_ + 1), _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | Int.ofNat 0, Int.negSucc _, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | Int.ofNat 1, Int.ofNat (_ + 1), _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | Int.ofNat 1, Int.negSucc _, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | Int.ofNat (_ + 2), _, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | Int.negSucc _, _, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Build the minimal bounded derived `A∞`-model from the homology/section/pd≤1 hypotheses. -/
private theorem forward (A : DGAlgebra R)
    (hH : A.HasHomologyConcentratedInZero)
    (hs : A.HasAlgebraSection)
    (hpd : HasProjDimAtMostOne R A.HZero) :
    HasMinimalBoundedDAInftyModel A := by
  obtain ⟨s, hs_sec⟩ := hs
  have hs_app : ∀ x : A.HZero, A.mkHZero (s x) = x := fun x => AlgHom.congr_fun hs_sec x
  obtain ⟨Q, K, hQadd, hQmod, hKadd, hKmod, hQproj, hKproj, j, π, hj, hπ, hkerK⟩ := hpd
  let P : Type u := MonoidAlgebra R A.HZero
  have : Module.Projective R P :=
    Module.Projective.of_basis (MonoidAlgebra.basis A.HZero R)
  let εAlg : P →ₐ[R] A.HZero := MonoidAlgebra.lift R A.HZero A.HZero (MonoidHom.id A.HZero)
  let ε : P →ₗ[R] A.HZero := εAlg.toLinearMap
  have hε_surj : Function.Surjective ε := fun x =>
    ⟨MonoidAlgebra.single x 1, by
      show MonoidAlgebra.lift R A.HZero A.HZero (MonoidHom.id A.HZero)
        (MonoidAlgebra.single x 1) = x
      rw [MonoidAlgebra.lift_single, one_smul]; rfl⟩
  let I : Submodule R P := LinearMap.ker ε
  have hI_proj : Module.Projective R I :=
    projective_of_schanuel I.subtype ε Subtype.val_injective hε_surj I.range_subtype j π hj hπ hkerK
  have hI_mul_left : ∀ (p : P) (x : I), p * x.1 ∈ I := fun p x => by
    change εAlg (p * x.1) = 0
    rw [map_mul, show εAlg x.1 = 0 from x.2, mul_zero]
  have hI_mul_right : ∀ (x : I) (p : P), x.1 * p ∈ I := fun x p => by
    change εAlg (x.1 * p) = 0
    rw [map_mul, show εAlg x.1 = 0 from x.2, zero_mul]
  let mul00 : P →ₗ[R] P →ₗ[R] P := LinearMap.mul R P
  let mul10 : I →ₗ[R] P →ₗ[R] I :=
    { toFun := fun x =>
        { toFun := fun p => ⟨x.1 * p, hI_mul_right x p⟩
          map_add' := fun p₁ p₂ => Subtype.ext (mul_add x.1 p₁ p₂)
          map_smul' := fun r p => Subtype.ext (mul_smul_comm r x.1 p) }
      map_add' := fun x₁ x₂ => LinearMap.ext fun p => Subtype.ext (add_mul x₁.1 x₂.1 p)
      map_smul' := fun r x => LinearMap.ext fun p => Subtype.ext (smul_mul_assoc r x.1 p) }
  let mul01 : P →ₗ[R] I →ₗ[R] I :=
    { toFun := fun p =>
        { toFun := fun x => ⟨p * x.1, hI_mul_left p x⟩
          map_add' := fun x₁ x₂ => Subtype.ext (mul_add p x₁.1 x₂.1)
          map_smul' := fun r x => Subtype.ext (mul_smul_comm r p x.1) }
      map_add' := fun p₁ p₂ => LinearMap.ext fun x => Subtype.ext (add_mul p₁ p₂ x.1)
      map_smul' := fun r p => LinearMap.ext fun x => Subtype.ext (smul_mul_assoc r p x.1) }
  let : ∀ p q, AddCommGroup (modelCarrier P I p q) := modelAddCommGroup P I
  let : ∀ p q, Module R (modelCarrier P I p q) := modelModule P I
  let : ∀ p q, Module.Projective R (modelCarrier P I p q) := modelProjective P I
  let modelM11 : ∀ p q : ℤ, modelCarrier P I p q →ₗ[R] modelCarrier P I (p - 1) q
    | 1, 0 => I.subtype
    | Int.ofNat 0, _ => 0
    | Int.ofNat 1, Int.ofNat (_ + 1) => 0
    | Int.ofNat 1, Int.negSucc _ => 0
    | Int.ofNat (_ + 2), _ => 0
    | Int.negSucc _, _ => 0
  let modelM02 : ∀ p₁ q₁ p₂ q₂ : ℤ,
      modelCarrier P I p₁ q₁ →ₗ[R] modelCarrier P I p₂ q₂ →ₗ[R]
        modelCarrier P I (p₁ + p₂) (q₁ + q₂)
    | 0, 0, 0, 0 => mul00
    | 1, 0, 0, 0 => mul10
    | 0, 0, 1, 0 => mul01
    | _, _, _, _ => 0
  let M : MinimalBoundedDAInftyAlgebra R :=
    { carrier := modelCarrier P I
      addCommGroup := modelAddCommGroup P I
      module := modelModule P I
      projective := modelProjective P I
      horiz_support := model_horiz_support P I
      vert_support := model_vert_support P I
      m01 := fun _ _ => 0
      m11 := modelM11
      m02 := modelM02
      m := fun _ _ _ _ _ => 0
      one := (1 : P)
      minimal := fun _ _ => rfl
      bounded := fun _ _ _ _ _ _ => rfl
      m11_sq := fun p q x => by
        cases p with
        | ofNat n =>
          cases n with
          | zero => change modelM11 (Int.ofNat 0 - 1) q 0 = 0; exact map_zero _
          | succ n =>
            cases n with
            | zero =>
              cases q with
              | ofNat m =>
                cases m with
                | zero => rfl
                | succ m => change modelM11 0 (Int.ofNat (m + 1)) 0 = 0; exact map_zero _
              | negSucc m => change modelM11 0 (Int.negSucc m) 0 = 0; exact map_zero _
            | succ n =>
              change modelM11 (Int.ofNat (n + 2) - 1) q 0 = 0; exact map_zero _
        | negSucc n =>
          change modelM11 (Int.negSucc n - 1) q 0 = 0; exact map_zero _
      m11_leibniz_10 := fun _ _ => rfl
      m11_leibniz_01 := fun _ _ => rfl
      m11_leibniz_11 := fun (x y : I) => Subtype.ext (rfl : x.1 * y.1 = x.1 * y.1)
      m02_assoc_000 := fun (x y z : P) => mul_assoc x y z
      m02_assoc_100 := fun (x : I) (y z : P) => Subtype.ext (mul_assoc x.1 y z)
      m02_assoc_010 := fun (x : P) (y : I) (z : P) => Subtype.ext (mul_assoc x y.1 z)
      m02_assoc_001 := fun (x y : P) (z : I) => Subtype.ext (mul_assoc x y z.1)
      m02_one_left_0 := fun (x : P) => one_mul x
      m02_one_right_0 := fun (x : P) => mul_one x
      m02_one_left_1 := fun (x : I) => Subtype.ext (one_mul x.1)
      m02_one_right_1 := fun (x : I) => Subtype.ext (mul_one x.1) }
  let f00Map : P →ₗ[R] A.carrier :=
    { toFun := fun p => (s (εAlg p)).1
      map_add' := fun p₁ p₂ => by rw [map_add, map_add]; rfl
      map_smul' := fun r p => by rw [map_smul, map_smul]; rfl }
  refine ⟨M, ⟨?_⟩⟩
  refine {
    f00 := f00Map
    f00_mem := fun (p : P) => (s (εAlg p)).2.1
    f00_one := by
      change (s (εAlg 1)).1 = 1
      rw [map_one, map_one]; rfl
    f00_mul := fun (x y : P) => by
      change (s (εAlg (x * y))).1 = (s (εAlg x)).1 * (s (εAlg y)).1
      rw [map_mul, map_mul]; rfl
    f00_d := fun (p : P) => (s (εAlg p)).2.2
    f00_m11 := fun (x : I) => by
      change (s (εAlg x.1)).1 = 0
      rw [show εAlg x.1 = 0 from x.2, map_zero]; rfl
    h10_zero := by
      intro (a : I) (b : I) (h : a.1 = b.1)
      exact Subtype.ext h
    h00_inj := by
      intro (p : P) h
      rcases h with ⟨y, hy, hdy⟩
      have hdy' : A.d y = (s (εAlg p)).1 := hdy
      have h0 : A.mkHZero (s (εAlg p)) = 0 := by
        change Quotient.mk'' (s (εAlg p)) = Quotient.mk'' 0
        exact Quotient.sound' ⟨y, hy, by simpa using hdy'⟩
      have hε0 : εAlg p = 0 := by rwa [hs_app] at h0
      exact ⟨⟨p, hε0⟩, rfl⟩
    h00_surj := fun x hx hd => by
      let c : A.cyclesZero := ⟨x, hx, hd⟩
      let w : P := MonoidAlgebra.single (A.mkHZero c) 1
      have hw : A.mkHZero (s (εAlg w)) = A.mkHZero c := by
        rw [hs_app]
        show MonoidAlgebra.lift R A.HZero A.HZero (MonoidHom.id A.HZero)
          (MonoidAlgebra.single (A.mkHZero c) 1) = A.mkHZero c
        rw [MonoidAlgebra.lift_single, one_smul]; rfl
      have hrel : A.boundariesCon.r c (s (εAlg w)) := by
        exact Quotient.exact' hw.symm
      rcases hrel with ⟨y, hy, hdy⟩
      exact ⟨w, y, hy, hdy⟩
    hq_zero := hH }

end Forward

section Converse

variable {R : Type u} [CommRing R]

/-- Recover homology concentration, algebra section, and `pd ≤ 1` from a minimal bounded model. -/
private theorem converse (A : DGAlgebra R) (h : HasMinimalBoundedDAInftyModel A) :
    A.HasHomologyConcentratedInZero ∧
    A.HasAlgebraSection ∧
    HasProjDimAtMostOne R A.HZero := by
  obtain ⟨M, ⟨f⟩⟩ := h
  refine ⟨f.hq_zero, ?_, ?_⟩
  · -- Build the Ring and Algebra R structure on `M.carrier 0 0` from `m02` and `one`.
    let : Mul (M.carrier 0 0) := ⟨fun x y => M.m02 0 0 0 0 x y⟩
    let : One (M.carrier 0 0) := ⟨M.one⟩
    let ringQ : Ring (M.carrier 0 0) :=
      { mul := fun x y => M.m02 0 0 0 0 x y
        left_distrib := fun x y z => map_add (M.m02 0 0 0 0 x) y z
        right_distrib := fun x y z => by
          change M.m02 0 0 0 0 (x + y) z = M.m02 0 0 0 0 x z + M.m02 0 0 0 0 y z
          rw [map_add]; rfl
        zero_mul := fun x => by
          change M.m02 0 0 0 0 0 x = 0
          rw [map_zero]; rfl
        mul_zero := fun x => map_zero (M.m02 0 0 0 0 x)
        mul_assoc := M.m02_assoc_000
        one := M.one
        one_mul := M.m02_one_left_0
        mul_one := M.m02_one_right_0 }
    let : Ring (M.carrier 0 0) := ringQ
    let algQ : Algebra R (M.carrier 0 0) :=
      { algebraMap :=
          { toFun := fun r => r • M.one
            map_one' := one_smul R M.one
            map_mul' := fun r s => by
              change (r * s) • M.one = M.m02 0 0 0 0 (r • M.one) (s • M.one)
              rw [map_smul, map_smul, LinearMap.smul_apply, M.m02_one_left_0, smul_smul, mul_comm]
            map_zero' := zero_smul R M.one
            map_add' := fun r s => add_smul r s M.one }
        commutes' := fun r x => by
          change M.m02 0 0 0 0 (r • M.one) x = M.m02 0 0 0 0 x (r • M.one)
          rw [map_smul, LinearMap.smul_apply, map_smul, M.m02_one_left_0, M.m02_one_right_0]
        smul_def' := fun r x => by
          change r • x = M.m02 0 0 0 0 (r • M.one) x
          rw [map_smul, LinearMap.smul_apply, M.m02_one_left_0] }
    let : Algebra R (M.carrier 0 0) := algQ
    -- Algebra map `φ : M_{0,0} →ₐ[R] Z₀(A)`.
    let φ : M.carrier 0 0 →ₐ[R] A.cyclesZero :=
      { toFun := fun x => ⟨f.f00 x, f.f00_mem x, f.f00_d x⟩
        map_one' := Subtype.ext f.f00_one
        map_mul' := fun x y => Subtype.ext (f.f00_mul x y)
        map_zero' := Subtype.ext (map_zero f.f00)
        map_add' := fun x y => Subtype.ext (map_add f.f00 x y)
        commutes' := fun r => by
          apply Subtype.ext
          change f.f00 (r • M.one) = algebraMap R A.carrier r
          rw [map_smul, f.f00_one, Algebra.algebraMap_eq_smul_one] }
    -- Ring congruence given by `im(m11)`.
    let con : RingCon (M.carrier 0 0) :=
      { r := fun x y => ∃ z : M.carrier 1 0, M.m11 1 0 z = x - y
        iseqv :=
          { refl := fun x => ⟨0, by simp⟩
            symm := fun {x y} ⟨z, hz⟩ => ⟨-z, by rw [map_neg, hz, neg_sub]⟩
            trans := fun {x y w} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ =>
              ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]; abel⟩ }
        add' := fun {x₁ x₂ y₁ y₂} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ =>
          ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]; abel⟩
        mul' := fun {x₁ x₂ y₁ y₂} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => by
          let t₁ : M.carrier 1 0 := M.m02 1 0 0 0 z₁ y₁
          let t₂ : M.carrier 1 0 := M.m02 0 0 1 0 x₂ z₂
          refine ⟨t₁ + t₂, ?_⟩
          rw [map_add, M.m11_leibniz_10, M.m11_leibniz_01, hz₁, hz₂]
          change (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) = x₁ * y₁ - x₂ * y₂
          noncomm_ring }
    let : Algebra R con.Quotient :=
      { smul := fun r x => Quotient.liftOn' x (fun a => RingCon.mk' con (r • a))
          fun a b ⟨z, hz⟩ =>
            Quotient.sound' ⟨r • z, by rw [map_smul, hz, smul_sub]⟩
        algebraMap := (RingCon.mk' con).comp (algebraMap R (M.carrier 0 0))
        commutes' := fun r x => by
          refine Quotient.inductionOn' x fun a => ?_
          change RingCon.mk' con (algebraMap R (M.carrier 0 0) r * a) =
            RingCon.mk' con (a * algebraMap R (M.carrier 0 0) r)
          rw [Algebra.commutes]
        smul_def' := fun r x => by
          refine Quotient.inductionOn' x fun a => ?_
          change RingCon.mk' con (r • a) =
            RingCon.mk' con (algebraMap R (M.carrier 0 0) r * a)
          rw [Algebra.smul_def] }
    -- Descend `φ` to `φBar : con.Quotient →ₐ[R] Z₀(A)`.
    let φBar : con.Quotient →ₐ[R] A.cyclesZero :=
      { toFun := fun x => Quotient.liftOn' x φ fun a b ⟨z, hz⟩ => by
          apply Subtype.ext
          have hsub : f.f00 a - f.f00 b = 0 := by
            rw [← map_sub, ← hz, f.f00_m11]
          exact sub_eq_zero.mp hsub
        map_one' := map_one φ
        map_mul' := fun x y => by
          refine Quotient.inductionOn₂' x y fun a b => map_mul φ a b
        map_zero' := map_zero φ
        map_add' := fun x y => by
          refine Quotient.inductionOn₂' x y fun a b => map_add φ a b
        commutes' := fun r => φ.commutes r }
    let ψ : con.Quotient →ₐ[R] A.HZero := A.mkHZero.comp φBar
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b hab => ?_) hxy
      have hrel : A.boundariesCon.r (φ a) (φ b) := Quotient.exact' hab
      rcases hrel with ⟨w, hw, hdw⟩
      obtain ⟨z, hz⟩ := f.h00_inj (a - b) ⟨w, hw, by rw [map_sub]; exact hdw⟩
      exact Quotient.sound' ⟨z, hz⟩
    have hψ_surj : Function.Surjective ψ := by
      intro x
      refine Quotient.inductionOn' x fun c => ?_
      obtain ⟨w, y, hy, hdy⟩ := f.h00_surj c.1 c.2.1 c.2.2
      refine ⟨RingCon.mk' con w, ?_⟩
      exact Quotient.sound' ⟨-y, (A.grade 1).neg_mem hy, by
        rw [map_neg, hdy]; change -(c.1 - f.f00 w) = f.f00 w - c.1; abel⟩
    let e : con.Quotient ≃ₐ[R] A.HZero := AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
    refine ⟨φBar.comp e.symm.toAlgHom, ?_⟩
    ext x
    change A.mkHZero (φBar (e.symm x)) = x
    exact e.apply_symm_apply x
  · -- Recover the length-one projective presentation `0 → M_{1,0} → M_{0,0} → H₀(A) → 0`.
    let φLin : M.carrier 0 0 →ₗ[R] A.cyclesZero :=
      { toFun := fun x => ⟨f.f00 x, f.f00_mem x, f.f00_d x⟩
        map_add' := fun x y => Subtype.ext (map_add f.f00 x y)
        map_smul' := fun r x => Subtype.ext (map_smul f.f00 r x) }
    let π : M.carrier 0 0 →ₗ[R] A.HZero := A.mkHZero.toLinearMap.comp φLin
    refine ⟨M.carrier 0 0, M.carrier 1 0, M.addCommGroup 0 0, M.module 0 0,
      M.addCommGroup 1 0, M.module 1 0, M.projective 0 0, M.projective 1 0,
      M.m11 1 0, π, f.h10_zero, ?_, ?_⟩
    · intro x
      refine Quotient.inductionOn' x fun c => ?_
      obtain ⟨w, y, hy, hdy⟩ := f.h00_surj c.1 c.2.1 c.2.2
      exact ⟨w, Quotient.sound' ⟨-y, (A.grade 1).neg_mem hy, by
        rw [map_neg, hdy]; change -(c.1 - f.f00 w) = f.f00 w - c.1; abel⟩⟩
    · ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨z, rfl⟩
        change Quotient.mk'' (φLin (M.m11 1 0 z)) = Quotient.mk'' 0
        exact Quotient.sound' ⟨0, (A.grade 1).zero_mem, by
          simp [φLin, f.f00_m11]⟩
      · intro hx
        have hrel : A.boundariesCon.r (φLin x) 0 := Quotient.exact' hx
        rcases hrel with ⟨y, hy, hdy⟩
        exact f.h00_inj x ⟨y, hy, by simpa [φLin] using hdy⟩

end Converse

end OMA.S_mo_409626

/-- Characterization of dg-algebras admitting a minimal, projective, bounded derived `A∞`-model
concentrated in vertical degree `0` and horizontal degrees `{0, 1}`. -/
theorem OMA.solution : type_of% @OMA.S_mo_409626.main :=
  fun A => ⟨OMA.S_mo_409626.converse A, fun ⟨hH, hs, hpd⟩ => OMA.S_mo_409626.forward A hH hs hpd⟩
