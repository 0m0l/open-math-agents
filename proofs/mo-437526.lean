import OMAStatements.S_mo_437526

open OMA.S_mo_437526 Module
open scoped BigOperators Matrix NNRat

section

variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J]

private def coefficient : Space K J →ₗ[K] K :=
  (LinearMap.snd K J K).comp (LinearMap.snd K K (J × K))

private def radicalInclusion : J →ₗ[K] Space K J :=
  (0 : J →ₗ[K] K).prod ((LinearMap.id : J →ₗ[K] J).prod (0 : J →ₗ[K] K))

private theorem vectorSplit (x : Space K J) :
    x = x.1 • unitVector + liftRadical x.2.1 + x.2.2 • socleVector := by
  apply Prod.ext
  · simp [unitVector, liftRadical, socleVector]
  · apply Prod.ext <;> simp [unitVector, liftRadical, socleVector]

private theorem tableBilinear (m : Multiplication K J) (b : Bilinear K J) :
    ∃ p : Multiplication K (Space K J), ∀ u v, p u v = table m b u v := by
  refine ⟨LinearMap.mk₂ K (table m b) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  all_goals
    intros
    apply Prod.ext
    · simp [table, add_mul, mul_add, mul_assoc, mul_left_comm]
    · apply Prod.ext
      · simp [table, add_smul, smul_add, LinearMap.add_apply, LinearMap.smul_apply]
        module
      · simp [table, LinearMap.add_apply, LinearMap.smul_apply]
        ring

private theorem basisBalance {n : ℕ} (e : Basis (Fin n) K J)
    (m : Multiplication K J) (b : Bilinear K J)
    (h : ∀ i j k, b (m (e i) (e j)) (e k) = b (e i) (m (e j) (e k))) :
    ∀ x y z, b (m x y) z = b x (m y z) := by
  have extend (l r : J →ₗ[K] K) (he : ∀ i, l (e i) = r (e i)) (x : J) :
      l x = r x := DFunLike.congr_fun (e.ext he) x
  have hyz (i j : Fin n) (z : J) : b (m (e i) (e j)) z = b (e i) (m (e j) z) :=
    extend (b (m (e i) (e j))) ((b (e i)).comp (m (e j))) (h i j) z
  have hx (i : Fin n) (y z : J) : b (m (e i) y) z = b (e i) (m y z) :=
    extend ((b.flip z).comp (m (e i))) ((b (e i)).comp (m.flip z)) (hyz i · z) y
  intro x y z
  exact extend ((b.flip z).comp (m.flip y)) (b.flip (m y z)) (hx · y z) x

private theorem gramRegular {n : ℕ} (e : Basis (Fin n) K J) (b : Bilinear K J) :
    (gram e b).det ≠ 0 ↔ ∀ x, (∀ y, b y x = 0) → x = 0 := by
  classical
  have evalVec (v : Fin n → K) (i : Fin n) :
      ((gram e b) *ᵥ v) i = b (e i) (∑ j, v j • e j) := by
    simp only [Matrix.mulVec, dotProduct, gram, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro hd x hx
    have hvec : gram e b *ᵥ (fun j => e.repr x j) = 0 := by
      funext i
      rw [evalVec, e.sum_repr, hx]
      rfl
    by_contra hne
    apply hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, ?_, hvec⟩)
    intro h
    exact hne (e.repr.injective (by ext j; simpa using congrFun h j))
  · intro hr hd
    obtain ⟨v, hv, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let x : J := ∑ j, v j • e j
    have hi (i : Fin n) : b (e i) x = 0 := by
      rw [← evalVec v i, hcv]
      rfl
    have hx : x = 0 := hr x fun y => by
      have hz : b.flip x = (0 : J →ₗ[K] K) := e.ext fun i => hi i
      exact DFunLike.congr_fun hz y
    apply hv
    funext i
    have hi' := congrArg (fun w => e.repr w i) hx
    change e.repr (∑ j, v j • e j) i = e.repr (0 : J) i at hi'
    rw [e.repr_sum_self] at hi'
    simpa using hi'

private theorem nilpotentExtension (m : Multiplication K J)
    (p : Multiplication K (Space K J)) (hn : nilpotentOn m fun _ => True)
    (hproj : ∀ u v, (p u v).1 = u.1 * v.1 ∧
      (p u v).2.1 = u.1 • v.2.1 + v.1 • u.2.1 + m u.2.1 v.2.1)
    (hs : ∀ u, p u socleVector = u.1 • socleVector) :
    nilpotentOn p (fun x => x.1 = 0) := by
  obtain ⟨N, hN⟩ := hn
  have foldProjection (xs : List (Space K J)) (x : Space K J) (hx : x.1 = 0)
      (hxs : ∀ a ∈ xs, a.1 = 0) : (xs.foldr (fun a z => p a z) x).1 = 0 ∧
      (xs.foldr (fun a z => p a z) x).2.1 = (xs.map fun a => a.2.1).foldr (fun a z => m a z) x.2.1 := by
    induction xs with
    | nil => exact ⟨hx, rfl⟩
    | cons a xs ih =>
      have ha := hxs a (by simp)
      have hs' := ih fun u hu => hxs u (List.mem_cons_of_mem a hu)
      simp only [List.foldr_cons, List.map_cons]
      exact ⟨by simp [(hproj _ _).1, ha], by simp [(hproj _ _).2, ha, hs'.1, hs'.2]⟩
  refine ⟨N + 1, ?_⟩
  intro xs x hlen hxs hx
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    let w := xs.foldr (fun a z => p a z) x
    have hw := foldProjection xs x hx fun u hu => hxs u (List.mem_cons_of_mem a hu)
    have hlen' : (xs.map fun u => u.2.1).length = N := by simpa using hlen
    have hm' := hN _ x.2.1 hlen' (fun _ _ => trivial) trivial
    have hw' : w = w.2.2 • socleVector := by
      have hw₁ : w.1 = 0 := hw.1
      have hw₂ : w.2.1 = 0 := hw.2.trans hm'
      exact Prod.ext (by simpa [socleVector] using hw₁)
        (Prod.ext (by simpa [socleVector] using hw₂) (by simp [socleVector]))
    have ha := hxs a (by simp)
    change p a w = 0
    rw [hw', map_smul, hs, ha, zero_smul, smul_zero]

private theorem buildExtension (m : Multiplication K J) (b : Bilinear K J)
    (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (hn : nilpotentOn m fun _ => True)
    (hb : ∀ x y z, b (m x y) z = b x (m y z))
    (hr : ∀ x, (∀ y, b y x = 0) → x = 0) :
    ∃ p, Realizes m p ∧ ∀ u v, p u v = table m b u v := by
  obtain ⟨p, hp⟩ := tableBilinear m b
  refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hp⟩
  · intro u v w
    simp only [hp]
    apply Prod.ext
    · simp [table, mul_assoc]
    · apply Prod.ext
      · simp only [table, smul_add, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, hm]
        simp_rw [smul_smul]
        rw [mul_comm w.1 v.1, mul_comm w.1 u.1]
        abel
      · simp only [table, mul_add, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hb]
        ring
  · intro u
    simp [hp, table, unitVector]
  · intro u v
    simp [hp, table]
  · intro u
    simp [hp, table, socleVector]
  · intro u
    constructor
    · rintro ⟨h₁, h₂⟩
      have hScalar : u.1 = 0 := by
        simpa [hp, table, socleVector] using congrArg Prod.snd (congrArg Prod.snd h₂)
      refine ⟨hScalar, hr _ fun x => ?_⟩
      simpa [hp, table, liftRadical, hScalar] using
        congrArg Prod.snd (congrArg Prod.snd (h₁ x))
    · rintro ⟨h₁, h₂⟩
      simp [hp, table, liftRadical, socleVector, h₁, h₂]
  · refine ⟨coefficient, fun u hu => ?_⟩
    have h₁ : u.1 = 0 := by simpa [coefficient, hp, table, socleVector] using hu socleVector
    have h₃ : u.2.2 = 0 := by simpa [coefficient, hp, table, unitVector] using hu unitVector
    have h₂ : u.2.1 = 0 := hr _ fun x => by
      simpa [coefficient, hp, table, liftRadical] using hu (liftRadical x)
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · apply nilpotentExtension m p hn
    · intro u v
      simp [hp, table]
    · intro u
      simp [hp, table, socleVector]

private theorem extractForm (m : Multiplication K J) {p : Multiplication K (Space K J)}
    (h : Realizes m p) :
    ∃ b : Bilinear K J,
      (∀ x y z, b (m x y) z = b x (m y z)) ∧
      (∀ x, (∀ y, b y x = 0) → x = 0) := by
  obtain ⟨ha, hone, hproj, hs, _, ⟨f, hf⟩, _⟩ := h
  have hse : (socleVector : Space K J) ≠ 0 := by
    intro h0
    have := congrArg (fun u : Space K J => u.2.2) h0
    exact one_ne_zero this
  have hfe : f socleVector ≠ 0 := by
    intro h0
    apply hse (hf socleVector fun v => ?_)
    rw [(hs v).2, map_smul, h0, smul_zero]
  let s : J →ₗ[K] Space K J :=
    radicalInclusion -
      (LinearMap.toSpanSingleton K _ (socleVector : Space K J)).comp
        ((f socleVector)⁻¹ • (f.comp radicalInclusion))
  have s_apply (x : J) :
      s x = liftRadical x - ((f socleVector)⁻¹ * f (liftRadical x)) • socleVector := rfl
  have s_fst (x : J) : (s x).1 = 0 := by simp [s_apply, liftRadical, socleVector]
  have s_mid (x : J) : (s x).2.1 = x := by simp [s_apply, liftRadical, socleVector]
  have fs (x : J) : f (s x) = 0 := by
    rw [s_apply, map_sub, map_smul, smul_eq_mul, mul_assoc, mul_comm (f (liftRadical x)),
      ← mul_assoc, inv_mul_cancel₀ hfe, one_mul, sub_self]
  let b : Bilinear K J := (f socleVector)⁻¹ •
    ((LinearMap.compr₂ p f).compl₁₂ s s)
  have b_apply (x y : J) : b x y = (f socleVector)⁻¹ * f (p (s x) (s y)) := rfl
  have product (x y : J) : p (s x) (s y) = s (m x y) + b x y • socleVector := by
    have h1 : (p (s x) (s y)).1 = 0 := by simp [(hproj _ _).1, s_fst]
    have h2 : (p (s x) (s y)).2.1 = m x y := by
      simp [(hproj _ _).2, s_fst, s_mid]
    let a := (p (s x) (s y)).2.2 - (s (m x y)).2.2
    have heq : p (s x) (s y) = s (m x y) + a • socleVector := by
      apply Prod.ext
      · simp [h1, s_fst, socleVector]
      · apply Prod.ext
        · simp [h2, s_mid, socleVector]
        · simp [a, socleVector]
    have hba : b x y = a := by
      rw [b_apply, heq, map_add, fs, zero_add, map_smul, smul_eq_mul, mul_comm a,
        ← mul_assoc, inv_mul_cancel₀ hfe, one_mul]
    rwa [hba]
  have hzL (x : J) : p socleVector (s x) = 0 := by rw [(hs _).1, s_fst, zero_smul]
  have hzR (x : J) : p (s x) socleVector = 0 := by rw [(hs _).2, s_fst, zero_smul]
  refine ⟨b, ?_, ?_⟩
  · intro x y z
    have hh := ha (s x) (s y) (s z)
    rw [product x y, product y z, LinearMap.map_add₂, LinearMap.map_smul₂,
      hzL, smul_zero, add_zero, map_add, map_smul, hzR, smul_zero, add_zero] at hh
    rw [b_apply, b_apply, hh]
  · intro x hx
    have hx' : s x = 0 := hf _ fun v => by
      have hv : v = v.1 • unitVector + s v.2.1 +
          (v.2.2 - (s v.2.1).2.2) • socleVector := by
        apply Prod.ext
        · simp [unitVector, s_fst, socleVector]
        · apply Prod.ext
          · simp [unitVector, s_mid, socleVector]
          · simp [unitVector, socleVector]
      nth_rw 1 [hv]
      rw [LinearMap.map_add₂, LinearMap.map_add₂, LinearMap.map_smul₂,
        LinearMap.map_smul₂, (hone _).1, hzL, smul_zero, add_zero,
        product, hx, zero_smul, add_zero, map_add, map_smul, fs, fs, smul_zero, add_zero]
    simpa [s_mid] using congrArg (fun v : Space K J => v.2.1) hx'

private theorem evaluateDeterminant {n d : ℕ} (e : Basis (Fin n) K J)
    (forms : Fin d → Bilinear K J) (t : Fin d → K) :
    MvPolynomial.eval t (genericGram e forms).det = (gram e (combination forms t)).det := by
  rw [(MvPolynomial.eval t).map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericGram, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, gram, combination, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_comm]

private theorem determinantDegree {n d : ℕ} (e : Basis (Fin n) K J)
    (forms : Fin d → Bilinear K J) : (genericGram e forms).det.totalDegree ≤ n := by
  have hentry (i j : Fin n) : (genericGram e forms i j).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro k _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hp : (∏ i, genericGram e forms (σ i) i).totalDegree ≤ n :=
    (MvPolynomial.totalDegree_finsetProd ..).trans
      (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hentry (σ i) i))
  have hc : (↑(Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) K).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin d) K)]
    exact MvPolynomial.totalDegree_C _
  simpa only [hc, zero_add] using hp

private theorem gridWitness {d : ℕ} {p : MvPolynomial (Fin d) K}
    (hp : p ≠ 0) (grid : Finset K) (hg : p.totalDegree < grid.card) :
    ∃ t : Fin d → K, (∀ i, t i ∈ grid) ∧ MvPolynomial.eval t p ≠ 0 := by
  classical
  by_contra! h
  have hfilter : ((Fintype.piFinset fun _ : Fin d => grid).filter
      (fun t => MvPolynomial.eval t p = 0)) = Fintype.piFinset (fun _ : Fin d => grid) :=
    Finset.filter_eq_self.mpr fun t ht => h t (Fintype.mem_piFinset.mp ht)
  have hz := MvPolynomial.schwartz_zippel_totalDegree hp grid
  rw [hfilter, Fintype.card_piFinset_const] at hz
  have hpos : (0 : ℚ≥0) < grid.card := by exact_mod_cast (Nat.zero_lt_of_lt hg)
  push_cast at hz
  rw [div_self (pow_ne_zero _ hpos.ne')] at hz
  have hlt : (p.totalDegree : ℚ≥0) / grid.card < 1 :=
    (div_lt_one hpos).mpr (by exact_mod_cast hg)
  exact (not_lt_of_ge hz) hlt

end

private theorem coordinateCriterion : CoordinateCriterion := by
  intro K J f a mod n e m hm hn
  have construct (b : Bilinear K J) (h : passes m e b) :=
    buildExtension m b hm hn (basisBalance e m b h.1) ((gramRegular e b).mp h.2)
  have criterion : (∃ p, Realizes m p) ↔ ∃ b, passes m e b := by
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨b, hb, hr⟩ := extractForm m hp
      exact ⟨b, fun i j k => hb (e i) (e j) (e k), (gramRegular e b).mpr hr⟩
    · rintro ⟨b, h⟩
      obtain ⟨p, hp, _⟩ := construct b h
      exact ⟨p, hp⟩
  refine ⟨criterion, construct, ?_⟩
  intro d forms hforms grid hg
  constructor
  · intro h
    obtain ⟨b, hb, hd⟩ := criterion.mp h
    obtain ⟨t, rfl⟩ := (hforms b).mp hb
    rcases hg with hlarge | hfull
    · have hp : (genericGram e forms).det ≠ 0 := by
        intro hp
        apply hd
        rw [← evaluateDeterminant e forms t, hp, map_zero]
      obtain ⟨s, hs, hne⟩ :=
        gridWitness hp grid ((determinantDegree e forms).trans_lt hlarge)
      exact ⟨s, hs, by simpa only [evaluateDeterminant] using hne⟩
    · exact ⟨t, fun i => hfull (t i), hd⟩
  · rintro ⟨t, _, ht⟩
    exact criterion.mpr ⟨_, (hforms _).mpr ⟨t, rfl⟩, ht⟩

section Coordinates

variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J] {n : ℕ}

private theorem flattenReshape (e : Basis (Fin n) K J) (v : Fin n × Fin n → K) :
    flatten (gram e (reshapeForm e v)) = v := by
  funext p
  rcases p with ⟨i, j⟩
  simp [flatten, gram, reshapeForm]

private theorem flattenInjective (e : Basis (Fin n) K J) :
    Function.Injective (fun b => flatten (gram e b)) := by
  intro b c h
  apply e.ext
  intro i
  apply e.ext
  intro j
  exact congrFun h (i, j)

private theorem equationRow (m : Multiplication K J) (e : Basis (Fin n) K J)
    (b : Bilinear K J) (i j k : Fin n) :
    ((equationMatrix m e).mulVec (flatten (gram e b))) (i, j, k) =
      b (m (e i) (e j)) (e k) - b (e i) (m (e j) (e k)) := by
  classical
  have h₁ := e.sum_repr (m (e i) (e j))
  have h₂ := e.sum_repr (m (e j) (e k))
  nth_rw 1 [← h₁, ← h₂]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, equationMatrix, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, smul_eq_mul, flatten, gram]
  simp [structureConstants]

private theorem equations (m : Multiplication K J) (e : Basis (Fin n) K J)
    (b : Bilinear K J) :
    b ∈ balancedForms m e ↔ (equationMatrix m e).mulVec (flatten (gram e b)) = 0 := by
  constructor
  · intro h
    funext p
    rcases p with ⟨i, j, k⟩
    exact (equationRow m e b i j k).trans (sub_eq_zero.mpr (h i j k))
  · intro h i j k
    exact sub_eq_zero.mp ((equationRow m e b i j k).symm.trans (congrFun h (i, j, k)))

private theorem kernelSpanning (m : Multiplication K J) (e : Basis (Fin n) K J)
    {d : ℕ} (v : Fin d → Fin n × Fin n → K)
    (hv : ∀ w, (equationMatrix m e).mulVec w = 0 ↔ ∃ t : Fin d → K,
        w = ∑ j, t j • v j) (b : Bilinear K J) :
    b ∈ balancedForms m e ↔ ∃ t, b = combination (fun j => reshapeForm e (v j)) t := by
  have hsum (t : Fin d → K) :
      flatten (gram e (combination (fun j => reshapeForm e (v j)) t)) = ∑ j, t j • v j := by
    funext p
    rcases p with ⟨i, j⟩
    simp [flatten, gram, combination, reshapeForm, LinearMap.sum_apply]
  rw [equations, hv]
  exact exists_congr fun t => by rw [← hsum t, (flattenInjective e).eq_iff]

end Coordinates

section Algebras

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

private theorem quotientViaMap :
    IsSocleQuotient K B A ↔ ∃ q : B →ₐ[K] A, SocleQuotient q := by
  constructor
  · rintro ⟨S, _, hS, ⟨iso⟩⟩
    let π := Ideal.Quotient.mkₐ K S
    refine ⟨iso.toAlgHom.comp π, iso.surjective.comp (Ideal.Quotient.mkₐ_surjective K S), ?_⟩
    rw [← hS]
    ext x
    change iso (π x) = 0 ↔ x ∈ S
    rw [← map_zero iso, iso.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  · rintro ⟨q, hq, hker⟩
    exact ⟨RingHom.ker q.toRingHom, inferInstance, hker,
      ⟨Ideal.quotientKerAlgEquivOfSurjective hq⟩⟩

private theorem foldIdeal (D : Ideal B) [D.IsTwoSided] (xs : List B) (x : B)
    (hxs : ∀ a ∈ xs, a ∈ D) (hx : x ∈ D) :
    xs.foldr (· * ·) x ∈ D ^ (xs.length + 1) := by
  induction xs with
  | nil => simpa [Submodule.pow_one] using hx
  | cons a xs ih =>
    simp only [List.foldr_cons, List.length_cons, Ideal.IsTwoSided.pow_succ (n := xs.length + 1)]
    exact Ideal.mul_mem_mul (hxs _ (by simp)) (ih fun z hz => hxs z (by simp [hz]))

private theorem inputNilpotent {g : ℕ} {I : Ideal (FreeAlgebra K (Fin g))}
    [I.IsTwoSided] (h : Admissible I) :
    IsNilpotent (RingHom.ker (residue h).toRingHom) := by
  let π := Ideal.Quotient.mkₐ K I
  let D := RingHom.ker (Augmentation (K := K) g).toRingHom
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  haveI : RingHomSurjective π.toRingHom := ⟨hπ⟩
  have heq : D.map π.toRingHom = RingHom.ker (residue h).toRingHom := by
    ext x
    obtain ⟨a, rfl⟩ := hπ x
    rw [Ideal.mem_map_iff_of_surjective π.toRingHom hπ]
    change (∃ z, z ∈ D ∧ π z = π a) ↔ residue h (π a) = 0
    constructor
    · rintro ⟨z, hz, hza⟩
      rw [← hza]
      exact hz
    · exact fun ha => ⟨a, ha, rfl⟩
  obtain ⟨N, _, hN⟩ := h.1
  have hpow (k : ℕ) : (D.map π.toRingHom) ^ k ≤ (D ^ k).map π.toRingHom := by
    induction k with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
    | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective π.toRingHom hπ).mp ha
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective π.toRingHom hπ).mp (ih hb)
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul hx hy)
  refine ⟨N, ?_⟩
  change _ = (⊥ : Ideal _)
  rw [← heq]
  refine le_bot_iff.mp ((hpow N).trans (Ideal.map_le_iff_le_comap.mpr ?_))
  exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hN hx)

private theorem radNilpotent (ε : A →ₐ[K] K)
    (h : IsNilpotent (RingHom.ker ε.toRingHom)) :
    nilpotentOn (radMul ε) (fun _ => True) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun xs x hx _ _ => Subtype.ext ?_⟩
  have heq (ys : List (Rad ε)) :
      ((ys.foldr (fun a z => radMul ε a z) x : Rad ε) : A) =
        (ys.map Subtype.val).foldr (· * ·) (x : A) := by
    induction ys with
    | nil => rfl
    | cons a ys ih => exact congrArg ((a : A) * ·) ih
  rw [heq]
  have hz := foldIdeal (RingHom.ker ε.toRingHom) (xs.map Subtype.val) (x : A)
    (List.forall_mem_map.mpr fun (a : Rad ε) _ => (show ε a = 0 from a.property))
    (show ε x = 0 from x.property)
  rw [List.length_map, hx] at hz
  exact (Ideal.pow_le_pow_right N.le_succ |>.trans_eq hN) hz

private theorem socleAnn [IsArtinianRing B] (x : B) :
    x ∈ leftSocle B ↔ ∀ r ∈ Ring.jacobson B, r * x = 0 := by
  let R := Ring.jacobson B
  let S : Ideal B :=
    { carrier := {z | ∀ r ∈ R, r * z = 0}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb r hr; rw [mul_add, ha r hr, hb r hr, add_zero]
      smul_mem' := by
        intro a b hb r hr
        change r * (a * b) = 0
        rw [← mul_assoc]
        exact hb _ (R.mul_mem_right _ hr) }
  change x ∈ leftSocle B ↔ x ∈ S
  constructor
  · apply (show leftSocle B ≤ S from sSup_le fun L hL y hy r hr => ?_)
    haveI : IsSimpleModule B L := hL
    have h := IsSemisimpleModule.jacobson_le_annihilator B L hr
    exact congrArg Subtype.val (Module.mem_annihilator.mp h ⟨y, hy⟩)
  · intro hx
    let π := Ideal.Quotient.mk R
    let ι : (B ⧸ R) →ₛₗ[π] (B ⧸ R) :=
      ⟨AddHom.id _, fun _ _ => rfl⟩
    haveI : RingHomSurjective π := ⟨Ideal.Quotient.mk_surjective⟩
    haveI : IsSemisimpleModule B (B ⧸ R) :=
      (ι.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance
    let f := R.liftQ (LinearMap.toSpanSingleton B B x) (fun r hr => hx r hr)
    haveI : IsSemisimpleModule B (LinearMap.range f) := IsSemisimpleModule.range _
    have hs := IsSemisimpleModule.sSup_simples_eq_top B (LinearMap.range f)
    have hle : LinearMap.range f ≤ leftSocle B := by
      rw [← Submodule.range_subtype (LinearMap.range f), ← Submodule.map_top,
        Submodule.map_le_iff_le_comap, ← hs]
      apply sSup_le
      intro L hL
      apply Submodule.map_le_iff_le_comap.mp
      apply le_sSup
      haveI : IsSimpleModule B L := hL
      exact (LinearEquiv.isSimpleModule_iff
        (Submodule.equivMapOfInjective _ (LinearMap.range f).subtype_injective L)).mp hL
    apply hle
    exact ⟨R.mkQ 1, one_mul _⟩

private theorem radicalImage [IsArtinianRing B] (ε : A →ₐ[K] K)
    (hn : ∀ a, ε a = 0 → IsNilpotent a)
    (q : B →ₐ[K] A) (hq : Function.Surjective q) :
    (Ring.jacobson B).map q.toRingHom = RingHom.ker ε.toRingHom := by
  let R := Ring.jacobson B
  let D := R.map q.toRingHom
  let J := RingHom.ker ε.toRingHom
  haveI : RingHomSurjective q.toRingHom := ⟨hq⟩
  have hle : D ≤ J := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hq).mp ha
    obtain ⟨N, hN⟩ := (IsSemiprimaryRing.isNilpotent (R := B))
    have hm : r ^ N ∈ (Ring.jacobson B) ^ N := Ideal.pow_mem_pow hr N
    rw [hN] at hm
    have hzero : r ^ N = 0 := hm
    exact IsNilpotent.eq_zero (⟨N, by simpa only [← map_pow, hzero, map_zero]⟩ :
      IsNilpotent (ε (q r)))
  apply le_antisymm hle
  let φ : (B ⧸ R) →+* (A ⧸ D) :=
    Ideal.quotientMap D q.toRingHom (fun _ hr => Ideal.mem_map_of_mem _ hr)
  haveI : IsSemisimpleRing (A ⧸ D) :=
    φ.isSemisimpleRing_of_surjective (Ideal.quotientMap_surjective hq)
  let π := Ideal.Quotient.mk D
  obtain ⟨u, hu, he⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (J.map π)
  have hum : u ∈ J.map π := he ▸ Ideal.mem_span_singleton_self u
  obtain ⟨a, ha, hπ⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hum
  obtain ⟨N, hzero⟩ := hn a ha
  have hu0 : u = 0 := hu.eq_zero_of_isNilpotent
    ⟨N, by rw [← hπ, ← map_pow, hzero, map_zero]⟩
  intro a ha
  have hz : π a ∈ (⊥ : Ideal (A ⧸ D)) := by
    simpa [he, hu0] using Ideal.mem_map_of_mem π ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

private noncomputable def pairing (f : B →ₗ[K] K) : Bilinear K B :=
  LinearMap.mk₂ K (fun x y => f (x * y))
    (by intros; rw [add_mul, map_add]) (by intros; rw [smul_mul_assoc, map_smul])
    (by intros; rw [mul_add, map_add]) (by intros; rw [mul_smul_comm, map_smul])

private theorem frobDual [Module.Finite K B] (f : B →ₗ[K] K)
    (hf : ∀ x, (∀ y, f (y * x) = 0) → x = 0) :
    Function.Bijective (pairing f).flip := by
  have hinj : Function.Injective (pairing f).flip := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply le_bot_iff.mp
    intro x hx
    exact hf x fun y => DFunLike.congr_fun hx y
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj

private theorem rightAnn [Module.Finite K B] (f : B →ₗ[K] K)
    (hf : ∀ x, (∀ y, f (y * x) = 0) → x = 0) (s : B)
    (hs : ∀ r ∈ Ring.jacobson B, r * s = 0) (r : B) (hr : r ∈ Ring.jacobson B) :
    s * r = 0 := by
  let P := pairing f
  have hP := frobDual f hf
  let T := LinearEquiv.ofBijective P.flip hP
  let ν := T.symm.toLinearMap.comp P
  have hν (a b : B) : f (b * ν a) = f (a * b) :=
    DFunLike.congr_fun (T.apply_symm_apply (P a)) b
  have hνinj : Function.Injective ν := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro a ha
    change ν a = 0 at ha
    apply hf a
    intro b
    obtain ⟨c, hc⟩ := hP.2 (P b)
    change P.flip c = P b at hc
    have he := DFunLike.congr_fun hc a
    change f (a * c) = f (b * a) at he
    rw [← he, ← hν, ha, mul_zero, map_zero]
  let σ : B →+* B :=
    { ν.toAddMonoidHom with
      map_one' := hP.1 (LinearMap.ext fun y => by change f (y * ν 1) = f (y * 1); simp [hν])
      map_mul' := fun a b => hP.1 (LinearMap.ext fun y => by
        change f (y * ν (a * b)) = f (y * (ν a * ν b))
        rw [hν, mul_assoc, ← hν a, mul_assoc, ← hν b, mul_assoc]) }
  haveI : RingHomSurjective σ :=
    ⟨LinearMap.surjective_of_injective hνinj⟩
  apply hf
  intro y
  rw [← mul_assoc]
  -- Move the radical element to the other edge of the pairing.
  obtain ⟨u, hu⟩ := (show Function.Surjective σ from RingHomSurjective.is_surjective) r
  have huR : u ∈ Ring.jacobson B := by
    let τ : B ≃+* B := RingEquiv.ofBijective σ ⟨hνinj, RingHomSurjective.is_surjective⟩
    haveI : RingHomSurjective τ.symm.toRingHom := ⟨τ.symm.surjective⟩
    have h := Ring.le_comap_jacobson τ.symm.toRingHom hr
    have hu' : τ u = r := hu
    rw [← hu'] at h
    simpa using h
  change ν u = r at hu
  rw [← hu, hν, ← mul_assoc,
    hs (u * y) ((Ring.jacobson B).mul_mem_right _ huR), map_zero]

private theorem centralGenerator {C : Type} [Ring C] [IsSemisimpleRing C]
    (I : Ideal C) [I.IsTwoSided] :
    ∃ e ∈ I, e * e = e ∧ (∀ x ∈ I, e * x = x ∧ x * e = x) ∧
      (∀ x, e * x = x * e) := by
  obtain ⟨e, he, heq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have em : e ∈ I := heq ▸ Ideal.mem_span_singleton_self e
  have hR (x) (hx : x ∈ I) : x * e = x := by
    rw [heq, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [mul_assoc, he.eq]
  haveI : IsSemisimpleRing Cᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  let J := I.toTwoSided.asIdealOpposite
  obtain ⟨a, ha, haq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent J
  have am : a.unop ∈ I := Ideal.mem_toTwoSided.mp
    (TwoSidedIdeal.mem_asIdealOpposite.mp
      (show a ∈ J from haq ▸ Ideal.mem_span_singleton_self a))
  have hL (x) (hx : x ∈ I) : a.unop * x = x := by
    have hx' : MulOpposite.op x ∈ J :=
      TwoSidedIdeal.mem_asIdealOpposite.mpr (Ideal.mem_toTwoSided.mpr hx)
    rw [haq, Ideal.mem_span_singleton'] at hx'
    obtain ⟨y, hy⟩ := hx'
    have hxy : MulOpposite.op x * a = MulOpposite.op x := by
      rw [← hy, mul_assoc, ha.eq]
    exact congrArg MulOpposite.unop hxy
  have hea : a.unop = e := (hR _ am).symm.trans (hL _ em)
  simp only [hea] at hL
  refine ⟨e, em, he.eq, fun x hx => ⟨hL x hx, hR x hx⟩, fun x => ?_⟩
  rw [← hR (e * x) (I.mul_mem_right _ em), ← hL (x * e) (I.mul_mem_left _ em),
    mul_assoc]

private theorem normalizedAux [Module.Finite K B] (ε : A →ₐ[K] K)
    (hn : IsNilpotent (RingHom.ker ε.toRingHom)) (q : B →ₐ[K] A)
    (hq : SocleQuotient q) (f : B →ₗ[K] K)
    (hf : ∀ x, (∀ y, f (y * x) = 0) → x = 0) :
    ∃ e s : B, e * e = e ∧ (∀ x, e * x = x * e) ∧ q e = 0 ∧
    e ∈ leftSocle B ∧ s ≠ 0 ∧ e * s = 0 ∧ f s = 1 ∧
    (∀ x, e * x = 0 → (q x = 0 ↔ ∃ c : K, x = c • s)) ∧
    (∀ x, x * s = ε (q x) • s ∧ s * x = ε (q x) • s) := by
  haveI : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let R := Ring.jacobson B
  let I := RingHom.ker q.toRingHom
  let π := Ideal.Quotient.mk R
  let χ := ε.comp q
  haveI : RingHomSurjective π := ⟨Ideal.Quotient.mk_surjective⟩
  have hI (x : B) : x ∈ I ↔ ∀ r ∈ R, r * x = 0 := by
    change x ∈ RingHom.ker q.toRingHom ↔ _
    rw [hq.2]
    exact socleAnn x
  have annR (x : B) (hx : x ∈ I) (r : B) (hr : r ∈ R) : x * r = 0 :=
    rightAnn f hf x ((hI x).mp hx) r hr
  have hqR := radicalImage ε (fun a ha => by
    obtain ⟨N, hN⟩ := hn
    have hm : a ^ N ∈ (RingHom.ker ε.toRingHom) ^ N := Ideal.pow_mem_pow ha N
    rw [hN] at hm
    exact ⟨N, hm⟩) q hq.1
  have decomp (x : B) (hx : χ x = 0) : ∃ r ∈ R, ∃ i ∈ I, x = r + i := by
    have hm : q x ∈ RingHom.ker ε.toRingHom := hx
    rw [← hqR] at hm
    obtain ⟨r, hr, he⟩ :=
      (Ideal.mem_map_iff_of_surjective q.toRingHom hq.1).mp hm
    change q r = q x at he
    exact ⟨r, hr, x - r, by change q (x - r) = 0; rw [map_sub, he, sub_self], by abel⟩
  have χR (r : B) (hr : r ∈ R) : χ r = 0 := by
    change q r ∈ RingHom.ker ε.toRingHom
    rw [← hqR]
    exact Ideal.mem_map_of_mem q.toRingHom hr
  obtain ⟨a, ham, ha, hAu, hAc⟩ := centralGenerator (I.map π)
  obtain ⟨t, ht, hta⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp ham
  let e := t * t
  have heI : e ∈ I := I.mul_mem_left _ ht
  have hte : t * t - t ∈ R := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change π (t * t - t) = 0
    rw [map_sub, map_mul, hta, ha, sub_self])
  have h3 : e * t = e := by
    have h := (hI t).mp ht _ hte
    rwa [sub_mul, sub_eq_zero] at h
  have hee : e * e = e := by change e * (t * t) = e; rw [← mul_assoc, h3, h3]
  have hπe : π e = a := by change π (t * t) = a; rw [map_mul, hta, ha]
  have ecentral (x : B) : e * x = x * e := by
    let c := e * x - x * e
    have hc : c ∈ R := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π (e * x - x * e) = 0
      rw [map_sub, map_mul π e x, map_mul π x e, hπe, hAc, sub_self])
    have hl := annR e heI c hc
    have hr := (hI e).mp heI c hc
    change e * (e * x - x * e) = 0 at hl
    change (e * x - x * e) * e = 0 at hr
    rw [mul_sub, ← mul_assoc e e, hee, sub_eq_zero] at hl
    rw [sub_mul, mul_assoc x e e, hee, sub_eq_zero] at hr
    exact hl.trans (mul_assoc e x e |>.symm.trans hr)
  have remR (x : B) (hx : x ∈ I) (hex : e * x = 0) : x ∈ R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [← (hAu (π x) (Ideal.mem_map_of_mem π hx)).1, ← hπe, ← map_mul, hex, map_zero]
  obtain ⟨s, hs⟩ := (frobDual f hf).2 χ.toLinearMap
  have hs' (x : B) : f (x * s) = χ x := DFunLike.congr_fun hs x
  have hfs : f s = 1 := by simpa only [one_mul, map_one] using hs' 1
  have hsn : s ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simpa [hz] using hfs.symm)
  have hmul (x : B) : x * s = χ x • s := by
    apply sub_eq_zero.mp
    apply hf
    intro y
    rw [mul_sub, ← mul_assoc, mul_smul_comm, map_sub, map_smul, hs', hs',
      map_mul, smul_eq_mul, mul_comm, sub_self]
  have hqe : q e = 0 := heI
  have hχe : χ e = 0 := by change ε (q e) = 0; rw [hqe, map_zero]
  have hes : e * s = 0 := by rw [hmul, hχe, zero_smul]
  have hsI : s ∈ I := (hI s).mpr fun r hr => by rw [hmul, χR r hr, zero_smul]
  have hsR : s ∈ R := remR s hsI hes
  have diff (x : B) : χ (x - χ x • (1 : B)) = 0 := by simp
  have hsmul (x : B) : s * x = χ x • s := by
    obtain ⟨r, hr, i, hi, hd⟩ := decomp _ (diff x)
    have hh := congrArg (s * ·) hd
    rw [mul_sub, mul_smul_comm, mul_one, mul_add, annR _ hsI _ hr,
      (hI i).mp hi s hsR, add_zero, sub_eq_zero] at hh
    exact hh
  have heS : e ∈ leftSocle B := by rw [← hq.2]; exact heI
  refine ⟨e, s, hee, ecentral, hqe, heS, hsn, hes, hfs, ?_, fun x => ⟨hmul x, hsmul x⟩⟩
  intro x hex
  constructor
  · intro hx
    have hxI : x ∈ I := hx
    have hxR := remR x hxI hex
    use f x
    apply sub_eq_zero.mp
    apply hf
    intro y
    obtain ⟨r, hr, i, hi, hd⟩ := decomp _ (diff y)
    have hh := congrArg (· * x) hd
    rw [sub_mul, smul_mul_assoc, one_mul, add_mul, (hI x).mp hxI r hr,
      annR i hi x hxR, add_zero, sub_eq_zero] at hh
    rw [mul_sub, mul_smul_comm, map_sub, map_smul, hs', hh, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · rintro ⟨c, rfl⟩
    rw [map_smul, show q s = 0 from hsI, smul_zero]

private theorem witnessForm [Module.Finite K B] (ε : A →ₐ[K] K)
    (hn : IsNilpotent (RingHom.ker ε.toRingHom)) (q : B →ₐ[K] A)
    (hq : SocleQuotient q) (f : B →ₗ[K] K)
    (hf : ∀ x, (∀ y, f (y * x) = 0) → x = 0) :
    Normalized ε q ∧ ∃ b : Bilinear K (Rad ε),
      (∀ x y z, b (radMul ε x y) z = b x (radMul ε y z)) ∧
      (∀ x, (∀ y, b y x = 0) → x = 0) := by
  obtain ⟨e, s, he, hc, hqe, heS, hsn, hes, hfs, hker, hs⟩ := normalizedAux ε hn q hq f hf
  have hcorner (x : B) : e * (x - e * x) = 0 := by rw [mul_sub, ← mul_assoc, he, sub_self]
  have hqcorner (x : B) : q (x - e * x) = q x := by rw [map_sub, map_mul, hqe, zero_mul, sub_zero]
  refine ⟨⟨e, s, he, hc, hqe, heS, ?_, hsn, hes, hker, hs, ?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := hq.1 a
    exact ⟨x - e * x, hcorner x, hqcorner x⟩
  · refine ⟨f, fun x hx h => hf x fun y => ?_⟩
    simpa [sub_mul, hc y, mul_assoc, hx] using h (y - e * y) (hcorner y)
  · intro x hx hχ
    obtain ⟨N, hN⟩ := hn
    have hQN : q x ^ N ∈ (RingHom.ker ε.toRingHom) ^ N := Ideal.pow_mem_pow hχ N
    rw [hN] at hQN
    have hQN' : q x ^ N = 0 := hQN
    have hxq : q (x ^ (N + 1)) = 0 := by rw [map_pow, pow_succ, hQN', zero_mul]
    have hxe : e * x ^ (N + 1) = 0 := by rw [pow_succ', ← mul_assoc, hx, zero_mul]
    obtain ⟨c, hcs⟩ := (hker _ hxe).mp hxq
    have hqs : q s = 0 := (hker _ hes).mpr ⟨1, (one_smul K s).symm⟩
    have hss : s * s = 0 := by rw [(hs s).1, hqs, map_zero, zero_smul]
    refine ⟨(N + 1) * 2, ?_⟩
    rw [pow_mul, hcs, pow_two, smul_mul_assoc, mul_smul_comm, hss, smul_zero, smul_zero]
  have hqs : q s = 0 := (hker _ hes).mpr ⟨1, (one_smul K s).symm⟩
  obtain ⟨r, hr⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq.1)
  let L : B →ₗ[K] B := LinearMap.id - LinearMap.mul K B e
  let v := L.comp (r.comp (Rad ε).subtype)
  have hv (x : Rad ε) : v x = r x - e * r x := rfl
  let l := v - (LinearMap.toSpanSingleton K B s).comp (f.comp v)
  have hl (x : Rad ε) : l x = v x - f (v x) • s := rfl
  have heL (x : Rad ε) : e * l x = 0 := by rw [hl, mul_sub, mul_smul_comm, hes, smul_zero, hv, hcorner, sub_zero]
  have hqL (x : Rad ε) : q (l x) = x := by
    rw [hl, hv, map_sub, hqcorner, map_smul, hqs, smul_zero, sub_zero]
    exact DFunLike.congr_fun hr (x : A)
  have hfL (x : Rad ε) : f (l x) = 0 := by rw [hl, map_sub, map_smul, hfs, smul_eq_mul, mul_one, sub_self]
  let b := (pairing f).compl₁₂ l l
  have hb (x y : Rad ε) : b x y = f (l x * l y) := rfl
  have prod (x y : Rad ε) : l x * l y = l (radMul ε x y) + b x y • s := by
    let w := l x * l y - l (radMul ε x y)
    have hew : e * w = 0 := by
      change e * (l x * l y - l (radMul ε x y)) = 0
      rw [mul_sub, ← mul_assoc, heL, heL, zero_mul, sub_zero]
    have hqw : q w = 0 := by
      change q (l x * l y - l (radMul ε x y)) = 0
      rw [map_sub, map_mul, hqL, hqL, hqL]
      exact sub_self _
    obtain ⟨c, hc'⟩ := (hker w hew).mp hqw
    have hcb : b x y = c := by
      have h := congrArg f hc'
      change f (l x * l y - l (radMul ε x y)) = f (c • s) at h
      simpa [hfL, hfs, hb] using h
    exact sub_eq_iff_eq_add'.mp (hcb ▸ hc')
  have hlz (x : Rad ε) : l x * s = 0 := by rw [(hs _).1, hqL, show ε x = 0 from x.property, zero_smul]
  have hzr (x : Rad ε) : s * l x = 0 := by rw [(hs _).2, hqL, show ε x = 0 from x.property, zero_smul]
  refine ⟨b, ?_, ?_⟩
  · intro x y z
    have h := mul_assoc (l x) (l y) (l z)
    rw [prod x y, prod y z, add_mul, smul_mul_assoc, hzr, smul_zero, add_zero,
      mul_add, mul_smul_comm, hlz, smul_zero, add_zero] at h
    exact congrArg f h
  · intro x hx
    have hlx : l x = 0 := hf _ fun a => by
      let c := ε (q a)
      let j : Rad ε := ⟨q a - algebraMap K A c, by change ε _ = 0; simp [c]⟩
      let w := (a - e * a) - (c • (1 - e) + l j)
      have hew : e * w = 0 := by
        change e * ((a - e * a) - (c • (1 - e) + l j)) = 0
        rw [mul_sub, hcorner, mul_add, mul_smul_comm, mul_sub, mul_one, he,
          sub_self, smul_zero, heL, add_zero, sub_zero]
      have hqw : q w = 0 := by
        change q ((a - e * a) - (c • (1 - e) + l j)) = 0
        rw [map_sub, hqcorner, map_add, map_smul, map_sub, map_one, hqe, sub_zero, hqL,
          Algebra.smul_def, mul_one]
        change q a - (algebraMap K A c + (q a - algebraMap K A c)) = 0
        abel
      obtain ⟨d, hd⟩ := (hker w hew).mp hqw
      have ha : a = e * a + c • (1 - e) + l j + d • s := by
        change a - e * a - (c • (1 - e) + l j) = d • s at hd
        have hd' := sub_eq_iff_eq_add.mp hd
        calc
          a = (a - e * a) + e * a := (sub_add_cancel ..).symm
          _ = _ := by rw [hd']; abel
      have hz : (e * a) * l x = 0 := by rw [hc a, mul_assoc, heL, mul_zero]
      nth_rw 1 [ha]
      rw [add_mul, add_mul, add_mul, hz, zero_add, smul_mul_assoc, sub_mul,
        one_mul, heL, sub_zero, smul_mul_assoc, hzr, smul_zero, add_zero, map_add,
        map_smul, hfL, smul_zero, zero_add, ← hb, hx]
    simpa [hqL] using congrArg q hlx

set_option maxHeartbeats 800000 in
private theorem makeWitness [Module.Finite K A] (ε : A →ₐ[K] K) {n : ℕ}
    (e : Basis (Fin n) K (Rad ε)) (b : Bilinear K (Rad ε))
    (p : Multiplication K (Space K (Rad ε))) (hp : Realizes (radMul ε) p)
    (ht : ∀ u v, p u v = table (radMul ε) b u v) :
    PresentedWitness ε e b := by
  classical
  let J := Rad ε
  let V := Space K J
  letI : Ring V :=
    { (inferInstance : AddCommGroup V) with
      mul := fun x y => p x y
      one := unitVector
      mul_assoc := hp.1
      one_mul := fun x => (hp.2.1 x).1
      mul_one := fun x => (hp.2.1 x).2
      left_distrib := fun x y z => map_add (p x) y z
      right_distrib := fun x y z => p.map_add₂ x y z
      zero_mul := fun x => p.map_zero₂ x
      mul_zero := fun x => map_zero (p x) }
  letI : Algebra K V := Algebra.ofModule (fun r x y => p.map_smul₂ r x y)
    (fun r x y => map_smul (p x) r y)
  haveI : Module.Finite K V := inferInstanceAs (Module.Finite K (K × J × K))
  haveI : IsArtinianRing V := isArtinian_of_tower K inferInstance
  have ones : (1 : V) = unitVector := rfl
  let m := radMul ε
  have htable (u v : V) : u * v = table m b u v := ht u v
  let q : V →ₐ[K] A :=
    { toFun := fun u => algebraMap K A u.1 + (u.2.1 : A)
      map_zero' := by simp
      map_one' := by simp [ones, unitVector]
      map_add' := by
        intro a b
        change algebraMap K A (a.1 + b.1) + ((a.2.1 : A) + (b.2.1 : A)) = _
        rw [map_add]; abel
      map_mul' := by
        intro a b
        simp only [htable, table, Submodule.coe_add, Submodule.coe_smul, map_mul,
          add_mul, mul_add]
        change _ + (_ + (a.2.1 : A) * (b.2.1 : A)) = _
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes _ (a.2.1 : A)]
        abel
      commutes' := by
        intro a
        change algebraMap K A (a * 1) + ((a • (0 : J) : J) : A) = _
        simp }
  have hq (x : V) : q x = algebraMap K A x.1 + (x.2.1 : A) := rfl
  have hDim : Module.finrank K (K × J × K) = Module.finrank K A + 1 := by
    let E : LinearMap.range ε.toLinearMap ≃ₗ[K] K :=
      LinearEquiv.ofBijective (LinearMap.range ε.toLinearMap).subtype
        ⟨Subtype.val_injective, fun c => ⟨⟨c, ⟨algebraMap K A c, ε.commutes c⟩⟩, rfl⟩⟩
    have h := ε.toLinearMap.finrank_range_add_finrank_ker
    rw [E.finrank_eq, Module.finrank_self] at h
    change 1 + Module.finrank K J = Module.finrank K A at h
    simp only [Module.finrank_prod, Module.finrank_self]
    omega
  have hqs : Function.Surjective q := by
    intro a
    refine ⟨(ε a, ⟨a - algebraMap K A (ε a), ?_⟩, 0), ?_⟩
    · change ε _ = 0
      simp
    · rw [hq]
      change algebraMap K A (ε a) + (a - algebraMap K A (ε a)) = a
      abel
  have hχ (x : V) : (ε.comp q) x = x.1 := by
    have hx : ε x.2.1 = 0 := x.2.1.property
    simp [hq, hx]
  have nilx (x : V) (hx : (ε.comp q) x = 0) : IsNilpotent x := by
    obtain ⟨N, hN⟩ := hp.2.2.2.2.2.2
    have hf := hN (List.replicate N x) x (by simp)
      (fun a ha => by simpa [List.eq_of_mem_replicate ha, ← hχ x] using hx)
      (by rwa [hχ] at hx)
    refine ⟨N + 1, ?_⟩
    have hrep (k : ℕ) : (List.replicate k x).foldr (fun a z => p a z) x = x ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.foldr_cons, ih, pow_succ' x (k + 1)]
        rfl
    rwa [hrep] at hf
  have hR := radicalImage (B := V) (ε.comp q) nilx (AlgHom.id K V) Function.surjective_id
  change (Ring.jacobson V).map (RingHom.id V) = _ at hR
  rw [Ideal.map_id] at hR
  have hSoc : SocleQuotient q := by
    refine ⟨hqs, ?_⟩
    ext x
    have hann : x ∈ leftSocle V ↔ x.1 = 0 ∧ x.2.1 = 0 := by
      rw [socleAnn, hR]
      refine ⟨fun h => (hp.2.2.2.2.1 x).mp ⟨fun y => h (liftRadical y) ?_, h socleVector ?_⟩, ?_⟩
      · change (ε.comp q) (liftRadical y) = 0
        rw [hχ]; rfl
      · change (ε.comp q) socleVector = 0
        rw [hχ]; rfl
      · rintro ⟨ha, hJ⟩ y hy
        have hy' : y.1 = 0 := (hχ y).symm.trans hy
        simp [htable, table, ha, hJ, hy'] <;> rfl
    rw [hann]
    change q x = 0 ↔ _
    constructor
    · intro hx
      have ha : x.1 = 0 := by rw [← hχ x, AlgHom.comp_apply, hx, map_zero]
      exact ⟨ha, Subtype.ext (by simpa [hq, ha] using hx)⟩
    · rintro ⟨ha, hb⟩
      simp [hq, ha, hb]
  let F := FreeAlgebra K (Option (Fin n))
  let ev : F →ₐ[K] V := FreeAlgebra.lift K (gen e)
  let propRel := tableRelations m e b
  let T := TwoSidedIdeal.span propRel
  have evgen (i : Option (Fin n)) : ev (FreeAlgebra.ι K i) = gen e i :=
    FreeAlgebra.lift_ι_apply _ _
  have coeffSum (x : J) : ∑ i, e.repr x i • e i = x := e.sum_repr _
  have radSum (a : Fin n → K) :
      (∑ i, a i • gen e (some i)) = liftRadical (∑ i, a i • e i) := by
    change (∑ i, a i • radicalInclusion (e i)) = radicalInclusion (∑ i, a i • e i)
    simp only [map_sum, map_smul]
  have tableGen (i j : Fin n) :
      gen e (some i) * gen e (some j) =
        (∑ r, structureConstants m e i j r • gen e (some r)) +
          gram e b i j • gen e none := by
    rw [radSum]
    change _ = liftRadical (∑ r, e.repr (m (e i) (e j)) r • e r) + _
    rw [coeffSum]
    simp [htable, table, gen, liftRadical, socleVector, gram]
  have hT : T ≤ TwoSidedIdeal.ker ev := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply (TwoSidedIdeal.mem_ker ev).mpr
    cases i <;> cases j <;>
      simp only [map_sub, map_mul, evgen, sub_eq_zero, map_zero, map_add, map_sum, map_smul]
    · simp [htable, table, gen, socleVector] <;> rfl
    · simp [htable, table, gen, liftRadical, socleVector] <;> rfl
    · simp [htable, table, gen, liftRadical, socleVector] <;> rfl
    · simpa only [map_add, map_sum, map_smul, evgen] using tableGen _ _
  let Q := F ⧸ T.asIdeal
  let π : F →ₐ[K] Q := Ideal.Quotient.mkₐ K T.asIdeal
  let E : Q →ₐ[K] V := Ideal.Quotient.liftₐ T.asIdeal ev
    (fun a ha => (TwoSidedIdeal.mem_ker ev).mp (hT ha))
  have hE (a : F) : E (π a) = ev a := rfl
  let gQ (i : Option (Fin n)) := π (FreeAlgebra.ι K i)
  let S : Submodule K Q := Submodule.span K (insert 1 (Set.range gQ))
  have hgen (i) : gQ i ∈ S := Submodule.subset_span (by simp)
  have h1 : (1 : Q) ∈ S := Submodule.subset_span (by simp)
  have hmulgen (i j : Option (Fin n)) : gQ i * gQ j ∈ S := by
    let rhs :=
      match (i, j) with
      | (some a, some c) => (∑ r, structureConstants m e a c r • FreeAlgebra.ι K (some r)) +
          gram e b a c • FreeAlgebra.ι K none
      | _ => 0
    have hmem : FreeAlgebra.ι K i * FreeAlgebra.ι K j - rhs ∈ T :=
      TwoSidedIdeal.subset_span ⟨(i, j), rfl⟩
    have heq : π (FreeAlgebra.ι K i * FreeAlgebra.ι K j - rhs) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_mul, sub_eq_zero] at heq
    change π (FreeAlgebra.ι K i) * π (FreeAlgebra.ι K j) ∈ S
    rw [heq]
    cases i <;> cases j <;> simp only [rhs, map_zero, map_add, map_sum, map_smul]
    all_goals
      first | exact S.zero_mem | exact S.add_mem (S.sum_mem fun r _ => S.smul_mem _ (hgen _)) (S.smul_mem _ (hgen _))
  have hmulS : S * S ≤ S := by
    change Submodule.span K _ * Submodule.span K _ ≤ _
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases hx with (rfl | ⟨i, rfl⟩) <;> rcases hy with (rfl | ⟨j, rfl⟩)
    · simpa using h1
    · simpa using hgen j
    · simpa using hgen i
    · exact hmulgen i j
  have allS (a : Q) : a ∈ S := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K T.asIdeal a
    induction x using FreeAlgebra.induction with
    | grade0 z => simpa [Algebra.algebraMap_eq_smul_one] using S.smul_mem z h1
    | grade1 i => exact hgen i
    | mul x y hx hy => rw [map_mul]; exact hmulS (Submodule.mul_mem_mul hx hy)
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  let gF (i : Option (Fin n)) := FreeAlgebra.ι K i
  let sect : V →ₗ[K] F :=
    ((LinearMap.toSpanSingleton K F 1).comp (LinearMap.fst K K (J × K))) +
    ((e.constr K (fun i => gF (some i))).comp
      ((LinearMap.fst K J K).comp (LinearMap.snd K K (J × K)))) +
    ((LinearMap.toSpanSingleton K F (gF none)).comp coefficient)
  have sectApply (x : V) : sect x = x.1 • 1 +
      (e.constr K (fun i => gF (some i))) x.2.1 + x.2.2 • gF none := rfl
  have hsect1 : sect 1 = 1 := by simp [sectApply, ones, unitVector]
  have hsectg (i : Option (Fin n)) : sect (gen e i) = gF i := by
    cases i <;> simp [sectApply, gen, liftRadical, socleVector]
  have spanV (x : V) :
      x = x.1 • (1 : V) + (∑ i, e.repr x.2.1 i • gen e (some i)) + x.2.2 • gen e none := by
    rw [radSum, coeffSum]
    exact vectorSplit x
  refine ⟨inferInstance, inferInstance, inferInstance, q, hp.2.2.2.2.2.1,
    hSoc, hDim, htable, hq, ?_, ?_⟩
  · intro x
    change ∃ y, ev y = x
    refine ⟨sect x, ?_⟩
    conv_lhs => rw [spanV x]
    simp only [map_add, map_sum, map_smul, hsect1, hsectg, gF, evgen, map_one]
    exact (spanV x).symm
  · change TwoSidedIdeal.ker ev = T
    refine le_antisymm (fun x hx => ?_) hT
    let back : Q →ₗ[K] Q := π.toLinearMap.comp (sect.comp E.toLinearMap) - LinearMap.id
    have hback : S ≤ LinearMap.ker back := by
      apply Submodule.span_le.mpr
      rintro z (rfl | ⟨i, rfl⟩)
      · change π (sect (E 1)) - 1 = 0
        rw [map_one, hsect1, map_one, sub_self]
      · change π (sect (E (π (gF i)))) - π (gF i) = 0
        rw [hE, show ev (gF i) = gen e i from evgen i, hsectg, sub_self]
    have h := sub_eq_zero.mp (show π (sect (E (π x))) - π x = 0 from hback (allS (π x)))
    rw [hE, (TwoSidedIdeal.mem_ker ev).mp hx, map_zero, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm

end Algebras

theorem OMA.solution : type_of% @OMA.S_mo_437526.main := by
  intro K _ g I _ _ h n e
  dsimp only
  let ε := residue h
  let A := FreeAlgebra K (Fin g) ⧸ I
  let m := radMul ε
  have hnil := inputNilpotent h
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have inputRad : Ring.jacobson A = RingHom.ker ε.toRingHom := by
    have hR := radicalImage ε (fun a ha => by
      obtain ⟨N, hN⟩ := hnil
      have hm : a ^ N ∈ (RingHom.ker ε.toRingHom) ^ N := Ideal.pow_mem_pow ha N
      rw [hN] at hm
      exact ⟨N, hm⟩) (AlgHom.id K A) Function.surjective_id
    change (Ring.jacobson A).map (RingHom.id A) = _ at hR
    rwa [Ideal.map_id] at hR
  have hassoc (x y z : Rad ε) : m (m x y) z = m x (m y z) :=
    Subtype.ext (mul_assoc _ _ _)
  have H := coordinateCriterion e m hassoc (radNilpotent ε hnil)
  have construct (b) (hb : passes m e b) : PresentedWitness ε e b := by
    obtain ⟨p, hp, ht⟩ := H.2.1 b hb
    exact makeWitness ε e b p hp ht
  have decision : HasWitness K A ↔ ∃ b, passes m e b := by
    constructor
    · rintro ⟨B, _, _, _, ⟨f, hf⟩, hw⟩
      obtain ⟨q, hq⟩ := quotientViaMap.mp hw
      obtain ⟨_, b, hb, hr⟩ := witnessForm ε hnil q hq f hf
      exact ⟨b, fun i j k => hb (e i) (e j) (e k), (gramRegular e b).mpr hr⟩
    · rintro ⟨b, hb⟩
      obtain ⟨r, al, fin, q, hf, hq, _⟩ := construct b hb
      exact ⟨Space K (Rad ε), r, al, fin, hf, quotientViaMap.mpr ⟨q, hq⟩⟩
  refine ⟨inputRad, decision, ?_, construct, equations m e, ?_⟩
  · rintro B _ _ _ q ⟨f, hf⟩ hq
    exact (witnessForm ε hnil q hq f hf).1
  · intro d v hv grid hg
    let forms := fun j => reshapeForm e (v j)
    have htranspose (w : Fin n × Fin n → K) :
        Matrix.vecMul w (equationMatrix m e).transpose = (equationMatrix m e).mulVec w := by
      funext p
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hright (w : Fin n × Fin n → K) :
        (equationMatrix m e).mulVec w = 0 ↔ ∃ t : Fin d → K, w = ∑ j, t j • v j := by
      rw [← htranspose]
      exact hv w
    exact decision.trans (H.1.symm.trans (H.2.2 forms (kernelSpanning m e v hright) grid hg))
