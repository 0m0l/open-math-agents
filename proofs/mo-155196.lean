import OMAStatements.S_mo_155196

namespace OMA.S_mo_155196

noncomputable section

open scoped Classical

abbrev Lines := Set (AffineSubspace ℝ Plane)
abbrev Seed := Fin 100 × Fin 2
abbrev Data (n : ℕ) := Fin n → Fin 2 → ℝ

def graphLine (m b : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, b] : Plane)
    (Submodule.span ℝ { (WithLp.toLp 2 ![1, m] : Plane) })

def seeds (c : Seed → ℝ) (i : Fin 100) := graphLine (c (i, 0)) (c (i, 1))

def Triangles (S : Lines) : Prop :=
  ∀ x ∈ Complement S,
    Bornology.IsBounded (connectedComponentIn (Complement S) x) →
    ∃ v : Fin 3 → Plane, AffineIndependent ℝ v ∧
      connectedComponentIn (Complement S) x =
        interior (convexHull ℝ (Set.range v))

theorem L1 : ∃ c : Seed → ℝ, AlgebraicIndependent ℚ c := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hi : Infinite s := by
    refine ⟨fun hf => ?_⟩
    let B := Algebra.adjoin ℚ (Set.range (Subtype.val : s → ℝ))
    have : Countable (MvPolynomial s ℚ) := by
      exact (AddMonoidAlgebra.coeff_injective (M := ↥s →₀ ℕ) (R := ℚ)).countable
    have : Countable B := hs.1.aevalEquiv.symm.injective.countable
    have ha : Algebra.IsAlgebraic B ℝ := hs.isAlgebraic
    apply not_countable (α := ℝ)
    apply Set.countable_univ_iff.mp
    exact (Algebraic.countable B ℝ).mono fun x _ => ha.isAlgebraic x
  let f := (Fintype.equivFin Seed).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding s))
  exact ⟨_, hs.1.comp f f.injective⟩

theorem L2 (m b : ℝ) : IsLine (graphLine m b) := by
  constructor
  · exact ⟨_, AffineSubspace.self_mem_mk' _ _⟩
  · rw [graphLine, AffineSubspace.direction_mk']
    apply finrank_span_singleton
    intro h
    have h0 := congrArg (fun z : Plane => z 0) h
    simp at h0

theorem L3 (m b : ℝ) (z : Plane) :
    z ∈ graphLine m b ↔ z 1 = m * z 0 + b := by
  rw [graphLine, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun v : Plane => v 0) hr
    have h1 := congrArg (fun v : Plane => v 1) hr
    simp at h0 h1
    rw [h0] at h1
    linarith
  · intro h
    refine ⟨z 0, ?_⟩
    ext j
    fin_cases j <;> simp [h, mul_comm]

variable {n : ℕ}

def Rep (S : Lines) (s : ℚ) (a : Data n) : Prop :=
  ∃ l : Fin n → AffineSubspace ℝ Plane, Function.Injective l ∧ Set.range l = S ∧
    ∀ i (z : Plane), z ∈ l i ↔
      z 1 = a i 0 * (z 0 + (s : ℝ) * z 1) + a i 1

def extractSeed (a : Data n) (e : Fin 100 ↪ Fin n) (u : Seed) := a (e u.1) u.2

theorem L4 {S : Lines} (hf : S.Finite) (hl : ∀ L ∈ S, IsLine L) :
    ∃ (n : ℕ) (s : ℚ) (a : Data n), Function.Injective a ∧ Rep S s a := by
  let := hf.fintype
  let N := Fintype.card S
  let g : Fin N ≃ S := (Fintype.equivFin S).symm
  let l : Fin N → AffineSubspace ℝ Plane := fun i => g i
  have hl' (i : Fin N) : IsLine (l i) := hl _ (g i).property
  have hx (i : Fin N) : ∃ v : Plane, v ≠ 0 ∧ (l i).direction = Submodule.span ℝ {v} := by
    have hex : ∃ v ∈ (l i).direction, v ≠ 0 := by
      by_contra! h
      have hb : (l i).direction = ⊥ := bot_unique fun x hx => by rw [h x hx]; exact Submodule.zero_mem _
      have hh := Submodule.finrank_eq_zero.mpr hb
      rw [(hl' i).2] at hh
      contradiction
    obtain ⟨v,hv,hv0⟩ := hex
    refine ⟨v, hv0, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv
    · rw [finrank_span_singleton hv0, (hl' i).2]
  choose v hv hv' using hx
  let bad := Set.range (fun i => -v i 0 / v i 1)
  have hbad : ((fun r : ℚ => (r : ℝ)) ⁻¹' bad).Finite :=
    (Set.finite_range _).preimage (Rat.cast_injective (α := ℝ)).injOn
  obtain ⟨s, hs⟩ := hbad.exists_notMem
  let d := fun i => v i 0 + (s : ℝ) * v i 1
  have hd (i : Fin N) : d i ≠ 0 := by
    unfold d
    intro h
    by_cases h1 : v i 1 = 0
    · have h0 : v i 0 = 0 := by simpa [h1] using h
      apply hv i
      apply PiLp.ext
      intro b
      fin_cases b
      · exact h0
      · exact h1
    · exact hs ⟨i, (div_eq_iff h1).mpr (by linarith)⟩
  have hpt (i : Fin N) : ∃ z : Plane, z ∈ l i := (hl' i).1
  choose p hp using hpt
  let m := fun i => v i 1 / d i
  let b := fun i => p i 1 - m i * (p i 0 + (s : ℝ) * p i 1)
  let a : Data N := fun i => ![m i,b i]
  have hr (i : Fin N) (z : Plane) : z ∈ l i ↔
      z 1 = a i 0 * (z 0 + (s : ℝ) * z 1) + a i 1 := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (hp i), vsub_eq_sub,
      hv', Submodule.mem_span_singleton]
    change _ ↔ z 1 = m i * (z 0 + (s : ℝ) * z 1) + b i
    have hdi := hd i
    unfold b
    have hg : z 1 = m i * (z 0 + (s : ℝ) * z 1) + (p i 1 - m i * (p i 0 + (s : ℝ) * p i 1)) ↔
        z 1 - p i 1 = m i * (z 0 + (s : ℝ) * z 1 - (p i 0 + (s : ℝ) * p i 1)) := by
      constructor <;> intro h <;> linear_combination h
    rw [hg]
    unfold m d
    unfold d at hdi
    rw [div_mul_eq_mul_div, eq_div_iff hdi]
    constructor
    · rintro ⟨r, hr⟩
      have h0 := congrArg (fun w : Plane => w 0) hr
      have h1 := congrArg (fun w : Plane => w 1) hr
      simp at h0 h1
      linear_combination v i 1 * h0 - v i 0 * h1
    · intro he
      refine ⟨(z 0 - p i 0 + (s : ℝ) * (z 1 - p i 1)) /
        (v i 0 + (s : ℝ) * v i 1), ?_⟩
      apply PiLp.ext
      intro k
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      fin_cases k
      · change _ * v i 0 = z 0 - p i 0
        rw [div_mul_eq_mul_div, div_eq_iff hdi]
        linear_combination (s : ℝ) * he
      · change _ * v i 1 = z 1 - p i 1
        rw [div_mul_eq_mul_div, div_eq_iff hdi]
        linear_combination -he
  have hin : Function.Injective l := Subtype.val_injective.comp g.injective
  refine ⟨N, s, a, ?_, l, hin, ?_, hr⟩
  · intro i j he
    apply hin
    ext z
    rw [hr, hr, he]
  · ext L
    constructor
    · rintro ⟨i, rfl⟩
      exact (g i).property
    · intro h
      obtain ⟨i,hi⟩ := g.surjective ⟨L,h⟩
      exact ⟨i, congrArg Subtype.val hi⟩

theorem L5 {S : Lines} {s : ℚ} {a : Data n} (hr : Rep S s a)
    {c : Seed → ℝ} (hc : AlgebraicIndependent ℚ c)
    (hs : Set.range (seeds c) ⊆ S)
    (hg : ∀ m b (z : Plane), z ∈ graphLine m b ↔ z 1 = m * z 0 + b) :
    ∃ e : Fin 100 ↪ Fin n, (∀ i, 1 - (s : ℝ) * a (e i) 0 ≠ 0) ∧
      ∀ u : Seed, c u = extractSeed a e u / (1 - (s : ℝ) * a (e u.1) 0) := by
  obtain ⟨l, _, hl, hr⟩ := hr
  have hh (i : Fin 100) : ∃ j, l j = seeds c i := by
    change seeds c i ∈ Set.range l
    rw [hl]
    exact hs (Set.mem_range_self i)
  choose f hf using hh
  have eqn (i : Fin 100) (x : ℝ) :
      c (i, 0) * x + c (i, 1) =
      a (f i) 0 * (x + (s : ℝ) * (c (i, 0) * x + c (i, 1))) + a (f i) 1 := by
    let z : Plane := WithLp.toLp 2 ![x, c (i, 0) * x + c (i, 1)]
    have hz : z ∈ l (f i) := by rw [hf, seeds, hg]; rfl
    exact (hr _ z).mp hz
  have hin : Function.Injective f := by
    intro i j h
    have he := (hf i).symm.trans ((congrArg l h).trans (hf j))
    let z : Plane := WithLp.toLp 2 ![0, c (i, 1)]
    have hz : z ∈ seeds c i := by rw [seeds, hg]; simp [z]
    rw [he, seeds, hg] at hz
    simp [z] at hz
    exact congrArg Prod.fst (hc.injective hz)
  have hid (u : Seed) : c u * (1 - (s : ℝ) * a (f u.1) 0) = a (f u.1) u.2 := by
    rcases u with ⟨i,k⟩
    fin_cases k
    · change c (i, 0) * (1 - (s : ℝ) * a (f i) 0) = a (f i) 0
      linear_combination eqn i 1 - eqn i 0
    · change c (i, 1) * (1 - (s : ℝ) * a (f i) 0) = a (f i) 1
      linear_combination eqn i 0
  have hd (i : Fin 100) : 1 - (s : ℝ) * a (f i) 0 ≠ 0 := by
    intro hz
    have h0 := hid (i, 0)
    simp only [hz, mul_zero] at h0
    rw [← h0] at hz
    norm_num at hz
  exact ⟨⟨f, hin⟩, hd, fun u => (eq_div_iff (hd u.1)).mpr (hid u)⟩

def Free {ι : Type} (x : ι → ℝ) : Prop :=
  ∀ y : ι → ℝ, ∃ D : Derivation ℚ ℝ ℝ, ∀ u, D (x u) = y u

theorem L6a {S : Type} [CommRing S] [Algebra ℚ S] [Algebra S ℝ]
    [IsScalarTower ℚ S ℝ] [Algebra.FormallyEtale S ℝ] (D : Derivation ℚ S ℝ) :
    ∃ E : Derivation ℚ ℝ ℝ, ∀ u, E (algebraMap S ℝ u) = D u := by
  let f := (D.liftKaehlerDifferential.liftBaseChange ℝ).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ S ℝ).symm.toLinearMap
  refine ⟨KaehlerDifferential.linearMapEquivDerivation ℚ ℝ f, fun u => ?_⟩
  rw [KaehlerDifferential.linearMapEquivDerivation_apply_apply]
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  exact D.liftKaehlerDifferential_comp_D u

open scoped nonZeroDivisors

theorem L6b {ι : Type} {x : ι → ℝ} (hx : IsTranscendenceBasis ℚ x) :
    Algebra.FormallyEtale (Algebra.adjoin ℚ (Set.range x)) ℝ := by
  let A := Algebra.adjoin ℚ (Set.range x)
  let F := IntermediateField.adjoin ℚ (Set.range x)
  have hAF : A ≤ F.toSubalgebra := Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
  let : Algebra A F := (Subalgebra.inclusion hAF).toRingHom.toAlgebra
  have hT : IsScalarTower A F ℝ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hloc : IsFractionRing A F := by
    have hin : Function.Injective (algebraMap A F) := by
      intro r s h
      have he := congrArg (fun u : F => u.val) h
      exact Subtype.ext he
    have hfaith : FaithfulSMul A F := by
      constructor
      intro r s h
      apply hin
      simpa only [Algebra.smul_def, mul_one] using h (1 : F)
    apply IsFractionRing.of_field
    intro z
    obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_iff ℚ (S := Set.range x) z.val).mp z.property
    let f := MvPolynomial.aeval (R := ℚ) (Subtype.val : Set.range x → ℝ)
    have hm (r : MvPolynomial (Set.range x) ℚ) : f r ∈ A := by
      unfold A
      rw [Algebra.adjoin_eq_range]
      exact ⟨r,rfl⟩
    exact ⟨⟨f p,hm p⟩,⟨f q,hm q⟩,Subtype.ext he⟩
  have hf : Algebra.IsAlgebraic F ℝ := hx.isAlgebraic_field
  have hs : Algebra.IsSeparable F ℝ := by infer_instance
  have he : Algebra.FormallyEtale F ℝ := Algebra.FormallyEtale.of_isSeparable F ℝ
  have hA : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (↥A)⁰
  exact Algebra.FormallyEtale.comp A F ℝ

theorem L6c {ι : Type} {x : ι → ℝ} (hx : IsTranscendenceBasis ℚ x) : Free x := by
  intro y
  let A := Algebra.adjoin ℚ (Set.range x)
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] A := hx.1.aevalEquiv
  let : Algebra (MvPolynomial ι ℚ) ℝ := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have ht : IsScalarTower ℚ (MvPolynomial ι ℚ) ℝ :=
    IsScalarTower.of_algebraMap_eq (fun r => ((MvPolynomial.aeval x).commutes r).symm)
  let D := MvPolynomial.mkDerivation ℚ y
  have hleib (a b : A) :
      D (e.symm (a * b)) = a • D (e.symm b) + b • D (e.symm a) := by
    have h (r : A) : algebraMap (MvPolynomial ι ℚ) ℝ (e.symm r) = algebraMap A ℝ r := by
      change MvPolynomial.aeval x (e.symm r) = r.val
      rw [← hx.1.aevalEquiv_apply_coe]
      exact congrArg Subtype.val (e.apply_symm_apply r)
    rw [map_mul, Derivation.leibniz]
    simp only [Algebra.smul_def,h]
  let d : Derivation ℚ A ℝ := Derivation.mk' (D.toLinearMap.comp e.symm.toLinearMap) hleib
  have ha : Algebra.FormallyEtale A ℝ := L6b hx
  obtain ⟨E,hE⟩ := L6a d
  refine ⟨E,fun u => ?_⟩
  have he : algebraMap A ℝ (e (MvPolynomial.X u)) = x u :=
    (hx.1.aevalEquiv_apply_coe _).trans (MvPolynomial.aeval_X x u)
  rw [← he,hE]
  change D (e.symm (e (MvPolynomial.X u))) = y u
  rw [e.symm_apply_apply]
  exact MvPolynomial.mkDerivation_X ℚ y u

theorem L6 {c : Seed → ℝ} (hc : AlgebraicIndependent ℚ c) : Free c := by
  let e := Equiv.ofInjective c hc.injective
  have h : AlgebraicIndepOn ℚ id (Set.range c) := by
    have he : c ∘ e.symm = (Subtype.val : Set.range c → ℝ) := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have hh := hc.comp e.symm e.symm.injective
    rw [he] at hh
    exact hh
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset h
  let f : Seed → t := fun i => ⟨c i, ht (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun _ _ h => hc.injective (congrArg Subtype.val h)
  intro y
  obtain ⟨D,hD⟩ := L6c hb (Function.extend f y 0)
  exact ⟨D, fun u => (hD (f u)).trans (hf.extend_apply y 0 u)⟩

theorem L7 {s : ℚ} {a : Data n} {e : Fin 100 ↪ Fin n} {c : Seed → ℝ}
    (hc : Free c) (hd : ∀ i, 1 - (s : ℝ) * a (e i) 0 ≠ 0)
    (he : ∀ u : Seed, c u = extractSeed a e u / (1 - (s : ℝ) * a (e u.1) 0)) :
    Free (extractSeed a e) := by
  intro y
  obtain ⟨D, hD⟩ := hc (fun u => (y u + s * c u * y (u.1, 0)) /
      (1 - (s : ℝ) * a (e u.1) 0))
  refine ⟨D, ?_⟩
  have ds : D (s : ℝ) = 0 := D.map_algebraMap s
  have H (u : Seed) : D (extractSeed a e u) - y u +
      s * c u * (D (a (e u.1) 0) - y (u.1, 0)) = 0 := by
    have h := congrArg (fun t => D t) ((eq_div_iff (hd u.1)).mp (he u))
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, ds, smul_eq_mul] at h
    have h' := (eq_div_iff (hd u.1)).mp (hD u)
    linear_combination -h + h'
  intro u
  have hn : 1 + (s : ℝ) * c (u.1, 0) ≠ 0 := by
    have h := (eq_div_iff (hd u.1)).mp (he (u.1, 0))
    simp only [extractSeed] at h
    intro hh
    have hh' := congrArg (fun t => t * a (e u.1) 0) hh
    have hz : c (u.1, 0) = 0 := by linear_combination h + hh'
    simp [hz] at hh
  have hz : D (a (e u.1) 0) - y (u.1, 0) = 0 := by
    apply (mul_eq_zero.mp (show (1 + (s : ℝ) * c (u.1, 0)) *
        (D (a (e u.1) 0) - y (u.1, 0)) = 0 from ?_)).resolve_left hn
    simpa only [extractSeed, add_mul, one_mul] using H (u.1, 0)
  simpa [hz, sub_eq_zero] using H u

abbrev Pt := Option ℝ × ℝ

def valAt (a : Data n) (i : Fin n) (x : Option ℝ) : ℝ :=
  match x with
  | none => a i 0
  | some u => a i 0 * u + a i 1

def onPt (a : Data n) (i : Fin n) (p : Pt) := valAt a i p.1 = p.2

def meet (a : Data n) (i j : Fin n) : Pt :=
  let x := if a i 0 = a j 0 then none else some ((a j 1 - a i 1) / (a i 0 - a j 0))
  (x, valAt a i x)

def pencil (a : Data n) (p : Pt) := Finset.univ.filter fun i => onPt a i p

def mult (a : Data n) (p : Pt) := (pencil a p).card

def delta (a : Data n) (i j k : Fin n) :=
  a i 0 * (a j 1 - a k 1) + a j 0 * (a k 1 - a i 1) + a k 0 * (a i 1 - a j 1)

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

def concurrent (a : Data n) (t : Triple n) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    onPt a t.2.2 (meet a t.1 t.2.1)

abbrev Row (a : Data n) := {t : Triple n // concurrent a t}

def loc {a : Data n} (t : Row a) := meet a t.val.1 t.val.2.1

def hits {a : Data n} (t : Row a) (i : Fin n) :=
  i = t.val.1 ∨ i = t.val.2.1 ∨ i = t.val.2.2

def coeff (a : Data n) (i j k : Fin n) (u : Fin n × Fin 2) : ℝ :=
  if i = u.1 then ![a j 1 - a k 1, a k 0 - a j 0] u.2 else 0

def jac (a : Data n) : Matrix (Row a) (Fin n × Fin 2) ℝ :=
  Matrix.of fun t u =>
    let i := t.val.1
    let j := t.val.2.1
    let k := t.val.2.2
    coeff a i j k u + coeff a j k i u + coeff a k i j u

def vel (a : Data n) (D : Derivation ℚ ℝ ℝ) (u : Fin n × Fin 2) := D (a u.1 u.2)

def nullity {T U : Type} [Fintype U] (A : Matrix T U ℝ) :=
  Module.finrank ℝ (LinearMap.ker A.mulVecLin)

theorem L8 {a : Data n} (ha : Function.Injective a) (i j : Fin n) (hne : i ≠ j)
    (p : Pt) : onPt a i p ∧ onPt a j p ↔ p = meet a i j := by
  rcases p with ⟨x,y⟩
  by_cases h : a i 0 = a j 0
  · have hb : a i 1 ≠ a j 1 := by
      intro he
      exact hne (ha (by funext b; fin_cases b; exact h; exact he))
    cases x with
    | none => simp [onPt, valAt, meet, h, eq_comm]
    | some u =>
      simp [onPt, valAt, meet, h]
      intro hx hy
      apply hb
      linarith
  · have hn := sub_ne_zero.mpr h
    cases x with
    | none =>
      simp [onPt, valAt, meet, h]
      exact fun hx hy => h (hx.trans hy.symm)
    | some u =>
      simp only [onPt, meet, h, if_false, valAt, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨h1,h2⟩
        have hu : u = (a j 1 - a i 1) / (a i 0 - a j 0) := by
          apply (eq_div_iff hn).mpr
          linear_combination h1 - h2
        exact ⟨hu, by rw [← hu, h1]⟩
      · rintro ⟨hu,hy⟩
        rw [← hu] at hy
        have hh := (eq_div_iff hn).mp hu
        exact ⟨hy.symm, by linear_combination -hh - hy⟩

theorem L9 {a : Data n} (ha : Function.Injective a) (t : Row a) :
    delta a t.val.1 t.val.2.1 t.val.2.2 = 0 := by
  obtain ⟨⟨i,j,k⟩, hij, _, _, hk⟩ := t
  obtain ⟨hi,hj⟩ := (L8 ha i j hij _).mpr rfl
  change onPt a k (meet a i j) at hk
  change delta a i j k = 0
  unfold delta
  unfold onPt at hi hj hk
  cases h : (meet a i j).1 with
  | none =>
    simp only [h, valAt] at hi hj hk
    rw [hi,hj,hk]
    ring
  | some u =>
    simp only [h, valAt] at hi hj hk
    linear_combination (a k 0 - a j 0) * hi + (a i 0 - a k 0) * hj + (a j 0 - a i 0) * hk

theorem L10 (a : Data n) (D : Derivation ℚ ℝ ℝ) (t : Row a) :
    (jac a).mulVecLin (vel a D) t = D (delta a t.val.1 t.val.2.1 t.val.2.2) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, jac, Matrix.of_apply, coeff, vel, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, delta, map_add, map_sub, Derivation.leibniz,
    smul_eq_mul]
  ring

theorem L11 {a : Data n} (ha : Function.Injective a) (D : Derivation ℚ ℝ ℝ) :
    vel a D ∈ LinearMap.ker (jac a).mulVecLin := by
  rw [LinearMap.mem_ker]
  funext t
  rw [L10, L9 ha, map_zero]
  rfl

theorem L12 {a : Data n} (ha : Function.Injective a) (e : Fin 100 ↪ Fin n)
    (he : Free (extractSeed a e)) : 200 ≤ nullity (jac a) := by
  let f : LinearMap.ker (jac a).mulVecLin →ₗ[ℝ] (Seed → ℝ) :=
    { toFun := fun v u => v.val (e u.1, u.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨D, hD⟩ := he y
    exact ⟨⟨vel a D, L11 ha D⟩, funext hD⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem L13 {a : Data n} (ha : Function.Injective a) (e : Fin 100 ↪ Fin n)
    (he : Free (extractSeed a e)) (p : Pt) : mult a p + 98 ≤ n := by
  let U := Finset.univ.filter (fun i => e i ∈ pencil a p)
  have hb : U.card ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp h
    have hpi := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    have hpj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
    have hpk := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
    have hp := (L8 ha _ _ (e.injective.ne hij) p).mp ⟨hpi,hpj⟩
    rw [hp] at hpk
    let t : Row a := ⟨(e i, e j, e k), e.injective.ne hij, e.injective.ne hik,
      e.injective.ne hjk, hpk⟩
    have hd : delta a (e i) (e j) (e k) = 0 := L9 ha t
    have heq (b : Fin 2) : a (e j) b = a (e k) b := by
      obtain ⟨D, hD⟩ := he (fun u => if u.1 = i ∧ u.2 ≠ b then 1 else 0)
      have hh (m : Fin 100) (r : Fin 2) :
          D (a (e m) r) = if m = i ∧ r ≠ b then 1 else 0 := hD (m,r)
      have H := congrArg (fun z => D z) hd
      simp only [delta, map_zero, map_add, Derivation.leibniz, map_sub, smul_eq_mul, hh] at H
      fin_cases b <;> simp [hij.symm, hik.symm] at H
      · change a (e j) 0 = a (e k) 0
        linarith
      · change a (e j) 1 = a (e k) 1
        linarith
    exact hjk (e.injective (ha (funext heq)))
  let V := Finset.univ \ U
  have hs : V.card ≤ (Finset.univ \ pencil a p).card := by
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro i hi
    have hh := (Finset.mem_sdiff.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)⟩
  have hv : V.card + U.card = 100 := by
    simpa [V] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hp : (Finset.univ \ pencil a p).card + (pencil a p).card = n := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pencil a p))
  unfold mult
  omega

def verts (a : Data n) (i : Fin n) := (Finset.univ.erase i).image (meet a i)

theorem L8a {a : Data n} (ha : Function.Injective a) {i : Fin n} {p : Pt}
    (hp : p ∈ verts a i) : onPt a i p ∧ 2 ≤ mult a p := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
  have hne := (Finset.mem_erase.mp hj).1
  obtain ⟨hi',hj'⟩ := (L8 ha i j hne.symm _).mpr rfl
  exact ⟨hi', Finset.one_lt_card.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩, j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩,hne.symm⟩⟩

theorem L8b {a : Data n} (ha : Function.Injective a) {i : Fin n} {p : Pt}
    (hp : p ∈ verts a i) :
    ((Finset.univ.erase i).filter fun j => meet a i j = p).card = mult a p - 1 := by
  have hi := (L8a ha hp).1
  have he : ((Finset.univ.erase i).filter fun j => meet a i j = p) = (pencil a p).erase i := by
    ext j
    by_cases h : j = i
    · subst j; simp
    · have hh : meet a i j = p ↔ onPt a j p := by
        rw [eq_comm, ← L8 ha _ _ (Ne.symm h)]
        simp [hi]
      simp [pencil,h,hh]
  have hmem : i ∈ pencil a p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [he, Finset.card_erase_of_mem hmem]
  rfl

theorem L8c {a : Data n} (ha : Function.Injective a) (i : Fin n) :
    (∑ p ∈ verts a i, (mult a p - 1)) + 1 = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := meet a i)
    (s := Finset.univ.erase i) (t := verts a i) (fun _ hj => Finset.mem_image_of_mem _ hj)
  have he := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ, Fintype.card_fin, h] at he
  refine Eq.trans ?_ he
  apply congrArg (· + 1)
  exact Finset.sum_congr rfl fun _ hp => (L8b ha hp).symm

theorem L8d {a : Data n} (ha : Function.Injective a) {i : Fin n} {p q : Pt}
    (hp : p ∈ verts a i) (hq : q ∈ verts a i) (hx : p.1 = q.1) : p = q :=
  Prod.ext hx ((L8a ha hp).1.symm.trans ((congrArg (valAt a i) hx).trans (L8a ha hq).1))

def finiteV (a : Data n) (i : Fin n) := (verts a i).filter fun p => p.1 ≠ none

def ord (a : Data n) (i : Fin n) := ((finiteV a i).filter fun p => mult a p = 2).card

def many (a : Data n) (i : Fin n) := ((finiteV a i).filter fun p => 3 ≤ mult a p).card

theorem L8e {a : Data n} (ha : Function.Injective a) (i : Fin n) :
    (verts a i).card ≤ (finiteV a i).card + 1 ∧
    (finiteV a i).card = ord a i + many a i := by
  constructor
  · have h := Finset.card_filter_add_card_filter_not (s := verts a i) (fun p => p.1 ≠ none)
    have h' : ((verts a i).filter (fun p => ¬p.1 ≠ none)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨hp,hpn⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq,hqn⟩ := Finset.mem_filter.mp hq
      exact L8d ha hp hq ((not_not.mp hpn).trans (not_not.mp hqn).symm)
    unfold finiteV
    omega
  · have he : (finiteV a i).filter (fun p => ¬mult a p = 2) =
        (finiteV a i).filter (fun p => 3 ≤ mult a p) := by
      apply Finset.filter_congr
      intro p hp
      have := (L8a ha (Finset.mem_filter.mp hp).1).2
      omega
    unfold ord many
    rw [← he]
    exact (Finset.card_filter_add_card_filter_not _).symm

def xOf (p : Pt) := p.1.getD 0

def edges (a : Data n) (i : Fin n) :=
  ((finiteV a i) ×ˢ (finiteV a i)).filter fun v =>
    mult a v.1 = 2 ∧ mult a v.2 = 2 ∧ xOf v.1 < xOf v.2 ∧
    ∀ p ∈ finiteV a i, xOf p ≤ xOf v.1 ∨ xOf v.2 ≤ xOf p

def cost (a : Data n) (i : Fin n) := (edges a i).card

def cx (s : ℚ) (z : Plane) := z 0 + (s : ℝ) * z 1
def vertex (s : ℚ) (p : Pt) : Plane :=
  WithLp.toLp 2 ![xOf p - (s : ℝ) * p.2, p.2]

def exposed (S : Lines) (s : ℚ) (v : Pt × Pt) : Prop :=
  ∃ z ∈ Complement S, vertex s v.1 ∈ closure (connectedComponentIn (Complement S) z) ∧
    vertex s v.2 ∈ closure (connectedComponentIn (Complement S) z) ∧
    ¬Bornology.IsBounded (connectedComponentIn (Complement S) z)

def flipSign (d : Bool) (x : ℝ) := if d then x else -x

abbrev Ticket (n : ℕ) := Bool × Bool × Fin n

def charge (a : Data n) (i : Fin n) (v : Pt × Pt) (c : Ticket n) : Prop :=
  let p := if c.1 then v.2 else v.1
  let j := c.2.2
  let m := fun k => flipSign c.2.1 (flipSign c.1 (a k 0))
  onPt a j p ∧ m i < m j ∧ ∀ k, m k < m j →
    flipSign c.2.1 (valAt a k p.1) ≤ flipSign c.2.1 p.2

def gap (a : Data n) (s : ℚ) (i : Fin n) (z : Plane) :=
  z 1 - (a i 0 * cx s z + a i 1)

def score (a : Data n) (s : ℚ) (w : Fin n → ℝ) (i : Fin n) (z : Plane) :=
  w i * gap a s i z

theorem L14a (a : Data n) (s : ℚ) (w : Fin n → ℝ) (i : Fin n) (x y : Plane)
    (r t : ℝ) (h : r + t = 1) :
    score a s w i (r • x + t • y) = r * score a s w i x + t * score a s w i y := by
  unfold score gap cx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination w i * a i 1 * h

theorem L14b {a : Data n} {s : ℚ} {S : Lines} (hr : Rep S s a)
    (z : Plane) : z ∈ Complement S ↔ ∀ i, gap a s i z ≠ 0 := by
  obtain ⟨l,_,rfl,hl⟩ := hr
  simp [Complement, hl, gap, cx, sub_eq_zero]

theorem L14c {a : Data n} {s : ℚ} {S : Lines} (hr : Rep S s a)
    {w : Fin n → ℝ} {z : Plane} (hz : ∀ i, 0 < score a s w i z) :
    z ∈ Complement S ∧ ∀ x, x ∈ closure (connectedComponentIn (Complement S) z) ↔
      ∀ i, 0 ≤ score a s w i x := by
  let D := {u | ∀ i, 0 < score a s w i u}
  have hd : D ⊆ Complement S := by
    intro u hu
    rw [L14b hr]
    intro i h
    have hi := hu i
    simp [score,h] at hi
  have hc : Convex ℝ D := by
    intro x hx y hy r t hr ht he i
    rw [L14a _ _ _ _ _ _ _ _ he]
    rcases hr.eq_or_lt with h | h
    · rw [← h, zero_add] at he
      simpa [← h,he] using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg ht (hy i).le)
  have hsub := hc.isPreconnected.subset_connectedComponentIn (show z ∈ D from hz) hd
  refine ⟨hd hz, fun x => ⟨?_,?_⟩⟩
  · intro hx i
    have hcont : Continuous (score a s w i) := by
      unfold score gap cx
      fun_prop
    refine closure_minimal (s := connectedComponentIn (Complement S) z)
      ?_ (isClosed_le continuous_const hcont) hx
    intro y hy
    change 0 ≤ score a s w i y
    by_contra! hn
    obtain ⟨u,hu,he⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
      (mem_connectedComponentIn (hd hz)) hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc
        (score a s w i y) (score a s w i z) from ⟨hn.le,(hz i).le⟩)
    have hne := (L14b hr u).mp (connectedComponentIn_subset _ _ hu) i
    have hw : w i ≠ 0 := by intro he'; simpa [score,he'] using hz i
    exact (mul_ne_zero hw hne) he
  · intro hx
    have ho : openSegment ℝ x z ⊆ D := by
      rintro _ ⟨r,t,hr,ht,he,rfl⟩ i
      rw [L14a _ _ _ _ _ _ _ _ he]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (hx i)) (mul_pos ht (hz i))
    apply closure_mono (ho.trans hsub)
    rw [closure_openSegment]
    exact left_mem_segment _ _ _

theorem L14d {a : Data n} {s : ℚ} {w : Fin n → ℝ} {j : Fin n} {v : Fin 3 → Plane}
    (h : ∀ x ∈ convexHull ℝ (Set.range v), 0 ≤ score a s w j x)
    {p q : Plane} (hne : p ≠ q) (hp : p ∈ convexHull ℝ (Set.range v))
    (hq : q ∈ convexHull ℝ (Set.range v))
    (h1 : score a s w j p = 0) (h2 : score a s w j q = 0) :
    2 ≤ (Finset.univ.filter fun i => score a s w j (v i) = 0).card := by
  have he (z : Plane) : ∃ i, score a s w j (v i) = 0 ∧ v i ≠ z := by
    by_contra! hn
    let U := {x | 0 < score a s w j x ∨ (score a s w j x = 0 ∧ x = z)}
    have hs : Set.range v ⊆ U := by
      rintro _ ⟨i,rfl⟩
      have hi := h (v i) (subset_convexHull ℝ _ (Set.mem_range_self _))
      exact hi.eq_or_lt.elim (fun h => Or.inr ⟨h.symm, hn i h.symm⟩) Or.inl
    have hc : Convex ℝ U := by
      intro x hx y hy r t hr ht hrt
      rcases hr.eq_or_lt with hr|hr
      · rw [← hr,zero_add] at hrt
        simpa [← hr,hrt] using hy
      rcases ht.eq_or_lt with ht|ht
      · rw [← ht,add_zero] at hrt
        simpa [← ht,hrt] using hx
      change 0 < score a s w j (r • x + t • y) ∨
        score a s w j (r • x + t • y) = 0 ∧ r • x + t • y = z
      rw [L14a _ _ _ _ _ _ _ _ hrt]
      rcases hx with hx|⟨h0,hxz⟩ <;> rcases hy with hy|⟨h1',hyz⟩
      · exact Or.inl (add_pos (mul_pos hr hx) (mul_pos ht hy))
      · rw [h1',mul_zero,add_zero]
        exact Or.inl (mul_pos hr hx)
      · rw [h0,mul_zero,zero_add]
        exact Or.inl (mul_pos ht hy)
      · rw [h0,h1',hxz,hyz, ← add_smul, hrt, one_smul]
        simp
    have hsub := convexHull_min hs hc
    have hpz := hsub hp
    have hqz := hsub hq
    simp [U,h1,h2] at hpz hqz
    exact hne (hpz.trans hqz.symm)
  obtain ⟨i,hi,_⟩ := he p
  obtain ⟨k,hk,hik⟩ := he (v i)
  exact Finset.one_lt_card.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,
    i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,fun he => hik (congrArg v he)⟩

def xy (s : ℚ) (x y : ℝ) : Plane := WithLp.toLp 2 ![x - (s : ℝ) * y, y]

theorem L14e {a : Data n} {s : ℚ} {p : Pt} (hp : p.1 ≠ none) (i : Fin n) :
    gap a s i (vertex s p) = 0 ↔ onPt a i p := by
  cases h : p.1
  · contradiction
  · simp [gap,cx,vertex,xOf,onPt,valAt,h,sub_eq_zero]
    exact eq_comm

theorem L14f {a : Data n} (ha : Function.Injective a) (s : ℚ)
    {i : Fin n} {v : Pt × Pt} (hv : v ∈ edges a i) {k : Fin n} (hk : k ≠ i) :
    0 ≤ gap a s k (vertex s v.1) * gap a s k (vertex s v.2) ∧
    gap a s k (vertex s v.1) + gap a s k (vertex s v.2) ≠ 0 := by
  obtain ⟨hmem,_,_,hx,hord⟩ := Finset.mem_filter.mp hv
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  have hi := (L8a ha hp).1
  have hj := (L8a ha hq).1
  let f := fun x : ℝ => a i 0 * x + a i 1 - (a k 0 * x + a k 1)
  have hf : Continuous f := by unfold f; fun_prop
  have he (p : Pt) (hpi : onPt a i p) (hn : p.1 ≠ none) :
      gap a s k (vertex s p) = f (xOf p) := by
    have hh := (L14e (s := s) hn i).mpr hpi
    simp [gap,cx,vertex,sub_eq_zero] at hh
    simp only [gap,vertex,cx,f,Matrix.cons_val_zero,Matrix.cons_val_one,PiLp.toLp_apply]
    rw [sub_add_cancel, hh]
  have hd : ¬(gap a s k (vertex s v.1) = 0 ∧ gap a s k (vertex s v.2) = 0) := by
    rintro ⟨h1,h2⟩
    have h := (L8 ha i k hk.symm v.1).mp ⟨hi,(L14e hp' k).mp h1⟩
    have h' := (L8 ha i k hk.symm v.2).mp ⟨hj,(L14e hq' k).mp h2⟩
    exact hx.ne (congrArg xOf (h.trans h'.symm))
  have hnn : 0 ≤ gap a s k (vertex s v.1) * gap a s k (vertex s v.2) := by
    rw [he _ hi hp', he _ hj hq']
    by_contra! h
    have hz : (0 : ℝ) ∈ f '' Set.Icc (xOf v.1) (xOf v.2) := by
      rcases mul_neg_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact isPreconnected_Icc.intermediate_value (Set.right_mem_Icc.mpr hx.le)
          (Set.left_mem_Icc.mpr hx.le) hf.continuousOn ⟨h2.le,h1.le⟩
      · exact isPreconnected_Icc.intermediate_value (Set.left_mem_Icc.mpr hx.le)
          (Set.right_mem_Icc.mpr hx.le) hf.continuousOn ⟨h1.le,h2.le⟩
    obtain ⟨x,⟨h1,h2⟩,hz⟩ := hz
    let p : Pt := (some x, a i 0 * x + a i 1)
    have hm : p ∈ finiteV a i := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩,
        ((L8 ha _ _ hk.symm p).mp ⟨rfl, (sub_eq_zero.mp hz).symm⟩).symm⟩,by simp [p]⟩
    rcases hord p hm with hle|hle
    · have he' : x = xOf v.1 := le_antisymm hle h1
      rw [← he',hz] at h
      simp at h
    · have he' : x = xOf v.2 := le_antisymm h2 hle
      rw [← he',hz] at h
      simp at h
  refine ⟨hnn, fun he => hd ?_⟩
  constructor <;> nlinarith [congrArg (fun u => u * gap a s k (vertex s v.1)) he,
    congrArg (fun u => u * gap a s k (vertex s v.2)) he]

theorem L14g {a : Data n} {s : ℚ} {w : Fin n → ℝ} (F : ℝ → Plane)
    (hf : Continuous F) (R : Fin n → Prop)
    (h : ∀ k, R k → 0 < score a s w k (F 0)) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, R k → 0 < score a s w k (F t) := by
  let U := fun k => {t : ℝ | R k → 0 < score a s w k (F t)}
  have ho : IsOpen (⋂ k, U k) := by
    apply isOpen_iInter_of_finite
    intro k
    by_cases hk : R k
    · simp only [U,hk,true_implies]
      apply isOpen_lt continuous_const
      unfold score gap cx
      fun_prop
    · simp [U,hk]
  have h0 : 0 ∈ ⋂ k, U k := Set.mem_iInter.mpr h
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h0)
  obtain ⟨t,ht,htu⟩ := exists_between hu
  exact ⟨t,ht,Set.mem_iInter.mp (hs ⟨hl.trans ht,htu⟩)⟩

theorem L14h (s : ℚ) {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => xy s (x t) (y t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

def weightSide (a : Data n) (s : ℚ) (v : Pt × Pt) (i : Fin n) (b : ℝ) (k : Fin n) :=
  if k = i then b else gap a s k (vertex s v.1) + gap a s k (vertex s v.2)

theorem L14i {a : Data n} (ha : Function.Injective a) (s : ℚ) {i : Fin n}
    {v : Pt × Pt} (hv : v ∈ edges a i) (b : ℝ) (hb : b ≠ 0) :
    let w := weightSide a s v i b
    (∀ k, w k ≠ 0) ∧ (∀ p ∈ ({v.1,v.2} : Set Pt), ∀ k, 0 ≤ score a s w k (vertex s p)) ∧
    ∃ z, ∀ k, 0 < score a s w k z := by
  intro w
  have h0 (p : Pt) (h : p ∈ finiteV a i) : gap a s i (vertex s p) = 0 :=
    (L14e (Finset.mem_filter.mp h).2 i).mpr (L8a ha (Finset.mem_filter.mp h).1).1
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
  have hp := h0 _ h1
  have hq := h0 _ h2
  have he (k : Fin n) (hk : k ≠ i) : w k =
      gap a s k (vertex s v.1) + gap a s k (vertex s v.2) := if_neg hk
  refine ⟨fun k => ?_, ?_, ?_⟩
  · by_cases hk : k = i
    · subst k; exact (show w i = b from if_pos rfl).trans_ne hb
    · rw [he k hk]; exact (L14f ha s hv hk).2
  · intro p h k
    by_cases hk : k = i
    · subst k
      rcases h with rfl|h
      · simp [score,hp]
      · have : p = v.2 := h
        simp [score,this,hq]
    · have hnn := (L14f ha s hv hk).1
      unfold score
      rw [he k hk]
      rcases (show p = v.1 ∨ p = v.2 from h) with rfl | rfl <;>
        nlinarith [sq_nonneg (gap a s k (vertex s v.1)), sq_nonneg (gap a s k (vertex s v.2))]
  · let m := (1/2 : ℝ) • vertex s v.1 + (1/2 : ℝ) • vertex s v.2
    let F := fun t : ℝ => xy s (cx s m) (m 1 + t / b)
    have hc : Continuous F := L14h s continuous_const (by fun_prop)
    have hf (k : Fin n) (t : ℝ) : gap a s k (F t) = gap a s k m + t / b := by
      simp [gap,F,xy,cx]
      ring
    have hm (k : Fin n) : gap a s k m =
        (gap a s k (vertex s v.1) + gap a s k (vertex s v.2)) / 2 := by
      unfold m gap cx
      simp
      ring
    have h (k : Fin n) (hk : k ≠ i) : 0 < score a s w k (F 0) := by
      have hne := (L14f ha s hv hk).2
      rw [score, hf, hm, he k hk, zero_div, add_zero]
      nlinarith [sq_pos_of_ne_zero hne]
    obtain ⟨t,ht,hh⟩ := L14g F hc (fun k => k ≠ i) h
    refine ⟨F t, fun k => ?_⟩
    by_cases hk : k = i
    · subst k
      rw [score, hf, hm, hp, hq, show w i = b from if_pos rfl]
      simpa [mul_div_cancel₀ _ hb] using ht
    · exact hh k hk

theorem L14j {a : Data n} (ha : Function.Injective a) (s : ℚ)
    {i j : Fin n} (hne : i ≠ j) {p : Pt} (hp : p ∈ finiteV a i)
    (hm : mult a p = 2) (hj : onPt a j p)
    {w : Fin n → ℝ} (hw : ∀ k, w k ≠ 0) (hpw : ∀ k, 0 ≤ score a s w k (vertex s p)) :
    ∃ u, vertex s p ≠ u ∧ (∀ k, 0 ≤ score a s w k u) ∧ score a s w j u = 0 := by
  obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hp
  have hi := (L8a ha hp).1
  have hi0 := (L14e (s := s) hf i).mpr hi
  have hj0 := (L14e (s := s) hf j).mpr hj
  have hx : a j 0 - a i 0 ≠ 0 := by
    have he := (L8 ha _ _ hne p).mp ⟨hi,hj⟩
    intro h
    have hh := (sub_eq_zero.mp h).symm
    simp [he,meet,hh] at hf
  let r := fun t : ℝ => t / (w i * (a j 0 - a i 0))
  let F := fun t : ℝ => xy s (xOf p + r t) (p.2 + a j 0 * r t)
  have hc : Continuous F := L14h s (by unfold r; fun_prop) (by unfold r; fun_prop)
  have he (k : Fin n) (t : ℝ) : gap a s k (F t) =
      gap a s k (vertex s p) + (a j 0 - a k 0) * r t := by
    simp [gap,F,xy,vertex,cx]
    ring
  have hs (k : Fin n) (hk : k ≠ i ∧ k ≠ j) : 0 < score a s w k (F 0) := by
    have hne' : gap a s k (vertex s p) ≠ 0 := by
      intro h
      have h' := (L14e hf k).mp h
      have h3 : 2 < mult a p := Finset.two_lt_card.mpr
        ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩,
          i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
          j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hk.1,hk.2,hne⟩
      omega
    have hp' := lt_of_le_of_ne (hpw k) (Ne.symm (mul_ne_zero (hw k) hne'))
    rw [score,he]
    simpa [r,score] using hp'
  obtain ⟨t,ht,h⟩ := L14g F hc (fun k => k ≠ i ∧ k ≠ j) hs
  have h1 : score a s w i (F t) = t := by
    rw [score,he,hi0,zero_add, ← mul_assoc]
    exact mul_div_cancel₀ _ (mul_ne_zero (hw i) hx)
  have h2 : score a s w j (F t) = 0 := by rw [score,he,hj0]; ring
  refine ⟨F t, ?_, fun k => ?_, h2⟩
  · intro heq
    rw [← heq,score,hi0, mul_zero] at h1
    exact ht.ne h1
  · by_cases hki : k = i
    · subst k; rw [h1]; exact ht.le
    by_cases hkj : k = j
    · subst k; exact h2.ge
    exact (h k ⟨hki,hkj⟩).le

theorem L14k {S : Lines} {s : ℚ} {a : Data n} (ha : Function.Injective a)
    (hr : Rep S s a) (ht : Triangles S) (i : Fin n) (v : Pt × Pt) (hv : v ∈ edges a i)
    (hu : ¬exposed S s v) {j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hj : onPt a j v.1) (hk : onPt a k v.2) (b : ℝ) (hb : b ≠ 0) :
    ∃ z, gap a s j z = 0 ∧ gap a s k z = 0 ∧ 0 ≤ b * gap a s i z := by
  let w := weightSide a s v i b
  obtain ⟨hw,hp,⟨z,hz⟩⟩ := L14i ha s hv b hb
  obtain ⟨hz',hcl⟩ := L14c hr hz
  have hp1 := hp v.1 (by simp)
  have hp2 := hp v.2 (by simp)
  have hbd : Bornology.IsBounded (connectedComponentIn (Complement S) z) := by
    by_contra h
    exact hu ⟨z,hz',(hcl _).mpr hp1,(hcl _).mpr hp2,h⟩
  obtain ⟨u,_,he⟩ := ht z hz' hbd
  have ht' : (interior (convexHull ℝ (Set.range u))).Nonempty :=
    ⟨z, he ▸ mem_connectedComponentIn hz'⟩
  have he' : closure (connectedComponentIn (Complement S) z) =
      convexHull ℝ (Set.range u) := by
    rw [he, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior ht',
      ((Set.finite_range u).isClosed_convexHull ℝ).closure_eq]
  have hmem (x : Plane) : x ∈ convexHull ℝ (Set.range u) ↔ ∀ r, 0 ≤ score a s w r x := by
    rw [← he']
    exact hcl x
  let A := fun r => Finset.univ.filter fun t => score a s w r (u t) = 0
  have hc (r : Fin n) (p : Pt) (hne : i ≠ r) (hpv : p ∈ finiteV a i) (hm : mult a p = 2)
      (hrp : onPt a r p) (hwp : ∀ l, 0 ≤ score a s w l (vertex s p)) : 2 ≤ (A r).card := by
    obtain ⟨q,hn,hq,h0⟩ := L14j ha s hne hpv hm hrp hw hwp
    have hp0 := (L14e (s := s) (Finset.mem_filter.mp hpv).2 r).mpr hrp
    exact L14d (fun x hx => (hmem x).mp hx r) hn ((hmem _).mpr hwp) ((hmem _).mpr hq)
      (by rw [score,hp0,mul_zero]) h0
  obtain ⟨hm,hm1,hm2,_⟩ := Finset.mem_filter.mp hv
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
  have hj' := hc j v.1 hij h1 hm1 hj hp1
  have hk' := hc k v.2 hik h2 hm2 hk hp2
  have hcard := Finset.card_inter_add_card_union (A j) (A k)
  have hle : (A j ∪ A k).card ≤ 3 := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (A j ∩ A k).card by omega)
  obtain ⟨hj0,hk0⟩ := Finset.mem_inter.mp ht
  have hsi := (hmem _).mp (subset_convexHull ℝ _ (Set.mem_range_self t)) i
  exact ⟨u t,(mul_eq_zero.mp (Finset.mem_filter.mp hj0).2).resolve_left (hw j),
    (mul_eq_zero.mp (Finset.mem_filter.mp hk0).2).resolve_left (hw k),
    by simpa [score,w,weightSide] using hsi⟩

theorem L14 {S : Lines} {s : ℚ} {a : Data n} (ha : Function.Injective a)
    (hr : Rep S s a) (ht : Triangles S) (i : Fin n) (v : Pt × Pt) (hv : v ∈ edges a i) :
    exposed S s v := by
  obtain ⟨hmem,_,_,hx,_⟩ := Finset.mem_filter.mp hv
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
  obtain ⟨j,hj,hjp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
  obtain ⟨k,hk,hkq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
  have hij := (Finset.mem_erase.mp hj).1.symm
  have hik := (Finset.mem_erase.mp hk).1.symm
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hx.ne (congrArg xOf (hjp.symm.trans hkq))
  have h1 := ((L8 ha _ _ hij v.1).mpr hjp.symm).2
  have h2 := ((L8 ha _ _ hik v.2).mpr hkq.symm).2
  by_contra hu
  obtain ⟨z,hjz,hkz,hz⟩ := L14k ha hr ht i v hv hu hij hik h1 h2 1 one_ne_zero
  obtain ⟨u,hju,hku,hu⟩ := L14k ha hr ht i v hv hu hij hik h1 h2 (-1) (by norm_num)
  let P := fun u : Plane => (some (cx s u), u 1)
  have hh (l : Fin n) (x : Plane) (h : gap a s l x = 0) : onPt a l (P x) :=
    (sub_eq_zero.mp h).symm
  have he := ((L8 ha j k hjk _).mp ⟨hh j z hjz,hh k z hkz⟩).trans
    ((L8 ha j k hjk _).mp ⟨hh j u hju,hh k u hku⟩).symm
  have he1 : cx s z = cx s u := Option.some.inj (congrArg Prod.fst he)
  have he2 : z 1 = u 1 := congrArg Prod.snd he
  have hi : gap a s i z = 0 := by
    unfold gap at hz hu ⊢
    rw [he1,he2] at hz ⊢
    linarith
  have hpz := ((L8 ha i j hij _).mp ⟨hh i z hi,hh j z hjz⟩).trans hjp
  have hqz := ((L8 ha i k hik _).mp ⟨hh i z hi,hh k z hkz⟩).trans hkq
  exact hx.ne (congrArg xOf (hpz.symm.trans hqz))

def slope (a : Data n) (b : Bool) (i : Fin n) := flipSign b (a i 0)

def height (a : Data n) (b : Bool) (i : Fin n) (x : ℝ) :=
  slope a b i * x + flipSign b (a i 1)

def lower (a : Data n) (s : ℚ) (b : Bool) (z : Plane) (i : Fin n) :=
  height a b i (cx s z) < flipSign b (z 1)

theorem L15a {S : Lines} {s : ℚ} {a : Data n} (hr : Rep S s a)
    (b : Bool) (z : Plane) (hz : z ∈ Complement S) (i : Fin n) :
    height a b i (cx s z) ≠ flipSign b (z 1) := by
  obtain ⟨l,_,hl,hr⟩ := hr
  intro h
  have h' : z 1 = a i 0 * cx s z + a i 1 := by
    cases b <;> simp only [height, slope, flipSign, Bool.false_eq_true,
      if_true, if_false] at h <;> linarith
  exact hz (Set.mem_iUnion₂.mpr ⟨l i, hl ▸ Set.mem_range_self i, (hr i z).mpr h'⟩)

theorem L15b {S : Lines} {s : ℚ} {a : Data n} (hr : Rep S s a)
    (b : Bool) (z : Plane) (hz : z ∈ Complement S) (i : Fin n) :
    (∀ u ∈ connectedComponentIn (Complement S) z, lower a s b u i ↔ lower a s b z i) ∧
    ∀ p : Pt, vertex s p ∈ closure (connectedComponentIn (Complement S) z) →
      (lower a s b z i → height a b i (xOf p) ≤ flipSign b p.2) ∧
      (¬lower a s b z i → flipSign b p.2 ≤ height a b i (xOf p)) := by
  have f : Continuous (fun u : Plane => height a b i (cx s u)) := by
    unfold height cx
    fun_prop
  have g : Continuous (fun u : Plane => flipSign b (u 1)) := by
    cases b <;> simp [flipSign] <;> fun_prop
  let C := connectedComponentIn (Complement S) z
  have hl (u : Plane) (hu : u ∈ C) (v : Plane) (hv : v ∈ C)
      (h : lower a s b u i) : lower a s b v i := by
    by_contra hn
    obtain ⟨w,hw,he⟩ := isPreconnected_connectedComponentIn.intermediate_value₂ hu hv
      f.continuousOn g.continuousOn (le_of_lt h) (le_of_not_gt hn)
    exact L15a hr b w (connectedComponentIn_subset _ _ hw) i he
  have he (u : Plane) (hu : u ∈ C) : lower a s b u i ↔ lower a s b z i :=
    ⟨hl u hu z (mem_connectedComponentIn hz), hl z (mem_connectedComponentIn hz) u hu⟩
  refine ⟨he, fun p hp => ?_⟩
  have hx : cx s (vertex s p) = xOf p := by simp [cx,vertex]
  rw [← hx]
  constructor
  · intro h
    exact closure_minimal (s := C) (fun u hu => le_of_lt ((he u hu).mpr h)) (isClosed_le f g) hp
  · intro h
    exact closure_minimal (s := C) (fun u hu => le_of_not_gt (mt (he u hu).mp h))
      (isClosed_le g f) hp

theorem L15c {D : Set Plane} (s : ℚ) (b : Bool)
    (l u m c k d : ℝ) (h : ∀ z ∈ D, l ≤ cx s z ∧ cx s z ≤ u ∧
      m * cx s z + c ≤ flipSign b (z 1) ∧ flipSign b (z 1) ≤ k * cx s z + d) :
    Bornology.IsBounded D := by
  let R := |l| + |u|
  let M := (|m| * R + |c|) + (|k| * R + |d|)
  let H := R + |(s : ℝ)| * M
  have hR : 0 ≤ R := by unfold R; positivity
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.sqrt (H ^ 2 + M ^ 2), fun z hz => ?_⟩
  obtain ⟨hl, hu, hm, hk⟩ := h z hz
  have hx : |cx s z| ≤ R := by
    unfold R
    exact abs_le.mpr ⟨by linarith [neg_le_abs l,abs_nonneg u],
      by linarith [le_abs_self u,abs_nonneg l]⟩
  have he (a e : ℝ) : |a * cx s z + e| ≤ |a| * R + |e| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl
  have hy : |z 1| ≤ M := by
    have h' : |flipSign b (z 1)| ≤ M := by
      unfold M
      apply abs_le.mpr
      constructor
      · linarith [(abs_le.mp (he m c)).1, mul_nonneg (abs_nonneg k) hR, abs_nonneg d]
      · linarith [(abs_le.mp (he k d)).2, mul_nonneg (abs_nonneg m) hR, abs_nonneg c]
    cases b <;> simpa [flipSign] using h'
  have hx' : |z 0| ≤ H := by
    have h0 : z 0 = cx s z - (s : ℝ) * z 1 := by simp [cx]
    rw [h0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) hx' 2) (pow_le_pow_left₀ (abs_nonneg _) hy 2))

theorem L15d {S : Lines} {s : ℚ} {a : Data n} (hr : Rep S s a)
    (b : Bool) (z : Plane) (hz : z ∈ Complement S)
    (hu : ¬Bornology.IsBounded (connectedComponentIn (Complement S) z)) :
    ∃ d : Bool, ∀ i j, lower a s b z i → ¬lower a s b z j →
      flipSign d (slope a b i) ≤ flipSign d (slope a b j) := by
  by_contra! h
  obtain ⟨i,j,hi,hj,hij⟩ := h true
  obtain ⟨k,l,hk,hl,hkl⟩ := h false
  simp [flipSign] at hij hkl
  apply hu
  refine L15c s b ((flipSign b (a k 1) - flipSign b (a l 1)) / (slope a b l - slope a b k))
    ((flipSign b (a j 1) - flipSign b (a i 1)) / (slope a b i - slope a b j))
    (slope a b i) (flipSign b (a i 1)) (slope a b j) (flipSign b (a j 1)) ?_
  intro u he
  have H (r : Fin n) := (L15b hr b z hz r).1 u he
  have h1 := (H i).mpr hi
  have h2 := mt (H j).mp hj
  have h3 := (H k).mpr hk
  have h4 := mt (H l).mp hl
  unfold lower height at h1 h2 h3 h4
  exact ⟨(div_le_iff₀ (sub_pos.mpr hkl)).mpr (by linarith),
    (le_div_iff₀ (sub_pos.mpr hij)).mpr (by linarith), h1.le, le_of_not_gt h2⟩

theorem L15e {S : Lines} {s : ℚ} {a : Data n} (ha : Function.Injective a)
    (hr : Rep S s a) (i : Fin n) (b d : Bool) (z : Plane) (hz : z ∈ Complement S)
    (hi : lower a s b z i)
    (hd : ∀ k j, lower a s b z k → ¬lower a s b z j →
      flipSign d (slope a b k) ≤ flipSign d (slope a b j))
    (p q : Pt) (hp : p ∈ finiteV a i) (hq : q ∈ finiteV a i)
    (hcp : vertex s p ∈ closure (connectedComponentIn (Complement S) z))
    (hcq : vertex s q ∈ closure (connectedComponentIn (Complement S) z))
    (hx : flipSign d (xOf q) < flipSign d (xOf p)) :
    ∃ j, onPt a j p ∧ flipSign b (flipSign d (a i 0)) < flipSign b (flipSign d (a j 0)) ∧
      ∀ k, flipSign b (flipSign d (a k 0)) < flipSign b (flipSign d (a j 0)) →
        flipSign b (valAt a k p.1) ≤ flipSign b p.2 := by
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  have he (r : Pt) (h : r.1 ≠ none) (k : Fin n) :
      height a b k (xOf r) = flipSign b (valAt a k r.1) := by
    unfold xOf height slope
    cases h' : r.1
    · contradiction
    · cases b <;> simp [flipSign,valAt]
      ring
  have hs (k : Fin n) : flipSign b (flipSign d (a k 0)) = flipSign d (slope a b k) := by
    cases b <;> cases d <;> simp [flipSign,slope]
  obtain ⟨j,hj,hjp⟩ := Finset.mem_image.mp hp
  have hne := (Finset.mem_erase.mp hj).1.symm
  obtain ⟨hi',hj'⟩ := (L8 ha i j hne p).mpr hjp.symm
  have hpe : height a b i (xOf p) = height a b j (xOf p) := by
    rw [he p hp', he p hp', hi', hj']
  have hqe : height a b i (xOf q) = flipSign b q.2 := by
    rw [he q hq', (L8a ha hq).1]
  have hn : height a b j (xOf q) ≠ height a b i (xOf q) := by
    intro hh
    rw [hqe, he q hq'] at hh
    have hjq : onPt a j q := by cases b <;> simpa [flipSign,onPt] using hh
    have heq := ((L8 ha i j hne q).mp ⟨(L8a ha hq).1,hjq⟩).trans hjp
    rw [heq] at hx
    exact (lt_irrefl _) hx
  have hdiff : height a b i (xOf q) - height a b j (xOf q) =
      (flipSign d (slope a b j) - flipSign d (slope a b i)) *
        (flipSign d (xOf p) - flipSign d (xOf q)) := by
    unfold height at hpe ⊢
    unfold flipSign at hpe
    cases d <;> simp only [flipSign, Bool.false_eq_true, if_false, if_true] <;>
      linear_combination hpe
  obtain ⟨h1,h2⟩ := (L15b hr b z hz j).2 q hcq
  rw [← hqe] at h1 h2
  have hlow : lower a s b z j := by
    by_contra h
    have hle := mul_nonneg (sub_nonneg.mpr (hd i j hi h)) (sub_nonneg.mpr hx.le)
    exact hn (by linarith [h2 h])
  have hm : flipSign d (slope a b i) < flipSign d (slope a b j) := by
    by_contra! h
    have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hx.le)
    exact hn (by linarith [h1 hlow])
  refine ⟨j, hj', by rw [hs,hs]; exact hm, ?_⟩
  intro k hk
  rw [hs,hs] at hk
  have hl : lower a s b z k := by
    by_contra hu
    exact (not_le_of_gt hk) (hd j k hlow hu)
  rw [← he p hp']
  exact ((L15b hr b z hz k).2 p hcp).1 hl

theorem L15 {S : Lines} {s : ℚ} {a : Data n} (ha : Function.Injective a)
    (hr : Rep S s a) (i : Fin n) (v : Pt × Pt) (hv : v ∈ edges a i)
    (hu : exposed S s v) : ∃ c, charge a i v c := by
  obtain ⟨z,hz,h1,h2,hu⟩ := hu
  obtain ⟨hm,_,_,hx,_⟩ := Finset.mem_filter.mp hv
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
  have hb : ∃ b, lower a s b z i := by
    rcases lt_or_gt_of_ne (L15a hr true z hz i) with h | h
    · exact ⟨true,h⟩
    · refine ⟨false,?_⟩
      simp [lower,height,slope,flipSign] at h ⊢
      linarith
  obtain ⟨b,hi⟩ := hb
  obtain ⟨d,hd⟩ := L15d hr b z hz hu
  cases d
  · obtain ⟨j,hj⟩ := L15e ha hr i b false z hz hi hd v.1 v.2 hp hq h1 h2
      (by simpa [flipSign] using hx)
    exact ⟨(false,b,j),hj⟩
  · obtain ⟨j,hj⟩ := L15e ha hr i b true z hz hi hd v.2 v.1 hq hp h2 h1 hx
    exact ⟨(true,b,j),hj⟩

theorem L18a {a : Data n} (ha : Function.Injective a) {i : Fin n} {p q : Pt}
    (hp : p ∈ finiteV a i) (hq : q ∈ finiteV a i) (hx : xOf p = xOf q) : p = q := by
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  apply L8d ha hp hq
  unfold xOf at hx
  cases h : p.1 <;> cases h' : q.1 <;> simp_all only [ne_eq, not_true_eq_false,
    Option.getD_some]

def lastPt (v : Pt × Pt) (c : Ticket n) := if c.1 then v.2 else v.1

def ms (a : Data n) (c : Ticket n) (k : Fin n) :=
  flipSign c.2.1 (flipSign c.1 (a k 0))

theorem L16a {a : Data n} {i : Fin n} {v : Pt × Pt}
    (hv : v ∈ edges a i) (c : Ticket n) :
    lastPt v c ∈ finiteV a i ∧ mult a (lastPt v c) = 2 := by
  obtain ⟨hv,h1,h2,_⟩ := Finset.mem_filter.mp hv
  obtain ⟨h3,h4⟩ := Finset.mem_product.mp hv
  unfold lastPt
  split
  · exact ⟨h4,h2⟩
  · exact ⟨h3,h1⟩

theorem L16b (a : Data n) (c : Ticket n) (k : Fin n) (p : Pt) (hp : p.1 ≠ none) :
    flipSign c.2.1 (valAt a k p.1) =
      ms a c k * flipSign c.1 (xOf p) + flipSign c.2.1 (a k 1) := by
  unfold xOf ms
  cases h : p.1
  · contradiction
  · cases h1 : c.1 <;> cases h2 : c.2.1 <;> simp [flipSign, valAt] <;> ring

theorem L16c {a : Data n} (ha : Function.Injective a) {i j : Fin n}
    {v w : Pt × Pt} {c : Ticket n} (hv : v ∈ edges a i) (hw : w ∈ edges a j)
    (hc : charge a i v c) (hc' : charge a j w c) :
    flipSign c.1 (xOf (lastPt w c)) ≤ flipSign c.1 (xOf (lastPt v c)) := by
  let p := lastPt v c
  let q := lastPt w c
  let k := c.2.2
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp (L16a hv c).1
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp (L16a hw c).1
  have hqj : onPt a j q := (L8a ha hq).1
  have hkp : onPt a k p := hc.1
  have hkq : onPt a k q := hc'.1
  have hlt : ms a c j < ms a c k := hc'.2.1
  have he : flipSign c.2.1 (valAt a j q.1) = flipSign c.2.1 (valAt a k q.1) :=
    congrArg _ (hqj.trans hkq.symm)
  have hle : flipSign c.2.1 (valAt a j p.1) ≤ flipSign c.2.1 (valAt a k p.1) := by
    rw [hkp]
    exact hc.2.2 j hlt
  rw [L16b a c j p hp', L16b a c k p hp'] at hle
  rw [L16b a c j q hq', L16b a c k q hq'] at he
  change flipSign c.1 (xOf q) ≤ flipSign c.1 (xOf p)
  by_contra! hx
  linarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hx)]

theorem L16 {a : Data n} (ha : Function.Injective a) {i j : Fin n}
    {v w : Pt × Pt} {c : Ticket n} (hv : v ∈ edges a i) (hw : w ∈ edges a j)
    (hc : charge a i v c) (hc' : charge a j w c) : i = j ∧ v = w := by
  have hd := le_antisymm (L16c ha hw hv hc' hc) (L16c ha hv hw hc hc')
  have hx : xOf (lastPt v c) = xOf (lastPt w c) := by
    cases h : c.1 <;> simpa [h,flipSign] using hd
  obtain ⟨hp,hp2⟩ := L16a hv c
  obtain ⟨hq,_⟩ := L16a hw c
  have hfirst : (lastPt v c).1 = (lastPt w c).1 := by
    have hn := (Finset.mem_filter.mp hp).2
    have hn' := (Finset.mem_filter.mp hq).2
    unfold xOf at hx
    cases hv' : (lastPt v c).1 <;> cases hw' : (lastPt w c).1 <;>
      simp_all only [ne_eq, not_true_eq_false, Option.getD_some]
  have he : lastPt v c = lastPt w c := by
    have h1 : onPt a c.2.2 (lastPt v c) := hc.1
    have h2 : onPt a c.2.2 (lastPt w c) := hc'.1
    exact Prod.ext hfirst (h1.symm.trans ((congrArg (valAt a c.2.2) hfirst).trans h2))
  have hi : i = j := by
    by_contra hne
    have hik : i ≠ c.2.2 := fun h =>
      (ne_of_lt (show ms a c i < ms a c c.2.2 from hc.2.1)) (congrArg (ms a c) h)
    have hjk : j ≠ c.2.2 := fun h =>
      (ne_of_lt (show ms a c j < ms a c c.2.2 from hc'.2.1)) (congrArg (ms a c) h)
    have hip := (L8a ha (Finset.mem_filter.mp hp).1).1
    have hjp := (L8a ha (Finset.mem_filter.mp hq).1).1
    rw [← he] at hjp
    have h3 : 2 < mult a (lastPt v c) := Finset.two_lt_card.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hip⟩,
       j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjp⟩,
       c.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.1⟩,hne,hik,hjk⟩
    omega
  subst j
  refine ⟨rfl, ?_⟩
  obtain ⟨hvp,_,_,hvt,hvs⟩ := Finset.mem_filter.mp hv
  obtain ⟨hwp,_,_,hwt,hws⟩ := Finset.mem_filter.mp hw
  obtain ⟨hv1,hv2⟩ := Finset.mem_product.mp hvp
  obtain ⟨hw1,hw2⟩ := Finset.mem_product.mp hwp
  unfold lastPt at he
  split at he
  · refine Prod.ext (L18a ha hv1 hw1 ?_) he
    have h1 := hvs _ hw1
    have h2 := hws _ hv1
    rw [he] at h1 hvt
    rcases h1 with _ | _ <;> rcases h2 with _ | _ <;> linarith
  · refine Prod.ext he (L18a ha hv2 hw2 ?_)
    have h1 := hvs _ hw2
    have h2 := hws _ hv2
    rw [he] at h1 hvt
    rcases h1 with _ | _ <;> rcases h2 with _ | _ <;> linarith

theorem L17 {a : Data n} (ha : Function.Injective a)
    (hc : ∀ i, ∀ v ∈ edges a i, ∃ c, charge a i v c) :
    ∑ i, cost a i ≤ 4 * n := by
  let E := Σ i : Fin n, ↥(edges a i)
  have hx (e : E) : ∃ c, charge a e.1 e.2.val c := hc e.1 e.2.val e.2.property
  choose f hf using hx
  have hinj : Function.Injective f := by
    rintro ⟨i, v, hv⟩ ⟨j, w, hw⟩ he
    obtain ⟨hij, hvw⟩ := L16 ha hv hw (hf ⟨i, v, hv⟩) (he.symm ▸ hf ⟨j, w, hw⟩)
    subst j
    subst w
    rfl
  have h := Fintype.card_le_of_injective f hinj
  simpa [E, Fintype.card_sigma, cost, ← mul_assoc] using h

theorem L18 {a : Data n} (ha : Function.Injective a) (i : Fin n) :
    ord a i ≤ many a i + 1 + cost a i := by
  let M := (finiteV a i).filter fun p => 3 ≤ mult a p
  let O := (finiteV a i).filter fun p => mult a p = 2
  let E := (edges a i).image Prod.snd
  let Z := O \ E
  have hx (q : ↥Z) : ∃ r : Option ↥M,
      (∀ p ∈ finiteV a i, xOf p < xOf q.val →
        ∃ u : ↥M, r = some u ∧ xOf p ≤ xOf u.val) ∧
      (∀ u : ↥M, r = some u → xOf u.val < xOf q.val) := by
    let P := (finiteV a i).filter (fun p => xOf p < xOf q.val)
    by_cases h : P.Nonempty
    · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image P xOf h
      obtain ⟨hpv,hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨ho,hne⟩ := Finset.mem_sdiff.mp q.property
      obtain ⟨hqv,hoq⟩ := Finset.mem_filter.mp ho
      have hm : p ∈ M := by
        apply Finset.mem_filter.mpr
        refine ⟨hpv, ?_⟩
        have := (L8a ha (Finset.mem_filter.mp hpv).1).2
        by_contra! hlow
        apply hne
        refine Finset.mem_image.mpr ⟨(p,q.val), ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨hpv,hqv⟩, show mult a p = 2 by omega, hoq, hlt, ?_⟩
        intro r hr
        exact or_iff_not_imp_right.mpr fun hn => hmax r
          (Finset.mem_filter.mpr ⟨hr, lt_of_not_ge hn⟩)
      refine ⟨some ⟨p,hm⟩, fun r hr hlt' => ⟨⟨p,hm⟩, rfl,
        hmax r (Finset.mem_filter.mpr ⟨hr,hlt'⟩)⟩, ?_⟩
      intro u hu
      cases Option.some.inj hu
      exact hlt
    · exact ⟨none, fun p hp hlt => (h ⟨p,Finset.mem_filter.mpr ⟨hp,hlt⟩⟩).elim,
        fun _ h => by contradiction⟩
  choose f hf using hx
  have hv (p : ↥Z) : p.val ∈ finiteV a i :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp p.property).1).1
  have hn (p q : ↥Z) (h : f p = f q) : xOf q.val ≤ xOf p.val := by
    by_contra! hl
    obtain ⟨u,hu,hpu⟩ := (hf q).1 p.val (hv p) hl
    exact (not_lt_of_ge hpu) ((hf p).2 u (h.trans hu))
  have hi : Function.Injective f := by
    intro p q h
    exact Subtype.ext (L18a ha (hv p) (hv q) (le_antisymm (hn q p h.symm) (hn p q h)))
  have hb : Z.card ≤ M.card + 1 := by simpa using Fintype.card_le_of_injective f hi
  have he : E.card ≤ cost a i := Finset.card_image_le
  have hs : O ⊆ Z ∪ E := by
    intro p hp
    by_cases h : p ∈ E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le Z E).trans (Nat.add_le_add hb he))

def good (a : Data n) := Finset.univ.filter fun i => 10 * cost a i ≤ n

theorem L19 {a : Data n} (hn : 100 ≤ n) (h : ∑ i, cost a i ≤ 4 * n) :
    n ≤ (good a).card + 40 := by
  let bad := Finset.univ \ good a
  have hb : bad.card * n ≤ 40 * n := calc
    _ = ∑ _i ∈ bad, n := by simp
    _ ≤ ∑ i ∈ bad, 10 * cost a i :=
      Finset.sum_le_sum fun i hi => by
        have h' := (Finset.mem_sdiff.mp hi).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at h'
        omega
    _ ≤ ∑ i, 10 * cost a i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by rw [← Finset.mul_sum]; omega
  have hc : (good a).card + bad.card = n := by
    rw [add_comm]
    simpa [bad] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (good a))
  have := Nat.le_of_mul_le_mul_right hb (by omega)
  omega

theorem L20 {a : Data n} (ha : Function.Injective a) (p : Pt) (i : Fin n)
    (hout : i ∉ pencil a p) :
    2 * mult a p ≤ ord a i + n ∧ many a i + mult a p + 1 ≤ n := by
  have hnot : ¬onPt a i p := fun h => hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hr : mult a p ≤ (verts a i).card := by
    apply Finset.card_le_card_of_injOn (meet a i)
    · intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    · intro j hj k hk h
      by_contra hne
      have hj' := (Finset.mem_filter.mp hj).2
      have hk' := (Finset.mem_filter.mp hk).2
      have hji : i ≠ j := by rintro rfl; contradiction
      have hki : i ≠ k := by rintro rfl; contradiction
      obtain ⟨hi,hj''⟩ := (L8 ha i j hji _).mpr rfl
      have hk'' := (L8 ha i k hki _).mpr h
      have he := (L8 ha j k hne _).mp ⟨hj'',hk''.2⟩
      have hp := (L8 ha j k hne p).mp ⟨hj',hk'⟩
      exact hnot ((he.trans hp.symm) ▸ hi)
  have hsum : (verts a i).card + many a i ≤ ∑ p ∈ verts a i, (mult a p - 1) := by
    have h : many a i ≤ ((verts a i).filter fun q => 3 ≤ mult a q).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    refine (Nat.add_le_add_left h _).trans ?_
    rw [Finset.card_filter]
    have hone : (verts a i).card = ∑ _p ∈ verts a i, 1 := by simp
    rw [hone, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have := (L8a ha hq).2
    split <;> omega
  have hsum' := L8c ha i
  obtain ⟨h1,h2⟩ := L8e ha i
  omega

theorem L21 {a : Data n} (ha : Function.Injective a) (hg : n ≤ (good a).card + 40)
    (ho : ∀ p, mult a p + 98 ≤ n) (p : Pt) : 10 * mult a p ≤ 7 * n := by
  have hx : ¬good a ⊆ pencil a p := by
    intro hh
    have h := Finset.card_le_card hh
    have := ho p
    unfold mult at *
    omega
  obtain ⟨i, hi, hp⟩ := Finset.not_subset.mp hx
  have hb := (Finset.mem_filter.mp hi).2
  obtain ⟨h1,h2⟩ := L20 ha p i hp
  have h3 := L18 ha i
  omega

def mass (a : Data n) (i : Fin n) (p : Option Pt) :=
  ∑ q ∈ (verts a i).filter (fun q => 3 ≤ mult a q ∧ some q ≠ p), (mult a q - 1)

theorem L22 {a : Data n} (ha : Function.Injective a) (i : Fin n) :
    n ≤ mass a i none + ord a i + 2 ∧ 2 * many a i ≤ mass a i none ∧
    ∀ p ∈ verts a i, n ≤ mult a p + mass a i (some p) + ord a i + 1 ∧
      2 * many a i ≤ mass a i (some p) + 2 := by
  have hv := L8c ha i
  obtain ⟨hc, he⟩ := L8e ha i
  let M := (verts a i).filter fun q => 3 ≤ mult a q
  have hM : many a i ≤ M.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hW : (∑ q ∈ verts a i, (mult a q - 1)) + M.card =
      mass a i none + (verts a i).card := by
    have hone : (verts a i).card = ∑ _p ∈ verts a i, 1 := by simp
    unfold M mass
    rw [Finset.card_filter, Finset.sum_filter, hone, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have := (L8a ha hq).2
    by_cases hq' : 3 ≤ mult a q <;> simp [hq']
    omega
  have h2 (p : Option Pt) : 2 * ((verts a i).filter
      (fun q => 3 ≤ mult a q ∧ some q ≠ p)).card ≤ mass a i p := by
    unfold mass
    rw [mul_comm]
    exact (show _ = ∑ _q ∈ (verts a i).filter
      (fun q => 3 ≤ mult a q ∧ some q ≠ p), 2 by simp).le.trans
      (Finset.sum_le_sum fun q hq => by
        have := (Finset.mem_filter.mp hq).2.1
        omega)
  have ht : 2 * M.card ≤ mass a i none := by simpa [M] using h2 none
  refine ⟨by omega, by omega, fun p hp => ?_⟩
  have hsub : (verts a i).filter (fun q => 3 ≤ mult a q ∧ some q ≠ some p) =
      M.erase p := by ext q; simp [M, and_comm, and_assoc]
  have hcard := h2 (some p)
  rw [hsub] at hcard
  have hle : M.card ≤ (M.erase p).card + 1 := by
    by_cases h : p ∈ M
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hq := (L8a ha hp).2
  have hd : mass a i none ≤ mass a i (some p) + (mult a p - 1) := by
    have hw : mass a i none = ∑ q ∈ M, (mult a q - 1) := by simp [mass,M]
    rw [hw]
    unfold mass
    rw [hsub]
    by_cases h : p ∈ M
    · exact (Finset.sum_erase_add _ _ h).symm.le
    · rw [Finset.erase_eq_of_notMem h]; omega
  omega

theorem L23 {a : Data n} (ha : Function.Injective a) (hn : 100 ≤ n)
    (hp : ∀ p, 10 * mult a p ≤ 7 * n) (i : ↥(good a)) :
    n ≤ 2 * mass a i none ∧ ∀ p ∈ verts a i, n ≤ 10 * mass a i (some p) := by
  obtain ⟨h1, h2, h3⟩ := L22 ha i
  have hc := (Finset.mem_filter.mp i.property).2
  have h4 := L18 ha i
  constructor
  · omega
  · intro p hm
    obtain ⟨h5, h6⟩ := h3 p hm
    have := hp p
    omega

abbrev Block (T I : Type) := Matrix T (I × Fin 2) ℝ
abbrev G (a : Data n) := ↥(good a)

def small (a : Data n) : Block (Row a) (G a) :=
  (jac a).submatrix id (fun u => (u.1.val, u.2))

def wt {a : Data n} (t : Row a) : ℝ := 1 / (6 * ((mult a (loc t) : ℝ) - 2))

variable {T I : Type}

def area (A : Block T I) (i : I) (t u : T) :=
  A t (i, 0) * A u (i, 1) - A t (i, 1) * A u (i, 0)

def sparse [Fintype T] [Fintype I] (A : Block T I) (w : T → ℝ) : Prop :=
  ∃ h : T → I → Prop, (∀ t i, ¬h t i → ∀ b, A t (i, b) = 0) ∧
    (∀ t, (Finset.univ.filter (h t)).card ≤ 3) ∧
    ∀ i j, i ≠ j → (∑ t with h t i ∧ h t j, w t) ≤ 1

theorem L24 {a : Data n} (ha : Function.Injective a) :
    ∀ t : Row a, 0 < wt t := by
  intro t
  have hm : 2 < mult a (loc t) := by
    obtain ⟨hi, hj⟩ := (L8 ha _ _ t.property.1 (loc t)).mpr rfl
    apply Finset.two_lt_card.mpr
    exact ⟨t.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      t.val.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
      t.val.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.property.2.2.2⟩,
      t.property.1, t.property.2.1, t.property.2.2.1⟩
  have hp : (2 : ℝ) < mult a (loc t) := by exact_mod_cast hm
  unfold wt
  positivity

theorem L25a {a : Data n} (ha : Function.Injective a) (t : Row a)
    (i : Fin n) (hi : hits t i) : onPt a i (loc t) := by
  obtain ⟨h1,h2⟩ := (L8 ha _ _ t.property.1 (loc t)).mpr rfl
  rcases hi with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact t.property.2.2.2

def pairRows (a : Data n) (i j : Fin n) :=
  Finset.univ.filter fun t : Row a => hits t i ∧ hits t j

def orders (i j k : Fin n) : Fin 6 → Triple n :=
  ![(i,j,k), (i,k,j), (j,i,k), (k,i,j), (j,k,i), (k,j,i)]

set_option maxHeartbeats 1400000 in
theorem L25b {a : Data n} (ha : Function.Injective a) {i j : Fin n} (hij : i ≠ j) :
    (pairRows a i j).card = 6 * (mult a (meet a i j) - 2) := by
  let p := meet a i j
  obtain ⟨hi,hj⟩ := (L8 ha i j hij p).mpr rfl
  let K := ((pencil a p).erase i).erase j
  have hk (k : Fin n) : k ∈ K ↔ k ≠ j ∧ k ≠ i ∧ onPt a k p := by
    simp [K, pencil]
  have hK : K.card = mult a p - 2 := by
    have hm : i ∈ pencil a p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hm' : j ∈ (pencil a p).erase i := Finset.mem_erase.mpr
      ⟨hij.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    unfold K mult
    rw [Finset.card_erase_of_mem hm', Finset.card_erase_of_mem hm]
    omega
  have hc (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hu : onPt a u p) (hv : onPt a v p) (hw : onPt a w p) :
      concurrent a (u,v,w) := by
    have he := (L8 ha _ _ huv p).mp ⟨hu,hv⟩
    exact ⟨huv,huw,hvw,he ▸ hw⟩
  let S := (Finset.univ : Finset (Fin 6)) ×ˢ K
  have hx (z : Fin 6 × Fin n) (hz : z ∈ S) : concurrent a (orders i j z.2 z.1) := by
    rcases z with ⟨b,k⟩
    obtain ⟨hkj,hki,hkp⟩ := (hk k).mp (Finset.mem_product.mp hz).2
    fin_cases b
    · exact hc i j k hij hki.symm hkj.symm hi hj hkp
    · exact hc i k j hki.symm hij hkj hi hkp hj
    · exact hc j i k hij.symm hkj.symm hki.symm hj hi hkp
    · exact hc k i j hki hkj hij hkp hi hj
    · exact hc j k i hkj.symm hij.symm hki hj hkp hi
    · exact hc k j i hkj hki hij.symm hkp hj hi
  have he : S.card = (pairRows a i j).card := by
    refine Finset.card_bij (fun z hz => ⟨_,hx z hz⟩) ?_ ?_ ?_
    · rintro ⟨b,k⟩ hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      fin_cases b <;> simp [hits, orders]
    · rintro ⟨b,k⟩ h ⟨c,l⟩ h' heq
      obtain ⟨hkj,hki,_⟩ := (hk k).mp (Finset.mem_product.mp h).2
      obtain ⟨hlj,hli,_⟩ := (hk l).mp (Finset.mem_product.mp h').2
      have he' : orders i j k b = orders i j l c := congrArg Subtype.val heq
      fin_cases b <;> fin_cases c <;>
        simp [orders, hij, Ne.symm hij, hki, hkj, Ne.symm hli, Ne.symm hlj] at he' <;>
        simp [he']
    · rintro ⟨⟨x,y,z⟩,ht⟩ hm
      obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hm).2
      have heq := (L8 ha i j hij _).mp
        ⟨L25a ha _ _ h1, L25a ha _ _ h2⟩
      have hpt (k : Fin n) (h : k = x ∨ k = y ∨ k = z) : onPt a k p :=
        by unfold p; rw [← heq]; exact L25a ha ⟨(x,y,z),ht⟩ k h
      obtain ⟨hxy,hxz,hyz,_⟩ := ht
      change i = x ∨ i = y ∨ i = z at h1
      change j = x ∨ j = y ∨ j = z at h2
      rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;> subst i <;> subst j
      · contradiction
      · exact ⟨(0,z), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hk _).mpr
          ⟨Ne.symm hyz,Ne.symm hxz,hpt z (by simp)⟩⟩, rfl⟩
      · exact ⟨(1,y), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hk _).mpr
          ⟨hyz,Ne.symm hxy,hpt y (by simp)⟩⟩, rfl⟩
      · exact ⟨(2,z), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hk _).mpr
          ⟨Ne.symm hxz,Ne.symm hyz,hpt z (by simp)⟩⟩, rfl⟩
      · contradiction
      · exact ⟨(3,x), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hk _).mpr
          ⟨hxz,hxy,hpt x (by simp)⟩⟩, rfl⟩
      · exact ⟨(4,y), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hk _).mpr
          ⟨Ne.symm hxy,hyz,hpt y (by simp)⟩⟩, rfl⟩
      · exact ⟨(5,x), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hk _).mpr
          ⟨hxy,hxz,hpt x (by simp)⟩⟩, rfl⟩
      · contradiction
  rw [← he, Finset.card_product, Finset.card_univ, Fintype.card_fin, hK]

theorem L25c {a : Data n} (ha : Function.Injective a) {i j : Fin n} (hij : i ≠ j)
    (p : Option Pt) :
    (∑ t : Row a with (hits t i ∧ hits t j) ∧ some (loc t) ≠ p, wt t) =
      if 3 ≤ mult a (meet a i j) ∧ some (meet a i j) ≠ p then 1 else 0 := by
  let r := mult a (meet a i j)
  have hc := L25b ha hij
  have he (t : Row a) (ht : hits t i ∧ hits t j) : loc t = meet a i j :=
    (L8 ha i j hij _).mp ⟨L25a ha _ _ ht.1, L25a ha _ _ ht.2⟩
  rw [← Finset.filter_filter]
  change (∑ t ∈ pairRows a i j with some (loc t) ≠ p, wt t) = _
  by_cases hp : some (meet a i j) = p
  · rw [if_neg (fun h => h.2 hp)]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨ht,hp'⟩ := Finset.mem_filter.mp ht
    exact (hp' ((congrArg some (he t (Finset.mem_filter.mp ht).2)).trans hp)).elim
  rw [Finset.sum_filter_of_ne (fun t ht _ =>
    by rw [he t (Finset.mem_filter.mp ht).2]; exact hp)]
  by_cases h : 3 ≤ r
  · rw [if_pos ⟨h,hp⟩]
    have he' : (∑ t ∈ pairRows a i j, wt t) =
        ∑ _t ∈ pairRows a i j, (1 : ℝ) / (6 * ((r : ℝ) - 2)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      unfold wt
      rw [he t (Finset.mem_filter.mp ht).2]
    rw [he', Finset.sum_const, nsmul_eq_mul, hc]
    change ((↑(6 * (r - 2)) : ℝ) * (1 / (6 * ((r : ℝ) - 2)))) = 1
    rw [Nat.cast_mul, Nat.cast_sub (show 2 ≤ r by omega)]
    have hr : (2 : ℝ) < r := by exact_mod_cast h
    norm_num
    field_simp
    exact div_self (sub_ne_zero.mpr hr.ne')
  · have hz : pairRows a i j = ∅ := by
      apply Finset.card_eq_zero.mp
      change (pairRows a i j).card = 6 * (r - 2) at hc
      omega
    rw [hz, Finset.sum_empty, if_neg (fun hh => h hh.1)]

theorem L25 {a : Data n} (ha : Function.Injective a) :
    sparse (small a) wt := by
  refine ⟨fun t i => hits t i, ?_, ?_, ?_⟩
  · intro t i h b
    simp only [hits, not_or] at h
    simp [small,jac,coeff, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]
  · intro t
    calc
      _ ≤ ({t.val.1, t.val.2.1, t.val.2.2} : Finset (Fin n)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro i hi
        simpa [hits] using (Finset.mem_filter.mp hi).2
      _ ≤ _ := by
        apply le_trans (Finset.card_insert_le _ _)
        have h := Finset.card_insert_le t.val.2.1 ({t.val.2.2} : Finset (Fin n))
        simpa using Nat.add_le_add_right h 1
  · intro i j h
    have he := L25c ha (show i.val ≠ j.val from fun hh => h (Subtype.ext hh)) none
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true] at he
    rw [he]
    split <;> norm_num

theorem L26a {a : Data n} (ha : Function.Injective a) (t : Row a) (i : G a)
    (hi : hits t i) :
    onPt a i (loc t) ∧
    (match (loc t).1 with
    | none => small a t (i,0) ≠ 0 ∧ small a t (i,1) = 0
    | some x => small a t (i,0) = x * small a t (i,1) ∧ small a t (i,1) ≠ 0) := by
  have hx : ∃ j k : Fin n, j ≠ k ∧ onPt a i (loc t) ∧ onPt a j (loc t) ∧
      onPt a k (loc t) ∧ small a t (i,0) = a j 1 - a k 1 ∧ small a t (i,1) = a k 0 - a j 0 := by
    obtain ⟨h1,h2⟩ := (L8 ha _ _ t.property.1 (loc t)).mpr rfl
    have h3 : onPt a t.val.2.2 (loc t) := t.property.2.2.2
    have hij := t.property.1
    have hik := t.property.2.1
    have hjk := t.property.2.2.1
    rcases hi with h | h | h
    · refine ⟨_,_,hjk,h.symm ▸ h1,h2,h3,?_⟩
      simp [small, jac, coeff, h, hij.symm, hik.symm]
    · refine ⟨_,_,hik.symm,h.symm ▸ h2,h3,h1,?_⟩
      simp [small, jac, coeff, h, hij, hjk.symm]
    · refine ⟨_,_,hij,h.symm ▸ h3,h1,h2,?_⟩
      simp [small, jac, coeff, h, hik, hjk]
  obtain ⟨j,k,hjk,hip,hj,hk,h0,h1⟩ := hx
  have hn (hm : a j 0 = a k 0) (hb : a j 1 = a k 1) : False :=
    hjk (ha (by funext b; fin_cases b; exact hm; exact hb))
  refine ⟨hip, ?_⟩
  unfold onPt at hj hk
  cases h : (loc t).1 with
  | none =>
    simp only [h, valAt] at hj hk
    simp only [h0,h1]
    exact ⟨sub_ne_zero.mpr (hn (hj.trans hk.symm)), sub_eq_zero.mpr (hk.trans hj.symm)⟩
  | some x =>
    simp only [h, valAt] at hj hk
    simp only [h0,h1]
    constructor
    · linear_combination hj - hk
    · apply sub_ne_zero.mpr
      intro he
      rw [he] at hk
      exact hn he.symm (by linarith)

theorem L26 {a : Data n} (ha : Function.Injective a)
    (i : G a) (t u : Row a) (ht : hits t i) (hu : hits u i) (hd : loc t ≠ loc u) :
    area (small a) i t u ≠ 0 := by
  obtain ⟨hp,h1⟩ := L26a ha t i ht
  obtain ⟨hq,h2⟩ := L26a ha u i hu
  have hn : (loc t).1 ≠ (loc u).1 := by
    intro h
    apply hd
    exact Prod.ext h (hp.symm.trans ((congrArg (valAt a i) h).trans hq))
  unfold area
  cases hx : (loc t).1 <;> cases hy : (loc u).1 <;>
    simp only [hx, hy] at hn h1 h2
  · exact (hn rfl).elim
  · rw [h1.2, zero_mul, sub_zero]
    exact mul_ne_zero h1.1 h2.2
  · rw [h2.2, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero h1.2 h2.1)
  · rename_i x y
    rw [h1.1, h2.1]
    have he : x ≠ y := fun h => hn (congrArg some h)
    convert mul_ne_zero (sub_ne_zero.mpr he) (mul_ne_zero h1.2 h2.2) using 1
    ring

def available (a : Data n) (i : G a) (p : Option Pt) :=
  ∑ t : Row a with hits t i ∧ some (loc t) ≠ p, wt t

theorem L27 {a : Data n} (ha : Function.Injective a) (i : G a) (p : Option Pt) :
    available a i p = (mass a i p : ℝ) / 2 := by
  let S := Finset.univ.erase i.val
  have hcount (t : Row a) (ht : hits t i) : (S.filter (hits t)).card = 2 := by
    let V : Finset (Fin n) := {t.val.1, t.val.2.1, t.val.2.2}
    have hV : V.card = 3 := by
      unfold V
      rw [Finset.card_insert_of_notMem, Finset.card_pair t.property.2.2.1]
      · simp [t.property.1, t.property.2.1]
    have he : S.filter (hits t) = V.erase i.val := by
      ext j
      simp [hits,S,V]
    rw [he, Finset.card_erase_of_mem (show i.val ∈ V by simpa [V,hits] using ht), hV]
  have hsum : (∑ j ∈ S, ∑ t : Row a with (hits t i ∧ hits t j) ∧ some (loc t) ≠ p, wt t) =
      2 * available a i p := by
    unfold available
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : hits t i
    · by_cases hp : some (loc t) = p
      · simp [hp]
      · simp only [ht, true_and, ne_eq, hp, not_false_eq_true, and_true, if_true]
        rw [← Finset.sum_filter, Finset.sum_const, hcount t ht]
        simp
    · simp [ht]
  have hmap : ∀ j ∈ S, meet a i j ∈ verts a i := fun j hj => Finset.mem_image_of_mem _ hj
  have he : (2 : ℝ) * available a i p = (mass a i p : ℝ) := by
    rw [← hsum]
    let f := fun q => if 3 ≤ mult a q ∧ some q ≠ p then (1 : ℝ) else 0
    calc
      _ = ∑ j ∈ S, f (meet a i j) := Finset.sum_congr rfl fun j hj =>
        L25c ha (Ne.symm (Finset.mem_erase.mp hj).1) p
      _ = ∑ q ∈ verts a i, ∑ j ∈ S with meet a i j = q, f (meet a i j) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ = _ := by
        unfold mass
        rw [Finset.sum_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro q hq
        have hs : (∑ j ∈ S with meet a i j = q, f (meet a i j)) =
            ∑ j ∈ S with meet a i j = q, f q :=
          Finset.sum_congr rfl fun j hj => congrArg f (Finset.mem_filter.mp hj).2
        rw [hs, Finset.sum_const, L8b ha hq, nsmul_eq_mul]
        unfold f
        split <;> simp
  linarith

variable [Fintype T] [Fintype I]

def plan (A : Block T I) (q : I → T → T → ℝ) : Prop :=
  (∀ i t u, 0 ≤ q i t u) ∧ (∀ i, (∑ t, ∑ u, q i t u) = 1) ∧
    ∀ i t u, q i t u ≠ 0 → area A i t u ≠ 0

def target (q : I → T → T → ℝ) (t : T) := ∑ i, ∑ u, (q i t u + q i u t)

def pick (a : Data n) (i : G a) (p : Option Pt) (t : Row a) :=
  if hits t i ∧ some (loc t) ≠ p then wt t / available a i p else 0

def draws (a : Data n) (i : G a) (t u : Row a) :=
  pick a i none t * pick a i (some (loc t)) u

theorem L28 {a : Data n} (ha : Function.Injective a) (hn : 100 ≤ n)
    (hp : ∀ p, 10 * mult a p ≤ 7 * n) (i : G a) :
    (n : ℝ) / 4 ≤ available a i none ∧
    ∀ p, (n : ℝ) / 20 ≤ available a i (some p) := by
  obtain ⟨h, h'⟩ := L23 ha hn hp i
  constructor
  · rw [L27 ha]
    have hh : (n : ℝ) ≤ 2 * mass a i none := by exact_mod_cast h
    linarith
  · intro p
    rw [L27 ha]
    by_cases hv : p ∈ verts a i
    · have hh : (n : ℝ) ≤ 10 * mass a i (some p) := by exact_mod_cast h' p hv
      linarith
    · have he : mass a i (some p) = mass a i none := by
        unfold mass
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext r
        by_cases hpr : r = p
        · subst r; simp [hv]
        · simp [hpr]
      rw [he]
      have hh : (n : ℝ) ≤ 2 * mass a i none := by exact_mod_cast h
      linarith

def enough (a : Data n) : Prop :=
  ∀ i : G a, (n : ℝ) / 4 ≤ available a i none ∧
    ∀ p, (n : ℝ) / 20 ≤ available a i (some p)

theorem L28a {a : Data n} (ha : Function.Injective a) (hn : 100 ≤ n)
    (hd : enough a) (i : G a) (p : Option Pt) :
    (∀ t, 0 ≤ pick a i p t) ∧ (∑ t, pick a i p t) = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < available a i p := by
    cases p with
    | none => exact lt_of_lt_of_le (by positivity) (hd i).1
    | some r => exact lt_of_lt_of_le (by positivity) ((hd i).2 r)
  constructor
  · intro t
    unfold pick
    split
    · exact (div_pos (L24 ha t) hv).le
    · exact le_rfl
  · unfold pick
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hv.ne'

theorem L29 {a : Data n} (ha : Function.Injective a) (hn : 100 ≤ n)
    (hd : enough a)
    (hi : ∀ i : G a, ∀ t u : Row a, hits t i → hits u i →
      loc t ≠ loc u → area (small a) i t u ≠ 0) :
    plan (small a) (draws a) := by
  refine ⟨fun i t u => mul_nonneg ((L28a ha hn hd i none).1 t)
    ((L28a ha hn hd i (some (loc t))).1 u), ?_, ?_⟩
  · intro i
    unfold draws
    simp_rw [← Finset.mul_sum]
    simp only [(L28a ha hn hd i _).2, mul_one]
  · intro i t u h
    unfold draws pick at h
    split at h
    · rename_i ht
      split at h
      · rename_i hu
        exact hi i t u ht.1 hu.1 fun he => hu.2 (congrArg some he.symm)
      · simp at h
    · simp at h

theorem L30 {a : Data n} (ha : Function.Injective a) (hn : 100 ≤ n)
    (hd : enough a) (t : Row a) : target (draws a) t ≤ 72 / (n : ℝ) * wt t := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw := L24 ha t
  have hu (i : G a) : pick a i none t ≤ 4 / (n : ℝ) * wt t := by
    unfold pick
    split
    · calc
        _ ≤ wt t / (n / 4) := div_le_div_of_nonneg_left hw.le (by positivity) (hd i).1
        _ = _ := by ring
    · positivity
  have hv (i : G a) (p : Pt) : pick a i (some p) t ≤ 20 / (n : ℝ) * wt t := by
    unfold pick
    split
    · calc
        _ ≤ wt t / (n / 20) := div_le_div_of_nonneg_left hw.le (by positivity) ((hd i).2 p)
        _ = _ := by ring
    · positivity
  have hh (i : G a) : (∑ u, (draws a i t u + draws a i u t)) ≤ 24 / (n : ℝ) * wt t := by
    rw [Finset.sum_add_distrib]
    have he : (∑ u, draws a i t u) = pick a i none t := by
      unfold draws
      rw [← Finset.mul_sum, (L28a ha hn hd i _).2, mul_one]
    have he' : (∑ u, draws a i u t) ≤ 20 / (n : ℝ) * wt t := calc
      _ ≤ ∑ u, pick a i none u * (20 / (n : ℝ) * wt t) :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hv i (loc u)) ((L28a ha hn hd i none).1 u)
      _ = _ := by rw [← Finset.sum_mul, (L28a ha hn hd i none).2, one_mul]
    rw [he]
    exact (add_le_add (hu i) he').trans (by apply le_of_eq; ring)
  let s := Finset.univ.filter (fun i : G a => hits t i)
  have hs : s.card ≤ 3 := by
    calc
      _ ≤ ({t.val.1, t.val.2.1, t.val.2.2} : Finset (Fin n)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro i hi
        simpa [hits] using (Finset.mem_filter.mp hi).2
      _ ≤ _ := by
        apply le_trans (Finset.card_insert_le _ _)
        have h := Finset.card_insert_le t.val.2.1 ({t.val.2.2} : Finset (Fin n))
        simpa using Nat.add_le_add_right h 1
  have he : target (draws a) t = ∑ i ∈ s, ∑ u, (draws a i t u + draws a i u t) := by
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hi
    by_contra hc
    exact hi (by simp [draws, pick, hc])
  rw [he]
  calc
    _ ≤ ∑ _i ∈ s, 24 / (n : ℝ) * wt t := Finset.sum_le_sum fun i _ => hh i
    _ ≤ (3 : ℝ) * (24 / (n : ℝ) * wt t) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = _ := by ring

theorem L31 {A : Block T I} {q : I → T → T → ℝ} (hq : plan A q) :
    (∀ t, 0 ≤ target q t) ∧ (∑ t, target q t) = 2 * (Fintype.card I : ℝ) := by
  constructor
  · intro t
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun u _ => add_nonneg (hq.1 i t u) (hq.1 i u t)
  · unfold target
    rw [Finset.sum_comm]
    have h (i : I) : (∑ t, ∑ u, (q i t u + q i u t)) = 2 := by
      simp only [Finset.sum_add_distrib]
      rw [hq.2.1, Finset.sum_comm, hq.2.1]
      norm_num
    simp [h, mul_comm]

def gram (A : Block T I) (x : T → ℝ) (i : I) (b c : Fin 2) :=
  ∑ t, Real.exp (x t) * A t (i, b) * A t (i, c)

def vol (A : Block T I) (x : T → ℝ) (i : I) :=
  gram A x i 0 0 * gram A x i 1 1 - gram A x i 0 1 * gram A x i 1 0

def pot (A : Block T I) (q : I → T → T → ℝ) (x : T → ℝ) :=
  (∑ i, Real.log (vol A x i)) - ∑ t, target q t * x t

def unitBlocks (B : Block T I) : Prop :=
  ∀ i b c, (∑ t, B t (i, b) * B t (i, c)) = if b = c then 1 else 0

def energy (B : Block T I) (t : T) (i : I) := ∑ b, B t (i, b) ^ 2
def loadRow (B : Block T I) (t : T) := ∑ i, energy B t i

def decRow (x : T → ℝ) (t : T) (u : T) :=
  x u + if t = u then Real.log (399 / 400) else 0

omit [Fintype I] in
theorem L32 {A : Block T I} {q : I → T → T → ℝ} (hq : plan A q)
    (x : T → ℝ) (i : I) :
    0 < vol A x i ∧ 2 * vol A x i =
      ∑ t, ∑ u, Real.exp (x t + x u) * area A i t u ^ 2 := by
  let f := fun t u => Real.exp (x t) * A t (i, 0) * A t (i, 0) *
        (Real.exp (x u) * A u (i, 1) * A u (i, 1)) -
        Real.exp (x t) * A t (i, 0) * A t (i, 1) *
        (Real.exp (x u) * A u (i, 1) * A u (i, 0))
  have hf : vol A x i = ∑ t, ∑ u, f t u := by
    unfold vol gram f
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  have he : 2 * vol A x i = ∑ t, ∑ u, Real.exp (x t + x u) * area A i t u ^ 2 := by
    rw [two_mul, hf]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    unfold area f
    rw [Real.exp_add]
    ring
  refine ⟨?_, he⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hq.2.1 i).trans_ne one_ne_zero)
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have ha := hq.2.2 i t u hu
  have hp : 0 < 2 * vol A x i := by
    rw [he]
    refine Finset.sum_pos' (by intros; positivity) ⟨t, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (by intros; positivity) ⟨u, Finset.mem_univ _, ?_⟩
    positivity
  linarith

theorem L33 {A : Block T I} {q : I → T → T → ℝ} (hq : plan A q)
    (hv : ∀ x i, 0 < vol A x i ∧ 2 * vol A x i =
      ∑ t, ∑ u, Real.exp (x t + x u) * area A i t u ^ 2) :
    BddBelow (Set.range (pot A q)) := by
  let c := fun i t u => Real.log (area A i t u ^ 2 / 2)
  refine ⟨∑ i, ∑ t, ∑ u, q i t u * c i t u, ?_⟩
  rintro _ ⟨x, rfl⟩
  have H (i : I) (t u : T) :
      q i t u * c i t u + q i t u * (x t + x u) ≤ q i t u * Real.log (vol A x i) := by
    by_cases hz : q i t u = 0
    · simp [hz]
    have ha := hq.2.2 i t u hz
    let z := fun v w => Real.exp (x v + x w) * area A i v w ^ 2
    have hz' (v w : T) : 0 ≤ z v w := by unfold z; positivity
    have hb : z t u ≤ 2 * vol A x i := by
      rw [(hv x i).2]
      exact (Finset.single_le_sum (f := z t) (fun w _ => hz' t w)
        (Finset.mem_univ u)).trans (Finset.single_le_sum
        (f := fun v => ∑ w, z v w) (fun v _ => Finset.sum_nonneg fun w _ => hz' v w)
        (Finset.mem_univ t))
    have hr : Real.exp (x t + x u) * (area A i t u ^ 2 / 2) ≤ vol A x i := by
      unfold z at hb
      linarith
    have hl := Real.log_le_log (by positivity) hr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hl
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hq.1 i t u)
    rw [add_comm]
    exact hl
  have hlin (i : I) : (∑ t, ∑ u, q i t u * (x t + x u)) =
      ∑ t, (∑ u, (q i t u + q i u t)) * x t := by
    simp only [mul_add, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun t u => q i t u * x u)]
  have hm (i : I) : (∑ t, ∑ u, q i t u * c i t u) +
      (∑ t, (∑ u, (q i t u + q i u t)) * x t) ≤ Real.log (vol A x i) := by
    rw [← hlin, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ t, ∑ u, q i t u * Real.log (vol A x i) := by
        apply Finset.sum_le_sum
        intro t _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun u _ => H i t u
      _ = _ := by simp_rw [← Finset.sum_mul]; rw [hq.2.1, one_mul]
  unfold pot
  rw [le_sub_iff_add_le]
  unfold target
  conv_lhs =>
    rhs
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa only [Finset.sum_mul] using hm i

def zrow (x : T → ℝ) (t : T) := Real.sqrt (Real.exp (x t))

omit [Fintype I] in
theorem L34a {A : Block T I} (x : T → ℝ) (i : I) (hv : 0 < vol A x i) :
    ∃ r s d : ℝ, 0 < r ∧ 0 < d ∧ gram A x i 0 0 = r ^ 2 ∧
      gram A x i 0 1 = r * s ∧ gram A x i 1 1 = s ^ 2 + d ^ 2 := by
  have hsym : gram A x i 1 0 = gram A x i 0 1 := by
    apply Finset.sum_congr rfl
    intros
    ring
  unfold vol at hv
  rw [hsym] at hv
  have hn (b : Fin 2) : 0 ≤ gram A x i b b := by
    unfold gram
    apply Finset.sum_nonneg
    intro t _
    rw [mul_assoc, ← sq]
    positivity
  have h : 0 < gram A x i 0 0 := by
    apply lt_of_le_of_ne (hn 0)
    intro he
    rw [← he] at hv
    nlinarith
  let r := Real.sqrt (gram A x i 0 0)
  let s := gram A x i 0 1 / r
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hr' : gram A x i 0 0 = r ^ 2 := (Real.sq_sqrt h.le).symm
  have hs : gram A x i 0 1 = r * s := (mul_div_cancel₀ _ hr.ne').symm
  have hd : 0 < gram A x i 1 1 - s ^ 2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg r)
    rw [hr', hs] at hv
    linarith
  refine ⟨r, s, Real.sqrt (gram A x i 1 1 - s ^ 2), hr, Real.sqrt_pos.mpr hd, hr', hs, ?_⟩
  rw [Real.sq_sqrt hd.le]
  ring

def factor (A B : Block T I) (x : T → ℝ) (r s d : I → ℝ) : Prop :=
  ∀ i, 0 < r i ∧ 0 < d i ∧ gram A x i 0 0 = r i ^ 2 ∧
    gram A x i 0 1 = r i * s i ∧ gram A x i 1 1 = s i ^ 2 + d i ^ 2 ∧
    (∀ t, zrow x t * A t (i,0) = B t (i,0) * r i) ∧
    (∀ t, zrow x t * A t (i,1) = B t (i,0) * s i + B t (i,1) * d i)

omit [Fintype I] in
theorem L34b {A B : Block T I} {x : T → ℝ} {r s d : I → ℝ}
    (hf : factor A B x r s d) : unitBlocks B := by
  intro i
  obtain ⟨hr,hd,h00,h01,h11,e0,e1⟩ := hf i
  have he (b c : Fin 2) : gram A x i b c =
      ∑ t, (zrow x t * A t (i,b)) * (zrow x t * A t (i,c)) := by
    apply Finset.sum_congr rfl
    intro t _
    have hz : zrow x t ^ 2 = Real.exp (x t) := Real.sq_sqrt (Real.exp_pos _).le
    rw [← hz]
    ring
  let f := fun b c => ∑ t, B t (i,b) * B t (i,c)
  have u : f 0 0 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
    rw [one_mul]
    conv_rhs => rw [← h00, he]
    unfold f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [e0]
    ring
  have v : f 0 1 = 0 := by
    have h : f 0 0 * (r i * s i) + f 0 1 * (r i * d i) = gram A x i 0 1 := by
      rw [he]
      unfold f
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [e0, e1]
      ring
    rw [h01, u, one_mul] at h
    apply mul_right_cancel₀ (mul_ne_zero hr.ne' hd.ne')
    linarith
  have v' : f 1 0 = 0 := by
    rw [← v]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have w : f 1 1 = 1 := by
    have h : f 0 0 * s i ^ 2 + f 0 1 * (2 * s i * d i) + f 1 1 * d i ^ 2 =
        gram A x i 1 1 := by
      rw [he]
      unfold f
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [e1]
      ring
    rw [h11, u, v] at h
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    linarith
  intro b c
  fin_cases b <;> fin_cases c
  · exact u
  · exact v
  · exact v'
  · exact w

theorem L34c {A B : Block T I} {x : T → ℝ} {r s d : I → ℝ}
    (hf : factor A B x r s d) : nullity B = nullity A := by
  let P : (I × Fin 2 → ℝ) →ₗ[ℝ] (I × Fin 2 → ℝ) :=
    { toFun := fun v u => ![r u.1 * v (u.1,0) + s u.1 * v (u.1,1), d u.1 * v (u.1,1)] u.2
      map_add' := by
        intro v w
        funext ⟨i,b⟩
        fin_cases b <;> simp <;> ring
      map_smul' := by
        intro a v
        funext ⟨i,b⟩
        fin_cases b <;> simp <;> ring }
  have hi : Function.Injective P := by
    intro u v he
    funext ⟨i,b⟩
    have hd := (hf i).2.1
    have hr := (hf i).1
    have h1 : d i * u (i,1) = d i * v (i,1) := congrFun he (i,1)
    have h := mul_left_cancel₀ hd.ne' h1
    have h0 : r i * u (i,0) + s i * u (i,1) = r i * v (i,0) + s i * v (i,1) :=
      congrFun he (i,0)
    rw [h] at h0
    fin_cases b
    · exact mul_left_cancel₀ hr.ne' (add_right_cancel h0)
    · exact h
  let e := LinearEquiv.ofBijective P (LinearMap.injective_iff_surjective.mp hi |>
    fun hs => ⟨hi,hs⟩)
  have he : (LinearMap.ker B.mulVecLin).comap e.toLinearMap = LinearMap.ker A.mulVecLin := by
    ext v
    have h (t : T) : B.mulVecLin (P v) t = zrow x t * A.mulVecLin v t := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨_,_,_,_,_,h0,h1⟩ := hf i
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_add (zrow x t), ← mul_assoc (zrow x t), ← mul_assoc (zrow x t), h0, h1]
      ring
    change B.mulVecLin (P v) = 0 ↔ A.mulVecLin v = 0
    constructor
    · intro hh
      ext t
      have hh' := h t
      rw [hh, Pi.zero_apply] at hh'
      exact (mul_eq_zero.mp hh'.symm).resolve_left (Real.sqrt_pos.mpr (Real.exp_pos _)).ne'
    · intro hh
      ext t
      rw [h, hh, Pi.zero_apply, mul_zero]
  unfold nullity
  rw [← he, Submodule.comap_equiv_eq_map_symm]
  exact (e.symm.submoduleMap _).finrank_eq

omit [Fintype I] in
theorem L34d {A B : Block T I} {x : T → ℝ} {r s d : I → ℝ}
    (hf : factor A B x r s d) (t : T) (i : I) :
    0 < 1 - energy B t i / 400 ∧
      vol A (decRow x t) i = vol A x i * (1 - energy B t i / 400) := by
  have hu := L34b hf
  have he (b : Fin 2) : B t (i,b) ^ 2 ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun u => B u (i,b) ^ 2)
      (fun u _ => sq_nonneg _) (Finset.mem_univ t)
    simpa only [sq, hu i b b, if_true] using h
  unfold energy
  rw [Fin.sum_univ_two]
  refine ⟨by linarith [he 0, he 1], ?_⟩
  have h (b c : Fin 2) : gram A (decRow x t) i b c = gram A x i b c -
      (zrow x t * A t (i,b)) * (zrow x t * A t (i,c)) / 400 := by
    let f := fun u => Real.exp (x u) * A u (i,b) * A u (i,c)
    have heq (u : T) : Real.exp (decRow x t u) * A u (i,b) * A u (i,c) =
        f u - if t = u then f u / 400 else 0 := by
      by_cases htu : t = u
      · simp only [decRow, htu, if_true, Real.exp_add, Real.exp_log (by norm_num :
          (0 : ℝ) < 399 / 400), f]
        ring
      · simp [decRow, htu, f]
    unfold gram
    simp only [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    change (∑ u, f u) - f t / 400 = (∑ u, f u) - _
    congr 1
    unfold f
    have hz : zrow x t ^ 2 = Real.exp (x t) := Real.sq_sqrt (Real.exp_pos _).le
    rw [← hz]
    ring
  have hsym : gram A x i 1 0 = gram A x i 0 1 := by
    apply Finset.sum_congr rfl
    intros
    ring
  obtain ⟨_,_,h00,h01,h11,e0,e1⟩ := hf i
  unfold vol
  rw [h, h, h, h, hsym, h00, h01, h11, e0, e1]
  ring

theorem L34 {A : Block T I} {w : T → ℝ} (hs : sparse A w)
    (x : T → ℝ) (hv : ∀ i, 0 < vol A x i) :
    ∃ B : Block T I, sparse B w ∧ nullity B = nullity A ∧ unitBlocks B ∧
      ∀ t i, 0 < 1 - energy B t i / 400 ∧
        vol A (decRow x t) i = vol A x i * (1 - energy B t i / 400) := by
  choose r s d h using fun i => L34a x i (hv i)
  let b := fun t i => zrow x t * A t (i,0) / r i
  let B : Block T I := Matrix.of fun t u =>
    ![b t u.1, (zrow x t * A t (u.1,1) - b t u.1 * s u.1) / d u.1] u.2
  have hf : factor A B x r s d := by
    intro i
    obtain ⟨hr,hd,h00,h01,h11⟩ := h i
    refine ⟨hr, hd, h00, h01, h11, fun t => ?_, fun t => ?_⟩
    · exact (div_mul_cancel₀ _ hr.ne').symm
    · change _ = b t i * s i + (zrow x t * A t (i,1) - b t i * s i) / d i * d i
      rw [div_mul_cancel₀ _ hd.ne']
      ring
  refine ⟨B, ?_, L34c hf, L34b hf, L34d hf⟩
  obtain ⟨p,hz,hc,hw⟩ := hs
  refine ⟨p, ?_, hc, hw⟩
  intro t i hi k
  fin_cases k <;> simp [B,b,hz t i hi]

theorem L35 {A : Block T I} {w : T → ℝ} {q : I → T → T → ℝ}
    (hw : ∀ t, 0 < w t) (hn : 100 ≤ n) (hb : BddBelow (Set.range (pot A q))) :
    ∃ x, ∀ t, pot A q x ≤ pot A q (decRow x t) + w t / (1600 * n) := by
  by_cases he : Nonempty T
  · have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    have hpos : 0 < w t / (1600 * n) := div_pos (hw t) (by positivity)
    obtain ⟨y, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty (pot A q)) (lt_add_of_pos_right (sInf (Set.range (pot A q))) hpos)
    refine ⟨x, fun u => hx.le.trans (add_le_add ?_ ?_)⟩
    · exact csInf_le hb (Set.mem_range_self _)
    · exact div_le_div_of_nonneg_right (ht u (Finset.mem_univ _)) (by positivity)
  · exact ⟨0, fun t => (he ⟨t⟩).elim⟩

theorem L36 {A B : Block T I} {q : I → T → T → ℝ} {x : T → ℝ}
    (hv : ∀ i, 0 < vol A x i)
    (hd : ∀ t i, 0 < 1 - energy B t i / 400 ∧
      vol A (decRow x t) i = vol A x i * (1 - energy B t i / 400))
    (t : T) (ht : 0 ≤ target q t) :
    pot A q (decRow x t) - pot A q x ≤ target q t / 399 - loadRow B t / 400 := by
  have h1 : (∑ i, Real.log (vol A (decRow x t) i)) ≤
      (∑ i, Real.log (vol A x i)) - loadRow B t / 400 := by
    unfold loadRow
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hd t i).2, Real.log_mul (hv i).ne' (hd t i).1.ne']
    linarith [Real.log_le_sub_one_of_pos (hd t i).1]
  have h2 : (∑ u, target q u * decRow x t u) =
      (∑ u, target q u * x u) + target q t * Real.log (399 / 400) := by
    simp [decRow, mul_add, Finset.sum_add_distrib, mul_ite]
  have h3 := Real.log_le_sub_one_of_pos (show 0 < ((399 : ℝ) / 400)⁻¹ by norm_num)
  rw [Real.log_inv] at h3
  unfold pot
  rw [h2]
  linarith [mul_le_mul_of_nonneg_left h3 ht]

theorem L37 {A : Block T I} {w : T → ℝ} {q : I → T → T → ℝ}
    (hn : 100 ≤ n) (hw : ∀ t, 0 < w t) (hs : sparse A w) (hq : plan A q)
    (ht : ∀ t, target q t ≤ 72 / (n : ℝ) * w t) :
    ∃ B : Block T I, sparse B w ∧ nullity B = nullity A ∧ unitBlocks B ∧
      ∀ t, loadRow B t ≤ 145 / (2 * (n : ℝ)) * w t := by
  have hv := L32 hq
  obtain ⟨x, hx⟩ := L35 hw hn (L33 hq hv)
  have hv' := fun i => (hv x i).1
  obtain ⟨B, hB, he, hu, hd⟩ := L34 hs x hv'
  refine ⟨B, hB, he, hu, fun t => ?_⟩
  have h := L36 hv' hd t ((L31 hq).1 t)
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := hx t
  have h2 := ht t
  field_simp at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h hp.le, hw t]

def crossSq (B : Block T I) (i j : I) :=
  ∑ b, ∑ c, (∑ t, B t (i, b) * B t (j, c)) ^ 2

def offSq (B : Block T I) :=
  ∑ i, ∑ j with i ≠ j, crossSq B i j

theorem L38 {B : Block T I} (hu : unitBlocks B) :
    (nullity B : ℝ) ≤ offSq B := by
  let U := I × Fin 2
  let E := EuclideanSpace ℝ U
  let e : E ≃ₗ[ℝ] (U → ℝ) := WithLp.linearEquiv 2 ℝ (U → ℝ)
  let K := (LinearMap.ker B.mulVecLin).comap e.toLinearMap
  have hd : nullity B = Module.finrank ℝ K := by
    unfold K nullity
    rw [Submodule.comap_equiv_eq_map_symm]
    exact (e.symm.submoduleMap _).finrank_eq
  let b := stdOrthonormalBasis ℝ K
  let v := fun k => (b k).val
  have ho : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  let H : Matrix U U ℝ := 1 - B.transpose * B
  have hm (k : Fin (Module.finrank ℝ K)) : H.mulVec (v k).ofLp = (v k).ofLp := by
    have h : B.mulVec (v k).ofLp = 0 := (b k).property
    unfold H
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_zero, sub_zero]
  have dot (x y : E) : inner ℝ x y = ∑ j, x j * y j := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hn (k : Fin (Module.finrank ℝ K)) : (∑ j, (v k j)^2) = 1 := by
    simp only [sq, ← dot, real_inner_self_eq_norm_sq, ho.norm_eq_one, one_mul]
  have hrow (j : U) : (∑ k, (v k j)^2) ≤ ∑ u, H j u ^ 2 := by
    let r : E := WithLp.toLp 2 (H j)
    have hr (k) : inner ℝ (v k) r = v k j := by
      rw [real_inner_comm, dot]
      exact congrFun (hm k) j
    have hh := ho.sum_inner_products_le (s := Finset.univ) r
    simp_rw [hr, Real.norm_eq_abs, sq_abs] at hh
    rw [← real_inner_self_eq_norm_sq, dot] at hh
    simpa only [sq] using hh
  have hoff : (∑ j, ∑ u, H j u ^ 2) = offSq B := by
    unfold offSq
    simp only [U, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [H, Matrix.one_apply, Matrix.mul_apply, hu i 0 0, hu i 1 0, hu i 0 1, hu i 1 1]
    · simp [H, Matrix.mul_apply, h, crossSq]
  rw [hd, ← hoff]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => hrow j)
  rw [Finset.sum_comm]
  simp only [hn]
  simp

theorem L39 {B : Block T I} {w : T → ℝ} (hw : ∀ t, 0 < w t)
    (hs : sparse B w) (i j : I) (h : i ≠ j) :
    crossSq B i j ≤ ∑ t, energy B t i * energy B t j / w t := by
  obtain ⟨p, hz, _, hc⟩ := hs
  let s := Finset.univ.filter fun t => p t i ∧ p t j
  have H (b c : Fin 2) : (∑ t, B t (i,b) * B t (j,c)) ^ 2 ≤
      ∑ t, B t (i,b) ^ 2 * B t (j,c) ^ 2 / w t := by
    let f := fun t => Real.sqrt (w t)
    let g := fun t => B t (i,b) * B t (j,c) / f t
    have hf (t : T) : f t ^ 2 = w t := Real.sq_sqrt (hw t).le
    have hfg (t : T) : f t * g t = B t (i,b) * B t (j,c) := by
      unfold g
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw t)).ne'
    have hu : ∑ t ∈ s, f t ^ 2 ≤ 1 := by simp_rw [hf]; exact hc i j h
    have hsum : ∑ t ∈ s, f t * g t = ∑ t, B t (i,b) * B t (j,c) := by
      simp_rw [hfg]
      apply Finset.sum_filter_of_ne
      intro t _ h1
      exact ⟨of_not_not fun hi => h1 (by simp [hz t i hi]),
        of_not_not fun hj => h1 (by simp [hz t j hj])⟩
    have hg (t : T) : g t ^ 2 = B t (i,b) ^ 2 * B t (j,c) ^ 2 / w t := by
      unfold g
      rw [div_pow, mul_pow, hf]
    rw [← hsum]
    calc
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq s f g
      _ ≤ ∑ t ∈ s, g t ^ 2 := mul_le_of_le_one_left (by positivity) hu
      _ ≤ ∑ t, g t ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)
      _ = _ := by simp only [hg]
  unfold crossSq
  calc
    _ ≤ ∑ b, ∑ c, ∑ t, B t (i,b) ^ 2 * B t (j,c) ^ 2 / w t :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => H b c
    _ = _ := by
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      unfold energy
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_div]

theorem L40 {B : Block T I} {w : T → ℝ} (hs : sparse B w) (t : T) :
    (∑ i, ∑ j with i ≠ j, energy B t i * energy B t j) ≤ 2 / 3 * loadRow B t ^ 2 := by
  obtain ⟨h, hz, hc, _⟩ := hs
  let f := energy B t
  have hf (i : I) (h0 : ¬h t i) : f i = 0 := by simp [f, energy, hz t i h0]
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (h t)) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at H
  rw [Finset.sum_filter_of_ne (by
    intro i _ hh; exact of_not_not fun hh' => hh (hf i hh')),
    Finset.sum_filter_of_ne (by
    intro i _ hh; exact of_not_not fun hh' => hh (by simp [hf i hh']))] at H
  have hc' : (((Finset.univ.filter (h t)).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hc t
  have hsum : (∑ i, ∑ j with i ≠ j, f i * f j) + (∑ i, f i ^ 2) = (∑ i, f i) ^ 2 := by
    rw [← Finset.sum_add_distrib, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => i ≠ j)
      (fun j => f i * f j)
    simpa [sq, Finset.mul_sum, Finset.sum_filter] using hi
  change (∑ i, ∑ j with i ≠ j, f i * f j) ≤ 2 / 3 * (∑ i, f i) ^ 2
  have hu : 0 ≤ ∑ i, f i ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc' hu]

theorem L41 {B : Block T I} {w : T → ℝ} (hw : ∀ t, 0 < w t)
    (hs : sparse B w) : offSq B ≤ 2 / 3 * ∑ t, loadRow B t ^ 2 / w t := by
  unfold offSq
  calc
    _ ≤ ∑ i, ∑ j with i ≠ j, ∑ t, energy B t i * energy B t j / w t :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        L39 hw hs i j (Finset.mem_filter.mp hj).2
    _ = ∑ t, (∑ i, ∑ j with i ≠ j, energy B t i * energy B t j) / w t := by
      simp_rw [Finset.sum_div]
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (L40 hs t) (hw t).le

theorem L42 {B : Block T I} (hu : unitBlocks B) :
    (∑ t, loadRow B t) = 2 * (Fintype.card I : ℝ) := by
  unfold loadRow energy
  rw [Finset.sum_comm]
  have h (i : I) : (∑ t, ∑ b, B t (i, b) ^ 2) = 2 := by
    rw [Finset.sum_comm]
    simp only [sq, hu i, if_true]
    simp
  simp only [h]
  simp [mul_comm]

theorem L43 {B : Block T I} {w : T → ℝ} (hn : 100 ≤ n) (hg : Fintype.card I ≤ n)
    (hw : ∀ t, 0 < w t) (hs : sparse B w) (hu : unitBlocks B)
    (hl : ∀ t, loadRow B t ≤ 145 / (2 * (n : ℝ)) * w t) : nullity B ≤ 96 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg' : (Fintype.card I : ℝ) ≤ n := by exact_mod_cast hg
  have h : (nullity B : ℝ) ≤ 290 / 3 := calc
    _ ≤ _ := L38 hu
    _ ≤ _ := L41 hw hs
    _ ≤ 2 / 3 * ∑ t, 145 / (2 * (n : ℝ)) * loadRow B t := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun t _ => ?_
      have h0 : 0 ≤ loadRow B t := by unfold loadRow energy; positivity
      apply (div_le_iff₀ (hw t)).mpr
      rw [sq, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hl t) h0
    _ = 2 / 3 * (145 / (2 * (n : ℝ)) * (2 * Fintype.card I)) := by
      rw [← Finset.mul_sum, L42 hu]
    _ ≤ _ := by field_simp; linarith
  by_contra! h'
  have hh : (97 : ℝ) ≤ nullity B := by exact_mod_cast (show 97 ≤ nullity B by omega)
  linarith

theorem L43a {A : Block T I} {w : T → ℝ} {q : I → T → T → ℝ}
    (hn : 100 ≤ n) (hg : Fintype.card I ≤ n) (hw : ∀ t, 0 < w t)
    (hs : sparse A w) (hq : plan A q) (ht : ∀ t, target q t ≤ 72 / (n : ℝ) * w t) :
    nullity A ≤ 96 := by
  obtain ⟨B, hb, he, hu, hl⟩ := L37 hn hw hs hq ht
  rw [← he]
  exact L43 hn hg hw hb hu hl

theorem L44 {a : Data n} (ha : Function.Injective a) (hn : 100 ≤ n)
    (hp : ∀ p, 10 * mult a p ≤ 7 * n) : nullity (small a) ≤ 96 := by
  have hd : enough a := L28 ha hn hp
  have hw := L24 ha
  have hg : Fintype.card (G a) ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  exact L43a hn hg hw (L25 ha) (L29 ha hn hd (L26 ha)) (L30 ha hn hd)

theorem L45 (a : Data n) (hg : n ≤ (good a).card + 40) (hb : nullity (small a) ≤ 96) :
    nullity (jac a) ≤ 176 := by
  have h : (small a).rank ≤ (jac a).rank := Matrix.rank_submatrix_le _ _ _
  have h1 := LinearMap.finrank_range_add_finrank_ker (jac a).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (small a).mulVecLin
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h2
  unfold Matrix.rank at h
  unfold nullity at *
  omega

theorem not_main : ¬ (type_of% @main) := by
  intro h
  obtain ⟨c, hc⟩ := L1
  have hi : ∀ L ∈ Set.range (seeds c), IsLine L := by
    rintro _ ⟨i, rfl⟩
    exact L2 _ _
  obtain ⟨S, hf, hs, hl, ht⟩ := h _ (Set.finite_range (seeds c)) hi
  obtain ⟨n, s, a, ha, hr⟩ := L4 hf hl
  obtain ⟨e, hd, he⟩ := L5 hr hc hs L3
  have hn : 100 ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hfree := L7 (L6 hc) hd he
  have lower := L12 ha e hfree
  have hcst := L17 ha fun i v hv => L15 ha hr i v hv (L14 ha hr ht i v hv)
  have hg := L19 hn hcst
  have hp := L21 ha hg (L13 ha e hfree)
  have upper := L45 a hg (L44 ha hn hp)
  omega

end

end OMA.S_mo_155196
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155196.main) := OMA.S_mo_155196.not_main
