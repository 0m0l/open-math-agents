import OMAStatements.S_wpc_sha_finite
import Mathlib

/-!
# Bounded splitting degrees for Tate–Shafarevich classes

Every finite family of locally trivial classes splits over one finite Galois extension.
Conversely, suppose that each class splits over some extension of degree at most B.
Summing the cocycle over cosets shows that the degree kills the class. Hence B factorial
kills all classes, and finite prime torsion gives finiteness. The degree bound is uniform
over the classes of one curve and may vary with the curve.

Credit: @sknowledge1
-/

namespace OMA.R_wpc_sha_finite_R2
open Classical OMA.S_wpc_sha_finite

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-sha-finite.R1.lean (via LTS Wiki)
-- The cocycle presentation and coset averaging argument are due to @samuelkahessay.
variable {E : WeierstrassCurve ℚ} {K : Type} [Field K] [CharZero K]

lemma act_one (P : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E (1 : Field.absoluteGaloisGroup K) P = P := by cases P <;> rfl

lemma act_mul (g h : Field.absoluteGaloisGroup K) (P : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E (g * h) P = galoisAction E g (galoisAction E h P) := by cases P <;> rfl

lemma act_add (g : Field.absoluteGaloisGroup K) (P Q : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E g (P + Q) = galoisAction E g P + galoisAction E g Q := map_add _ _ _

lemma act_sub (g : Field.absoluteGaloisGroup K) (P Q : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E g (P - Q) = galoisAction E g P - galoisAction E g Q := map_sub _ _ _

lemma act_nsmul (g : Field.absoluteGaloisGroup K) (n : ℕ) (P : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E g (n • P) = n • galoisAction E g P := map_nsmul _ _ _

lemma closure_algebraic (a : Algebra ℚ (AlgebraicClosure ℚ)) :
    @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ a := by
  convert! AlgebraicClosure.isAlgebraic ℚ using 1
  apply Subsingleton.elim

lemma closure_compact [a : Algebra ℚ (AlgebraicClosure ℚ)] :
    CompactSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, closure_algebraic a⟩
  infer_instance

lemma embeddings_conjugate (e f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ s : Field.absoluteGaloisGroup ℚ, ∀ x, e (fieldAut s x) = f x := by
  let : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, closure_algebraic _⟩
  let s := f.restrictNormal' (AlgebraicClosure ℚ)
  exact ⟨{ s.toRingEquiv with commutes' := fun q => map_ratCast s.toRingEquiv q },
    fun x => f.restrictNormal_commutes (AlgebraicClosure ℚ) x⟩

lemma compatible_points (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (g : Field.absoluteGaloisGroup K) (h : Field.absoluteGaloisGroup ℚ)
    (compat : ∀ x, e (fieldAut h x) = fieldAut g (e x))
    (P : CurvePoints E (AlgebraicClosure ℚ)) :
    pointMap E e (galoisAction E h P) = galoisAction E g (pointMap E e P) := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
    exact ⟨compat x, compat y⟩

lemma fixed_embedding {c : Cochain E}
    (hc : ∀ g h, c (g * h) = c g + galoisAction E g (c h))
    (hl : IsLocalCoboundary E c K) (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ P : CurvePoints E (AlgebraicClosure K),
      ∀ g h, (∀ x, e (fieldAut h x) = fieldAut g (e x)) →
        pointMap E e (c h) = galoisAction E g P - P := by
  obtain ⟨f, Q, hQ⟩ := hl
  obtain ⟨s, hs⟩ := embeddings_conjugate e f
  refine ⟨Q - pointMap E e (c s), fun g h he => ?_⟩
  let t := s⁻¹ * h * s
  have ht : h * s = s * t := by simp [t, mul_assoc]
  have hst (x) : fieldAut s (fieldAut t x) = fieldAut h (fieldAut s x) :=
    congrArg (fun u => fieldAut u x) ht.symm
  have hf (x) : f (fieldAut t x) = fieldAut g (f x) := by rw [← hs, hst, he, hs]
  have hpoints (P : CurvePoints E (AlgebraicClosure ℚ)) :
      pointMap E e (galoisAction E s P) = pointMap E f P := by
    cases P with
    | zero => rfl
    | some x y hxy =>
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      exact ⟨hs x, hs y⟩
  have heq := congrArg (pointMap E e) ((hc h s).symm.trans ((congrArg c ht).trans (hc s t)))
  rw [map_add, map_add, compatible_points e g h he, hpoints, hQ g t hf] at heq
  rw [act_sub]
  abel_nf at heq ⊢
  grind

lemma cocycle_kernel {c : Cochain E}
    (hc : ∀ g h, c (g * h) = c g + galoisAction E g (c h)) :
    ∃ U : Subgroup (Field.absoluteGaloisGroup ℚ), (U : Set _) = {g | c g = 0} := by
  have h1 : c 1 = 0 := by simpa [act_one] using hc 1 1
  refine ⟨{ carrier := {g | c g = 0}, one_mem' := h1, mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
  · intro g h hg hh
    change c (g * h) = 0
    rw [hc, show c g = 0 from hg, show c h = 0 from hh]
    rfl
  · intro g hg
    have h := hc g⁻¹ g
    simpa [show c g = 0 from hg, h1, galoisAction] using h.symm

/-- The index of any subgroup on which the representative vanishes kills its class. -/
theorem kill_index (c : LocalCocycles E) (U : Subgroup (Field.absoluteGaloisGroup ℚ))
    [Finite (Field.absoluteGaloisGroup ℚ ⧸ U)] (zero : ∀ u ∈ U, c.val u = 0) :
    ∃ P : CurvePoints E (AlgebraicClosure ℚ), ∀ g,
      Nat.card (Field.absoluteGaloisGroup ℚ ⧸ U) • c.val g = galoisAction E g P - P := by
  classical
  have hc := c.property.2.1
  let T := Field.absoluteGaloisGroup ℚ ⧸ U
  let : Fintype T := Fintype.ofFinite _
  let v : T → CurvePoints E (AlgebraicClosure ℚ) := fun q => c.val q.out
  have hv (g : Field.absoluteGaloisGroup ℚ) : v (QuotientGroup.mk g) = c.val g := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (s := U) g
    have hz := zero u u.property
    simp [v, hu, hc, hz, galoisAction]
  let S := ∑ q : T, v q
  refine ⟨-S, fun g => ?_⟩
  rw [Nat.card_eq_fintype_card]
  have shift (q : T) : v (g • q) = c.val g + galoisAction E g (v q) := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change v (QuotientGroup.mk (g * r)) = _
    rw [hv, hv, hc]
  have perm := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm T) v
  change (∑ q : T, v (g • q)) = S at perm
  simp only [shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at perm
  change _ = (pointMap E _) (-S) - (-S)
  rw [map_neg]
  simp only [S, map_sum]
  change _ = -(∑ q : T, galoisAction E g (v q)) - -S
  rw [← perm]
  abel

lemma local_add {a b : Cochain E}
    (ha : ∀ g h, a (g * h) = a g + galoisAction E g (a h))
    (hb : ∀ g h, b (g * h) = b g + galoisAction E g (b h))
    (h₁ : IsLocalCoboundary E a K) (h₂ : IsLocalCoboundary E b K) :
    IsLocalCoboundary E (a + b) K := by
  have := closure_algebraic (inferInstance : Algebra ℚ (AlgebraicClosure ℚ))
  let e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨P, hP⟩ := fixed_embedding ha h₁ e
  obtain ⟨Q, hQ⟩ := fixed_embedding hb h₂ e
  refine ⟨e, P + Q, fun g h hh => ?_⟩
  simp only [Pi.add_apply, map_add, hP g h hh, hQ g h hh, act_add]
  abel

lemma local_neg {a : Cochain E} (ha : IsLocalCoboundary E a K) :
    IsLocalCoboundary E (-a) K := by
  obtain ⟨e, P, hP⟩ := ha
  refine ⟨e, -P, fun g h hh => ?_⟩
  simp [hP g h hh, galoisAction]
  abel

lemma local_zero : IsLocalCoboundary E 0 K := by
  have := closure_algebraic (inferInstance : Algebra ℚ (AlgebraicClosure ℚ))
  exact ⟨IsAlgClosed.lift, 0, by simp [galoisAction]⟩

lemma cocycle_subgroup (E : WeierstrassCurve ℚ) :
    ∃ L : AddSubgroup (Cochain E), (L : Set _) = Set.range (fun d : LocalCocycles E => d.val) := by
  classical
  refine ⟨{ carrier := Set.range (fun d : LocalCocycles E => d.val),
            zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hc (g h) : (a.val + b.val) (g * h) =
        (a.val + b.val) g + galoisAction E g ((a.val + b.val) h) := by
      simp only [Pi.add_apply, a.property.2.1, b.property.2.1, act_add]
      abel
    obtain ⟨U, hU⟩ := cocycle_kernel hc
    have ho : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) := by
      obtain ⟨V, hV⟩ := cocycle_kernel a.property.2.1
      obtain ⟨W, hW⟩ := cocycle_kernel b.property.2.1
      apply U.isOpen_of_mem_nhds (g := 1)
      apply Filter.mem_of_superset (Filter.inter_mem
        ((hV ▸ a.property.1 : IsOpen (V : Set (Field.absoluteGaloisGroup ℚ))).mem_nhds V.one_mem)
        ((hW ▸ b.property.1 : IsOpen (W : Set (Field.absoluteGaloisGroup ℚ))).mem_nhds W.one_mem))
      rw [hV, hW, hU]
      rintro g ⟨h₁, h₂⟩
      exact (congrArg₂ (· + ·) h₁ h₂).trans (zero_add 0)
    refine ⟨⟨a.val + b.val, hU ▸ ho, hc, ?_, ?_⟩, rfl⟩
    · exact local_add a.property.2.1 b.property.2.1 a.property.2.2.1 b.property.2.2.1
    · intro p hp
      exact local_add a.property.2.1 b.property.2.1 (a.property.2.2.2 p hp) (b.property.2.2.2 p hp)
  · refine ⟨⟨0, ?_, ?_, local_zero, fun p _ => local_zero⟩, rfl⟩ <;> simp [galoisAction]
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨-a.val, ?_, ?_, local_neg a.property.2.2.1,
      fun p hp => local_neg (a.property.2.2.2 p hp)⟩, rfl⟩
    · simpa only [Pi.neg_apply, neg_eq_zero] using a.property.1
    · intro g h
      simp [a.property.2.1, galoisAction, add_comm]

/-- Present the raw quotient by an additive group quotient, retaining the exact
criterion that a multiple of a representative vanishes. -/
lemma presentation (E : WeierstrassCurve ℚ) :
    ∃ (A : Type) (_ : AddCommGroup A) (e : TateShafarevichClasses E ≃ A),
      ∀ (n : ℕ) (c : LocalCocycles E), n • e (Quot.mk _ c) = 0 ↔
        ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, n • c.val g = galoisAction E g P - P := by
  classical
  obtain ⟨L, hL⟩ := cocycle_subgroup E
  let δ : CurvePoints E (AlgebraicClosure ℚ) →+ Cochain E :=
    { toFun := fun P g => galoisAction E g P - P
      map_zero' := by ext g; simp [galoisAction]
      map_add' := by intro x y; funext g; simp only [act_add, Pi.add_apply]; abel }
  let D := δ.range.comap L.subtype
  let A := L ⧸ D
  let rep (c : LocalCocycles E) : L := ⟨c.val, by change c.val ∈ (L : Set (Cochain E)); rw [hL]; exact ⟨c, rfl⟩⟩
  let mk := QuotientAddGroup.mk' D
  have rel (c d : LocalCocycles E) :
      mk (rep c) = mk (rep d) ↔ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, d.val g = c.val g + (galoisAction E g P - P) := by
    rw [eq_comm]
    change (QuotientAddGroup.mk (rep d) : A) = QuotientAddGroup.mk (rep c) ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change (∃ P, δ P = d.val - c.val) ↔ _
    constructor
    · rintro ⟨P, hP⟩
      exact ⟨P, fun g => by have h := congrFun hP g; change galoisAction E g P - P = d.val g - c.val g at h; rw [h]; abel⟩
    · rintro ⟨P, hP⟩
      refine ⟨P, funext fun g => ?_⟩
      change galoisAction E g P - P = d.val g - c.val g
      rw [hP]; abel
  let q : TateShafarevichClasses E → A :=
    Quot.lift (fun c => mk (rep c)) fun c d h => (rel c d).2 h
  have inj : Function.Injective q := by
    intro x y
    induction x using Quot.ind with | _ c => induction y using Quot.ind with
      | _ d => exact fun h => Quot.sound ((rel c d).1 h)
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective D x
    obtain ⟨c, hc⟩ : r.val ∈ Set.range (fun c : LocalCocycles E => c.val) := hL ▸ r.property
    exact ⟨Quot.mk _ c, congrArg mk (Subtype.ext hc)⟩
  refine ⟨A, inferInstance, Equiv.ofBijective q ⟨inj, sur⟩, fun n c => ?_⟩
  change n • mk (rep c) = 0 ↔ _
  rw [← map_nsmul]
  change (QuotientAddGroup.mk (n • rep c) : A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ P, δ P = n • c.val) ↔ _
  exact ⟨fun ⟨P, hP⟩ => ⟨P, fun g => (congrFun hP g).symm⟩,
    fun ⟨P, hP⟩ => ⟨P, funext fun g => (hP g).symm⟩⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.lean (via LTS Wiki)
-- Finite torsion layers by @ancientastronauttheorist.
theorem lay_fiber_finite {A : Type*} [AddCommGroup A] {p : ℕ}
    (hK : {a : A | p • a = 0}.Finite) (z : A) : {w : A | p • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, p • w₀ = z
  · obtain ⟨w₀, h₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, show w₀ + (w - w₀) = w by abel⟩
    change p • (w - w₀) = 0
    rw [nsmul_sub, show p • w = z from hw, h₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

-- LAY. Finite p-torsion for all primes p gives finite n-torsion for all n > 0.
theorem finite_torsion_of_prime {A : Type*} [AddCommGroup A]
    (hfin : ∀ p : ℕ, p.Prime → Finite {x : A // p • x = 0}) (n : ℕ) (hn : 0 < n) :
    Finite {x : A // n • x = 0} := by
  suffices hs : {x : A | n • x = 0}.Finite from Set.finite_coe_iff.mpr hs
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hm; omega
    have hmn : m < n := by
      rw [hm]
      exact lt_mul_left hm0 hp.one_lt
    have hK : {a : A | Nat.minFac n • a = 0}.Finite := Set.finite_coe_iff.mp (hfin _ hp)
    refine ((ih m hmn hm0).preimage' (f := fun a : A ↦ Nat.minFac n • a)
      fun b _ ↦ lay_fiber_finite hK b).subset fun a ha ↦ ?_
    change m • Nat.minFac n • a = 0
    rw [smul_smul, mul_comm, ← hm]
    exact ha
  · obtain rfl : n = 1 := by omega
    exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha

theorem finite_of_exponent {A : Type*} [AddCommGroup A]
    (hfin : ∀ p : ℕ, p.Prime → Finite {x : A // p • x = 0}) {M : ℕ} (hM : 0 < M)
    (h : ∀ x : A, M • x = 0) : Finite A := by
  have := finite_torsion_of_prime hfin M hM
  exact Finite.of_injective (fun x : A ↦ (⟨x, h x⟩ : {x : A // M • x = 0}))
    fun a b hab ↦ congrArg Subtype.val hab


/-- A finite family of continuous cocycles vanishes simultaneously on one open normal subgroup. -/
theorem common_for_family {I : Type} [Finite I] (c : I → LocalCocycles E) :
    ∃ U : OpenNormalSubgroup (Field.absoluteGaloisGroup ℚ), ∀ i, ∀ g ∈ U, (c i).val g = 0 := by
  classical
  letI : CompactSpace (Field.absoluteGaloisGroup ℚ) := by
    unfold Field.absoluteGaloisGroup; exact closure_compact
  choose K hK using fun i => cocycle_kernel (c i).property.2.1
  have op (i : I) : IsOpen (↑(K i) : Set (Field.absoluteGaloisGroup ℚ)) := by
    rw [hK i]
    exact (c i).property.1
  let H : Subgroup (Field.absoluteGaloisGroup ℚ) := ⨅ i, K i
  have hOpen : IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) := by
    change IsOpen (↑(⨅ i, K i) : Set (Field.absoluteGaloisGroup ℚ))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite op
  obtain ⟨U,sub⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (W := (H : Set (Field.absoluteGaloisGroup ℚ)))
    ⟨H.isClosed_of_isOpen hOpen,hOpen⟩ H.one_mem
  refine ⟨U,fun i g hg => ?_⟩
  have hi : g ∈ (K i : Set (Field.absoluteGaloisGroup ℚ)) := (iInf_le K i : H ≤ K i) (sub hg)
  rwa [hK i] at hi

/-- In particular, finiteness of the classes supplies the common subgroup in the reduction. -/
theorem common_of_finite (E : WeierstrassCurve ℚ) [Finite (TateShafarevichClasses E)] :
    ∃ U : OpenNormalSubgroup (Field.absoluteGaloisGroup ℚ), ∀ q : TateShafarevichClasses E,
      ∃ c : LocalCocycles E, Quot.mk _ c = q ∧ ∀ g ∈ U, c.val g = 0 := by
  classical
  choose c hc using fun q : TateShafarevichClasses E => Quot.exists_rep q
  obtain ⟨U,hU⟩ := common_for_family c
  exact ⟨U,fun q => ⟨c q,hc q,hU q⟩⟩

/-- Finiteness of classes killed by one prime, the finite Selmer descent input. -/
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → ∀ p : ℕ, p.Prime →
    {q : TateShafarevichClasses E | ∃ (c : LocalCocycles E), Quot.mk _ c = q ∧
      ∃ P : CurvePoints E (AlgebraicClosure ℚ), ∀ g,
        p • c.val g = galoisAction E g P - P}.Finite

/-- The field is allowed to depend on the class. Only its degree must have a uniform bound. -/
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ B : ℕ, ∀ q : TateShafarevichClasses E, ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ B ∧ ∃ c : LocalCocycles E,
        Quot.mk _ c = q ∧ ∀ g ∈ L.fixingSubgroup, c.val g = 0

/-- A finite group of classes admits a single finite Galois splitting field. -/
theorem splitting_field_of_finite (E : WeierstrassCurve ℚ) [Finite (TateShafarevichClasses E)] :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      ∀ q : TateShafarevichClasses E, ∃ c : LocalCocycles E,
        Quot.mk _ c = q ∧ ∀ g ∈ L.fixingSubgroup, c.val g = 0 := by
  obtain ⟨U,rep⟩ := common_of_finite E
  let C : ClosedSubgroup (Field.absoluteGaloisGroup ℚ) := ⟨U.toSubgroup,U.isClosed⟩
  let L := IntermediateField.fixedField C.toSubgroup
  have eq : L.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField C
  have finiteGal := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [eq]; exact ⟨U.isOpen,U.isNormal'⟩)
  refine ⟨L,finiteGal.1,finiteGal.2,?_⟩
  intro q
  obtain ⟨c,hc,h⟩ := rep q
  refine ⟨c,hc,fun g hg => h g ?_⟩
  change g ∈ U.toSubgroup
  rw [← eq]
  exact hg

theorem main : H1 → H2 → type_of% @OMA.S_wpc_sha_finite.main := by
  classical
  intro layers splitting E ell
  obtain ⟨B,allrep⟩ := splitting E ell
  obtain ⟨A,grp,e,test⟩ := presentation E
  letI := grp
  have prime (p : ℕ) (hp : p.Prime) : Finite {x : A // p • x = 0} := by
    have fin := (layers E ell p hp).image e
    apply Set.finite_coe_iff.mpr (fin.subset ?_)
    intro x hx
    obtain ⟨L,_,_,c,hc,_⟩ := allrep (e.symm x)
    have ex : e (Quot.mk _ c) = x := by simp [hc]
    exact ⟨Quot.mk _ c,⟨c,rfl,(test p c).mp (ex ▸ hx)⟩,ex⟩
  have annihilator (x : A) : B.factorial • x = 0 := by
    obtain ⟨L,fd,le,c,hc,split⟩ := allrep (e.symm x)
    letI := fd
    let N : Subgroup (Field.absoluteGaloisGroup ℚ) := L.fixingSubgroup
    have index_eq : Module.finrank ℚ L = N.index := by
      letI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,closure_algebraic _⟩
      exact L.finrank_eq_fixingSubgroup_index
    have index_pos : 0 < N.index := index_eq ▸ Module.finrank_pos (R := ℚ) (M := L)
    letI : Finite (Field.absoluteGaloisGroup ℚ ⧸ N) := N.index_ne_zero_iff_finite.mp index_pos.ne'
    have he := (test _ c).mpr (kill_index c N split)
    have killed : Module.finrank ℚ L • x = 0 := by
      rw [index_eq]
      simpa [hc,Subgroup.index] using he
    obtain ⟨m,hm⟩ := Nat.dvd_factorial (Module.finrank_pos (R := ℚ) (M := L)) le
    rw [hm,Nat.mul_comm,mul_smul,killed,smul_zero]
  letI := finite_of_exponent prime (Nat.factorial_pos B) annihilator
  exact Finite.of_injective e e.injective

end OMA.R_wpc_sha_finite_R2
