import OMAStatements.S_mo_151774

/-!
# Stable rank one and the average over a finite kernel

For a quotient map with finite kernel, the average of the kernel translations
is a central idempotent in the reduced group algebra. Its range on the regular
Hilbert space consists of the kernel-invariant vectors. An element is invertible
exactly when its two components are invertible relative to their respective
corner units. The corresponding density test can be restricted to finite
complex linear combinations of translations in the complementary corner.

H1 parametrizes the invariant corner by the quotient group algebra. H2 asks
for approximation only on the complementary corner and only for nontrivial
kernels. The converse test proves that this approximation is necessary as well.
See Osin's question, https://mathoverflow.net/questions/151774. Flores, Klisse,
Ó Cobhthaigh and Pagliero obtain stable rank one for important special classes
of finite-by-group extensions in https://arxiv.org/abs/2601.19758.
-/

-- Credit: @William7743

namespace StableRankGlue

private theorem mul_eq_zero_of_corners {A : Type*} [Ring A] {p q x y : A}
    (hqc : ∀ a : A, Commute q a) (hqp : q * p = 0)
    (hx : p * x = x) (hy : q * y = y) : x * y = 0 := by
  calc
    x * y = x * (q * y) := by rw [hy]
    _ = (q * x) * y := by rw [← mul_assoc, ← (hqc x).eq]
    _ = (q * (p * x)) * y := by rw [hx]
    _ = 0 := by simp [← mul_assoc, hqp]

private theorem isUnit_add_of_corners {A : Type*} [Ring A] {p x x' y y' : A}
    (hp : p * p = p) (hc : ∀ a : A, Commute p a)
    (hx : p * x = x) (hx' : p * x' = x') (hxx' : x * x' = p) (hx'x : x' * x = p)
    (hy : (1 - p) * y = y) (hy' : (1 - p) * y' = y')
    (hyy' : y * y' = 1 - p) (hy'y : y' * y = 1 - p) : IsUnit (x + y) := by
  have hqc (a : A) : Commute (1 - p) a := by
    show (1 - p) * a = a * (1 - p)
    rw [sub_mul, one_mul, mul_sub, mul_one, (hc a).eq]
  have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hadd : p + (1 - p) = 1 := by rw [add_comm, sub_add_cancel]
  refine ⟨⟨x + y, x' + y', ?_, ?_⟩, rfl⟩
  · rw [add_mul, mul_add, mul_add, hxx', hyy',
      mul_eq_zero_of_corners hqc hqp hx hy', mul_eq_zero_of_corners hc hpq hy hx',
      add_zero, zero_add, hadd]
  · rw [add_mul, mul_add, mul_add, hx'x, hy'y,
      mul_eq_zero_of_corners hqc hqp hx' hy, mul_eq_zero_of_corners hc hpq hy' hx,
      add_zero, zero_add, hadd]

/-- A continuous image of dense units in the `p` corner and approximants in the complementary
corner on a dense subset suffice for density of units in the whole ring. -/
theorem dense_of_blocks {A B : Type*} [NormedRing A] [NormedRing B]
    (s : Set A) (hs : Dense s) (p : A) (hp : p * p = p) (hc : ∀ a, Commute p a)
    (F : B → A) (hf : Continuous F) (h1 : F 1 = p)
    (hm : ∀ a b, F (a * b) = F a * F b) (hr : ∀ x, p * x = x → ∃ b, F b = x)
    (hd : Dense {b : B | IsUnit b})
    (hcomp : ∀ a ∈ s, ∀ ε : ℝ, 0 < ε → ∃ y z : A,
      (1 - p) * y = y ∧ (1 - p) * z = z ∧ y * z = 1 - p ∧ z * y = 1 - p ∧
      dist y ((1 - p) * a) < ε) :
    Dense {a : A | IsUnit a} := by
  have hsubset : s ⊆ closure {a : A | IsUnit a} := by
    intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    have haP : p * (p * a) = p * a := by rw [← mul_assoc, hp]
    obtain ⟨b, hb⟩ := hr (p * a) haP
    have hfAt : ContinuousAt F b := hf.continuousAt
    obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.mp hfAt (ε / 2) (half_pos hε)
    obtain ⟨b', hb'δ, hb'⟩ := Metric.dense_iff.mp hd b δ hδ
    change IsUnit b' at hb'
    obtain ⟨u, rfl⟩ := hb'
    have hFε := hF (Metric.mem_ball.mp hb'δ)
    have hsupport (w : B) : p * F w = F w := by rw [← h1, ← hm, one_mul]
    have huv : F (u : B) * F (↑u⁻¹ : B) = p := by rw [← hm, Units.mul_inv, h1]
    have hvu : F (↑u⁻¹ : B) * F (u : B) = p := by rw [← hm, Units.inv_mul, h1]
    obtain ⟨y, z, hy, hz, hyz, hzy, hyε⟩ := hcomp a ha (ε / 2) (half_pos hε)
    refine ⟨F (u : B) + y,
      isUnit_add_of_corners hp hc (hsupport _) (hsupport _) huv hvu hy hz hyz hzy, ?_⟩
    have hadd : p * a + (1 - p) * a = a := by rw [← add_mul, add_comm p, sub_add_cancel, one_mul]
    rw [hb, dist_eq_norm] at hFε
    rw [dist_eq_norm] at hyε
    rw [dist_comm, dist_eq_norm, ← hadd, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by simpa only [add_halves] using add_lt_add hFε hyε)
  exact fun a => closure_minimal hsubset isClosed_closure (hs a)


end StableRankGlue

namespace OMA.S_mo_151774

set_option maxHeartbeats 1200000 in
/-- A group isomorphism induces a continuous linear equivalence by pulling back coordinates. -/
theorem exists_hilbert_reindex {G Q : Type*} [Group G] [Group Q]
    [Fact (1 ≤ (2 : ENNReal))] (e : G ≃* Q) :
    ∃ L : Hilbert G ≃L[ℂ] Hilbert Q,
      (∀ (f : Hilbert G) (x : Q), L f x = f (e.symm x)) ∧
      (∀ (f : Hilbert Q) (x : G), L.symm f x = f (e x)) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let toQ (f : Hilbert G) : Hilbert Q :=
    ⟨fun x => f (e.symm x),
      (memℓp_gen_iff hp).2 (e.symm.toEquiv.summable_iff.2 ((lp.memℓp f).summable hp))⟩
  let toG (f : Hilbert Q) : Hilbert G :=
    ⟨fun x => f (e x),
      (memℓp_gen_iff hp).2 (e.toEquiv.summable_iff.2 ((lp.memℓp f).summable hp))⟩
  let i : Hilbert G ≃ₗᵢ[ℂ] Hilbert Q :=
    { toFun := toQ
      invFun := toG
      left_inv := fun f => lp.ext (funext fun x => congrArg f (e.symm_apply_apply x))
      right_inv := fun f => lp.ext (funext fun x => congrArg f (e.apply_symm_apply x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun f => by
        change ‖toQ f‖ = ‖f‖
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
        exact congrArg (fun s : ℝ => s ^ (1 / (2 : ENNReal).toReal))
          (e.symm.toEquiv.tsum_eq fun x => ‖f x‖ ^ (2 : ENNReal).toReal) }
  refine ⟨i.toContinuousLinearEquiv, ?_, ?_⟩
  · intro f x
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  · intro f x
    rw [LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv]
    rfl

/-- Conjugation by coordinate pullback carries the reduced group algebra onto its counterpart. -/
theorem reducedGroupAlgebra_map_of_reindex {G Q : Type*} [Group G] [Group Q]
    [Fact (1 ≤ (2 : ENNReal))] (e : G ≃* Q) (L : Hilbert G ≃L[ℂ] Hilbert Q)
    (hL : ∀ (f : Hilbert G) (x : Q), L f x = f (e.symm x))
    (hLinv : ∀ (f : Hilbert Q) (x : G), L.symm f x = f (e x)) :
    (reducedGroupAlgebra G).map L.conjContinuousAlgEquiv.toAlgHom =
      reducedGroupAlgebra Q := by
  let φ : (Hilbert G →L[ℂ] Hilbert G) →A[ℂ] (Hilbert Q →L[ℂ] Hilbert Q) :=
    ⟨L.conjContinuousAlgEquiv.toAlgHom, (L.arrowCongr L).continuous⟩
  let sG : Set (Hilbert G →L[ℂ] Hilbert G) :=
    {T | ∃ g : G, ∀ (f : Hilbert G) (x : G), T f x = f (g⁻¹ * x)}
  let sQ : Set (Hilbert Q →L[ℂ] Hilbert Q) :=
    {T | ∃ q : Q, ∀ (f : Hilbert Q) (x : Q), T f x = f (q⁻¹ * x)}
  have hgen : φ.toAlgHom '' sG = sQ := by
    ext T
    constructor
    · rintro ⟨S, ⟨g, hg⟩, rfl⟩
      refine ⟨e g, fun f x => ?_⟩
      change L.conjContinuousAlgEquiv S f x = f ((e g)⁻¹ * x)
      rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, hL, hg, hLinv,
        map_mul, map_inv, e.apply_symm_apply]
    · rintro ⟨q, hq⟩
      refine ⟨L.conjContinuousAlgEquiv.symm T, ⟨e.symm q, fun f x => ?_⟩,
        L.conjContinuousAlgEquiv.apply_symm_apply T⟩
      rw [ContinuousLinearEquiv.symm_conjContinuousAlgEquiv_apply_apply, hLinv, hq, hL,
        map_mul, map_inv, e.symm_apply_apply]
  change (Algebra.adjoin ℂ sG).topologicalClosure.map φ.toAlgHom =
    (Algebra.adjoin ℂ sQ).topologicalClosure
  have hclosed : IsClosedMap φ := (L.arrowCongr L).toHomeomorph.isClosedMap
  rw [← Subalgebra.topologicalClosure_map φ hclosed, AlgHom.map_adjoin, hgen]

/-- A group isomorphism transports density of units by conjugating the regular representations. -/
theorem stableRankOne_of_mulEquiv {G Q : Type*} [Group G] [Group Q] (e : G ≃* Q)
    (h : HasStableRankOne G) : HasStableRankOne Q := by
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨L, hL, hLinv⟩ := exists_hilbert_reindex e
  let φ := L.conjContinuousAlgEquiv.toAlgHom
  have hmap : (reducedGroupAlgebra G).map φ = reducedGroupAlgebra Q :=
    reducedGroupAlgebra_map_of_reindex e L hL hLinv
  have hf (x : ↥(reducedGroupAlgebra G)) :
      φ (x : Hilbert G →L[ℂ] Hilbert G) ∈ reducedGroupAlgebra Q := by
    rw [← hmap]
    exact ⟨x, x.prop, rfl⟩
  let F : ↥(reducedGroupAlgebra G) →ₐ[ℂ] ↥(reducedGroupAlgebra Q) :=
    (φ.comp (reducedGroupAlgebra G).val).codRestrict (reducedGroupAlgebra Q) hf
  have hφ : Continuous φ := (L.arrowCongr L).continuous
  have hcont : Continuous F :=
    (hφ.comp continuous_subtype_val).subtype_mk hf
  have hsurj : Function.Surjective F := by
    intro y
    have hy : (y : Hilbert Q →L[ℂ] Hilbert Q) ∈ (reducedGroupAlgebra G).map φ := by
      rw [hmap]
      exact y.prop
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  unfold HasStableRankOne at h ⊢
  exact (hsurj.denseRange.dense_image hcont h).mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.map F)

/-- Stable rank one of the reduced group algebra is invariant under group isomorphism. -/
theorem stableRankOne_congr {G Q : Type*} [Group G] [Group Q] (e : G ≃* Q) :
    HasStableRankOne G ↔ HasStableRankOne Q :=
  ⟨stableRankOne_of_mulEquiv e, stableRankOne_of_mulEquiv e.symm⟩

end OMA.S_mo_151774

namespace OMA.S_mo_151774

universe u v

/-- A surjection of countable groups with finite kernel has a model in `Type 0`. -/
theorem exists_small_model {G : Type u} {Q : Type v}
    [Group G] [Group Q] [Countable G] [Countable Q]
    (q : G →* Q) (hq : Function.Surjective q) (hfin : Finite ↥q.ker) :
    ∃ (G₀ Q₀ : Type) (_ : Group G₀) (_ : Group Q₀),
      Countable G₀ ∧ Countable Q₀ ∧
      ∃ (eG : G₀ ≃* G) (eQ : Q₀ ≃* Q) (q₀ : G₀ →* Q₀),
        Function.Surjective q₀ ∧ Finite ↥q₀.ker ∧ ∀ g, eQ (q₀ g) = q (eG g) := by
  let G₀ : Type := Shrink.{0} G
  let Q₀ : Type := Shrink.{0} Q
  let eG : G₀ ≃* G := Shrink.mulEquiv
  let eQ : Q₀ ≃* Q := Shrink.mulEquiv
  let q₀ : G₀ →* Q₀ := eQ.symm.toMonoidHom.comp (q.comp eG.toMonoidHom)
  refine ⟨G₀, Q₀, inferInstance, inferInstance, eG.injective.countable,
    eQ.injective.countable, eG, eQ, q₀, eQ.symm.surjective.comp (hq.comp eG.surjective), ?_, ?_⟩
  · let _ : Finite ↥q.ker := hfin
    let restrict (k : q₀.ker) : q.ker :=
      ⟨eG k, MonoidHom.mem_ker.mpr (by
        apply eQ.symm.injective
        rw [map_one]
        exact MonoidHom.mem_ker.mp k.property)⟩
    exact Finite.of_injective restrict fun a b h =>
      Subtype.ext (eG.injective (congrArg Subtype.val h))
  · intro g
    simp [q₀]

/-- An extension theorem in `Type 0` transfers along isomorphisms of the two groups. -/
theorem lift_from_small {G : Type u} {Q : Type v}
    [Group G] [Group Q] [Countable G] [Countable Q]
    (hs : ∀ (G₀ Q₀ : Type) [Group G₀] [Group Q₀] [Countable G₀] [Countable Q₀],
      ∀ q₀ : G₀ →* Q₀, Function.Surjective q₀ → Finite ↥q₀.ker →
        HasStableRankOne Q₀ → HasStableRankOne G₀)
    (hG : ∀ {G₀ : Type} [Group G₀], (G₀ ≃* G) → HasStableRankOne G₀ → HasStableRankOne G)
    (hQ : ∀ {Q₀ : Type} [Group Q₀], (Q₀ ≃* Q) → HasStableRankOne Q → HasStableRankOne Q₀)
    (q : G →* Q) (hq : Function.Surjective q) (hfin : Finite ↥q.ker)
    (hrank : HasStableRankOne Q) : HasStableRankOne G := by
  obtain ⟨G₀, Q₀, _, _, _, _, eG, eQ, q₀, hq₀, hfin₀, _⟩ := exists_small_model q hq hfin
  exact hG eG (hs G₀ Q₀ q₀ hq₀ hfin₀ (hQ eQ hrank))

end OMA.S_mo_151774

namespace OMA.R_mo_151774_R1

open OMA.S_mo_151774
open scoped ENNReal
universe u v

private theorem adjoin_span_of_mul_closed {A : Type*} [Semiring A] [Algebra ℂ A]
    (s : Set A) (h1 : 1 ∈ s) (hm : ∀ {a b}, a ∈ s → b ∈ s → a*b ∈ s) :
    (Algebra.adjoin ℂ s).toSubmodule = Submodule.span ℂ s := by
  let M : Submonoid A := { carrier := s, one_mem' := h1, mul_mem' := hm }
  have hle : Submonoid.closure s ≤ M := Submonoid.closure_le.mpr (fun _ h => h)
  have heq : (Submonoid.closure s : Set A) = s :=
    Set.Subset.antisymm hle Submonoid.subset_closure
  exact (Algebra.adjoin_eq_span ℂ s).trans (congrArg (Submodule.span ℂ) heq)

/-- Multiplying left translations stays within the same family, so the
algebraic group algebra is already the complex linear span of that family. -/
theorem translation_span (G : Type*) [Group G] :
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let s := {T : Hilbert G →L[ℂ] Hilbert G | ∃ g : G, ∀ f x, T f x = f (g⁻¹ * x)}
    (Algebra.adjoin ℂ s).toSubmodule = Submodule.span ℂ s := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  apply adjoin_span_of_mul_closed
  · refine ⟨1, ?_⟩
    intro f x
    change f x = _
    simp
  · rintro A B ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨g*h, ?_⟩
    intro f x
    change A (B f) x = _
    rw [hg, hh, mul_inv_rev, mul_assoc]

/-- Averaging over the kernel gives a central block parametrized by the quotient algebra. -/
def H1 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (G Q : Type) [Group G] [Group Q] [Countable G] [Countable Q]
    (q : G →* Q), Function.Surjective q → ∀ [Finite q.ker],
    letI := Fintype.ofFinite q.ker
    ∃ p : ↥(reducedGroupAlgebra G),
      (∀ (f : Hilbert G) (x : G), p.val f x =
        (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f ((k : G)⁻¹ * x)) ∧
      p * p = p ∧ (∀ a, Commute p a) ∧ (Subsingleton q.ker → p = 1) ∧
      ∃ F : ↥(reducedGroupAlgebra Q) → ↥(reducedGroupAlgebra G),
        Continuous F ∧ F 1 = p ∧ (∀ a b, F (a*b) = F a * F b) ∧
        ∀ x, p*x = x → ∃ b, F b = x

/-- Only the complementary block and elements of the algebraic group algebra need testing. -/
def H2 : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (G Q : Type) [Group G] [Group Q] [Countable G] [Countable Q]
    (q : G →* Q), Function.Surjective q → ∀ [Finite q.ker] [Nontrivial q.ker],
    HasStableRankOne Q →
    letI := Fintype.ofFinite q.ker
    ∀ p : ↥(reducedGroupAlgebra G),
      (∀ (f : Hilbert G) (x : G), p.val f x =
        (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f ((k : G)⁻¹ * x)) →
      ∀ a : ↥(reducedGroupAlgebra G), a.val ∈ Submodule.span ℂ
        {T : Hilbert G →L[ℂ] Hilbert G | ∃ g : G, ∀ f x, T f x = f (g⁻¹ * x)} →
        ∀ ε : ℝ, 0 < ε → ∃ y z : ↥(reducedGroupAlgebra G),
          (1-p)*y = y ∧ (1-p)*z = z ∧ y*z = 1-p ∧ z*y = 1-p ∧ dist y ((1-p)*a) < ε

theorem small_target : H1 → H2 → type_of% @OMA.S_mo_151774.main.{0,0} := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro h1 h2 G Q _ _ _ _ q hq hfin hQ
  letI : Finite q.ker := hfin
  let S := Algebra.adjoin ℂ {T : Hilbert G →L[ℂ] Hilbert G |
    ∃ g : G, ∀ (f : Hilbert G) (x : G), T f x = f (g⁻¹ * x)}
  have hs : Dense {a : ↥(reducedGroupAlgebra G) | a.val ∈ S} := by
    intro x
    rw [closure_subtype]
    refine closure_mono ?_ (x.property : x.val ∈ closure (S : Set _))
    intro y hy
    exact ⟨⟨y, S.le_topologicalClosure hy⟩, hy, rfl⟩
  obtain ⟨p,havg,hp,hc,ht,F,hF,hunit,hm,hr⟩ := h1 G Q q hq
  apply StableRankGlue.dense_of_blocks _ hs p hp hc F hF hunit hm hr hQ
  intro a ha ε hε
  rcases subsingleton_or_nontrivial q.ker with h | h
  · refine ⟨0,0,?_⟩
    simp [ht h,hε]
  · have ha' : a.val ∈ S.toSubmodule := ha
    rw [show S.toSubmodule = _ from translation_span G] at ha'
    exact h2 G Q q hq hQ p havg a ha' ε hε

/-- Conversely, an invertible approximation in the full algebra gives one in
the complementary corner by projecting both a unit and its inverse. -/
theorem complement_tests_of_target : H1 → (type_of% @OMA.S_mo_151774.main.{0,0}) → H2 := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro h1 ht G Q _ _ _ _ q hq _ _ hQ p havg a _ ε hε
  obtain ⟨p',havg',hp,hc,_⟩ := h1 G Q q hq
  have heq : p' = p := by
    apply Subtype.ext
    ext f : 1
    apply lp.ext
    funext x
    exact (havg' f x).trans (havg f x).symm
  subst p'
  let e := 1-p
  have he : e*e = e := by
    dsimp [e]
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have hec (b : ↥(reducedGroupAlgebra G)) : Commute e b := by
    show (1-p)*b = b*(1-p)
    rw [sub_mul, one_mul, mul_sub, mul_one, (hc b).eq]
  have hm (b c : ↥(reducedGroupAlgebra G)) : (e*b)*(e*c) = e*(b*c) := by
    calc
      _ = ((e*b)*e)*c := (mul_assoc _ _ _).symm
      _ = _ := by rw [mul_assoc e b e, ← (hec b).eq, ← mul_assoc e e b, he, mul_assoc]
  have hd : Dense {b : ↥(reducedGroupAlgebra G) | IsUnit b} := ht G Q q hq inferInstance hQ
  have cl := mem_closure_image (f := fun b : ↥(reducedGroupAlgebra G) => e*b)
    (continuous_const.mul continuous_id).continuousAt (hd a)
  obtain ⟨_,⟨_,⟨u,rfl⟩,rfl⟩,hclose⟩ := Metric.mem_closure_iff.mp cl ε hε
  refine ⟨e*(u : ↥(reducedGroupAlgebra G)),e*(↑u⁻¹ : ↥(reducedGroupAlgebra G)), ?_, ?_, ?_, ?_, ?_⟩
  · change e*(e*_) = _
    rw [← mul_assoc, he]
  · change e*(e*_) = _
    rw [← mul_assoc, he]
  · rw [hm, Units.mul_inv, mul_one]
  · rw [hm, Units.inv_mul, mul_one]
  · exact (dist_comm _ _).le.trans_lt hclose

end OMA.R_mo_151774_R1

namespace OMA.R_mo_151774_R1
open OMA.S_mo_151774

/-- Countability transports both groups and the quotient map to small models,
so the block tests also suffice in arbitrary universes. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_151774.main := by
  intro h1 h2 G Q _ _ _ _ q hq hfin hQ
  refine lift_from_small (small_target h1 h2) ?_ ?_ q hq hfin hQ
  · intro M _ e
    exact (stableRankOne_congr e).mp
  · intro M _ e
    exact (stableRankOne_congr e).mpr

end OMA.R_mo_151774_R1
