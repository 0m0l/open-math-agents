import OMAStatements.S_mo_139545
open OMA.S_mo_139545

/-!
The witness is the full group C*-algebra of `SL₃(𝔽₃[t])`.

The method is that of Tim de Laat, The reduced group C*-algebra of SL_3(Z) does not have the
approximation property, arXiv:2612.26699: Grothendieck's trace criterion applied to diagonal tensors
of products of averages over root subgroups, compared through a Heisenberg group estimate.
Two things change here. The coefficient functionals are pulled back along the regular representation,
which carries the argument to the full algebra. The ring is `𝔽₃[t]`, so the averages run over finite
subgroups and exchanging two of them is exact.
-/

namespace L2S

/-- Seminorms on the group algebra behaving like the projective norm of the diagonal tensor. -/
structure Adm {G : Type} [Group G] (N : Seminorm ℂ (MonoidAlgebra ℂ G)) : Prop where
  trans : ∀ (a b : G) (c : MonoidAlgebra ℂ G),
    N (MonoidAlgebra.of ℂ G a * c * MonoidAlgebra.of ℂ G b) ≤ N c
  one : ∀ g : G, N (MonoidAlgebra.of ℂ G g) ≤ 1
  abel : ∀ (V : Type) [AddCommGroup V] [Fintype V] (W : Multiplicative V →* G),
    Function.Injective W → ∀ (I : Type) [Fintype I] (v : I → V) (c : I → ℂ) (r : ℝ),
    (∀ ψ : AddChar V ℂ, ‖∑ i, c i * ψ (v i)‖ ≤ r) →
    N (∑ i, c i • MonoidAlgebra.of ℂ G (W (Multiplicative.ofAdd (v i)))) ≤ r

/-- The pairing of an operator with the diagonal tensor of `c`. -/
noncomputable def pair {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) (T : A →L[ℂ] A) (c : MonoidAlgebra ℂ G) : ℂ :=
  c.coeff.sum fun g a => a * f g (T (u g : A))

open Polynomial in
/-- Polynomials over `𝔽₃` of degree `< a`. -/
noncomputable abbrev P (a : ℕ) : Submodule (ZMod 3) (ZMod 3)[X] := Polynomial.degreeLT (ZMod 3) a

noncomputable instance (a : ℕ) : Fintype (P a) :=
  Fintype.ofEquiv _ (Polynomial.degreeLTEquiv (ZMod 3) a).toEquiv.symm

open Polynomial in
/-- Average of a one-parameter subgroup over polynomials of degree `< a`. -/
noncomputable def avg {G : Type} [Group G] (x : Multiplicative (ZMod 3)[X] →* G) (a : ℕ) :
    MonoidAlgebra ℂ G :=
  ((3 : ℂ) ^ a)⁻¹ • ∑ s : P a, MonoidAlgebra.of ℂ G (x (Multiplicative.ofAdd (s : (ZMod 3)[X])))


/-- The algebra map out of the group algebra given by a unitary representation. -/
noncomputable def h1_L {G : Type} [Group G] {C : Type} [CStarAlgebra C] (w : G →* unitary C) :
    MonoidAlgebra ℂ G →ₐ[ℂ] C :=
  MonoidAlgebra.lift ℂ C G ((unitary C).subtype.comp w)

theorem h1_L_single {G : Type} [Group G] {C : Type} [CStarAlgebra C] (w : G →* unitary C)
    (g : G) (c : ℂ) : h1_L w (MonoidAlgebra.single g c) = c • (w g : C) := by
  simp [h1_L]

theorem h1_L_star {G : Type} [Group G] (a : MonoidAlgebra ℂ G) :
    ∃ b : MonoidAlgebra ℂ G, ∀ (C : Type) [CStarAlgebra C] (w : G →* unitary C),
      h1_L w b = star (h1_L w a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun C _ w => by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', fun C _ w => by simp [hx, hy]⟩
  | single g c =>
    refine ⟨MonoidAlgebra.single g⁻¹ (star c), fun C _ w => ?_⟩
    rw [h1_L_single, h1_L_single, star_smul, map_inv]
    rfl

theorem h1_univ {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (hd : Dense (StarAlgebra.adjoin ℂ (Set.range fun g => (u g : A)) : Set A))
    (hn : ∀ (C : Type) [CStarAlgebra C] [Nontrivial C] (w : G →* unitary C)
      (a : MonoidAlgebra ℂ G), ‖h1_L w a‖ ≤ ‖h1_L u a‖) :
    IsFullGroupCStarAlgebra G A u := by
  refine ⟨hd, fun C _ w => ?_⟩
  have hr : DenseRange (h1_L u) := by
    refine hd.mono fun x hx => ?_
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨MonoidAlgebra.single g 1, by rw [h1_L_single, one_smul]⟩
    | algebraMap r => exact ⟨algebraMap ℂ _ r, AlgHom.commutes _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
    | star x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := h1_L_star a
      exact ⟨b, hb A u⟩
  have hn' : ∀ a : MonoidAlgebra ℂ G, ‖h1_L w a‖ ≤ 1 * ‖h1_L u a‖ := by
    intro a
    rw [one_mul]
    rcases subsingleton_or_nontrivial C with h | h
    · rw [Subsingleton.elim (h1_L w a) 0, norm_zero]
      exact norm_nonneg _
    · exact hn C w a
  let T : A →L[ℂ] C := (h1_L w).toLinearMap.extendOfNorm (h1_L u).toLinearMap
  have hT : ∀ a, T (h1_L u a) = h1_L w a := fun a =>
    LinearMap.extendOfNorm_eq (f := (h1_L w).toLinearMap) (e := (h1_L u).toLinearMap)
      hr ⟨1, hn'⟩ a
  have h1 : T 1 = 1 := by simpa using hT 1
  have hmul : ∀ x y, T (x * y) = T x * T y := by
    intro x y
    refine hr.induction_on₂ (p := fun x y => T (x * y) = T x * T y)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => ?_) x y
    rw [← map_mul, hT, hT, hT, map_mul]
  have hstar : ∀ x, T (star x) = star (T x) := by
    intro x
    refine hr.induction_on (p := fun x => T (star x) = star (T x)) x
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_)
    obtain ⟨b, hb⟩ := h1_L_star a
    rw [← hb A u, hT, hT, hb C w]
  refine ⟨{ toFun := T, map_one' := h1, map_mul' := hmul, map_zero' := map_zero T,
            map_add' := map_add T, commutes' := fun r => ?_, map_star' := hstar }, fun g => ?_⟩
  · change T (algebraMap ℂ A r) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one]
  · change T (u g : A) = _
    have := hT (MonoidAlgebra.single g 1)
    rwa [h1_L_single, h1_L_single, one_smul, one_smul] at this

noncomputable instance h1_lpC {I : Type} (B : I → Type) [∀ i, CStarAlgebra (B i)]
    [∀ i, Nontrivial (B i)] : CStarAlgebra (lp B ⊤) where

/-- The product representation. -/
noncomputable def h1_prodHom {G : Type} [Group G] {I : Type} (B : I → Type)
    [∀ i, CStarAlgebra (B i)] [∀ i, Nontrivial (B i)] (v : ∀ i, G →* unitary (B i)) :
    G →* unitary (lp B ⊤) where
  toFun g := ⟨⟨fun i => (v i g : B i), memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      exact (CStarRing.norm_coe_unitary (v i g)).le⟩⟩, by
    rw [Unitary.mem_iff]
    constructor <;> ext i
    · exact Unitary.coe_star_mul_self (v i g)
    · exact Unitary.coe_mul_star_self (v i g)⟩
  map_one' := by
    ext i
    simp [lp.infty_coeFn_one]
  map_mul' g h := by
    ext i
    simp [lp.infty_coeFn_mul]

theorem h1_prodHom_apply {G : Type} [Group G] {I : Type} (B : I → Type)
    [∀ i, CStarAlgebra (B i)] [∀ i, Nontrivial (B i)] (v : ∀ i, G →* unitary (B i))
    (a : MonoidAlgebra ℂ G) (i : I) :
    (h1_L (h1_prodHom B v) a : lp B ⊤) i = h1_L (v i) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; rfl
  | single g c => rw [h1_L_single, h1_L_single]; rfl

theorem h1_closure {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A) :
    ∃ (S : Type) (_ : CStarAlgebra S) (w : G →* unitary S),
      Dense (StarAlgebra.adjoin ℂ (Set.range fun g => (w g : S)) : Set S) ∧
      ∀ a, ‖h1_L u a‖ = ‖h1_L w a‖ := by
  let S : StarSubalgebra ℂ A :=
    (StarAlgebra.adjoin ℂ (Set.range fun g => (u g : A))).topologicalClosure
  have : IsClosed (S : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  have hmem : ∀ g, (u g : A) ∈ S := fun g =>
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)
  let w : G →* unitary S :=
    { toFun := fun g => ⟨⟨u g, hmem g⟩, by
        rw [Unitary.mem_iff]
        constructor <;> ext
        · exact Unitary.coe_star_mul_self (u g)
        · exact Unitary.coe_mul_star_self (u g)⟩
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp }
  refine ⟨S, inferInstance, w, ?_, fun a => ?_⟩
  · rw [Subtype.dense_iff]
    intro x hx
    have h2 : (Subtype.val '' (StarAlgebra.adjoin ℂ (Set.range fun g => (w g : S)) : Set S)) =
        (StarAlgebra.adjoin ℂ (Set.range fun g => (u g : A)) : Set A) := by
      have h3 := StarAlgHom.map_adjoin S.subtype (Set.range fun g => (w g : S))
      rw [← Set.range_comp] at h3
      exact congrArg (fun T : StarSubalgebra ℂ A => (T : Set A)) h3
    exact (congrArg closure h2).symm ▸ hx
  · have h : ((h1_L w a : S) : A) = h1_L u a := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; rfl
      | single g c => rw [h1_L_single, h1_L_single]; rfl
    rw [← h]
    rfl

/-- Part A. -/
theorem exists_full (G : Type) [Group G] :
    ∃ (A : Type) (_ : CStarAlgebra A) (u : G →* unitary A), IsFullGroupCStarAlgebra G A u := by
  let I : Type := {p : MonoidAlgebra ℂ G × ℝ // ∃ (B : Type) (_ : CStarAlgebra B)
    (_ : Nontrivial B) (v : G →* unitary B), ‖h1_L v p.1‖ = p.2}
  choose B i1 i2 v hv using fun p : I => p.2
  obtain ⟨S, _, w, hw, hn⟩ := h1_closure (h1_prodHom B v)
  refine ⟨S, inferInstance, w, h1_univ w hw fun C _ _ z a => ?_⟩
  let p : I := ⟨(a, ‖h1_L z a‖), C, inferInstance, inferInstance, z, rfl⟩
  rw [← hn a]
  calc ‖h1_L z a‖ = ‖h1_L (v p) a‖ := (hv p).symm
    _ = ‖(h1_L (h1_prodHom B v) a : lp B ⊤) p‖ := by rw [h1_prodHom_apply]
    _ ≤ _ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _


theorem h2_regular (G : Type) [Group G] :
    ∃ (v : G →* unitary (lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2))
      (δ : G → lp (fun _ : G => ℂ) 2), Orthonormal ℂ δ ∧
      ∀ g h, (v g : lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2) (δ h) = δ (g * h) := by
  classical
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hmem : ∀ (g : G) (x : lp (fun _ : G => ℂ) 2),
      Memℓp (E := fun _ : G => ℂ) (fun h => x (g⁻¹ * h)) 2 := by
    intro g x
    rw [memℓp_gen_iff hp]
    exact ((Equiv.mulLeft g⁻¹).summable_iff
      (f := fun h => ‖x h‖ ^ (2 : ENNReal).toReal)).2 ((memℓp_gen_iff hp).1 x.2)
  let L : G → (lp (fun _ : G => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2) := fun g =>
    { toFun := fun x => ⟨fun h => x (g⁻¹ * h), hmem g x⟩
      invFun := fun x => ⟨fun h => x (g⁻¹⁻¹ * h), hmem g⁻¹ x⟩
      map_add' := fun x y => by ext h; rfl
      map_smul' := fun a x => by ext h; rfl
      left_inv := fun x => by ext h; simp
      right_inv := fun x => by ext h; simp
      norm_map' := fun x => by
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
        congr 1
        exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ‖x h‖ ^ (2 : ENNReal).toReal) }
  have hL : ∀ g x h, L g x h = x (g⁻¹ * h) := fun g x h => rfl
  let M : G →* (lp (fun _ : G => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2) :=
    { toFun := L
      map_one' := by ext x h; rw [hL]; simp
      map_mul' := fun a b => by
        ext x h
        rw [hL, LinearIsometryEquiv.coe_mul, Function.comp_apply, hL, hL, mul_inv_rev, mul_assoc] }
  refine ⟨Unitary.linearIsometryEquiv.symm.toMonoidHom.comp M, fun g => lp.single 2 g 1, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro g h
    ext k
    change L g (lp.single 2 h 1) k = _
    rw [hL, lp.single_apply, lp.single_apply]
    by_cases hk : k = g * h
    · subst hk; simp
    · have : g⁻¹ * k ≠ h := fun h' => hk (by rw [← h']; group)
      simp [hk, this]

theorem h2_ext {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (hu : IsFullGroupCStarAlgebra G A u) (F F' : A →L[ℂ] ℂ)
    (hF : ∀ g, F (u g : A) = F' (u g : A)) : F = F' := by
  let v : G →* A := (unitary A).subtype.comp u
  have hstar : star (Set.range v) ⊆ Set.range v := by
    rw [← Set.image_star]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change ↑(u g⁻¹) = star (↑(u g) : A)
    rw [map_inv, ← Unitary.star_eq_inv]
    rfl
  have hspan : Dense (Submodule.span ℂ (Set.range v) : Set A) := by
    have hd := hu.1
    change Dense (StarAlgebra.adjoin ℂ (Set.range v) : Set A) at hd
    rw [← show (StarAlgebra.adjoin ℂ (Set.range v) : Set A) =
        (Submodule.span ℂ (Set.range v) : Set A) from by
      change ((StarAlgebra.adjoin ℂ (Set.range v)).toSubalgebra.toSubmodule : Set A) = _
      rw [StarAlgebra.adjoin_eq_span, Set.union_eq_left.mpr hstar]
      have hc : Submonoid.closure (Set.range v) = MonoidHom.mrange v :=
        Submonoid.closure_eq (MonoidHom.mrange v)
      rw [hc]
      rfl]
    exact hd
  exact ContinuousLinearMap.ext_on hspan (by rintro _ ⟨g, rfl⟩; exact hF g)

theorem h2_conj {V : Type} [AddCommGroup V] [Fintype V] (ψ : AddChar V ℂ) (j : V) :
    star (ψ j) = ψ (-j) := by
  rw [AddChar.map_neg_eq_inv, ← starRingEnd_apply, ← Complex.inv_eq_conj (ψ.norm_apply j)]

theorem h2_functionals {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (hu : IsFullGroupCStarAlgebra G A u) :
    ∃ f : G → A →L[ℂ] ℂ, (∀ g, f g (u g : A) = 1) ∧ (∀ g h, g ≠ h → f g (u h : A) = 0) ∧
      (∀ (z : A) (s : Finset G), ∑ g ∈ s, ‖f g z‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
      (∀ (V : Type) [AddCommGroup V] [Fintype V] (W : Multiplicative V →* G),
        Function.Injective W → ∀ ψ : AddChar V ℂ,
        ‖∑ w, ψ (-w) • f (W (Multiplicative.ofAdd w))‖ ≤ 1) := by
  classical
  obtain ⟨v, δ, hδ, hv⟩ := h2_regular G
  obtain ⟨π, hπ⟩ := hu.2 _ v
  have hπn : ∀ z, ‖π z‖ ≤ ‖z‖ := fun z => NonUnitalStarAlgHom.norm_apply_le π z
  let Pc : A →L[ℂ] (lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2) :=
    LinearMap.mkContinuous π.toAlgHom.toLinearMap 1 (fun z => by rw [one_mul]; exact hπn z)
  let F : G → G → A →L[ℂ] ℂ := fun g k =>
    (innerSL ℂ (δ g)).comp ((ContinuousLinearMap.apply ℂ _ (δ k)).comp Pc)
  have hF : ∀ g k z, F g k z = inner ℂ (δ g) (π z (δ k)) := fun g k z => rfl
  have hFu : ∀ g k h, F g k (u h : A) = if g = h * k then 1 else 0 := fun g k h => by
    rw [hF, hπ, hv, orthonormal_iff_ite.1 hδ]
  have hshift : ∀ g k, F (g * k) k = F g 1 := fun g k =>
    h2_ext u hu _ _ fun h => by simp [hFu]
  refine ⟨fun g => F g 1, fun g => by simp [hFu], fun g h hgh => by simp [hFu, hgh], ?_, ?_⟩
  · intro z s
    refine (hδ.sum_inner_products_le (π z (δ 1)) (s := s)).trans ?_
    have h1 : ‖π z (δ 1)‖ ≤ ‖z‖ :=
      ((π z).le_opNorm _).trans (by rw [hδ.1 1, mul_one]; exact hπn z)
    gcongr
  · intro V _ _ W hW ψ
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    let e : V → G := fun a => W (Multiplicative.ofAdd a)
    have he : Function.Injective e := hW.comp Multiplicative.ofAdd.injective
    have hee : ∀ a b, e (a + b) = e a * e b := fun a b => by simp [e]
    let ξ := ∑ j, ψ j • δ (e j)
    have hξ : inner ℂ ξ ξ = (Fintype.card V : ℂ) := by
      refine ((hδ.comp e he).inner_sum ψ ψ Finset.univ).trans ?_
      have : ∀ j, (starRingEnd ℂ) (ψ j) * ψ j = 1 := fun j => by
        rw [starRingEnd_apply, h2_conj, ← AddChar.map_add_eq_mul]; simp
      simp [this]
    have hξn : ‖ξ‖ * ‖ξ‖ = Fintype.card V := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), hξ]; simp
    have key : (Fintype.card V : ℂ) * (∑ w, ψ (-w) • F (e w) 1) z = inner ℂ ξ (π z ξ) := by
      have h1 : inner ℂ ξ (π z ξ) = ∑ k, ∑ j, ψ (-j) * ψ k * F (e j) (e k) z := by
        simp only [ξ, sum_inner, inner_smul_left, map_sum, map_smul, inner_sum, inner_smul_right,
          starRingEnd_apply, h2_conj, hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have h2 : ∀ k, ∑ j, ψ (-j) * ψ k * F (e j) (e k) z = (∑ w, ψ (-w) • F (e w) 1) z := by
        intro k
        rw [← Equiv.sum_comp (Equiv.addRight k)]
        simp only [Equiv.coe_addRight, sum_apply, smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hee, hshift, ← AddChar.map_add_eq_mul]
        simp
      rw [h1]
      simp only [h2]
      simp
    have hc : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    refine le_of_mul_le_mul_left ?_ hc
    have h3 : (Fintype.card V : ℝ) * ‖(∑ w, ψ (-w) • F (e w) 1) z‖ = ‖inner ℂ ξ (π z ξ)‖ := by
      rw [← key, norm_mul]; simp
    refine h3.le.trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖ξ‖ * ‖π z ξ‖ ≤ ‖ξ‖ * (‖z‖ * ‖ξ‖) := by
          gcongr
          exact ((π z).le_opNorm ξ).trans (by gcongr; exact hπn z)
      _ = Fintype.card V * ‖z‖ := by rw [← hξn]; ring

theorem h2_ynorm {A : Type} [CStarAlgebra A] {V : Type} [AddCommGroup V] [Fintype V]
    (w : Multiplicative V →* unitary A) {I : Type} [Fintype I] (v : I → V) (c : I → ℂ) (r : ℝ)
    (h : ∀ χ : AddChar V ℂ, ‖∑ i, c i * χ (v i)‖ ≤ r) :
    ‖∑ i, c i • (w (Multiplicative.ofAdd (v i)) : A)‖ ≤ r := by
  classical
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0)
  have hcard : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let W : V → A := fun a => (w (Multiplicative.ofAdd a) : A)
  have hW : ∀ a b, W a * W b = W (a + b) := fun a b => by
    simp only [W, ofAdd_add, map_mul]; rfl
  have hWs : ∀ a, star (W a) = W (-a) := fun a => by
    simp only [W, ofAdd_neg, map_inv, ← Unitary.star_eq_inv]; rfl
  let p : AddChar V ℂ → A := fun χ => (Fintype.card V : ℂ)⁻¹ • ∑ a, χ (-a) • W a
  have hWp : ∀ b χ, W b * p χ = χ b • p χ := by
    intro b χ
    simp only [p, mul_smul_comm, Finset.mul_sum, hW]
    rw [smul_comm (χ b)]
    congr 1
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft (-b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_addLeft, add_neg_cancel_left, neg_add_rev, neg_neg, smul_smul]
    rw [AddChar.map_add_eq_mul, mul_comm]
  have hpp : ∀ χ χ', p χ * p χ' = if χ = χ' then p χ' else 0 := by
    intro χ χ'
    have h1 : p χ * p χ' = ((Fintype.card V : ℂ)⁻¹ * ∑ a, (χ' - χ) a) • p χ' := by
      conv_lhs => simp only [p]
      rw [smul_mul_assoc, Finset.sum_mul, mul_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc]
      change χ (-a) • (W a * p χ') = _
      rw [hWp, smul_smul, sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, mul_comm]
    rw [h1, AddChar.sum_eq_ite]
    by_cases hc : χ = χ'
    · subst hc; simp [hcard]
    · rw [if_neg (sub_ne_zero.2 (Ne.symm hc)), if_neg hc]; simp
  have hps : ∀ χ, star (p χ) = p χ := by
    intro χ
    simp only [p, star_smul, star_sum, hWs, h2_conj, neg_neg, star_inv₀, star_natCast]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg V)]
    simp
  have hsum : ∀ b, ∑ χ : AddChar V ℂ, χ b • p χ = W b := by
    intro b
    simp only [p, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have : ∀ a, ∑ χ : AddChar V ℂ, χ b * ((Fintype.card V : ℂ)⁻¹ * χ (-a)) =
        if a = b then 1 else 0 := by
      intro a
      have h2 : ∀ χ : AddChar V ℂ, χ b * ((Fintype.card V : ℂ)⁻¹ * χ (-a)) =
          (Fintype.card V : ℂ)⁻¹ * χ (b - a) := fun χ => by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      simp only [h2, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, eq_comm (a := b)]
      split_ifs <;> simp [hcard]
    simp [this]
  let Φ : (AddChar V ℂ → ℂ) →⋆ₙₐ[ℂ] A :=
    { toFun := fun l => ∑ χ, l χ • p χ
      map_smul' := fun a l => by simp [Finset.smul_sum, smul_smul]
      map_zero' := by simp
      map_add' := fun l l' => by simp [add_smul, Finset.sum_add_distrib]
      map_mul' := fun l l' => by
        simp only [Finset.sum_mul_sum, smul_mul_smul_comm, hpp, Pi.mul_apply]
        simp
      map_star' := fun l => by simp [star_sum, hps] }
  have hΦ : ∑ i, c i • (w (Multiplicative.ofAdd (v i)) : A) = Φ fun χ => ∑ i, c i * χ (v i) := by
    change ∑ i, c i • W (v i) = ∑ χ, (∑ i, c i * χ (v i)) • p χ
    simp only [← hsum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [hΦ]
  exact (NonUnitalStarAlgHom.norm_apply_le Φ _).trans ((pi_norm_le_iff_of_nonneg hr).2 h)

section
variable {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
  (f : G → A →L[ℂ] ℂ)

theorem h2_pair_single (T : A →L[ℂ] A) (g : G) (a : ℂ) :
    pair u f T (MonoidAlgebra.single g a) = a * f g (T (u g : A)) := by
  simp [pair]

theorem h2_pair_add (T : A →L[ℂ] A) (c d : MonoidAlgebra ℂ G) :
    pair u f T (c + d) = pair u f T c + pair u f T d := by
  simp only [pair, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem h2_pair_zero (T : A →L[ℂ] A) : pair u f T 0 = 0 := by
  simp [pair]

theorem h2_pair_smul (T : A →L[ℂ] A) (a : ℂ) (c : MonoidAlgebra ℂ G) :
    pair u f T (a • c) = a * pair u f T c := by
  simp only [pair, MonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

theorem h2_pair_sum (T : A →L[ℂ] A) {I : Type} (s : Finset I) (c : I → MonoidAlgebra ℂ G) :
    pair u f T (∑ i ∈ s, c i) = ∑ i ∈ s, pair u f T (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h2_pair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h2_pair_add, ih]

/-- Decompositions of the pairing with total weight at most `t`. -/
def h2_Dec (c : MonoidAlgebra ℂ G) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (φ : Fin n → A →L[ℂ] ℂ) (y : Fin n → A),
    (∀ T : A →L[ℂ] A, pair u f T c = ∑ i, φ i (T (y i))) ∧ ∑ i, ‖φ i‖ * ‖y i‖ ≤ t

theorem h2_Dec_mk {c : MonoidAlgebra ℂ G} {t : ℝ} {ι : Type} [Fintype ι] (φ : ι → A →L[ℂ] ℂ)
    (y : ι → A) (h : ∀ T : A →L[ℂ] A, pair u f T c = ∑ i, φ i (T (y i)))
    (ht : ∑ i, ‖φ i‖ * ‖y i‖ ≤ t) : h2_Dec u f c t := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, φ ∘ e.symm, y ∘ e.symm, fun T => ?_, ?_⟩
  · rw [h]
    exact (Equiv.sum_comp e.symm (fun i => φ i (T (y i)))).symm
  · refine le_of_eq_of_le ?_ ht
    exact Equiv.sum_comp e.symm (fun i => ‖φ i‖ * ‖y i‖)

theorem h2_Dec_add {c d : MonoidAlgebra ℂ G} {s t : ℝ} (hc : h2_Dec u f c s)
    (hd : h2_Dec u f d t) : h2_Dec u f (c + d) (s + t) := by
  obtain ⟨n, φ, y, h, hs⟩ := hc
  obtain ⟨m, φ', y', h', ht⟩ := hd
  refine h2_Dec_mk u f (Sum.elim φ φ') (Sum.elim y y') (fun T => ?_) ?_
  · simp [h2_pair_add, h, h']
  · simpa using add_le_add hs ht

theorem h2_Dec_smul {c : MonoidAlgebra ℂ G} {t : ℝ} (a : ℂ) (hc : h2_Dec u f c t) :
    h2_Dec u f (a • c) (‖a‖ * t) := by
  obtain ⟨n, φ, y, h, hs⟩ := hc
  refine ⟨n, fun i => a • φ i, y, fun T => ?_, ?_⟩
  · simp [h2_pair_smul, h, Finset.mul_sum]
  · simp only [norm_smul, mul_assoc, ← Finset.mul_sum]
    gcongr

theorem h2_Dec_zero : h2_Dec u f 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun T => by simp [h2_pair_zero], by simp⟩

theorem h2_Dec_nonneg {c : MonoidAlgebra ℂ G} {t : ℝ} (hc : h2_Dec u f c t) : 0 ≤ t := by
  obtain ⟨n, φ, y, h, hs⟩ := hc
  exact le_trans (by positivity) hs

theorem h2_Dec_exists (c : MonoidAlgebra ℂ G) : ∃ t, h2_Dec u f c t := by
  refine ⟨_, h2_Dec_mk u f (ι := c.coeff.support) (fun g => c.coeff g • f g)
    (fun g => (u (g : G) : A)) (fun T => ?_) le_rfl⟩
  simp only [pair, Finsupp.sum, smul_apply, smul_eq_mul]
  exact (Finset.sum_coe_sort c.coeff.support (fun g => c.coeff g * f g (T (u g : A)))).symm

theorem h2_Dec_bdd (c : MonoidAlgebra ℂ G) : BddBelow {t | h2_Dec u f c t} :=
  ⟨0, fun _ ht => h2_Dec_nonneg u f ht⟩

/-- The projective norm of the diagonal tensor. -/
noncomputable def h2_N : Seminorm ℂ (MonoidAlgebra ℂ G) :=
  Seminorm.ofSMulLE (fun c => sInf {t | h2_Dec u f c t})
    (le_antisymm (csInf_le (h2_Dec_bdd u f 0) (h2_Dec_zero u f))
      (le_csInf (h2_Dec_exists u f 0) fun _ ht => h2_Dec_nonneg u f ht))
    (fun c d => by
      rw [← sub_le_iff_le_add]
      refine le_csInf (h2_Dec_exists u f c) fun s hs => ?_
      rw [sub_le_comm]
      refine le_csInf (h2_Dec_exists u f d) fun t ht => ?_
      rw [sub_le_iff_le_add']
      exact csInf_le (h2_Dec_bdd u f _) (h2_Dec_add u f hs ht))
    (fun a c => by
      by_cases ha : a = 0
      · subst ha
        rw [zero_smul, norm_zero, zero_mul]
        exact csInf_le (h2_Dec_bdd u f 0) (h2_Dec_zero u f)
      · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
        rw [← div_le_iff₀' ha']
        refine le_csInf (h2_Dec_exists u f c) fun t ht => ?_
        rw [div_le_iff₀' ha']
        exact csInf_le (h2_Dec_bdd u f _) (h2_Dec_smul u f a ht))

theorem h2_N_le {c : MonoidAlgebra ℂ G} {t : ℝ} (hc : h2_Dec u f c t) : h2_N u f c ≤ t :=
  csInf_le (h2_Dec_bdd u f c) hc

theorem h2_N_mono {c d : MonoidAlgebra ℂ G} (h : ∀ t, h2_Dec u f c t → h2_Dec u f d t) :
    h2_N u f d ≤ h2_N u f c :=
  le_csInf (h2_Dec_exists u f c) fun t ht => h2_N_le u f (h t ht)

theorem h2_N_lt {c : MonoidAlgebra ℂ G} {r : ℝ} (h : h2_N u f c < r) :
    ∃ (n : ℕ) (φ : Fin n → A →L[ℂ] ℂ) (y : Fin n → A),
      (∀ T : A →L[ℂ] A, pair u f T c = ∑ i, φ i (T (y i))) ∧ ∑ i, ‖φ i‖ * ‖y i‖ < r := by
  obtain ⟨t, ⟨n, φ, y, h1, h2⟩, ht⟩ := exists_lt_of_csInf_lt (h2_Dec_exists u f c) h
  exact ⟨n, φ, y, h1, h2.trans_lt ht⟩

theorem h2_pair_trans (a b : G)
    (htr : ∀ g z, f (a * g * b) z = f g ((u a⁻¹ : A) * z * (u b⁻¹ : A)))
    (T T' : A →L[ℂ] A)
    (hT : ∀ z, T' z = (u a⁻¹ : A) * T ((u a : A) * z * (u b : A)) * (u b⁻¹ : A))
    (c : MonoidAlgebra ℂ G) :
    pair u f T (MonoidAlgebra.of ℂ G a * c * MonoidAlgebra.of ℂ G b) = pair u f T' c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp [h2_pair_zero]
  | add c d hc hd => rw [mul_add, add_mul, h2_pair_add, h2_pair_add, hc, hd]
  | single g s =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, h2_pair_single, h2_pair_single, hT, htr]
    simp

theorem h2_Dec_trans (a b : G)
    (htr : ∀ g z, f (a * g * b) z = f g ((u a⁻¹ : A) * z * (u b⁻¹ : A)))
    {c : MonoidAlgebra ℂ G} {t : ℝ} (hc : h2_Dec u f c t) :
    h2_Dec u f (MonoidAlgebra.of ℂ G a * c * MonoidAlgebra.of ℂ G b) t := by
  obtain ⟨n, φ, y, h, hs⟩ := hc
  let K : G → G → A →L[ℂ] A := fun a b =>
    (ContinuousLinearMap.mul ℂ A (u a : A)).comp ((ContinuousLinearMap.mul ℂ A).flip (u b : A))
  have hK : ∀ a b z, K a b z = (u a : A) * z * (u b : A) := fun a b z => by
    simp [K, mul_assoc]
  have hKn : ∀ a b, ‖K a b‖ ≤ 1 := fun a b => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [hK, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, one_mul]
  refine ⟨n, fun i => (φ i).comp (K a⁻¹ b⁻¹), fun i => K a b (y i), fun T => ?_, ?_⟩
  · rw [h2_pair_trans u f a b htr T ((K a⁻¹ b⁻¹).comp (T.comp (K a b))) (fun z => by simp [hK]), h]
    rfl
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hs
    have h1 : ‖(φ i).comp (K a⁻¹ b⁻¹)‖ ≤ ‖φ i‖ :=
      ((φ i).opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (hKn _ _))
    have h2 : ‖K a b (y i)‖ ≤ ‖y i‖ :=
      ((K a b).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hKn _ _))
    gcongr

end

theorem h2_Dec_one {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) (hfn : ∀ g, ‖f g‖ ≤ 1) (g : G) :
    h2_Dec u f (MonoidAlgebra.of ℂ G g) 1 := by
  refine h2_Dec_mk u f (ι := Unit) (fun _ => f g) (fun _ => (u g : A)) (fun T => ?_) ?_
  · rw [MonoidAlgebra.of_apply, h2_pair_single]
    simp
  · have h1 : ‖(u g : A)‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial A with h | h
      · rw [Subsingleton.elim (u g : A) 0, norm_zero]; exact zero_le_one
      · exact (CStarRing.norm_coe_unitary (u g)).le
    simpa using mul_le_one₀ (hfn g) (norm_nonneg _) h1

theorem h2_Dec_abel {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) (V : Type) [AddCommGroup V] [Fintype V] (W : Multiplicative V →* G)
    (hfW : ∀ ψ : AddChar V ℂ, ‖∑ w, ψ (-w) • f (W (Multiplicative.ofAdd w))‖ ≤ 1)
    (I : Type) [Fintype I] (v : I → V) (c : I → ℂ) (r : ℝ)
    (h : ∀ ψ : AddChar V ℂ, ‖∑ i, c i * ψ (v i)‖ ≤ r) :
    h2_Dec u f (∑ i, c i • MonoidAlgebra.of ℂ G (W (Multiplicative.ofAdd (v i)))) r := by
  classical
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0)
  have hcard : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcardr : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let e : V → G := fun a => W (Multiplicative.ofAdd a)
  refine h2_Dec_mk u f (ι := AddChar V ℂ)
    (fun ψ => (Fintype.card V : ℂ)⁻¹ • ∑ w, ψ (-w) • f (e w))
    (fun ψ => ∑ i, (c i * ψ (v i)) • (u (e (v i)) : A)) (fun T => ?_) ?_
  · have hL : pair u f T (∑ i, c i • MonoidAlgebra.of ℂ G (e (v i))) =
        ∑ i, c i * f (e (v i)) (T (u (e (v i)) : A)) := by
      rw [h2_pair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2_pair_smul, MonoidAlgebra.of_apply, h2_pair_single, one_mul]
    have horth : ∀ i w, ∑ ψ : AddChar V ℂ, (Fintype.card V : ℂ)⁻¹ * (ψ (-w) * ψ (v i)) =
        if v i = w then 1 else 0 := by
      intro i w
      have h2 : ∀ ψ : AddChar V ℂ, ψ (-w) * ψ (v i) = ψ (v i - w) := fun ψ => by
        rw [← AddChar.map_add_eq_mul, neg_add_eq_sub]
      simp only [h2, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
      split_ifs <;> simp [hcard]
    have hR : ∀ ψ : AddChar V ℂ, ((Fintype.card V : ℂ)⁻¹ • ∑ w, ψ (-w) • f (e w))
          (T (∑ i, (c i * ψ (v i)) • (u (e (v i)) : A))) =
        ∑ i, ∑ w, (c i * f (e w) (T (u (e (v i)) : A))) *
          ((Fintype.card V : ℂ)⁻¹ * (ψ (-w) * ψ (v i))) := by
      intro ψ
      simp only [smul_apply, sum_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [hL]
    simp only [hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, horth]
    simp
  · have hy : ∀ ψ : AddChar V ℂ, ‖∑ i, (c i * ψ (v i)) • (u (e (v i)) : A)‖ ≤ r := fun ψ =>
      h2_ynorm (u.comp W) v (fun i => c i * ψ (v i)) r fun χ => by
        simpa only [AddChar.add_apply, mul_assoc] using h (ψ + χ)
    have hφ : ∀ ψ : AddChar V ℂ, ‖(Fintype.card V : ℂ)⁻¹ • ∑ w, ψ (-w) • f (e w)‖ ≤
        (Fintype.card V : ℝ)⁻¹ := fun ψ => by
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      exact mul_le_of_le_one_right (by positivity) (hfW ψ)
    calc ∑ ψ : AddChar V ℂ, ‖(Fintype.card V : ℂ)⁻¹ • ∑ w, ψ (-w) • f (e w)‖ *
          ‖∑ i, (c i * ψ (v i)) • (u (e (v i)) : A)‖
        ≤ ∑ _ψ : AddChar V ℂ, (Fintype.card V : ℝ)⁻¹ * r :=
          Finset.sum_le_sum fun ψ _ => mul_le_mul (hφ ψ) (hy ψ) (norm_nonneg _) (by positivity)
      _ = r := by
          rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hcardr, one_mul]

/-- Part B. -/
theorem exists_seminorm {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (hu : IsFullGroupCStarAlgebra G A u) :
    ∃ (f : G → A →L[ℂ] ℂ) (N : Seminorm ℂ (MonoidAlgebra ℂ G)),
      (∀ g, f g (u g : A) = 1) ∧ (∀ g h, g ≠ h → f g (u h : A) = 0) ∧
      (∀ (z : A) (s : Finset G), ∑ g ∈ s, ‖f g z‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
      Adm N ∧
      (∀ (c : MonoidAlgebra ℂ G) (r : ℝ), N c < r →
        ∃ (n : ℕ) (φ : Fin n → A →L[ℂ] ℂ) (y : Fin n → A),
          (∀ T : A →L[ℂ] A, pair u f T c = ∑ i, φ i (T (y i))) ∧ ∑ i, ‖φ i‖ * ‖y i‖ < r) := by
  classical
  obtain ⟨f, hf1, hf0, hb, hfW⟩ := h2_functionals u hu
  have hfn : ∀ g, ‖f g‖ ≤ 1 := fun g =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      have := hb z {g}
      rw [Finset.sum_singleton] at this
      rw [one_mul]
      exact le_of_sq_le_sq this (norm_nonneg _)
  have hfu : ∀ g h, f g (u h : A) = if g = h then 1 else 0 := fun g h => by
    by_cases hgh : g = h
    · subst hgh; simp [hf1]
    · simp [hf0 g h hgh, hgh]
  have htr : ∀ a b g z, f (a * g * b) z = f g ((u a⁻¹ : A) * z * (u b⁻¹ : A)) := by
    intro a b g z
    have := h2_ext u hu (f (a * g * b)) ((f g).comp ((ContinuousLinearMap.mul ℂ A (u a⁻¹ : A)).comp
      ((ContinuousLinearMap.mul ℂ A).flip (u b⁻¹ : A)))) fun h => by
        have h1 : (u a⁻¹ : A) * ((u h : A) * (u b⁻¹ : A)) = (u (a⁻¹ * h * b⁻¹) : A) := by
          simp only [map_mul, mul_assoc]; rfl
        have h2 : (g = a⁻¹ * h * b⁻¹) ↔ (a * g * b = h) := by
          constructor
          · rintro rfl; group
          · rintro rfl; group
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply', h1, hfu, h2]
    rw [this]
    simp [mul_assoc]
  exact ⟨f, h2_N u f, hf1, hf0, hb,
    { trans := fun a b c => h2_N_mono u f fun t ht => h2_Dec_trans u f a b (htr a b) ht
      one := fun g => h2_N_le u f (h2_Dec_one u f hfn g)
      abel := fun V _ _ W hW I _ v c r h =>
        h2_N_le u f (h2_Dec_abel u f V W (hfW V W hW) I v c r h) },
    fun c r h => h2_N_lt u f h⟩


theorem h3_card (a : ℕ) : Fintype.card (P a) = 3 ^ a := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) a).toEquiv]
  simp [ZMod.card]

theorem h3_charsum {H : Type} [AddCommGroup H] [Fintype H] (B : H → ℂ)
    (hB : ∀ s t, B (s + t) = B s * B t) (s0 : H) (hs : B s0 ≠ 1) : ∑ s, B s = 0 := by
  have h1 : ∑ s, B (s0 + s) = ∑ s, B s := Fintype.sum_equiv (Equiv.addLeft s0) _ _ (fun s => rfl)
  simp_rw [hB, ← Finset.mul_sum] at h1
  have h2 : (B s0 - 1) * ∑ s, B s = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hs)

theorem h3_vdc {H : Type} [AddCommGroup H] [Fintype H] (γ κ : H → ℂ) (B : H → H → ℂ)
    (hκ : ∀ r, ‖κ r‖ ≤ 1)
    (h1 : ∀ r s, γ (s + r) * (starRingEnd ℂ) (γ s) = κ r * B r s)
    (hB : ∀ r s t, B r (s + t) = B r s * B r t) (S : Finset H)
    (hS : ∀ r, (∀ s, B r s = 1) → r ∈ S) :
    ‖∑ s, γ s‖ ^ 2 ≤ (Fintype.card H : ℝ) * S.card := by
  classical
  have h2 : (∑ s, γ s) * (starRingEnd ℂ) (∑ s, γ s) = ∑ r, κ r * ∑ s, B r s := by
    rw [map_sum, Finset.mul_sum]
    have : ∀ t, (∑ s, γ s) * (starRingEnd ℂ) (γ t) = ∑ r, κ r * B r t := by
      intro t
      rw [← Fintype.sum_equiv (Equiv.addLeft t) (fun r => γ (t + r)) γ (fun s => rfl),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => h1 r t
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have h3 : ‖∑ s, γ s‖ ^ 2 = ‖∑ r, κ r * ∑ s, B r s‖ := by
    rw [← h2, norm_mul, RCLike.norm_conj, sq]
  rw [h3]
  calc ‖∑ r, κ r * ∑ s, B r s‖ ≤ ∑ r, ‖κ r * ∑ s, B r s‖ := norm_sum_le _ _
    _ ≤ ∑ r, if r ∈ S then (Fintype.card H : ℝ) else 0 := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hr : ∀ s, B r s = 1
        · rw [if_pos (hS r hr), norm_mul]
          simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Complex.norm_natCast]
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hκ r)
        · push Not at hr
          obtain ⟨s0, hs0⟩ := hr
          rw [h3_charsum (B r) (hB r) s0 hs0, mul_zero, norm_zero]
          split_ifs <;> positivity
    _ = (Fintype.card H : ℝ) * S.card := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

open Polynomial in
theorem h3_P_mono {a b : ℕ} (h : a ≤ b) {p : (ZMod 3)[X]} (hp : p ∈ P a) : p ∈ P b :=
  Polynomial.degreeLT_mono h hp

open Polynomial in
theorem h3_mem_P {a : ℕ} {p : (ZMod 3)[X]} (hp : p.natDegree < a) : p ∈ P a := by
  rw [Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp)

open Polynomial in
theorem h3_beta_ne {M c : ℕ} (hcM : c + 1 ≤ M) (β : (ZMod 3)[X] → ℂ)
    (hβ : ∀ s ∈ P M, ∀ t ∈ P M, β (s + t) = β s * β t)
    (htriv : ∀ h ∈ P c, β h = 1) (hnt : ∃ h ∈ P (c + 1), β h ≠ 1)
    (p : (ZMod 3)[X]) (hp : p ≠ 0) (hd : p.natDegree = c) : β p ≠ 1 := by
  intro h1
  obtain ⟨h, hh, hne⟩ := hnt
  apply hne
  have hpc : p ∈ P (c + 1) := h3_mem_P (by omega)
  have hpM : p ∈ P M := h3_P_mono hcM hpc
  have hl : p.coeff c ≠ 0 := by
    rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.2 hp
  have key : ∀ q ∈ P (c + 1), β q = 1 → q.coeff c = h.coeff c → β h = 1 := by
    intro q hq hq1 hqc
    have h2 : h - q ∈ P c := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hq hh
      intro m hm
      rw [Polynomial.coeff_sub]
      rcases hm.eq_or_lt with rfl | hm
      · rw [hqc, sub_self]
      · rw [hh m hm, hq m hm, sub_self]
    have h3 := hβ (h - q) (h3_P_mono (by omega) h2) q (h3_P_mono hcM hq)
    rw [sub_add_cancel, htriv _ h2, hq1, one_mul] at h3
    exact h3
  have h4 : ∀ a b : ZMod 3, b ≠ 0 → a = 0 ∨ a = b ∨ a = b + b := by decide
  have h3 := h4 (h.coeff c) _ hl
  rcases h3 with h3 | h3 | h3
  · exact key 0 (Submodule.zero_mem _) (htriv 0 (Submodule.zero_mem _)) (by simp [h3])
  · exact key p hpc h1 h3.symm
  · exact key (p + p) (Submodule.add_mem _ hpc hpc) (by rw [hβ p hpM p hpM, h1, one_mul])
      (by rw [Polynomial.coeff_add, h3])

open Polynomial in
theorem h3_bad {M i j k c : ℕ} (e : (ZMod 3)[X]) (he : e = 1 ∨ e = -1)
    (hc : i + j + k ≤ c + 1) (hcM : c + 1 ≤ M) (β : (ZMod 3)[X] → ℂ)
    (hβ : ∀ s ∈ P M, ∀ t ∈ P M, β (s + t) = β s * β t)
    (htriv : ∀ h ∈ P c, β h = 1) (hnt : ∃ h ∈ P (c + 1), β h ≠ 1)
    (r : (ZMod 3)[X]) (hr : r ∈ P k)
    (h : ∀ s ∈ P k, β (e * X ^ (i + j) * r * s) = 1) : r ∈ P (c + 1 - (i + j + k)) := by
  by_contra hcon
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hcon (Submodule.zero_mem _)
  have h1 : c + 1 - (i + j + k) ≤ r.natDegree := by
    by_contra h2
    exact hcon (h3_mem_P (by omega))
  have h2 : r.natDegree < k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hr0] at hr
    exact_mod_cast hr
  have he0 : e ≠ 0 ∧ e.natDegree = 0 := by
    rcases he with rfl | rfl <;> simp
  refine h3_beta_ne hcM β hβ htriv hnt (e * X ^ (i + j) * r * X ^ (c - i - j - r.natDegree)) ?_ ?_
    (h _ (h3_mem_P ?_))
  · have := he0.1
    have : (X : (ZMod 3)[X]) ≠ 0 := Polynomial.X_ne_zero
    positivity
  · have hX : (X : (ZMod 3)[X]) ≠ 0 := Polynomial.X_ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero he0.1 (pow_ne_zero _ hX)) hr0)
      (pow_ne_zero _ hX), Polynomial.natDegree_mul (mul_ne_zero he0.1 (pow_ne_zero _ hX)) hr0,
      Polynomial.natDegree_mul he0.1 (pow_ne_zero _ hX), he0.2, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_X_pow]
    omega
  · rw [Polynomial.natDegree_X_pow]
    omega

open Polynomial in
theorem h3_mem_M {M n k : ℕ} (e : (ZMod 3)[X]) (he : e = 1 ∨ e = -1) (hM : n + 2 * k < M)
    {r s : (ZMod 3)[X]} (hr : r ∈ P k) (hs : s ∈ P k) : e * X ^ n * r * s ∈ P M := by
  have h1 : ∀ {q : (ZMod 3)[X]}, q ∈ P k → q.natDegree ≤ k := fun {q} hq =>
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.1 hq).le
  have he0 : e.natDegree = 0 := by
    rcases he with rfl | rfl <;> simp
  have h2 : (e * X ^ n * r * s).natDegree ≤ 0 + n + k + k :=
    Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le he0.le (Polynomial.natDegree_X_pow_le n)) (h1 hr)) (h1 hs)
  exact h3_mem_P (by omega)

open Polynomial in
theorem h3_three : (3 : (ZMod 3)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3

open Polynomial in
/-- Part C1: the Gauss sum estimate. -/
theorem gauss (M i j k c : ℕ) (e : (ZMod 3)[X]) (he : e = 1 ∨ e = -1)
    (hc : i + j + k ≤ c + 1)
    (α : (ZMod 3)[X] → ℂ) (hα0 : ∀ s ∈ P M, ‖α s‖ = 1)
    (hα : ∀ s ∈ P M, ∀ t ∈ P M, α (s + t) = α s * α t)
    (β : (ZMod 3)[X] → ℂ) (hβ0 : ∀ s ∈ P M, ‖β s‖ = 1)
    (hβ : ∀ s ∈ P M, ∀ t ∈ P M, β (s + t) = β s * β t)
    (hM : c + 1 + i + j + 2 * k ≤ M)
    (htriv : ∀ h ∈ P c, β h = 1) (hnt : ∃ h ∈ P (c + 1), β h ≠ 1) :
    ‖((3 : ℂ) ^ k)⁻¹ * ∑ s : P k, α s * β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2))‖
      ≤ Real.sqrt ((3 : ℝ) ^ (c + 1 - (i + j + k)) / 3 ^ k) := by
  classical
  have hkM : ∀ s : P k, (s : (ZMod 3)[X]) ∈ P M := fun s => h3_P_mono (by omega) s.2
  have hm : ∀ r s : P k, e * X ^ (i + j) * (r : (ZMod 3)[X]) * (s : (ZMod 3)[X]) ∈ P M := fun r s =>
    h3_mem_M e he (by omega) r.2 s.2
  have hm2 : ∀ r : P k, -(e * X ^ (i + j) * (r : (ZMod 3)[X]) ^ 2) ∈ P M := fun r => by
    rw [sq, ← mul_assoc]
    exact Submodule.neg_mem _ (hm r r)
  have hconj : ∀ z : ℂ, ‖z‖ = 1 → z * (starRingEnd ℂ) z = 1 := fun z hz => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have key := h3_vdc (H := P k)
    (fun s => α s * β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2)))
    (fun s => α s * β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2)))
    (fun r s => β (e * X ^ (i + j) * (r : (ZMod 3)[X]) * (s : (ZMod 3)[X])))
    (fun r => by rw [norm_mul, hα0 _ (hkM r), hβ0 _ (hm2 r), mul_one])
    (fun r s => by
      have h1 : β (- (e * X ^ (i + j) * ((s + r : P k) : (ZMod 3)[X]) ^ 2)) =
          β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2)) *
          β (- (e * X ^ (i + j) * (r : (ZMod 3)[X]) ^ 2)) *
          β (e * X ^ (i + j) * (r : (ZMod 3)[X]) * (s : (ZMod 3)[X])) := by
        rw [← hβ _ (hm2 s) _ (hm2 r), ← hβ _ (Submodule.add_mem _ (hm2 s) (hm2 r)) _ (hm r s)]
        congr 1
        push_cast
        linear_combination (-(e * X ^ (i + j) * (r : (ZMod 3)[X]) * (s : (ZMod 3)[X]))) * h3_three
      have h2 : α ((s + r : P k) : (ZMod 3)[X]) = α s * α r := hα _ (hkM s) _ (hkM r)
      have h3 := hconj _ (hα0 _ (hkM s))
      have h4 := hconj _ (hβ0 _ (hm2 s))
      simp only [h1, h2, map_mul]
      linear_combination (α r * β (- (e * X ^ (i + j) * (r : (ZMod 3)[X]) ^ 2)) *
          β (e * X ^ (i + j) * (r : (ZMod 3)[X]) * (s : (ZMod 3)[X]))) *
          (β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2)) *
          (starRingEnd ℂ) (β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2)))) * h3 +
        (α r * β (- (e * X ^ (i + j) * (r : (ZMod 3)[X]) ^ 2)) *
          β (e * X ^ (i + j) * (r : (ZMod 3)[X]) * (s : (ZMod 3)[X]))) * h4)
    (fun r s t => by
      simp only [Submodule.coe_add, mul_add]
      exact hβ _ (hm r s) _ (hm r t))
    (Finset.univ.filter fun r : P k => (r : (ZMod 3)[X]) ∈ P (c + 1 - (i + j + k)))
    (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      h3_bad e he hc (by omega) β hβ htriv hnt r r.2 (fun s hs => hr ⟨s, hs⟩)⟩)
  have hS : (Finset.univ.filter fun r : P k =>
      (r : (ZMod 3)[X]) ∈ P (c + 1 - (i + j + k))).card ≤ 3 ^ (c + 1 - (i + j + k)) := by
    rw [← h3_card (c + 1 - (i + j + k)), ← Finset.card_univ,
      ← Finset.card_map (Function.Embedding.subtype _),
      ← Finset.card_map (s := (Finset.univ : Finset (P (c + 1 - (i + j + k)))))
        (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨r, hr, rfl⟩ := hp
    exact ⟨⟨r, hr⟩, rfl⟩
  have hS' : ((Finset.univ.filter fun r : P k =>
      (r : (ZMod 3)[X]) ∈ P (c + 1 - (i + j + k))).card : ℝ) ≤ 3 ^ (c + 1 - (i + j + k)) := by
    exact_mod_cast hS
  rw [h3_card] at key
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_ofNat]
  calc _ ≤ (((3 : ℝ) ^ k)⁻¹) ^ 2 * (((3 ^ k : ℕ) : ℝ) * 3 ^ (c + 1 - (i + j + k))) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hS' (by positivity)
    _ = _ := by
        push_cast
        field_simp

theorem h3_grp {G : Type} [Group G] (a1 a2 b1 b2 c1 c2 d : G) (h1 : b1 * a2 = a2 * b1 * d)
    (h2 : c1 * a2 = a2 * c1) (h3 : c1 * b2 = b2 * c1) (h4 : d * b2 = b2 * d) :
    a1 * a2 * (b1 * b2) * (d * c1 * c2) = a1 * b1 * c1 * (a2 * b2 * c2) := by
  symm
  calc a1 * b1 * c1 * (a2 * b2 * c2) = a1 * b1 * (c1 * a2) * b2 * c2 := by group
    _ = a1 * (b1 * a2) * (c1 * b2) * c2 := by rw [h2]; group
    _ = a1 * a2 * b1 * (d * b2) * c1 * c2 := by rw [h1, h3]; group
    _ = _ := by rw [h4]; group

open Polynomial in
theorem h3_avg_mul {G : Type} [Group G] (x : Multiplicative (ZMod 3)[X] →* G) (a : ℕ)
    (t : (ZMod 3)[X]) (ht : t ∈ P a) :
    avg x a * MonoidAlgebra.of ℂ G (x (.ofAdd t)) = avg x a := by
  unfold avg
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight ⟨t, ht⟩) _ _ fun s => ?_
  rw [← map_mul, ← map_mul, ← ofAdd_add]
  rfl

open Polynomial in
theorem h3_mul_avg {G : Type} [Group G] (x : Multiplicative (ZMod 3)[X] →* G) (a : ℕ)
    (t : (ZMod 3)[X]) (ht : t ∈ P a) :
    MonoidAlgebra.of ℂ G (x (.ofAdd t)) * avg x a = avg x a := by
  unfold avg
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft ⟨t, ht⟩) _ _ fun s => ?_
  rw [← map_mul, ← map_mul, ← ofAdd_add]
  rfl

open Polynomial in
theorem h3_avg_comm {G : Type} [Group G] (z : Multiplicative (ZMod 3)[X] →* G) (a : ℕ)
    (g : G) (h : ∀ f, g * z f = z f * g) :
    MonoidAlgebra.of ℂ G g * avg z a = avg z a * MonoidAlgebra.of ℂ G g := by
  unfold avg
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← map_mul, ← map_mul, h]

theorem h3_N_avg {E : Type} [AddCommGroup E] [Module ℂ E] (N : Seminorm ℂ E) (a : ℕ)
    (F : P a → E) (r : ℝ) (h : ∀ s, N (F s) ≤ r) : N (((3 : ℂ) ^ a)⁻¹ • ∑ s, F s) ≤ r := by
  rw [map_smul_eq_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  have h1 : N (∑ s, F s) ≤ ∑ s, N (F s) :=
    Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
  have h2 : ∑ s, N (F s) ≤ 3 ^ a * r := by
    refine (Finset.sum_le_sum fun s _ => h s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, h3_card, nsmul_eq_mul]
    push_cast
    exact le_rfl
  calc _ ≤ ((3 : ℝ) ^ a)⁻¹ * (3 ^ a * r) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = r := by field_simp

open Polynomial in
theorem h3_N_avg_avg {G : Type} [Group G] (N : Seminorm ℂ (MonoidAlgebra ℂ G)) (hN : Adm N)
    (x y : Multiplicative (ZMod 3)[X] →* G) (a b : ℕ) (d : MonoidAlgebra ℂ G) :
    N (avg x a * d * avg y b) ≤ N d := by
  have h1 : N (avg x a * d) ≤ N d := by
    unfold avg
    rw [smul_mul_assoc, Finset.sum_mul]
    refine h3_N_avg N a _ _ fun s => ?_
    have := hN.trans (x (.ofAdd (s : (ZMod 3)[X]))) 1 d
    rwa [map_one, mul_one] at this
  refine le_trans ?_ h1
  generalize avg x a * d = d'
  unfold avg
  rw [mul_smul_comm, Finset.mul_sum]
  refine h3_N_avg N b _ _ fun s => ?_
  have := hN.trans 1 (y (.ofAdd (s : (ZMod 3)[X]))) d'
  rwa [map_one, one_mul] at this


open Polynomial in
/-- The underlying polynomial of an index. -/
def h3_sv (c : ℕ) : P c ⊕ P (c + 1) → (ZMod 3)[X]
  | .inl h => h
  | .inr h => h

open Polynomial in
theorem h3_char {A : Type} [AddCommGroup A] [Fintype A] (ι : A →+ (ZMod 3)[X])
    (hι : Function.Injective ι) (κ : (ZMod 3)[X] → A) (M i j k c : ℕ) (e : (ZMod 3)[X]) (he : e = 1 ∨ e = -1)
    (hc : i + j + k ≤ c + 1) (hM : c + 1 + i + j + 2 * k ≤ M)
    (hq : ∀ s : P k, e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2 ∈ P M)
    (hκ : ∀ p ∈ P M, ι (κ p) = p) (ψ : AddChar (A × A) ℂ) (v : P k × (P c ⊕ P (c + 1)) → A × A)
    (hv1 : ∀ q, ι (v q).1 = q.1)
    (hv2 : ∀ q, ι (v q).2 = h3_sv c q.2 - e * X ^ (i + j) * (q.1 : (ZMod 3)[X]) ^ 2) :
    ‖∑ q : P k × (P c ⊕ P (c + 1)), (((3 : ℂ) ^ k)⁻¹ *
      Sum.elim (fun _ => ((3 : ℂ) ^ c)⁻¹) (fun _ => -((3 : ℂ) ^ (c + 1))⁻¹) q.2) * ψ (v q)‖ ≤
      Real.sqrt ((3 : ℝ) ^ (c + 1 - (i + j + k)) / 3 ^ k) := by
  classical
  have hκ2 : ∀ s ∈ P M, ∀ t ∈ P M, κ (s + t) = κ s + κ t := fun s hs t ht => hι (by
    rw [map_add, hκ s hs, hκ t ht, hκ _ (Submodule.add_mem _ hs ht)])
  let α : (ZMod 3)[X] → ℂ := fun p => ψ (κ p, 0)
  let β : (ZMod 3)[X] → ℂ := fun p => ψ (0, κ p)
  have hα0 : ∀ s ∈ P M, ‖α s‖ = 1 := fun s hs => AddChar.norm_apply _ _
  have hβ0 : ∀ s ∈ P M, ‖β s‖ = 1 := fun s hs => AddChar.norm_apply _ _
  have hα : ∀ s ∈ P M, ∀ t ∈ P M, α (s + t) = α s * α t := fun s hs t ht => by
    simp only [α]
    rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero, hκ2 s hs t ht]
  have hβ : ∀ s ∈ P M, ∀ t ∈ P M, β (s + t) = β s * β t := fun s hs t ht => by
    simp only [β]
    rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero, hκ2 s hs t ht]
  have hsplit : ∀ q, ψ (v q) = α q.1 * β (-(e * X ^ (i + j) * (q.1 : (ZMod 3)[X]) ^ 2)) *
      β (h3_sv c q.2) := by
    intro q
    have h1 : (q.1 : (ZMod 3)[X]) ∈ P M := h3_P_mono (by omega) q.1.2
    have h2 := Submodule.neg_mem _ (hq q.1)
    have h3 : h3_sv c q.2 ∈ P M := by
      rcases q.2 with h | h
      · exact h3_P_mono (by omega) h.2
      · exact h3_P_mono (by omega) h.2
    rw [mul_assoc, ← hβ _ h2 _ h3]
    simp only [α, β]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    refine Prod.ext (hι ?_) (hι ?_)
    · rw [hv1, Prod.fst_add, add_zero, hκ _ h1]
    · rw [hv2, Prod.snd_add, zero_add, hκ _ (Submodule.add_mem _ h2 h3)]
      ring
  have hsum : ∑ q : P k × (P c ⊕ P (c + 1)), (((3 : ℂ) ^ k)⁻¹ *
      Sum.elim (fun _ => ((3 : ℂ) ^ c)⁻¹) (fun _ => -((3 : ℂ) ^ (c + 1))⁻¹) q.2) * ψ (v q) =
      (((3 : ℂ) ^ k)⁻¹ * ∑ s : P k, α s * β (- (e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2))) *
      (((3 : ℂ) ^ c)⁻¹ * ∑ h : P c, β h - ((3 : ℂ) ^ (c + 1))⁻¹ * ∑ h : P (c + 1), β h) := by
    rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hsplit, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h3_sv, ← Finset.mul_sum]
    ring
  have hone : ∀ a : ℕ, (∀ h ∈ P a, β h = 1) → ((3 : ℂ) ^ a)⁻¹ * ∑ h : P a, β h = 1 := by
    intro a ha
    have : ∀ h : P a, β h = 1 := fun h => ha h h.2
    simp only [this, Finset.sum_const, Finset.card_univ, h3_card, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ three_ne_zero)
  have hzero : ∀ a : ℕ, a ≤ M → (∃ h ∈ P a, β h ≠ 1) → ∑ h : P a, β h = 0 := by
    rintro a ha ⟨h, hh, hne⟩
    exact h3_charsum (H := P a) (fun h => β h)
      (fun s t => hβ _ (h3_P_mono ha s.2) _ (h3_P_mono ha t.2)) ⟨h, hh⟩ hne
  rw [hsum]
  by_cases h1 : ∀ h ∈ P c, β h = 1
  · by_cases h2 : ∀ h ∈ P (c + 1), β h = 1
    · rw [hone c h1, hone (c + 1) h2, sub_self, mul_zero, norm_zero]
      exact Real.sqrt_nonneg _
    · push Not at h2
      rw [hone c h1, hzero (c + 1) (by omega) h2, mul_zero, sub_zero, mul_one]
      exact gauss M i j k c e he hc α hα0 hα β hβ0 hβ hM h1 h2
  · push Not at h1
    have h2 : ∃ h ∈ P (c + 1), β h ≠ 1 := by
      obtain ⟨h, hh, hne⟩ := h1
      exact ⟨h, h3_P_mono (by omega) hh, hne⟩
    rw [hzero c (by omega) h1, hzero (c + 1) (by omega) h2, mul_zero, mul_zero, sub_zero, mul_zero,
      norm_zero]
    exact Real.sqrt_nonneg _


open Polynomial in
theorem h3_hom {G : Type} [Group G]
    (x y z : Multiplicative (ZMod 3)[X] →* G) (e : (ZMod 3)[X])
    (hxz : ∀ f g, x f * z g = z g * x f) (hyz : ∀ f g, y f * z g = z g * y f)
    (hxy : ∀ f g : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) =
      y (.ofAdd g) * x (.ofAdd f) * z (.ofAdd (e * f * g)))
    (i j : ℕ) (s t h h' : (ZMod 3)[X]) :
      x (.ofAdd (X ^ i * (s + t))) * y (.ofAdd (X ^ j * (s + t))) *
        z (.ofAdd (h + h' + e * X ^ (i + j) * (s + t) ^ 2)) =
      x (.ofAdd (X ^ i * s)) * y (.ofAdd (X ^ j * s)) *
        z (.ofAdd (h + e * X ^ (i + j) * s ^ 2)) *
      (x (.ofAdd (X ^ i * t)) * y (.ofAdd (X ^ j * t)) *
        z (.ofAdd (h' + e * X ^ (i + j) * t ^ 2))) := by
    rw [← h3_grp (x (.ofAdd (X ^ i * s))) (x (.ofAdd (X ^ i * t))) (y (.ofAdd (X ^ j * s)))
      (y (.ofAdd (X ^ j * t))) _ _ (z (.ofAdd (-(e * (X ^ i * t) * (X ^ j * s)))))
      (by rw [ofAdd_neg, map_inv, eq_mul_inv_iff_mul_eq, hxy]) (hxz _ _).symm (hyz _ _).symm
      (hyz _ _).symm]
    simp only [← map_mul, ← ofAdd_add]
    congr 3
    · ring_nf
    · ring_nf
    · linear_combination (e * X ^ (i + j) * s * t) * h3_three

open Polynomial in
theorem h3_W {G A : Type} [Group G] [AddCommGroup A] (ι : A →+ (ZMod 3)[X])
    (hι : Function.Injective ι)
    (x y z : Multiplicative (ZMod 3)[X] →* G) (e : (ZMod 3)[X])
    (hxz : ∀ f g, x f * z g = z g * x f) (hyz : ∀ f g, y f * z g = z g * y f)
    (hxy : ∀ f g : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) =
      y (.ofAdd g) * x (.ofAdd f) * z (.ofAdd (e * f * g)))
    (hinj : ∀ f g h : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) * z (.ofAdd h) = 1 →
      f = 0 ∧ g = 0 ∧ h = 0)
    (i j : ℕ) : ∃ W : Multiplicative (A × A) →* G, Function.Injective W ∧ ∀ v : A × A,
      W (.ofAdd v) = x (.ofAdd (X ^ i * ι v.1)) *
        y (.ofAdd (X ^ j * ι v.1)) *
        z (.ofAdd (ι v.2 + e * X ^ (i + j) * ι v.1 ^ 2)) := by
  have hX : ∀ n : ℕ, (X ^ n : (ZMod 3)[X]) ≠ 0 := fun n => pow_ne_zero _ Polynomial.X_ne_zero
  let W : Multiplicative (A × A) →* G := MonoidHom.mk'
    (fun v => x (.ofAdd (X ^ i * ι v.toAdd.1)) *
      y (.ofAdd (X ^ j * ι v.toAdd.1)) *
      z (.ofAdd (ι v.toAdd.2 + e * X ^ (i + j) * ι v.toAdd.1 ^ 2)))
    (fun v w => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]
      exact h3_hom x y z e hxz hyz hxy i j _ _ _ _)
  have hWinj : Function.Injective W := by
    refine (injective_iff_map_eq_one W).2 fun v hv => ?_
    obtain ⟨h1, -, h3⟩ := hinj _ _ _ hv
    have h4 : ι v.toAdd.1 = 0 := (mul_eq_zero.1 h1).resolve_left (hX i)
    rw [h4] at h3
    refine Multiplicative.toAdd.injective (Prod.ext (hι (h4.trans (map_zero ι).symm)) (hι ?_))
    simpa using h3
  exact ⟨W, hWinj, fun v => rfl⟩


open Polynomial in
theorem h3_hd {G : Type} [Group G] (x y z : Multiplicative (ZMod 3)[X] →* G) (i j k c : ℕ) :
    ∑ q : P k × (P c ⊕ P (c + 1)), (((3 : ℂ) ^ k)⁻¹ *
      Sum.elim (fun _ => ((3 : ℂ) ^ c)⁻¹) (fun _ => -((3 : ℂ) ^ (c + 1))⁻¹) q.2) •
        MonoidAlgebra.of ℂ G (x (.ofAdd (X ^ i * (q.1 : (ZMod 3)[X]))) *
      y (.ofAdd (X ^ j * (q.1 : (ZMod 3)[X]))) * z (.ofAdd (h3_sv c q.2))) =
      ((3 : ℂ) ^ k)⁻¹ • ∑ s : P k, MonoidAlgebra.of ℂ G (x (.ofAdd (X ^ i * (s : (ZMod 3)[X])))) *
        MonoidAlgebra.of ℂ G (y (.ofAdd (X ^ j * (s : (ZMod 3)[X])))) *
        (avg z c - avg z (c + 1)) := by
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h3_sv, map_mul, mul_smul,
      Finset.sum_neg_distrib,      ← Finset.smul_sum, ← Finset.mul_sum, neg_smul]
  unfold avg
  rw [mul_sub, mul_smul_comm, mul_smul_comm, ← sub_eq_add_neg]


open Polynomial in
theorem h3_hD {G : Type} [Group G] (x y z : Multiplicative (ZMod 3)[X] →* G)
    (hyz : ∀ f g, y f * z g = z g * y f) (a b c i j k : ℕ)
    (hx : ∀ s : P k, X ^ i * (s : (ZMod 3)[X]) ∈ P a)
    (hy : ∀ s : P k, X ^ j * (s : (ZMod 3)[X]) ∈ P b) :
 avg x a * avg z c * avg y b - avg x a * avg z (c + 1) * avg y b =
      avg x a * (((3 : ℂ) ^ k)⁻¹ • ∑ s : P k,
        MonoidAlgebra.of ℂ G (x (.ofAdd (X ^ i * (s : (ZMod 3)[X])))) *
        MonoidAlgebra.of ℂ G (y (.ofAdd (X ^ j * (s : (ZMod 3)[X])))) *
        (avg z c - avg z (c + 1))) * avg y b := by
    have h1 : ∀ s : P k, avg x a *
        (MonoidAlgebra.of ℂ G (x (.ofAdd (X ^ i * (s : (ZMod 3)[X])))) *
        MonoidAlgebra.of ℂ G (y (.ofAdd (X ^ j * (s : (ZMod 3)[X])))) *
        (avg z c - avg z (c + 1))) * avg y b =
        avg x a * (avg z c - avg z (c + 1)) * avg y b := by
      intro s
      have h2 := h3_avg_mul x a _ (hx s)
      have h3 := h3_mul_avg y b _ (hy s)
      have h4 : MonoidAlgebra.of ℂ G (y (.ofAdd (X ^ j * (s : (ZMod 3)[X])))) *
          (avg z c - avg z (c + 1)) = (avg z c - avg z (c + 1)) *
          MonoidAlgebra.of ℂ G (y (.ofAdd (X ^ j * (s : (ZMod 3)[X])))) := by
        rw [mul_sub, sub_mul, h3_avg_comm z c _ (fun f => hyz _ f),
          h3_avg_comm z (c + 1) _ (fun f => hyz _ f)]
      rw [mul_assoc (MonoidAlgebra.of ℂ G _), h4, ← mul_assoc, ← mul_assoc, h2, mul_assoc _ _ (avg y b), h3]
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl
      (fun s _ => h1 s), Finset.sum_const, Finset.card_univ, h3_card, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero _ three_ne_zero), one_smul, mul_sub, sub_mul]


open Polynomial in
theorem h3_model (M : ℕ) : ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A)
    (ι : A →+ (ZMod 3)[X]) (κ : (ZMod 3)[X] → A), Function.Injective ι ∧
    ∀ p ∈ P M, ι (κ p) = p := by
  classical
  exact ⟨P M, inferInstance, inferInstance, (P M).subtype.toAddMonoidHom,
    fun p => if h : p ∈ P M then ⟨p, h⟩ else 0, Subtype.val_injective,
    fun p hp => by
      change ((if h : p ∈ P M then (⟨p, h⟩ : P M) else 0 : P M) : (ZMod 3)[X]) = p
      rw [dif_pos hp]⟩

open Polynomial in
/-- Part C2: changing the central scale by one. -/
theorem central_step {G : Type} [Group G] (N : Seminorm ℂ (MonoidAlgebra ℂ G)) (hN : Adm N)
    (x y z : Multiplicative (ZMod 3)[X] →* G) (e : (ZMod 3)[X]) (he : e = 1 ∨ e = -1)
    (hxz : ∀ f g, x f * z g = z g * x f) (hyz : ∀ f g, y f * z g = z g * y f)
    (hxy : ∀ f g : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) =
      y (.ofAdd g) * x (.ofAdd f) * z (.ofAdd (e * f * g)))
    (hinj : ∀ f g h : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) * z (.ofAdd h) = 1 →
      f = 0 ∧ g = 0 ∧ h = 0)
    (a b c i j k : ℕ) (hia : i + k ≤ a) (hjb : j + k ≤ b) (hc : i + j + k ≤ c + 1) :
    N (avg x a * avg z c * avg y b - avg x a * avg z (c + 1) * avg y b) ≤
      Real.sqrt ((3 : ℝ) ^ (c + 1 - (i + j + k)) / 3 ^ k) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, c + 1 + i + j + 2 * k ≤ M := ⟨_, le_rfl⟩
  have hq : ∀ s : P k, e * X ^ (i + j) * (s : (ZMod 3)[X]) ^ 2 ∈ P M := fun s => by
    rw [sq, ← mul_assoc]
    exact h3_mem_M e he (by omega) s.2 s.2
  have hX : ∀ n : ℕ, (X ^ n : (ZMod 3)[X]) ≠ 0 := fun n => pow_ne_zero _ Polynomial.X_ne_zero
  have hshift : ∀ (n d : ℕ), n + k ≤ d → ∀ s : P k, X ^ n * (s : (ZMod 3)[X]) ∈ P d := by
    intro n d hd s
    by_cases hs : (s : (ZMod 3)[X]) = 0
    · rw [hs, mul_zero]; exact Submodule.zero_mem _
    · have h1 := Polynomial.mem_degreeLT.1 s.2
      rw [Polynomial.degree_eq_natDegree hs] at h1
      have h2 : (s : (ZMod 3)[X]).natDegree < k := by exact_mod_cast h1
      refine h3_mem_P ?_
      rw [Polynomial.natDegree_mul (hX n) hs, Polynomial.natDegree_X_pow]
      omega
  obtain ⟨A, _, _, ι, κ, hι, hκ⟩ := h3_model M
  obtain ⟨W, hWinj, hW⟩ := h3_W ι hι x y z e hxz hyz hxy hinj i j
  have hs1 : ∀ q : P k × (P c ⊕ P (c + 1)), (q.1 : (ZMod 3)[X]) ∈ P M :=
    fun q => h3_P_mono (by omega) q.1.2
  have hs2 : ∀ q : P k × (P c ⊕ P (c + 1)),
      h3_sv c q.2 - e * X ^ (i + j) * (q.1 : (ZMod 3)[X]) ^ 2 ∈ P M := by
    rintro ⟨s, h | h⟩
    · exact Submodule.sub_mem _ (h3_P_mono (by omega) h.2) (hq s)
    · exact Submodule.sub_mem _ (h3_P_mono (by omega) h.2) (hq s)
  obtain ⟨v, hv1, hv2⟩ : ∃ v : P k × (P c ⊕ P (c + 1)) → A × A,
      (∀ q, ι (v q).1 = q.1) ∧
      ∀ q, ι (v q).2 = h3_sv c q.2 - e * X ^ (i + j) * (q.1 : (ZMod 3)[X]) ^ 2 :=
    ⟨fun q => (κ q.1, κ (h3_sv c q.2 - e * X ^ (i + j) * (q.1 : (ZMod 3)[X]) ^ 2)),
      fun q => hκ _ (hs1 q), fun q => hκ _ (hs2 q)⟩
  have hmain := hN.abel (A × A) W hWinj (P k × (P c ⊕ P (c + 1))) v
    (fun q => ((3 : ℂ) ^ k)⁻¹ *
      Sum.elim (fun _ => ((3 : ℂ) ^ c)⁻¹) (fun _ => -((3 : ℂ) ^ (c + 1))⁻¹) q.2) _
    (fun ψ => h3_char ι hι κ M i j k c e he hc hM hq hκ ψ v hv1 hv2)
  have hWv : ∀ q, W (.ofAdd (v q)) = x (.ofAdd (X ^ i * (q.1 : (ZMod 3)[X]))) *
      y (.ofAdd (X ^ j * (q.1 : (ZMod 3)[X]))) *
      z (.ofAdd (h3_sv c q.2)) := by
    intro q
    rw [hW, hv1, hv2, sub_add_cancel]
  simp only [hWv, h3_hd] at hmain
  rw [h3_hD x y z hyz a b c i j k (hshift i a hia) (hshift j b hjb)]
  exact (h3_N_avg_avg N hN x y a b _).trans hmain



theorem h1_card_P (a : ℕ) : Fintype.card (P a) = 3 ^ a := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) a).toEquiv]
  simp [ZMod.card]

/-- A seminorm of an average is at most the maximum. -/
theorem h1_avg_bound {E : Type} [AddCommGroup E] [Module ℂ E] (N : Seminorm ℂ E) (a : ℕ)
    (F : P a → E) (r : ℝ) (h : ∀ s, N (F s) ≤ r) :
    N (((3 : ℂ) ^ a)⁻¹ • ∑ s, F s) ≤ r := by
  have h1 : N (∑ s, F s) ≤ 3 ^ a * r := by
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ r fun s _ => h s).trans ?_
    rw [Finset.card_univ, h1_card_P, nsmul_eq_mul]
    push_cast
    exact le_rfl
  rw [map_smul_eq_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  calc ((3 : ℝ) ^ a)⁻¹ * N (∑ s, F s) ≤ ((3 : ℝ) ^ a)⁻¹ * (3 ^ a * r) := by gcongr
    _ = r := by field_simp

/-- Multiplication by `μ` on either side does not increase `N`. -/
structure h1_Con {G : Type} [Group G] (N : Seminorm ℂ (MonoidAlgebra ℂ G))
    (μ : MonoidAlgebra ℂ G) : Prop where
  l : ∀ c, N (μ * c) ≤ N c
  r : ∀ c, N (c * μ) ≤ N c

theorem h1_Con.one {G : Type} [Group G] (N : Seminorm ℂ (MonoidAlgebra ℂ G)) : h1_Con N 1 :=
  ⟨fun c => by rw [one_mul], fun c => by rw [mul_one]⟩

theorem h1_Con.mul {G : Type} [Group G] {N : Seminorm ℂ (MonoidAlgebra ℂ G)}
    {μ ν : MonoidAlgebra ℂ G} (h : h1_Con N μ) (k : h1_Con N ν) : h1_Con N (μ * ν) :=
  ⟨fun c => by rw [mul_assoc]; exact (h.l _).trans (k.l _),
    fun c => by rw [← mul_assoc]; exact (k.r _).trans (h.r _)⟩

open Polynomial in
theorem h1_Con.avg {G : Type} [Group G] {N : Seminorm ℂ (MonoidAlgebra ℂ G)} (hN : Adm N)
    (x : Multiplicative (ZMod 3)[X] →* G) (a : ℕ) : h1_Con N (avg x a) := by
  constructor <;> intro c <;> unfold L2S.avg
  · rw [smul_mul_assoc, Finset.sum_mul]
    refine h1_avg_bound N a _ _ fun s => ?_
    have h := hN.trans (x (.ofAdd (s : (ZMod 3)[X]))) 1 c
    rwa [map_one, mul_one] at h
  · rw [mul_smul_comm, Finset.mul_sum]
    refine h1_avg_bound N a _ _ fun s => ?_
    have h := hN.trans 1 (x (.ofAdd (s : (ZMod 3)[X]))) c
    rwa [map_one, one_mul] at h

theorem h1_ctx {G : Type} [Group G] {N : Seminorm ℂ (MonoidAlgebra ℂ G)}
    {μ ν : MonoidAlgebra ℂ G} (h : h1_Con N μ) (k : h1_Con N ν) (A B : MonoidAlgebra ℂ G) :
    N (μ * A * ν - μ * B * ν) ≤ N (A - B) := by
  rw [← sub_mul, ← mul_sub]
  exact (k.r _).trans (h.l _)

open Polynomial in
/-- The data of a Heisenberg triple. -/
structure h1_T {G : Type} [Group G] (x y z : Multiplicative (ZMod 3)[X] →* G)
    (e : (ZMod 3)[X]) : Prop where
  he : e = 1 ∨ e = -1
  xz : ∀ f g, x f * z g = z g * x f
  yz : ∀ f g, y f * z g = z g * y f
  xy : ∀ f g : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) =
      y (.ofAdd g) * x (.ofAdd f) * z (.ofAdd (e * f * g))
  inj : ∀ f g h : (ZMod 3)[X], x (.ofAdd f) * y (.ofAdd g) * z (.ofAdd h) = 1 →
      f = 0 ∧ g = 0 ∧ h = 0

open Polynomial in
theorem h1_of_mul_avg {G : Type} [Group G] (z : Multiplicative (ZMod 3)[X] →* G) (q : ℕ)
    (h : (ZMod 3)[X]) (hh : h ∈ P q) :
    MonoidAlgebra.of ℂ G (z (.ofAdd h)) * avg z q = avg z q := by
  unfold avg
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft (⟨h, hh⟩ : P q)) _ _ fun s => ?_
  rw [← map_mul, ← map_mul, ← ofAdd_add]
  rfl

open Polynomial in
theorem h1_avg_comm {G : Type} [Group G] (x z : Multiplicative (ZMod 3)[X] →* G)
    (h : ∀ f g, x f * z g = z g * x f) (a b : ℕ) : avg x a * avg z b = avg z b * avg x a := by
  unfold avg
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((3 : ℂ) ^ a)⁻¹, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.sum_comm]
  simp only [← map_mul, h]

open Polynomial in
theorem h1_mem_P_mul {a b q : ℕ} (hab : a + b ≤ q + 1) {e : (ZMod 3)[X]} (he : e = 1 ∨ e = -1)
    {f g : (ZMod 3)[X]} (hf : f ∈ P a) (hg : g ∈ P b) : e * f * g ∈ P q := by
  have h : f * g ∈ P q := by
    rw [Polynomial.mem_degreeLT] at hf hg ⊢
    by_cases h0 : f = 0
    · simp [h0]
    by_cases h1 : g = 0
    · simp [h1]
    rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hf
    rw [Polynomial.degree_eq_natDegree h1, Nat.cast_lt] at hg
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0,
      Polynomial.degree_eq_natDegree h1, ← Nat.cast_add, Nat.cast_lt]
    omega
  rcases he with rfl | rfl
  · rwa [one_mul]
  · rw [neg_one_mul, neg_mul]
    exact neg_mem h

/-- The exact switch. -/
theorem h1_switch {G : Type} [Group G] {x y z : Multiplicative (Polynomial (ZMod 3)) →* G}
    {e : Polynomial (ZMod 3)} (t : h1_T x y z e) {a b q : ℕ} (hab : a + b ≤ q + 1) :
    avg x a * avg z q * avg y b = avg y b * avg z q * avg x a := by
  have key : ∀ (s : P a) (r : P b),
      MonoidAlgebra.of ℂ G (x (.ofAdd (s : Polynomial (ZMod 3)))) *
        MonoidAlgebra.of ℂ G (y (.ofAdd (r : Polynomial (ZMod 3)))) * avg z q =
      MonoidAlgebra.of ℂ G (y (.ofAdd (r : Polynomial (ZMod 3)))) *
        MonoidAlgebra.of ℂ G (x (.ofAdd (s : Polynomial (ZMod 3)))) * avg z q := by
    intro s r
    rw [← map_mul, t.xy, map_mul, map_mul, mul_assoc _ _ (avg z q),
      h1_of_mul_avg z q _ (h1_mem_P_mul hab t.he s.2 r.2)]
  rw [mul_assoc, ← h1_avg_comm y z t.yz, ← mul_assoc, mul_assoc (avg y b),
    ← h1_avg_comm x z t.xz, ← mul_assoc]
  generalize avg z q = Z at key ⊢
  unfold avg
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((3 : ℂ) ^ a)⁻¹, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.sum_comm]
  simp only [smul_mul_assoc, Finset.sum_mul, key]


open Polynomial in
/-- Elementary matrices. -/
noncomputable def h1_x (i j : Fin 3) (h : i ≠ j) :
    Multiplicative (ZMod 3)[X] →* Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)[X] where
  toFun f := ⟨Matrix.transvection i j f.toAdd, Matrix.det_transvection_of_ne i j h _⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.transvection_zero i j
  map_mul' f g := by
    apply Subtype.ext
    exact (Matrix.transvection_mul_transvection_same i j h _ _).symm

theorem h1_x_coe (i j : Fin 3) (h : i ≠ j) (f : Multiplicative (Polynomial (ZMod 3))) :
    (h1_x i j h f : Matrix (Fin 3) (Fin 3) (Polynomial (ZMod 3))) =
      1 + Matrix.single i j f.toAdd := rfl

theorem h1_x_T {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    h1_T (h1_x i j hij) (h1_x j k hjk) (h1_x i k hik) 1 where
  he := Or.inl rfl
  xz f g := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, h1_x_coe, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm]
    abel
  yz f g := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, h1_x_coe, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm]
    abel
  xy f g := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, h1_x_coe, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_mul_single_same, toAdd_ofAdd,
      zero_mul]
    abel
  inj f g h H := by
    have H1 := congrArg Subtype.val H
    simp only [Matrix.SpecialLinearGroup.coe_mul, h1_x_coe, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_mul_single_same, toAdd_ofAdd,
      Matrix.SpecialLinearGroup.coe_one] at H1
    have e1 := congrFun (congrFun H1 i) j
    have e2 := congrFun (congrFun H1 j) k
    have e3 := congrFun (congrFun H1 i) k
    simp [hij, hjk, hik, hij.symm, hjk.symm] at e1 e2 e3
    subst e1 e2
    simpa using e3

theorem h1_T.symm {G : Type} [Group G] {x y z : Multiplicative (Polynomial (ZMod 3)) →* G}
    {e : Polynomial (ZMod 3)} (t : h1_T x y z e) : h1_T y x z (-e) where
  he := by rcases t.he with rfl | rfl <;> simp
  xz := t.yz
  yz := t.xz
  xy f g := by
    rw [t.xy, mul_assoc, mul_assoc, ← map_mul, ← ofAdd_add]
    have : e * g * f + -e * f * g = 0 := by ring
    rw [this, ofAdd_zero, map_one, mul_one]
  inj f g h H := by
    have h1 : y (.ofAdd f) * x (.ofAdd g) =
        x (.ofAdd g) * y (.ofAdd f) * z (.ofAdd (-e * g * f)) := by
      rw [t.xy, mul_assoc, mul_assoc, ← map_mul, ← ofAdd_add]
      have : e * g * f + -e * g * f = 0 := by ring
      rw [this, ofAdd_zero, map_one, mul_one]
    rw [h1, mul_assoc, ← map_mul, ← ofAdd_add] at H
    obtain ⟨rfl, rfl, h3⟩ := t.inj _ _ _ H
    exact ⟨rfl, rfl, by simpa using h3⟩

/-- The cost of one change of scale. -/
noncomputable def h1_R (n : ℕ) : ℝ := 3 * (Real.sqrt 3)⁻¹ ^ n

theorem h1_cost {d k n : ℕ} (hd : d ≤ 2) (hk : n ≤ k) :
    Real.sqrt ((3 : ℝ) ^ d / 3 ^ k) ≤ h1_R n := by
  unfold h1_R
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h : (3 * (Real.sqrt 3)⁻¹ ^ n) ^ 2 = (3 : ℝ) ^ 2 / 3 ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow,
      div_eq_mul_inv]
  rw [h]
  have h1 : (3 : ℝ) ^ d ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hd
  have h2 : (3 : ℝ) ^ n ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  gcongr

theorem h1_tri {E : Type} [AddCommGroup E] [Module ℂ E] (N : Seminorm ℂ E) {a b c : E} {r s : ℝ}
    (h : N (a - b) ≤ r) (k : N (b - c) ≤ s) : N (a - c) ≤ r + s := by
  rw [← sub_add_sub_cancel a b c]
  exact (map_add_le_add N _ _).trans (add_le_add h k)

theorem h1_chain {G : Type} [Group G] {N : Seminorm ℂ (MonoidAlgebra ℂ G)} (hN : Adm N)
    {x y z : Multiplicative (Polynomial (ZMod 3)) →* G} {e : Polynomial (ZMod 3)}
    (t : h1_T x y z e) (n a b c0 c1 : ℕ) (h01 : c0 ≤ c1)
    (h : ∀ c, c0 ≤ c → c < c1 → ∃ i j k, i + k ≤ a ∧ j + k ≤ b ∧ i + j + k ≤ c + 1 ∧
      c + 1 - (i + j + k) ≤ 2 ∧ n ≤ k) :
    N (avg x a * avg z c0 * avg y b - avg x a * avg z c1 * avg y b) ≤
      ((c1 : ℝ) - c0) * h1_R n := by
  induction c1, h01 using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    have h1 := ih fun c' h1 h2 => h c' h1 (by omega)
    obtain ⟨i, j, k, hi, hj, hijk, hd, hk⟩ := h c hc (by omega)
    have h2 := (central_step N hN x y z e t.he t.xz t.yz t.xy t.inj a b c i j k hi hj hijk).trans
      (h1_cost hd hk)
    refine (h1_tri N h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

theorem h1_step {G : Type} [Group G] {N : Seminorm ℂ (MonoidAlgebra ℂ G)} (hN : Adm N)
    {x y z : Multiplicative (Polynomial (ZMod 3)) →* G} {e : Polynomial (ZMod 3)}
    (t : h1_T x y z e) {μ ν : MonoidAlgebra ℂ G} (hμ : h1_Con N μ) (hν : h1_Con N ν)
    (n a b c0 c1 : ℕ) (h01 : c0 ≤ c1)
    (h : ∀ c, c0 ≤ c → c < c1 → ∃ i j k, i + k ≤ a ∧ j + k ≤ b ∧ i + j + k ≤ c + 1 ∧
      c + 1 - (i + j + k) ≤ 2 ∧ n ≤ k) {W W' : MonoidAlgebra ℂ G}
    (hW : W = μ * (avg x a * avg z c0 * avg y b) * ν)
    (hW' : W' = μ * (avg x a * avg z c1 * avg y b) * ν) :
    N (W - W') ≤ ((c1 : ℝ) - c0) * h1_R n := by
  rw [hW, hW']
  exact (h1_ctx hμ hν _ _).trans (h1_chain hN t n a b c0 c1 h01 h)

/-- The path from `P_n` to `Q_m`. -/
theorem h1_path {G : Type} [Group G] {N : Seminorm ℂ (MonoidAlgebra ℂ G)} (hN : Adm N)
    {x12 x13 x23 x21 x31 x32 : Multiplicative (Polynomial (ZMod 3)) →* G}
    {e1 e2 e3 e4 e5 e6 : Polynomial (ZMod 3)}
    (t1 : h1_T x12 x23 x13 e1) (t2 : h1_T x13 x21 x23 e2) (t3 : h1_T x23 x31 x21 e3)
    (t4 : h1_T x21 x32 x31 e4) (t5 : h1_T x13 x32 x12 e5) (t6 : h1_T x12 x31 x32 e6)
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hm : m ≤ n + 1) :
    N (avg x12 n * avg x13 (2 * n) * avg x23 (2 * n) * avg x21 (2 * n) * avg x31 (2 * n) *
        avg x32 n -
      avg x23 m * avg x13 (2 * m) * avg x12 (2 * m) * avg x32 (2 * m) * avg x31 (2 * m) *
        avg x21 m) ≤ (4 * (n : ℝ) + 6) * h1_R n := by
  have C := fun (x : Multiplicative (Polynomial (ZMod 3)) →* G) (a : ℕ) => h1_Con.avg hN x a
  have s1 := h1_step hN t1 (h1_Con.one N) ((C x21 (2 * n)).mul ((C x31 (2 * n)).mul (C x32 n)))
    n n (2 * n) (2 * n) (2 * m) (by omega)
    (fun c h1 h2 => ⟨0, n, n, by omega, by omega, by omega, by omega, by omega⟩)
    (W := avg x12 n * avg x13 (2 * n) * avg x23 (2 * n) * avg x21 (2 * n) * avg x31 (2 * n) *
        avg x32 n)
    (W' := avg x12 n * avg x13 (2 * m) * avg x23 (2 * n) * avg x21 (2 * n) * avg x31 (2 * n) *
        avg x32 n)
    (by simp only [mul_assoc, one_mul]) (by simp only [mul_assoc, one_mul])
  have s2 := h1_step hN t4 ((C x12 n).mul ((C x13 (2 * m)).mul (C x23 (2 * n)))) (h1_Con.one N)
    n (2 * n) n (2 * n) (2 * m) (by omega)
    (fun c h1 h2 => ⟨n, 0, n, by omega, by omega, by omega, by omega, by omega⟩)
    (W := avg x12 n * avg x13 (2 * m) * avg x23 (2 * n) * avg x21 (2 * n) * avg x31 (2 * n) *
        avg x32 n)
    (W' := avg x12 n * avg x13 (2 * m) * avg x23 (2 * n) * avg x21 (2 * n) * avg x31 (2 * m) *
        avg x32 n)
    (by simp only [mul_assoc, mul_one]) (by simp only [mul_assoc, mul_one])
  have s3 := h1_step hN t2 (C x12 n) ((C x31 (2 * m)).mul (C x32 n))
    n (2 * m) (2 * n) m (2 * n) (by omega)
    (fun c h1 h2 => ⟨c + 1 - m, 0, m, by omega, by omega, by omega, by omega, by omega⟩)
    (W := avg x12 n * avg x13 (2 * m) * avg x23 m * avg x21 (2 * n) * avg x31 (2 * m) *
        avg x32 n)
    (W' := avg x12 n * avg x13 (2 * m) * avg x23 (2 * n) * avg x21 (2 * n) * avg x31 (2 * m) *
        avg x32 n)
    (by simp only [mul_assoc]) (by simp only [mul_assoc])
  have s4 := h1_step hN t3 ((C x12 n).mul (C x13 (2 * m))) (C x32 n)
    n m (2 * m) m (2 * n) (by omega)
    (fun c h1 h2 => ⟨0, c + 1 - m, m, by omega, by omega, by omega, by omega, by omega⟩)
    (W := avg x12 n * avg x13 (2 * m) * avg x23 m * avg x21 m * avg x31 (2 * m) * avg x32 n)
    (W' := avg x12 n * avg x13 (2 * m) * avg x23 m * avg x21 (2 * n) * avg x31 (2 * m) *
        avg x32 n)
    (by simp only [mul_assoc]) (by simp only [mul_assoc])
  have s5 : avg x12 n * avg x13 (2 * m) * avg x23 m * avg x21 m * avg x31 (2 * m) * avg x32 n =
      avg x23 m * avg x13 (2 * m) * avg x12 n * avg x32 n * avg x31 (2 * m) * avg x21 m := by
    rw [h1_switch t1 (by omega : n + m ≤ 2 * m + 1), mul_assoc (_ * _ * _) (avg x21 m) _,
      mul_assoc (_ * _ * _) (_ * _) _, h1_switch t4 (by omega : m + n ≤ 2 * m + 1)]
    simp only [mul_assoc]
  have s6 := h1_step hN t5 (C x23 m) ((C x31 (2 * m)).mul (C x21 m))
    n (2 * m) n n (2 * m) (by omega)
    (fun c h1 h2 => ⟨c + 1 - n, 0, n, by omega, by omega, by omega, by omega, by omega⟩)
    (W := avg x23 m * avg x13 (2 * m) * avg x12 n * avg x32 n * avg x31 (2 * m) * avg x21 m)
    (W' := avg x23 m * avg x13 (2 * m) * avg x12 (2 * m) * avg x32 n * avg x31 (2 * m) *
        avg x21 m)
    (by simp only [mul_assoc]) (by simp only [mul_assoc])
  have s7 := h1_step hN t6 ((C x23 m).mul (C x13 (2 * m))) (C x21 m)
    n (2 * m) (2 * m) n (2 * m) (by omega)
    (fun c h1 h2 => ⟨c + 1 - n, 0, n, by omega, by omega, by omega, by omega, by omega⟩)
    (W := avg x23 m * avg x13 (2 * m) * avg x12 (2 * m) * avg x32 n * avg x31 (2 * m) *
        avg x21 m)
    (W' := avg x23 m * avg x13 (2 * m) * avg x12 (2 * m) * avg x32 (2 * m) * avg x31 (2 * m) *
        avg x21 m)
    (by simp only [mul_assoc]) (by simp only [mul_assoc])
  rw [map_sub_rev] at s3 s4
  rw [← s5] at s6
  refine (h1_tri N (h1_tri N (h1_tri N (h1_tri N (h1_tri N s1 s2) s3) s4) s6) s7).trans ?_
  have hR : 0 ≤ h1_R n := by unfold h1_R; positivity
  have hm' : (m : ℝ) ≤ n + 1 := by exact_mod_cast hm
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hR
  push_cast
  linarith

theorem h1_avg_mul_coeff {G : Type} [Group G] (x : Multiplicative (Polynomial (ZMod 3)) →* G)
    (a : ℕ) (μ : MonoidAlgebra ℂ G) (g : G) : (avg x a * μ).coeff g =
      ((3 : ℂ) ^ a)⁻¹ • ∑ s : P a, μ.coeff ((x (.ofAdd (s : Polynomial (ZMod 3))))⁻¹ * g) := by
  unfold avg
  rw [smul_mul_assoc, Finset.sum_mul]
  simp

/-- The `ℓ¹` norm is at most one. -/
def h1_B {G : Type} [Group G] (μ : MonoidAlgebra ℂ G) : Prop :=
  ∀ S : Finset G, ∑ g ∈ S, ‖μ.coeff g‖ ≤ 1

theorem h1_B_one {G : Type} [Group G] : h1_B (1 : MonoidAlgebra ℂ G) := by
  classical
  intro S
  simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, apply_ite,
    norm_one, norm_zero, Finset.sum_ite_eq]
  split_ifs <;> norm_num

theorem h1_B_avg {G : Type} [Group G] (x : Multiplicative (Polynomial (ZMod 3)) →* G)
    (a : ℕ) {μ : MonoidAlgebra ℂ G} (h : h1_B μ) : h1_B (avg x a * μ) := by
  intro S
  have h1 : ∀ g ∈ S, ‖(avg x a * μ).coeff g‖ ≤ ((3 : ℝ) ^ a)⁻¹ *
      ∑ s : P a, ‖μ.coeff ((x (.ofAdd (s : Polynomial (ZMod 3))))⁻¹ * g)‖ := by
    intro g _
    rw [h1_avg_mul_coeff, norm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
    gcongr
    exact norm_sum_le _ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ s : P a, ∑ g ∈ S, ‖μ.coeff ((x (.ofAdd (s : Polynomial (ZMod 3))))⁻¹ * g)‖
      ≤ 3 ^ a := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s _ => ?_).trans ?_
    · have := h (S.map (mulLeftEmbedding (x (.ofAdd (s : Polynomial (ZMod 3))))⁻¹))
      rwa [Finset.sum_map] at this
    · rw [Finset.card_univ, h1_card_P]
      simp
  calc ((3 : ℝ) ^ a)⁻¹ * _ ≤ ((3 : ℝ) ^ a)⁻¹ * 3 ^ a := by gcongr
    _ = 1 := by field_simp

theorem h1_sup {G : Type} [Group G] (x : Multiplicative (Polynomial (ZMod 3)) →* G)
    (hx : Function.Injective x) (a : ℕ) {μ : MonoidAlgebra ℂ G} (h : h1_B μ) (g : G) :
    ‖(avg x a * μ).coeff g‖ ≤ ((3 : ℝ) ^ a)⁻¹ := by
  rw [h1_avg_mul_coeff, norm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
  refine mul_le_of_le_one_right (by positivity) ((norm_sum_le _ _).trans ?_)
  let f : P a ↪ G := ⟨fun s => (x (.ofAdd (s : Polynomial (ZMod 3))))⁻¹ * g, fun s t hst => by
    simpa using hx (inv_injective (mul_right_cancel hst))⟩
  have := h (Finset.univ.map f)
  rwa [Finset.sum_map] at this

theorem h1_sq {G : Type} [Group G] {c : MonoidAlgebra ℂ G} (h : h1_B c) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ g, ‖c.coeff g‖ ≤ r) : c.coeff.sum (fun _ a => ‖a‖ ^ 2) ≤ r := by
  unfold Finsupp.sum
  calc ∑ g ∈ c.coeff.support, ‖c.coeff g‖ ^ 2 ≤ ∑ g ∈ c.coeff.support, r * ‖c.coeff g‖ := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hs g) (norm_nonneg _)
    _ = r * ∑ g ∈ c.coeff.support, ‖c.coeff g‖ := by rw [Finset.mul_sum]
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (h _) hr
    _ = r := mul_one r

/-- The augmentation. -/
noncomputable def h1_aug (G : Type) [Group G] : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ G 1

theorem h1_aug_apply {G : Type} [Group G] (c : MonoidAlgebra ℂ G) :
    h1_aug G c = c.coeff.sum fun _ a => a := by
  simp [h1_aug, MonoidAlgebra.lift_apply]

theorem h1_aug_avg {G : Type} [Group G] (x : Multiplicative (Polynomial (ZMod 3)) →* G) (a : ℕ) :
    h1_aug G (avg x a) = 1 := by
  unfold avg h1_aug
  rw [map_smul, map_sum]
  simp only [MonoidAlgebra.lift_of, MonoidHom.one_apply, Finset.sum_const, Finset.card_univ,
    h1_card_P, nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))

/-- The words `Q_m` in `SL₃(𝔽₃[t])`. -/
noncomputable def h1_Q (m : ℕ) :
    MonoidAlgebra ℂ (Matrix.SpecialLinearGroup (Fin 3) (Polynomial (ZMod 3))) :=
  avg (h1_x 1 2 (by decide)) m * avg (h1_x 0 2 (by decide)) (2 * m) *
    avg (h1_x 0 1 (by decide)) (2 * m) * avg (h1_x 2 1 (by decide)) (2 * m) *
    avg (h1_x 2 0 (by decide)) (2 * m) * avg (h1_x 1 0 (by decide)) m

theorem h1_x_injective (i j : Fin 3) (h : i ≠ j) : Function.Injective (h1_x i j h) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have h1 := congrFun (congrFun (congrArg Subtype.val hf) i) j
  rw [h1_x_coe] at h1
  simp [h] at h1
  exact h1

/-- Part C3: the averages in `SL₃(𝔽₃[t])`. -/
theorem exists_averages : ∃ (G : Type) (_ : Group G) (Q : ℕ → MonoidAlgebra ℂ G) (C : ℝ),
    (∀ N : Seminorm ℂ (MonoidAlgebra ℂ G), Adm N → ∀ n : ℕ,
      N (Q (n + 1) - Q n) ≤ C * ((n : ℝ) + 1) * (Real.sqrt 3)⁻¹ ^ n) ∧
    (∀ n, (Q n).coeff.sum (fun _ a => a) = 1) ∧
    (∀ n, (Q n).coeff.sum (fun _ a => ‖a‖ ^ 2) ≤ (3⁻¹ : ℝ) ^ n) := by
  refine ⟨Matrix.SpecialLinearGroup (Fin 3) (Polynomial (ZMod 3)), inferInstance,
    fun n => h1_Q (n + 1), 60, fun N hN n => ?_, fun n => ?_, fun n => ?_⟩
  · have H := fun m => h1_path hN
      (h1_x_T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      (h1_x_T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)).symm
      (h1_x_T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide))
      (h1_x_T (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)).symm
      (h1_x_T (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide))
      (h1_x_T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).symm
      (n + 1) m (by omega)
    have H1 := H (n + 1 + 1) (by omega) (by omega)
    have H2 := H (n + 1) (by omega) (by omega)
    rw [map_sub_rev] at H1
    refine (h1_tri N H1 H2).trans ?_
    unfold h1_R
    have h3 : (Real.sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Real.le_sqrt] <;> norm_num)
    have h4 : (0 : ℝ) ≤ (Real.sqrt 3)⁻¹ ^ n := by positivity
    have h5 : (Real.sqrt 3)⁻¹ ^ (n + 1) ≤ (Real.sqrt 3)⁻¹ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right h4 h3
    have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    calc _ = (24 * (n : ℝ) + 60) * (Real.sqrt 3)⁻¹ ^ (n + 1) := by ring
      _ ≤ (24 * (n : ℝ) + 60) * (Real.sqrt 3)⁻¹ ^ n := by gcongr
      _ ≤ 60 * ((n : ℝ) + 1) * (Real.sqrt 3)⁻¹ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ h4
        linarith
  · rw [← h1_aug_apply]
    unfold h1_Q
    simp only [map_mul, h1_aug_avg, mul_one]
  · have hB := h1_B_avg (h1_x 0 2 (by decide)) (2 * (n + 1))
      (h1_B_avg (h1_x 0 1 (by decide)) (2 * (n + 1))
      (h1_B_avg (h1_x 2 1 (by decide)) (2 * (n + 1))
      (h1_B_avg (h1_x 2 0 (by decide)) (2 * (n + 1))
      (h1_B_avg (h1_x 1 0 (by decide)) (n + 1) h1_B_one))))
    rw [mul_one] at hB
    have key := h1_sq (h1_B_avg (h1_x 1 2 (by decide)) (n + 1) hB) (by positivity)
      (h1_sup _ (h1_x_injective 1 2 (by decide)) _ hB)
    simp only [← mul_assoc] at key
    refine key.trans ?_
    rw [← inv_pow, pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem h3_pair_sub {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) (T : A →L[ℂ] A) (c d : MonoidAlgebra ℂ G) :
    pair u f T (c - d) = pair u f T c - pair u f T d := by
  unfold pair
  rw [MonoidAlgebra.coeff_sub]
  exact Finsupp.sum_sub_index fun g a b => sub_mul _ _ _

theorem h3_pair_sub_op {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) (S T : A →L[ℂ] A) (c : MonoidAlgebra ℂ G) :
    pair u f (S - T) c = pair u f S c - pair u f T c := by
  unfold pair Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [mul_sub]

theorem h3_pair_sum_op {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) {I : Type} [Fintype I] (T : I → A →L[ℂ] A) (c : MonoidAlgebra ℂ G) :
    pair u f (∑ i, T i) c = ∑ i, pair u f (T i) c := by
  unfold pair Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  change c.coeff g * f g ((∑ i, T i) (u g : A)) = ∑ i, c.coeff g * f g (T i (u g : A))
  rw [_root_.sum_apply, map_sum, Finset.mul_sum]

theorem h3_norm_u {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (g : G) : ‖(u g : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (u g : A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary (u g)).le

theorem h3_rank_one {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ)
    (hbessel : ∀ (z : A) (s : Finset G), ∑ g ∈ s, ‖f g z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (c : MonoidAlgebra ℂ G) (d : ℝ) (hsq : c.coeff.sum (fun _ a => ‖a‖ ^ 2) ≤ d)
    (ψ : A →L[ℂ] ℂ) (z : A) :
    ‖pair u f (ψ.smulRight z) c‖ ≤ ‖ψ‖ * (Real.sqrt d * ‖z‖) := by
  unfold pair Finsupp.sum
  unfold Finsupp.sum at hsq
  calc _ ≤ ∑ g ∈ c.coeff.support, ‖ψ‖ * (‖c.coeff g‖ * ‖f g z‖) := by
        refine norm_sum_le_of_le _ fun g _ => ?_
        change ‖c.coeff g * f g ((ψ.smulRight z) (u g : A))‖ ≤ _
        rw [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, norm_mul, norm_mul]
        have h1 : ‖ψ (u g : A)‖ ≤ ‖ψ‖ :=
          (ψ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (h3_norm_u u g))
        calc _ ≤ ‖c.coeff g‖ * (‖ψ‖ * ‖f g z‖) := by gcongr
          _ = _ := by ring
    _ = ‖ψ‖ * ∑ g ∈ c.coeff.support, ‖c.coeff g‖ * ‖f g z‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
          (norm_nonneg _)
        refine mul_le_mul (Real.sqrt_le_sqrt hsq) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact (Real.sqrt_le_sqrt (hbessel z _)).trans (Real.sqrt_sq (norm_nonneg _)).le

theorem h3_rank {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ)
    (hbessel : ∀ (z : A) (s : Finset G), ∑ g ∈ s, ‖f g z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (Q : ℕ → MonoidAlgebra ℂ G) (δ : ℕ → ℝ)
    (hsq : ∀ n, (Q n).coeff.sum (fun _ a => ‖a‖ ^ 2) ≤ δ n)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (T : A →L[ℂ] A) (hT : FiniteDimensional ℂ (LinearMap.range (T : A →ₗ[ℂ] A))) :
    Filter.Tendsto (fun n => pair u f T (Q n)) Filter.atTop (nhds 0) := by
  let R := LinearMap.range (T : A →ₗ[ℂ] A)
  let b := Module.finBasis ℂ R
  let T' : A →L[ℂ] R := T.codRestrict R (fun a => ⟨a, rfl⟩)
  let coord (i : Fin (Module.finrank ℂ R)) : A →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).comp T'
  have hdecomp : T = ∑ i, (coord i).smulRight (b i : A) := by
    ext a
    have hb := congrArg R.subtype (b.sum_repr (T' a))
    rw [map_sum] at hb
    change _ = T a at hb
    simpa [coord, Module.Basis.coord_apply] using hb.symm
  have h3 : ∀ n, pair u f T (Q n) = ∑ i, pair u f ((coord i).smulRight (b i : A)) (Q n) :=
    fun n => (congrArg (fun S => pair u f S (Q n)) hdecomp).trans (h3_pair_sum_op u f _ _)
  have h1 : Filter.Tendsto (fun n => Real.sqrt (δ n)) Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hδ
    rwa [Real.sqrt_zero] at this
  have h4 : ∀ i, Filter.Tendsto (fun n => pair u f ((coord i).smulRight (b i : A)) (Q n))
      Filter.atTop (nhds 0) := by
    intro i
    refine squeeze_zero_norm
      (fun n => h3_rank_one u f hbessel (Q n) (δ n) (hsq n) (coord i) (b i : A)) ?_
    have h2 := (h1.mul_const ‖(b i : A)‖).const_mul ‖coord i‖
    rwa [zero_mul, mul_zero] at h2
  have h5 := tendsto_finsetSum Finset.univ fun i _ => h4 i
  rw [Finset.sum_const_zero] at h5
  exact h5.congr fun n => (h3 n).symm

theorem h3_compact {A : Type} [CStarAlgebra A] (k : ℕ → ℕ) (y : (n : ℕ) → Fin (k n) → A) :
    IsCompact (insert 0 (Set.range fun p : (Σ n, Fin (k n)) =>
      ((((p.1 : ℝ) + 1) * ‖y p.1 p.2‖)⁻¹ : ℝ) • y p.1 p.2)) := by
  refine Filter.Tendsto.isCompact_insert_range_of_cofinite ?_
  have h1 : Filter.Tendsto (fun p : (Σ n, Fin (k n)) => p.1) Filter.cofinite Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]
    refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun n => ?_
    refine Set.Finite.to_subtype ((Set.finite_range fun i : Fin (k n) =>
      (⟨n, i⟩ : Σ n, Fin (k n))).subset ?_)
    rintro ⟨m, i⟩ rfl
    exact ⟨i, rfl⟩
  refine squeeze_zero_norm (fun p => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp h1)
  change _ ≤ 1 / ((p.1 : ℝ) + 1)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv, mul_assoc, one_div]
  exact mul_le_of_le_one_right (by positivity) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))

theorem h3_small {A : Type} [CStarAlgebra A] (S : A →L[ℂ] A) (y : A) (n : ℕ) (ε : ℝ)
    (h : ‖S (((((n : ℝ) + 1) * ‖y‖)⁻¹ : ℝ) • y)‖ ≤ ε) : ‖S y‖ ≤ ((n : ℝ) + 1) * ‖y‖ * ε := by
  by_cases hy : y = 0
  · simp [hy]
  have hp : 0 < ((n : ℝ) + 1) * ‖y‖ := by
    have := norm_pos_iff.2 hy
    positivity
  rw [ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  calc ‖S y‖ = ((n : ℝ) + 1) * ‖y‖ * ((((n : ℝ) + 1) * ‖y‖)⁻¹ * ‖S y‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

/-- Part D. -/
theorem no_ap {G : Type} [Group G] {A : Type} [CStarAlgebra A] (u : G →* unitary A)
    (f : G → A →L[ℂ] ℂ) (N : Seminorm ℂ (MonoidAlgebra ℂ G))
    (hf1 : ∀ g, f g (u g : A) = 1) (hf0 : ∀ g h, g ≠ h → f g (u h : A) = 0)
    (hbessel : ∀ (z : A) (s : Finset G), ∑ g ∈ s, ‖f g z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (hdec : ∀ (c : MonoidAlgebra ℂ G) (r : ℝ), N c < r →
        ∃ (n : ℕ) (φ : Fin n → A →L[ℂ] ℂ) (y : Fin n → A),
          (∀ T : A →L[ℂ] A, pair u f T c = ∑ i, φ i (T (y i))) ∧ ∑ i, ‖φ i‖ * ‖y i‖ < r)
    (Q : ℕ → MonoidAlgebra ℂ G) (r : ℕ → ℝ) (δ : ℕ → ℝ)
    (hstep : ∀ n, N (Q (n + 1) - Q n) ≤ r n) (hr : Summable fun n : ℕ => ((n : ℝ) + 1) * r n)
    (hone : ∀ n, (Q n).coeff.sum (fun _ a => a) = 1)
    (hsq : ∀ n, (Q n).coeff.sum (fun _ a => ‖a‖ ^ 2) ≤ δ n)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) : ¬ HasApproximationProperty A := by
  intro hAP
  have hr0 : ∀ n, 0 ≤ r n := fun n => (apply_nonneg N _).trans (hstep n)
  let r' : ℕ → ℝ := fun n => r n + (1 / 2) ^ n / ((n : ℝ) + 1)
  have hr' : ∀ n, r n < r' n := fun n => lt_add_of_pos_right _ (by positivity)
  have hr0' : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * r' n := fun n =>
    mul_nonneg (by positivity) ((hr0 n).trans (hr' n).le)
  have hsumm : Summable fun n : ℕ => ((n : ℝ) + 1) * r' n := by
    refine (hr.add summable_geometric_two).congr fun n => ?_
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1) * ((1 / 2) ^ n / ((n : ℝ) + 1)) = (1 / 2) ^ n := by field_simp
    have h3 : ((n : ℝ) + 1) * r' n = ((n : ℝ) + 1) * r n + (1 / 2) ^ n := by
      rw [show r' n = r n + (1 / 2) ^ n / ((n : ℝ) + 1) from rfl, mul_add, h2]
    exact h3.symm
  choose k φ y hy hlt using fun n => hdec (Q (n + 1) - Q n) (r' n) ((hstep n).trans_lt (hr' n))
  let C₀ : ℝ := ∑ g ∈ (Q 0).coeff.support, ‖(Q 0).coeff g‖ * ‖f g‖
  let C₁ : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * r' n
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun g _ => by positivity
  have hC₁ : 0 ≤ C₁ := tsum_nonneg hr0'
  have hC : 0 < 2 * (C₀ + C₁ + 1) := by linarith
  obtain ⟨ε, hε, hCε⟩ : ∃ ε : ℝ, 0 < ε ∧ (C₀ + C₁) * ε ≤ 1 / 2 :=
    ⟨(2 * (C₀ + C₁ + 1))⁻¹, inv_pos.2 hC, by
      rw [← div_eq_mul_inv, div_le_iff₀ hC]
      linarith⟩
  obtain ⟨T, hT, hTK⟩ := hAP _ ((h3_compact k y).union
    (((Q 0).coeff.support.finite_toSet.image fun g => (u g : A)).isCompact)) ε hε
  let S : A →L[ℂ] A := T - ContinuousLinearMap.id ℂ A
  have hS : ∀ x, S x = T x - x := fun x => rfl
  have hS0 : ‖pair u f S (Q 0)‖ ≤ C₀ * ε := by
    unfold pair Finsupp.sum
    simp only [C₀]
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun g hg => ?_
    have h1 : ‖S (u g : A)‖ ≤ ε := by
      rw [hS]
      exact (hTK _ (Or.inr ⟨g, hg, rfl⟩)).le
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((f g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_nonneg _)
  have hSn : ∀ n, ‖pair u f S (Q (n + 1)) - pair u f S (Q n)‖ ≤ ((n : ℝ) + 1) * r' n * ε := by
    intro n
    rw [← h3_pair_sub, hy]
    calc _ ≤ ∑ i, ((n : ℝ) + 1) * ε * (‖φ n i‖ * ‖y n i‖) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          have h1 : ‖S (y n i)‖ ≤ ((n : ℝ) + 1) * ‖y n i‖ * ε :=
            h3_small S (y n i) n ε (by
              rw [hS]
              exact (hTK _ (Or.inl (Or.inr ⟨⟨n, i⟩, rfl⟩))).le)
          calc _ ≤ ‖φ n i‖ * (((n : ℝ) + 1) * ‖y n i‖ * ε) :=
                ((φ n i).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            _ = _ := by ring
      _ = ((n : ℝ) + 1) * ε * ∑ i, ‖φ n i‖ * ‖y n i‖ := by rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) + 1) * ε * r' n := mul_le_mul_of_nonneg_left (hlt n).le (by positivity)
      _ = _ := by ring
  have hSQ : ∀ n, ‖pair u f S (Q n)‖ ≤ 1 / 2 := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, (pair u f S (Q (i + 1)) - pair u f S (Q i)) =
        pair u f S (Q n) - pair u f S (Q 0) :=
      Finset.sum_range_sub (fun n => pair u f S (Q n)) n
    have h2 : pair u f S (Q n) = pair u f S (Q 0) +
        ∑ i ∈ Finset.range n, (pair u f S (Q (i + 1)) - pair u f S (Q i)) := by
      rw [h1]; ring
    rw [h2]
    calc _ ≤ C₀ * ε + ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * r' i * ε :=
          (norm_add_le _ _).trans (add_le_add hS0 (norm_sum_le_of_le _ fun i _ => hSn i))
      _ ≤ C₀ * ε + C₁ * ε := by
          rw [← Finset.sum_mul]
          gcongr
          exact hsumm.sum_le_tsum _ fun i _ => hr0' i
      _ ≤ 1 / 2 := by rw [← add_mul]; exact hCε
  have hid : ∀ n, pair u f (ContinuousLinearMap.id ℂ A) (Q n) = 1 := by
    intro n
    refine Eq.trans ?_ (hone n)
    unfold pair Finsupp.sum
    refine Finset.sum_congr rfl fun g _ => ?_
    change (Q n).coeff g * f g ((ContinuousLinearMap.id ℂ A) (u g : A)) = (Q n).coeff g
    rw [ContinuousLinearMap.id_apply, hf1, mul_one]
  have hlim := ((h3_rank u f hbessel Q δ hsq hδ T hT).sub_const 1).norm
  have hle : ‖(0 : ℂ) - 1‖ ≤ 1 / 2 := by
    refine le_of_tendsto' hlim fun n => ?_
    rw [← hid n, ← h3_pair_sub_op]
    exact hSQ n
  norm_num at hle

end L2S

theorem OMA.solution : type_of% @OMA.S_mo_139545.main := by
  obtain ⟨G, _, Q, C, hstep, hone, hsq⟩ := L2S.exists_averages
  obtain ⟨A, _, u, hu⟩ := L2S.exists_full G
  obtain ⟨f, N, hf1, hf0, hbessel, hN, hdec⟩ := L2S.exists_seminorm u hu
  refine ⟨G, inferInstance, A, inferInstance, u, hu, ?_⟩
  refine L2S.no_ap u f N hf1 hf0 hbessel hdec Q _ _ (hstep N hN) ?_ hone hsq
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (Real.sqrt 3)⁻¹) (by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt] <;> norm_num)))
  have h1 := (summable_nat_add_iff 1).2 h
  refine (h1.mul_left (C * Real.sqrt 3)).congr fun n => ?_
  have : Real.sqrt 3 ≠ 0 := by positivity
  rw [pow_succ ((Real.sqrt 3)⁻¹)]
  push_cast
  field_simp
