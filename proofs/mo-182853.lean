import OMAStatements.S_mo_182853
import Mathlib

namespace OMA.P_mo_182853

open CategoryTheory Pretriangulated Limits ZeroObject

universe u v w z

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [Linear k D]
    [∀ l : ℤ, (shiftFunctor D l).Additive] [Pretriangulated D]

/-- An integer function on objects that is invariant under isomorphism and additive on
distinguished triangles (a homomorphism from K_0 to the integers). -/
def IsAdditive (lam : D → ℤ) : Prop :=
  (∀ X Y : D, Nonempty (X ≅ Y) → lam X = lam Y) ∧
  ∀ T ∈ distTriang D, lam T.obj₂ = lam T.obj₁ + lam T.obj₃

lemma IsAdditive.zero {lam : D → ℤ} (h : IsAdditive lam) : lam (0 : D) = 0 := by
  have := h.2 _ (contractible_distinguished (0 : D))
  simp only [contractibleTriangle, Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
  linarith

lemma IsAdditive.shift_one {lam : D → ℤ} (h : IsAdditive lam) (X : D) :
    lam (X⟦(1 : ℤ)⟧) = - lam X := by
  have := h.2 _ (rot_of_distTriang _ (contractible_distinguished X))
  simp only [contractibleTriangle, Triangle.rotate, Triangle.mk_obj₁, Triangle.mk_obj₂,
    Triangle.mk_obj₃] at this
  have h0 := h.zero
  linarith

lemma IsAdditive.shift_zero_of_zero {lam : D → ℤ} (h : IsAdditive lam) (X : D) (hX : lam X = 0)
    (a : ℤ) : lam (X⟦a⟧) = 0 := by
  induction a using Int.induction_on with
  | zero => rw [h.1 _ X ⟨(shiftFunctorZero D ℤ).app X⟩, hX]
  | succ a ih =>
    rw [h.1 _ _ ⟨(shiftFunctorAdd' D (a : ℤ) 1 (a + 1) rfl).app X⟩, Functor.comp_obj, h.shift_one,
      ih, neg_zero]
  | pred a ih =>
    have e := h.1 _ _ ⟨(shiftFunctorAdd' D (-(a : ℤ) - 1) 1 (-(a : ℤ)) (by omega)).app X⟩
    rw [Functor.comp_obj, h.shift_one, ih] at e
    linarith

/-- The kernel of an additive function -/
def ker (lam : D → ℤ) : ObjectProperty D := fun X => lam X = 0

lemma ker_triangulated {lam : D → ℤ} (h : IsAdditive lam) : (ker lam).IsTriangulated :=
  { exists_zero := ⟨0, isZero_zero D, h.zero⟩
    isStableUnderShiftBy := fun a => ⟨fun X hX => h.shift_zero_of_zero X hX a⟩
    ext₂' := fun T hT h1 h3 => (ker lam).le_isoClosure _ (by
      have := h.2 T hT
      have h1' : lam T.obj₁ = 0 := h1
      have h3' : lam T.obj₃ = 0 := h3
      show lam T.obj₂ = 0
      omega) }

/-- An additive function vanishing on a generating family vanishes. -/
lemma eq_zero_of_gen {n : ℕ} (E : Fin (n + 1) → D)
    (hE : ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (E i)) → P.ι.IsEquivalence)
    {lam : D → ℤ} (h : IsAdditive lam) (h0 : ∀ i, lam (E i) = 0) (X : D) : lam X = 0 := by
  have := ker_triangulated h
  have := hE (ker lam) h0
  have e : (ker lam).ι.obj ((ker lam).ι.objPreimage X) ≅ X := (ker lam).ι.objObjPreimageIso X
  rw [← h.1 _ _ ⟨e⟩]
  exact ((ker lam).ι.objPreimage X).property

section Euler

open scoped BigOperators

variable (G : D ⥤ ModuleCat.{z} k)

private abbrev H (X : D) (a : ℤ) := (G.obj (X⟦a⟧) : Type z)

private def BoundedFinite : ObjectProperty D := fun X =>
  (∀ a, Module.Finite k (H G X a)) ∧ {a | ¬ Subsingleton (H G X a)}.Finite

private lemma finite_subsingleton {V : Type*} [AddCommGroup V] [Module k V]
    [Subsingleton V] : Module.Finite k V :=
  Module.Finite.of_surjective (0 : k →ₗ[k] V) (fun _ => ⟨0, Subsingleton.elim _ _⟩)

private lemma finite_of_exact {A B C : ModuleCat k} (f : A ⟶ B) (g : B ⟶ C)
    (h : LinearMap.range f.hom = LinearMap.ker g.hom)
    [Module.Finite k A] [Module.Finite k C] : Module.Finite k B := by
  have : Module.Finite k (LinearMap.ker g.hom) := h ▸ inferInstanceAs
    (Module.Finite k (LinearMap.range f.hom))
  have : Module.Finite k (B ⧸ LinearMap.ker g.hom) :=
    Module.Finite.equiv g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g.hom)

private lemma subsingleton_of_exact {A B C : ModuleCat k} (f : A ⟶ B) (g : B ⟶ C)
    (h : LinearMap.range f.hom = LinearMap.ker g.hom)
    [Subsingleton A] [Subsingleton C] : Subsingleton B := by
  have hf : f.hom = 0 := Subsingleton.elim _ _
  have hg : g.hom = 0 := Subsingleton.elim _ _
  rw [hf, hg, LinearMap.range_zero, LinearMap.ker_zero] at h
  exact ⟨fun x y => by
    have hz (z : B) : z = 0 := by
      have hm : z ∈ (⊤ : Submodule k B) := trivial
      rwa [← h, Submodule.mem_bot] at hm
    rw [hz x, hz y]⟩

omit [HasZeroObject D] [Preadditive D] [Linear k D] [∀ (l : ℤ), (shiftFunctor D l).Additive]
  [Pretriangulated D] in
private lemma boundedFinite_iso {X Y : D} (e : X ≅ Y) (h : BoundedFinite G X) :
    BoundedFinite G Y := by
  let e' (a : ℤ) : H G X a ≃ₗ[k] H G Y a :=
    (G.mapIso ((shiftFunctor D a).mapIso e)).toLinearEquiv
  refine ⟨fun a => (Module.Finite.equiv_iff (e' a)).mp (h.1 a), h.2.subset ?_⟩
  intro a ha hx
  exact ha (e' a).symm.injective.subsingleton

omit [Linear k D] in
private lemma boundedFinite_triangulated [G.IsHomological] : (BoundedFinite G).IsTriangulated := by
  let : G.ShiftSequence ℤ := Functor.ShiftSequence.tautological G ℤ
  refine
    { exists_zero := ⟨0, isZero_zero D, ?_⟩
      isStableUnderShiftBy := fun a => ⟨fun X hX => ?_⟩
      ext₂' := fun T hT h₁ h₃ => (BoundedFinite G).le_isoClosure _ ?_ }
  · have hs (a : ℤ) : Subsingleton (H G (0 : D) a) := by
      exact ModuleCat.subsingleton_of_isZero
        (G.map_isZero ((shiftFunctor D a).map_isZero (isZero_zero D)))
    exact ⟨fun a => by have := hs a; exact finite_subsingleton,
      Set.finite_empty.subset (fun a ha => (ha (hs a)).elim)⟩
  · let e (b : ℤ) : H G (X⟦a⟧) b ≃ₗ[k] H G X (a + b) :=
      (G.mapIso ((shiftFunctorAdd D a b).app X)).toLinearEquiv.symm
    refine ⟨fun b => (Module.Finite.equiv_iff (e b)).mpr (hX.1 (a + b)), ?_⟩
    refine (hX.2.preimage (Equiv.addLeft a).injective.injOn).subset ?_
    intro b hb h
    have : Subsingleton (H G X (a + b)) := h
    exact hb (e b).injective.subsingleton
  · have hf (a : ℤ) : LinearMap.range (G.map (T.mor₁⟦a⟧')).hom =
        LinearMap.ker (G.map (T.mor₂⟦a⟧')).hom :=
      (G.homologySequence_exact₂ T hT a).moduleCat_range_eq_ker
    refine ⟨fun a => ?_, (h₁.2.union h₃.2).subset ?_⟩
    · have := h₁.1 a
      have := h₃.1 a
      exact finite_of_exact _ _ (hf a)
    · intro a ha
      by_contra hn
      have : Subsingleton (H G T.obj₁ a) := not_not.mp (fun h => hn (Or.inl h))
      have : Subsingleton (H G T.obj₃ a) := not_not.mp (fun h => hn (Or.inr h))
      exact ha (subsingleton_of_exact _ _ (hf a))

omit [Linear k D] in
private lemma boundedFinite_of_generates [G.IsHomological] {n : ℕ} (E : Fin (n + 1) → D)
    (hE : ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (E i)) → P.ι.IsEquivalence)
    (h : ∀ i, BoundedFinite G (E i)) (X : D) : BoundedFinite G X := by
  let := boundedFinite_triangulated G
  let := hE (BoundedFinite G) h
  exact boundedFinite_iso G ((BoundedFinite G).ι.objObjPreimageIso X)
    ((BoundedFinite G).ι.objPreimage X).property

private noncomputable def signedSum (f : ℤ → ℤ) : ℤ := ∑ᶠ a : ℤ, a.negOnePow • f a

/-- The alternating sum of the dimensions of the shifted values of a homological functor. -/
private noncomputable def euler (X : D) : ℤ :=
  signedSum (fun a => (Module.finrank k (H G X a) : ℤ))

private lemma signed_support {f : ℤ → ℤ} (hf : f.HasFiniteSupport) :
    (fun a : ℤ => a.negOnePow • f a).HasFiniteSupport :=
  hf.subset (fun a ha hf₀ => ha (by simp [hf₀]))

private lemma signedSum_add {f g : ℤ → ℤ} (hf : f.HasFiniteSupport)
    (hg : g.HasFiniteSupport) : signedSum (f + g) = signedSum f + signedSum g := by
  unfold signedSum
  simpa only [Pi.add_apply, smul_add] using finsum_add_distrib (signed_support hf) (signed_support hg)

private lemma signedSum_translate (f : ℤ → ℤ) :
    signedSum (fun a => f (a - 1)) = -signedSum f := by
  unfold signedSum
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
  change (∑ᶠ a : ℤ, (a + 1).negOnePow • f (a + 1 - 1)) = _
  simp only [add_sub_cancel_right, Int.negOnePow_succ, Units.neg_smul,
    finsum_neg_distrib]

omit [Linear k D] in
private lemma euler_additive [G.IsHomological] (hG : ∀ X, BoundedFinite G X) :
    IsAdditive (euler G) := by
  refine ⟨?_, ?_⟩
  · rintro X Y ⟨e⟩
    unfold euler signedSum
    apply finsum_congr
    intro a
    change a.negOnePow • (Module.finrank k (H G X a) : ℤ) =
      a.negOnePow • (Module.finrank k (H G Y a) : ℤ)
    rw [((G.mapIso ((shiftFunctor D a).mapIso e)).toLinearEquiv).finrank_eq]
  · intro T hT
    let : G.ShiftSequence ℤ := Functor.ShiftSequence.tautological G ℤ
    let f (a : ℤ) : H G T.obj₁ a →ₗ[k] H G T.obj₂ a := ((G.shift a).map T.mor₁).hom
    let g (a : ℤ) : H G T.obj₂ a →ₗ[k] H G T.obj₃ a := ((G.shift a).map T.mor₂).hom
    let d (a : ℤ) : H G T.obj₃ a →ₗ[k] H G T.obj₁ (a + 1) := (G.homologySequenceδ T a (a + 1) rfl).hom
    let r (a : ℤ) : ℤ := Module.finrank k (LinearMap.range (d a))
    let dim (X : D) (a : ℤ) : ℤ := Module.finrank k (H G X a)
    have hdim (X : D) : (dim X).HasFiniteSupport := (hG X).2.subset (by
      intro a ha hs
      let : Subsingleton (H G X a) := hs
      exact ha (by simp [dim, Module.finrank_zero_of_subsingleton]))
    have hr : r.HasFiniteSupport := (hG T.obj₃).2.subset (by
      intro a ha hs
      let : Subsingleton (H G T.obj₃ a) := hs
      have : d a = 0 := Subsingleton.elim _ _
      exact ha (by change r a = 0; simp [r, this]))
    have hr' : (fun a => r (a - 1)).HasFiniteSupport :=
      hr.preimage (Equiv.subRight (1 : ℤ)).injective.injOn
    -- The dimensions of the incoming and outgoing images account for each term.
    have heq : dim T.obj₂ + ((fun a => r (a - 1)) + r) = dim T.obj₁ + dim T.obj₃ := by
      funext a
      let : Module.Finite k (H G T.obj₁ a) := (hG _).1 a
      let : Module.Finite k (H G T.obj₂ a) := (hG _).1 a
      let : Module.Finite k (H G T.obj₃ a) := (hG _).1 a
      have hab : LinearMap.range (f a) = LinearMap.ker (g a) :=
        (G.homologySequence_exact₂ T hT a).moduleCat_range_eq_ker
      have hbc : LinearMap.range (g a) = LinearMap.ker (d a) :=
        (G.homologySequence_exact₃ T hT a (a + 1) rfl).moduleCat_range_eq_ker
      have hδ (b c : ℤ) (h : b + 1 = c) :
          Module.finrank k (LinearMap.range (d b)) =
            Module.finrank k (LinearMap.range (G.homologySequenceδ T b c h).hom) := by
        subst c
        rfl
      have hca : Module.finrank k (LinearMap.range (d (a - 1))) =
          Module.finrank k (LinearMap.ker (f a)) := by
        have h : a - 1 + 1 = a := by omega
        rw [hδ (a - 1) a h]
        exact congrArg (fun S : Submodule k (H G T.obj₁ a) => Module.finrank k S)
          (G.homologySequence_exact₁ T hT (a - 1) a h).moduleCat_range_eq_ker
      have ha := (f a).finrank_range_add_finrank_ker
      have hb := (g a).finrank_range_add_finrank_ker
      have hc := (d a).finrank_range_add_finrank_ker
      rw [← hca] at ha
      rw [← hab] at hb
      rw [← hbc] at hc
      change dim T.obj₂ a + (r (a - 1) + r a) = dim T.obj₁ a + dim T.obj₃ a
      dsimp only [r, dim]
      omega
    -- The two occurrences of every connecting image have opposite signs.
    have hs := congrArg signedSum heq
    rw [signedSum_add (hdim _) (hr'.add hr), signedSum_add hr' hr,
      signedSum_translate, neg_add_cancel, add_zero, signedSum_add (hdim _) (hdim _)] at hs
    exact hs

end Euler

private lemma linearCoyoneda_homological (A : D) :
    ((linearCoyoneda k D).obj (Opposite.op A)).IsHomological where
  exact T hT := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x : A ⟶ T.obj₂) (hx : x ≫ T.mor₂ = 0)
    obtain ⟨y, hy⟩ := T.coyoneda_exact₂ hT x hx
    exact ⟨y, hy.symm⟩

/-- The Euler characteristic in the quotient by the left orthogonal of the tail
takes value one on its first object and zero on every other generator. -/
private lemma exists_additive_at [IsTriangulated D] {n : ℕ} (E : Fin (n + 1) → D)
    (hE : OMA.S_mo_182853.IsFullExceptionalSequence (k := k) E) (i : Fin (n + 1)) :
    ∃ lam : D → ℤ, IsAdditive lam ∧ ∀ j, lam (E j) = if i = j then 1 else 0 := by
  classical
  let S := (ObjectProperty.ofObj (fun j : {j // i ≤ j} => E j.1)).shiftClosure ℤ
  let P := S.leftOrthogonal
  let W := P.trW
  let L := W.Q
  let A := L.obj (E i)
  have := linearCoyoneda_homological (k := k) A
  let G := L ⋙ (linearCoyoneda k W.Localization).obj (Opposite.op A)
  have : G.IsHomological := by dsimp [G, L]; infer_instance
  have hp (j : Fin (n + 1)) (hji : j < i) : P (E j) := by
    intro Y f hY
    obtain ⟨Z, a, e, hZ⟩ := hY
    obtain ⟨l, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hZ
    have := hE.1.1 j l.1 (lt_of_lt_of_le hji l.2) a
    apply (cancel_mono e.hom).mp
    exact Subsingleton.elim _ _
  have hon (j : Fin (n + 1)) (hij : i ≤ j) (a : ℤ) :
      (E i ⟶ (E j)⟦a⟧) ≃ₗ[k] H G (E j) a := by
    have hs : S ((E j)⟦a⟧) :=
      ⟨E j, a, Iso.refl _, (ObjectProperty.ofObj_iff _ _).mpr ⟨⟨j, hij⟩, rfl⟩⟩
    have ho : P.rightOrthogonal ((E j)⟦a⟧) := fun X f hX => hX f hs
    exact LinearEquiv.ofBijective (L.mapLinearMap k)
      (ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated ho L (E i))
  have hz (j : Fin (n + 1)) (hji : j < i) (a : ℤ) : Subsingleton (H G (E j) a) := by
    have hx : P ((E j)⟦a⟧) := P.le_shift a _ (hp j hji)
    have hW : W (0 : 0 ⟶ (E j)⟦a⟧) :=
      ObjectProperty.trW.mk P (contractible_distinguished₁ _) hx
    have : IsIso (L.map (0 : 0 ⟶ (E j)⟦a⟧)) := Localization.inverts L W _ hW
    have hzero := (L.map_isZero (isZero_zero D)).of_iso (asIso (L.map
      (0 : 0 ⟶ (E j)⟦a⟧))).symm
    exact ⟨fun f g => hzero.eq_of_tgt f g⟩
  have diag : H G (E i) 0 ≃ₗ[k] k :=
    (hon i le_rfl 0).symm.trans (hE.1.2.2 i).some
  have hvan (j : Fin (n + 1)) (a : ℤ) (h : j ≠ i ∨ a ≠ 0) :
      Subsingleton (H G (E j) a) := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact hz j hj a
    · have := hE.1.2.1 j a (h.resolve_left (not_not.mpr rfl))
      exact (hon j le_rfl a).symm.injective.subsingleton
    · have := hE.1.1 i j hj a
      exact (hon j hj.le a).symm.injective.subsingleton
  have hfinite (j : Fin (n + 1)) : BoundedFinite G (E j) := by
    refine ⟨fun a => ?_, (Set.finite_singleton (0 : ℤ)).subset ?_⟩
    · by_cases hj : j = i ∧ a = 0
      · obtain ⟨rfl, rfl⟩ := hj
        exact Module.Finite.equiv diag.symm
      · let := hvan j a (not_and_or.mp hj)
        exact finite_subsingleton
    · intro a ha
      by_contra hn
      exact ha (hvan j a (Or.inr hn))
  refine ⟨euler G, euler_additive G (boundedFinite_of_generates G E hE.2 hfinite), ?_⟩
  intro j
  unfold euler signedSum
  rw [finsum_eq_single _ 0]
  · by_cases hij : i = j
    · subst j
      simp [diag.finrank_eq]
    · let := hvan j 0 (Or.inl (Ne.symm hij))
      simp [hij, Module.finrank_zero_of_subsingleton]
  · intro a ha
    let := hvan j a (Or.inr ha)
    simp [Module.finrank_zero_of_subsingleton]

private lemma exists_dual_additive [IsTriangulated D] {n : ℕ} (E : Fin (n + 1) → D)
    (hE : OMA.S_mo_182853.IsFullExceptionalSequence (k := k) E) :
    ∃ lam : Fin (n + 1) → D → ℤ, (∀ i, IsAdditive (lam i)) ∧
      ∀ i j, lam i (E j) = if i = j then 1 else 0 := by
  choose lam h using exists_additive_at (k := k) E hE
  exact ⟨lam, fun i => (h i).1, fun i => (h i).2⟩

/-- Expansion of an additive function in a dual family -/
lemma expand {m : ℕ} (F : Fin (m + 1) → D)
    (hF : ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (F i)) → P.ι.IsEquivalence)
    (lamF : Fin (m + 1) → D → ℤ) (hl : ∀ j, IsAdditive (lamF j))
    (hd : ∀ i j, lamF i (F j) = if i = j then 1 else 0)
    {mu : D → ℤ} (hmu : IsAdditive mu) (X : D) :
    mu X = ∑ j, mu (F j) * lamF j X := by
  have hg : IsAdditive (fun X => mu X - ∑ j, mu (F j) * lamF j X) := by
    refine ⟨fun X Y hXY => ?_, fun T hT => ?_⟩
    · simp only
      rw [hmu.1 X Y hXY]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [(hl j).1 X Y hXY]
    · simp only
      rw [hmu.2 T hT]
      have : ∑ j, mu (F j) * lamF j T.obj₂ =
          ∑ j, mu (F j) * lamF j T.obj₁ + ∑ j, mu (F j) * lamF j T.obj₃ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [(hl j).2 T hT, mul_add]
      rw [this]
      ring
  have := eq_zero_of_gen F hF hg (fun i => by
    simp only [hd]
    simp) X
  have this' : mu X - ∑ j, mu (F j) * lamF j X = 0 := this
  linarith

lemma le_of_dual {n m : ℕ} (E : Fin (n + 1) → D) (F : Fin (m + 1) → D)
    (hE : ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (E i)) → P.ι.IsEquivalence)
    (hF : ∀ (P : ObjectProperty D) [P.IsTriangulated], (∀ i, P (F i)) → P.ι.IsEquivalence)
    (lamE : Fin (n + 1) → D → ℤ) (hlE : ∀ j, IsAdditive (lamE j))
    (hdE : ∀ i j, lamE i (E j) = if i = j then 1 else 0)
    (lamF : Fin (m + 1) → D → ℤ) (hlF : ∀ j, IsAdditive (lamF j))
    (hdF : ∀ i j, lamF i (F j) = if i = j then 1 else 0) : n = m := by
  let M : Matrix (Fin (n + 1)) (Fin (m + 1)) ℤ := fun i j => lamE i (F j)
  let N : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := fun j i => lamF j (E i)
  have h1 : M * N = 1 := by
    ext i i'
    have := expand F hF lamF hlF hdF (hlE i) (E i')
    rw [Matrix.mul_apply, Matrix.one_apply, ← hdE i i']
    exact this.symm
  have h2 : N * M = 1 := by
    ext j j'
    have := expand E hE lamE hlE hdE (hlF j) (F j')
    rw [Matrix.mul_apply, Matrix.one_apply, ← hdF j j']
    exact this.symm
  have t := Matrix.trace_mul_comm M N
  rw [h1, h2, Matrix.trace_one, Matrix.trace_one] at t
  simp only [Fintype.card_fin] at t
  have : ((n + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by exact_mod_cast t
  omega

end OMA.P_mo_182853

open OMA.P_mo_182853 in
theorem OMA.solution : type_of% @OMA.S_mo_182853.main := by
  intro k _ D _ _ _ _ _ _ _ _ n m E F hE hF
  obtain ⟨lamE, hlE, hdE⟩ := exists_dual_additive (k := k) E hE
  obtain ⟨lamF, hlF, hdF⟩ := exists_dual_additive (k := k) F hF
  exact le_of_dual E F hE.2 hF.2 lamE hlE hdE lamF hlF hdF
