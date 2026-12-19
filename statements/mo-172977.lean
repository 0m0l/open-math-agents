import Mathlib

/-!
# Vanishing of Andre-Quillen homology and injective dimension

Source: https://mathoverflow.net/questions/172977
Credit: @Andyi955

The question asks:

  Let (A, m, k) be a commutative local ring. Assume that for all n >= 3, the Andre-Quillen
  homology modules H_n(A, k, k) vanish. Does this imply that A has finite injective dimension
  over itself?

  If A is Noetherian then the answer is yes (vanishing of H_n(A, k, k) for n >= 3 implies
  that A is a complete intersection ring, hence Gorenstein). The question explicitly asks
  about the general (possibly non-Noetherian) case.

## Encoding

* We define the canonical (Godement / standard) simplicial polynomial A-algebra resolution
  P_.(B/A) of a commutative A-algebra B (Stacks Project, Tag 08P5; Weibel, Section 8.8.1),
  where P_n = F^(n+1)(B) for the free polynomial A-algebra comonad F(S) = MvPolynomial S A.
* Applying Kahler differentials base-changed to B gives the canonical simplicial B-module
  B tensor_{P_n} Omega_{P_n/A}, whose alternating face map chain complex computes the
  Andre-Quillen homology H_n(A, B, B).
* For a commutative local ring A with residue field k = IsLocalRing.ResidueField A,
  vanishing of H_n(A, k, k) for all n >= 3 is expressed as
  `forall n >= 3, Subsingleton (AndreQuillenHomology A (IsLocalRing.ResidueField A) n)`.
* Finite injective dimension of A over itself is expressed via Mathlib's
  `CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of A A) d`.
-/

namespace OMA.S_mo_172977

open CategoryTheory Opposite
open scoped TensorProduct

universe u

/-- Iterated free polynomial `A`-algebra `F^n(B)` in `CommAlgCat A`, where
`F(S) = MvPolynomial S A`. -/
noncomputable def iterFree (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ℕ → CommAlgCat.{u} A
  | 0 => CommAlgCat.of A B
  | n + 1 => CommAlgCat.of A (MvPolynomial (iterFree A B n) A)

/-- Transport an `A`-algebra morphism along an equality of iteration counts. -/
noncomputable def iterFreeCast (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    {m n : ℕ} (h : m = n) : iterFree A B m ⟶ iterFree A B n :=
  eqToHom (congrArg (iterFree A B) h)

/-- Functorial action of `F = MvPolynomial · A` on morphisms between `iterFree` stages. -/
noncomputable def renameHom {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {m n : ℕ} (φ : iterFree A B m ⟶ iterFree A B n) :
    iterFree A B (m + 1) ⟶ iterFree A B (n + 1) :=
  CommAlgCat.ofHom (MvPolynomial.rename φ.hom)

/-- Iterated variable inclusion `X^r : iterFree A B m → iterFree A B (m + r)`. -/
noncomputable def iterX (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    ∀ r : ℕ, ↑(iterFree A B m) → ↑(iterFree A B (m + r))
  | 0, x => x
  | r + 1, x => MvPolynomial.X (iterX A B m r x)

/-- The `r`-fold comultiplication `F(S) ⟶ F^r(S)` of the free polynomial `A`-algebra comonad,
where `S = iterFree A B m`. For `r = 0` this is the counit `aeval id`; for `r = d + 1` it is
`MvPolynomial.rename (iterX A B m d)`. -/
noncomputable def comulPow (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    ∀ r : ℕ, iterFree A B (m + 1) ⟶ iterFree A B (m + r)
  | 0 => CommAlgCat.ofHom (MvPolynomial.aeval id)
  | r + 1 => CommAlgCat.ofHom (MvPolynomial.rename (iterX A B m r))

/-- Number of elements of `Fin k` mapped strictly below `m` by a monotone map `f : Fin k →o Fin s`. -/
def belowCount {k s : ℕ} (f : Fin k →o Fin s) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => (f i : ℕ) < m)).card

/-- Restrict `f : Fin k →o Fin s` to the initial segment mapping into `Fin m`. -/
def restrictBelow {k s : ℕ} (f : Fin k →o Fin s) (m : ℕ) :
    Fin (belowCount f m) →o Fin m where
  toFun i :=
    have hle : belowCount f m ≤ k := by
      simpa [belowCount] using Finset.card_le_univ (Finset.univ.filter (fun j : Fin k => (f j : ℕ) < m))
    ⟨(f (Fin.castLE hle i)).val, by
      have hmono : ∀ a b : Fin k, a ≤ b → (f b : ℕ) < m → (f a : ℕ) < m :=
        fun a b hab hb => lt_of_le_of_lt (f.monotone hab) hb
      set S : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => (f x : ℕ) < m)
      have hS : S = Finset.univ.filter (fun x : Fin k => (x : ℕ) < S.card) := by
        by_cases hne : S.Nonempty
        · set mx : Fin k := S.max' hne
          have hS_eq : S = Finset.univ.filter (fun x : Fin k => x ≤ mx) := by
            ext x
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hx => Finset.le_max' S x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
              fun hx => hmono x mx hx (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩
          have hcard : S.card = (mx : ℕ) + 1 := by
            rw [hS_eq]
            have : (Finset.univ.filter (fun x : Fin k => x ≤ mx)).image Fin.val =
                Finset.range ((mx : ℕ) + 1) := by
              ext a
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              exact ⟨fun ⟨x, hx, hxa⟩ => hxa ▸ Nat.lt_succ_of_le hx,
                fun ha => ⟨⟨a, lt_of_lt_of_le ha mx.isLt⟩, Nat.le_of_lt_succ ha, rfl⟩⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
          rw [hcard]
          ext x
          rw [hS_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff,
            Fin.le_iff_val_le_val]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            Nat.not_lt_zero]
      have hmem : Fin.castLE hle i ∈ S := by
        rw [hS]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      exact (Finset.mem_filter.mp hmem).2⟩
  monotone' _ _ hij := f.monotone hij

/-- The canonical contravariant action of a monotone map `f : Fin k →o Fin l` on the iterated
free polynomial resolution `iterFree A B l ⟶ iterFree A B k`. -/
noncomputable def barMap (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ∀ {k l : ℕ}, (Fin k →o Fin l) → (iterFree A B l ⟶ iterFree A B k)
  | 0, 0, _ => 𝟙 (iterFree A B 0)
  | _ + 1, 0, f => Fin.elim0 (f 0)
  | k, l + 1, f =>
    let m := belowCount f l
    let hm : m ≤ k := by
      simpa [m, belowCount] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin k => (f i : ℕ) < l))
    let inner : iterFree A B l ⟶ iterFree A B m := barMap A B (restrictBelow f l)
    renameHom inner ≫ comulPow A B m (k - m) ≫ iterFreeCast A B (Nat.add_sub_of_le hm)

/-- Canonical monotone map `Fin 0 →o Fin n`. -/
def finZeroOrderHom (n : ℕ) : Fin 0 →o Fin n where
  toFun := Fin.elim0
  monotone' i := Fin.elim0 i

/-- Canonical augmentation `iterFree A B n →ₐ[A] B` induced by `Fin 0 →o Fin n`. -/
noncomputable def stdAug (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ) :
    ↑(iterFree A B n) →ₐ[A] B :=
  (barMap A B (finZeroOrderHom n)).hom

/-- `B`-module `B ⊗[S] Ω[S ⁄ A]` for an `A`-algebra `S` augmented over `B`. -/
noncomputable abbrev augmentedCotangentModuleCat (A B S : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [CommRing S] [Algebra A S] (aug : S →ₐ[A] B) : ModuleCat.{u} B :=
  letI : Algebra S B := aug.toRingHom.toAlgebra
  ModuleCat.of B (B ⊗[S] KaehlerDifferential A S)

/-- Functorial map on base-changed Kahler differentials induced by a morphism `φ : S →ₐ[A] T`
compatible with augmentations to `B`. -/
noncomputable def augmentedCotangentMap {A B S T : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
    {augS : S →ₐ[A] B} {augT : T →ₐ[A] B}
    (φ : S →ₐ[A] T) (hφ : augT.comp φ = augS) :
    augmentedCotangentModuleCat A B S augS ⟶ augmentedCotangentModuleCat A B T augT := by
  letI algS : Algebra S B := augS.toRingHom.toAlgebra
  letI algT : Algebra T B := augT.toRingHom.toAlgebra
  haveI : IsScalarTower A S B := IsScalarTower.of_algebraMap_eq (fun a => (augS.commutes a).symm)
  haveI : IsScalarTower A T B := IsScalarTower.of_algebraMap_eq (fun a => (augT.commutes a).symm)
  let d : Derivation A S (B ⊗[T] KaehlerDifferential A T) :=
    { toFun := fun s => (1 : B) ⊗ₜ[T] KaehlerDifferential.D A T (φ s)
      map_add' := fun x y => by simp [map_add, TensorProduct.tmul_add]
      map_smul' := fun a x => by
        simp only [map_smul, RingHom.id_apply]
        rw [Derivation.map_smul, ← algebraMap_smul T a, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        have h : algebraMap T B (algebraMap A T a) = algebraMap A B a := augT.commutes a
        rw [h, ← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.smul_tmul']
      map_one_eq_zero' := by
        change (1 : B) ⊗ₜ[T] KaehlerDifferential.D A T (φ 1) = 0
        rw [map_one, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]
      leibniz' := fun x y => by
        change (1 : B) ⊗ₜ[T] KaehlerDifferential.D A T (φ (x * y)) =
          x • ((1 : B) ⊗ₜ[T] KaehlerDifferential.D A T (φ y)) +
            y • ((1 : B) ⊗ₜ[T] KaehlerDifferential.D A T (φ x))
        rw [map_mul, Derivation.leibniz, TensorProduct.tmul_add]
        congr 1
        · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          have hx : algebraMap T B (φ x) = algebraMap S B x := congrArg (fun g => g x) hφ
          rw [hx, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          have hy : algebraMap T B (φ y) = algebraMap S B y := congrArg (fun g => g y) hφ
          rw [hy, TensorProduct.smul_tmul', Algebra.smul_def, mul_one] }
  let liftD : KaehlerDifferential A S →ₗ[S] (B ⊗[T] KaehlerDifferential A T) :=
    d.liftKaehlerDifferential
  let bilin : B →ₗ[B] KaehlerDifferential A S →ₗ[S] (B ⊗[T] KaehlerDifferential A T) :=
    { toFun := fun b => b • liftD
      map_add' := fun b1 b2 => by ext ω; simp [add_smul]
      map_smul' := fun b1 b2 => by ext ω; simp [mul_smul] }
  exact ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift bilin)

/-- The canonical simplicial `B`-module `B ⊗_{P_n} Ω_{P_n / A}` computing the cotangent complex
of `B` over `A`, where `P_n = F^(n+1)(B)` is the standard simplicial polynomial resolution. -/
noncomputable def cotangentSimplicial (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    SimplicialObject (ModuleCat.{u} B) := by
  have iterFreeCast_refl : ∀ m : ℕ, iterFreeCast A B (rfl : m = m) = 𝟙 (iterFree A B m) :=
    fun _ => rfl
  have iterFreeCast_comp : ∀ {k m n : ℕ} (h1 : k = m) (h2 : m = n),
      iterFreeCast A B h1 ≫ iterFreeCast A B h2 = iterFreeCast A B (h1.trans h2) := by
    intro k m n h1 h2; subst h1; subst h2; simp [iterFreeCast]
  have renameHom_X : ∀ {m n : ℕ} (φ : iterFree A B m ⟶ iterFree A B n) (x : iterFree A B m),
      (renameHom φ).hom (MvPolynomial.X x) = MvPolynomial.X (φ.hom x) :=
    fun φ x => MvPolynomial.rename_X φ.hom x
  have renameHom_comp : ∀ {k m n : ℕ} (φ : iterFree A B k ⟶ iterFree A B m)
      (ψ : iterFree A B m ⟶ iterFree A B n),
      renameHom φ ≫ renameHom ψ = renameHom (φ ≫ ψ) := by
    intro k m n φ ψ
    apply CommAlgCat.hom_ext; apply MvPolynomial.algHom_ext; intro x
    change (renameHom ψ).hom ((renameHom φ).hom (MvPolynomial.X x)) =
      (renameHom (φ ≫ ψ)).hom (MvPolynomial.X x)
    rw [renameHom_X, renameHom_X, renameHom_X]; rfl
  have iterX_add : ∀ (m r s : ℕ) (x : iterFree A B m),
      (iterFreeCast A B (Nat.add_assoc m r s)).hom (iterX A B (m + r) s (iterX A B m r x)) =
        iterX A B m (r + s) x := by
    intro m r s x
    induction s with
    | zero => rfl
    | succ s ih =>
      have h1 : ∀ {a b : ℕ} (h : a = b) (y : iterFree A B a),
          (iterFreeCast A B (congrArg Nat.succ h)).hom (MvPolynomial.X y) =
            MvPolynomial.X ((iterFreeCast A B h).hom y) := by
        intro a b h y; subst h; rfl
      change (iterFreeCast A B (congrArg Nat.succ (Nat.add_assoc m r s))).hom
        (MvPolynomial.X (iterX A B (m + r) s (iterX A B m r x))) =
        MvPolynomial.X (iterX A B m (r + s) x)
      rw [h1 (Nat.add_assoc m r s), ih]
  have comulPow_zero_X : ∀ (m : ℕ) (x : iterFree A B m),
      (comulPow A B m 0).hom (MvPolynomial.X x) = x :=
    fun m x => MvPolynomial.aeval_X id x
  have comulPow_succ_X : ∀ (m r : ℕ) (x : iterFree A B m),
      (comulPow A B m (r + 1)).hom (MvPolynomial.X x) = iterX A B m (r + 1) x :=
    fun m r x => MvPolynomial.rename_X (iterX A B m r) x
  have comulPow_one : ∀ m : ℕ, comulPow A B m 1 = 𝟙 (iterFree A B (m + 1)) := by
    intro m
    apply CommAlgCat.hom_ext; apply MvPolynomial.algHom_ext; intro x
    exact MvPolynomial.rename_X (iterX A B m 0) x
  have belowCount_le : ∀ {k s : ℕ} (f : Fin k →o Fin s) (m : ℕ), belowCount f m ≤ k := by
    intro k s f m
    simpa [belowCount] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin k => (f i : ℕ) < m))
  have val_lt_iff_lt_belowCount : ∀ {k s : ℕ} (f : Fin k →o Fin s) (m : ℕ) (i : Fin k),
      (f i : ℕ) < m ↔ (i : ℕ) < belowCount f m := by
    intro k s f m i
    have hmono : ∀ a b : Fin k, a ≤ b → (f b : ℕ) < m → (f a : ℕ) < m :=
      fun a b hab hb => lt_of_le_of_lt (f.monotone hab) hb
    set S : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => (f x : ℕ) < m)
    have hS : S = Finset.univ.filter (fun x : Fin k => (x : ℕ) < S.card) := by
      by_cases hne : S.Nonempty
      · set mx : Fin k := S.max' hne
        have hS_eq : S = Finset.univ.filter (fun x : Fin k => x ≤ mx) := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hx => Finset.le_max' S x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
            fun hx => hmono x mx hx (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩
        have hcard : S.card = (mx : ℕ) + 1 := by
          rw [hS_eq]
          have : (Finset.univ.filter (fun x : Fin k => x ≤ mx)).image Fin.val =
              Finset.range ((mx : ℕ) + 1) := by
            ext a
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨x, hx, hxa⟩ => hxa ▸ Nat.lt_succ_of_le hx,
              fun ha => ⟨⟨a, lt_of_lt_of_le ha mx.isLt⟩, Nat.le_of_lt_succ ha, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        rw [hcard]
        ext x
        rw [hS_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff,
          Fin.le_iff_val_le_val]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          Nat.not_lt_zero]
    have hmem : (f i : ℕ) < m ↔ i ∈ S :=
      ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    rw [hmem, hS]
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have belowCount_eq_self : ∀ {k s : ℕ} (f : Fin k →o Fin s) {m : ℕ}, s ≤ m →
      belowCount f m = k := by
    intro k s f m hsm
    have : Finset.univ.filter (fun i : Fin k => (f i : ℕ) < m) = Finset.univ := by
      ext i; simp [lt_of_lt_of_le (f i).isLt hsm]
    simp [belowCount, this]
  have belowCount_restrictBelow : ∀ {k s : ℕ} (f : Fin k →o Fin s) {m n : ℕ}, m ≤ n →
      belowCount (restrictBelow f n) m = belowCount f m := by
    intro k s f m n hmn
    have hbij : (Finset.univ.filter (fun i : Fin (belowCount f n) =>
        (restrictBelow f n i : ℕ) < m)).image (Fin.castLE (belowCount_le f n)) =
        Finset.univ.filter (fun i : Fin k => (f i : ℕ) < m) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj
        have hjn : (j : ℕ) < belowCount f n :=
          (val_lt_iff_lt_belowCount f n j).mp (lt_of_lt_of_le hj hmn)
        exact ⟨⟨j.val, hjn⟩, hj, rfl⟩
    rw [belowCount, ← Finset.card_image_of_injective _ (Fin.castLE_injective (belowCount_le f n)), hbij]
    rfl
  have belowCount_comp : ∀ {k m l : ℕ} (f : Fin k →o Fin m) (g : Fin m →o Fin (l + 1)),
      belowCount (g.comp f) l = belowCount f (belowCount g l) := by
    intro k m l f g
    unfold belowCount
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderHom.comp_coe, Function.comp_apply]
    exact val_lt_iff_lt_belowCount g l (f i)
  have barMap_succ : ∀ {k l : ℕ} (f : Fin k →o Fin (l + 1)),
      barMap A B f =
        renameHom (barMap A B (restrictBelow f l)) ≫
          comulPow A B (belowCount f l) (k - belowCount f l) ≫
            iterFreeCast A B (Nat.add_sub_of_le (belowCount_le f l)) := by
    intro k l f; cases k <;> rfl
  have barMap_congr_dom : ∀ {k1 k2 l : ℕ} (hk : k1 = k2) (f1 : Fin k1 →o Fin l)
      (f2 : Fin k2 →o Fin l), (∀ i : Fin k1, f1 i = f2 (Fin.cast hk i)) →
      barMap A B f1 ≫ iterFreeCast A B hk = barMap A B f2 := by
    intro k1 k2 l hk f1 f2 hf
    subst hk
    have : f1 = f2 := by ext i; exact congrArg Fin.val (hf i)
    subst this; simp [iterFreeCast_refl]
  have barMap_id : ∀ l : ℕ, barMap A B (OrderHom.id : Fin l →o Fin l) = 𝟙 (iterFree A B l) := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      have hm : belowCount (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) l = l := by
        have : (Finset.univ.filter (fun i : Fin (l + 1) => (i : ℕ) < l)).image Fin.val =
            Finset.range l := by
          ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨x, hx, hxa⟩ => hxa ▸ hx, fun ha => ⟨⟨a, Nat.lt_succ_of_lt ha⟩, ha, rfl⟩⟩
        change (Finset.univ.filter (fun i : Fin (l + 1) => (i : ℕ) < l)).card = l
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      have hinner : barMap A B (restrictBelow (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) l) ≫
          iterFreeCast A B hm = barMap A B (OrderHom.id : Fin l →o Fin l) :=
        barMap_congr_dom hm _ _ (fun _ => rfl)
      rw [ih] at hinner
      have hspec : ∀ {k : ℕ} (f : Fin k →o Fin (l + 1)) (m : ℕ) (hmk : m = belowCount f l)
          (hm_le : m ≤ k) (inner : iterFree A B l ⟶ iterFree A B m)
          (hinner' : inner ≫ iterFreeCast A B hmk = barMap A B (restrictBelow f l)),
          barMap A B f =
            renameHom inner ≫ comulPow A B m (k - m) ≫ iterFreeCast A B (Nat.add_sub_of_le hm_le) := by
        intro k f m hmk hm_le inner hinner'
        subst hmk
        simp only [iterFreeCast_refl, Category.comp_id] at hinner'
        rw [hinner', barMap_succ]
      rw [hspec OrderHom.id l hm.symm (Nat.le_succ l) (𝟙 (iterFree A B l)) (by
        have := congrArg (fun g => g ≫ iterFreeCast A B hm.symm) hinner
        simpa [Category.assoc, iterFreeCast_comp, iterFreeCast_refl] using this.symm)]
      have hsub : l + 1 - l = 1 := Nat.add_sub_cancel_left l 1
      apply CommAlgCat.hom_ext; apply MvPolynomial.algHom_ext; intro x
      change (iterFreeCast A B (Nat.add_sub_of_le (Nat.le_succ l))).hom
        ((comulPow A B l (l + 1 - l)).hom
          ((renameHom (𝟙 (iterFree A B l))).hom (MvPolynomial.X x))) = MvPolynomial.X x
      rw [renameHom_X]
      have haux : ∀ (r : ℕ) (hr : r = 1) (hsum : l + r = l + 1),
          (iterFreeCast A B hsum).hom ((comulPow A B l r).hom (MvPolynomial.X x)) =
            MvPolynomial.X x := by
        intro r hr hsum; subst hr; rw [comulPow_one]; rfl
      exact haux (l + 1 - l) hsub (Nat.add_sub_of_le (Nat.le_succ l))
  have barMap_comp_comulPow : ∀ (r : ℕ) {k m : ℕ} (f : Fin k →o Fin (m + r)),
      comulPow A B m r ≫ barMap A B f =
        renameHom (barMap A B (restrictBelow f m)) ≫
          comulPow A B (belowCount f m) (k - belowCount f m) ≫
            iterFreeCast A B (Nat.add_sub_of_le (belowCount_le f m)) := by
    intro r
    induction r with
    | zero =>
      intro k m f
      have hbc : belowCount f m = k := belowCount_eq_self f le_rfl
      have hcongr : barMap A B (restrictBelow f m) ≫ iterFreeCast A B hbc = barMap A B f :=
        barMap_congr_dom hbc _ _ (fun _ => rfl)
      apply CommAlgCat.hom_ext; apply MvPolynomial.algHom_ext; intro x
      change (barMap A B f).hom ((comulPow A B m 0).hom (MvPolynomial.X x)) =
        (iterFreeCast A B (Nat.add_sub_of_le (belowCount_le f m))).hom
          ((comulPow A B (belowCount f m) (k - belowCount f m)).hom
            ((renameHom (barMap A B (restrictBelow f m))).hom (MvPolynomial.X x)))
      rw [comulPow_zero_X, renameHom_X]
      have hgen : ∀ (n : ℕ) (h1 : n = k) (h2 : n + (k - n) = k)
          (g : iterFree A B m ⟶ iterFree A B n),
          (iterFreeCast A B h2).hom ((comulPow A B n (k - n)).hom (MvPolynomial.X (g.hom x))) =
            (iterFreeCast A B h1).hom (g.hom x) := by
        intro n h1 h2 g
        subst h1
        have hsub : n - n = 0 := Nat.sub_self n
        have haux : ∀ (t : ℕ) (ht : t = 0) (hs : n + t = n),
            (iterFreeCast A B hs).hom ((comulPow A B n t).hom (MvPolynomial.X (g.hom x))) =
              g.hom x := by
          intro t ht hs; subst ht; exact comulPow_zero_X n (g.hom x)
        exact haux (n - n) hsub h2
      rw [hgen (belowCount f m) hbc (Nat.add_sub_of_le (belowCount_le f m))
        (barMap A B (restrictBelow f m))]
      exact (congrArg (fun h => h.hom x) hcongr).symm
    | succ r ih =>
      cases r with
      | zero =>
        intro k m f
        rw [comulPow_one, Category.id_comp, barMap_succ]
      | succ r =>
        intro k m f
        let k1 := belowCount f (m + r + 1)
        let hk1 : k1 ≤ k := belowCount_le f (m + r + 1)
        let f1 : Fin k1 →o Fin (m + r + 1) := restrictBelow f (m + r + 1)
        have hih := ih f1
        have hbc : belowCount f1 m = belowCount f m := belowCount_restrictBelow f (by omega)
        have hcongr : barMap A B (restrictBelow f1 m) ≫ iterFreeCast A B hbc =
            barMap A B (restrictBelow f m) :=
          barMap_congr_dom hbc _ _ (fun _ => rfl)
        apply CommAlgCat.hom_ext; apply MvPolynomial.algHom_ext; intro x
        rw [barMap_succ f]
        change (iterFreeCast A B (Nat.add_sub_of_le hk1)).hom
          ((comulPow A B k1 (k - k1)).hom
            ((renameHom (barMap A B f1)).hom
              ((comulPow A B m (r + 2)).hom (MvPolynomial.X x)))) =
          (iterFreeCast A B (Nat.add_sub_of_le (belowCount_le f m))).hom
            ((comulPow A B (belowCount f m) (k - belowCount f m)).hom
              ((renameHom (barMap A B (restrictBelow f m))).hom (MvPolynomial.X x)))
        rw [comulPow_succ_X, iterX, renameHom_X, renameHom_X]
        have hih_x : (barMap A B f1).hom (iterX A B m (r + 1) x) =
            (iterFreeCast A B (Nat.add_sub_of_le (belowCount_le f1 m))).hom
              ((comulPow A B (belowCount f1 m) (k1 - belowCount f1 m)).hom
                (MvPolynomial.X ((barMap A B (restrictBelow f1 m)).hom x))) := by
          have := congrArg (fun g => g.hom (MvPolynomial.X x)) hih
          change (barMap A B f1).hom ((comulPow A B m (r + 1)).hom (MvPolynomial.X x)) =
            (iterFreeCast A B (Nat.add_sub_of_le (belowCount_le f1 m))).hom
              ((comulPow A B (belowCount f1 m) (k1 - belowCount f1 m)).hom
                ((renameHom (barMap A B (restrictBelow f1 m))).hom (MvPolynomial.X x))) at this
          rw [comulPow_succ_X, renameHom_X] at this
          exact this
        rw [hih_x]
        set m1 := belowCount f1 m
        set m0 := belowCount f m
        set y1 : iterFree A B m1 := (barMap A B (restrictBelow f1 m)).hom x
        set y0 : iterFree A B m0 := (barMap A B (restrictBelow f m)).hom x
        have hy : (iterFreeCast A B hbc).hom y1 = y0 := congrArg (fun g => g.hom x) hcongr
        have hcase : ∀ (a b c : ℕ) (hab : a ≤ b) (hbc' : b ≤ c) (y : iterFree A B a),
            (iterFreeCast A B (Nat.add_sub_of_le hbc')).hom
              ((comulPow A B b (c - b)).hom (MvPolynomial.X
                ((iterFreeCast A B (Nat.add_sub_of_le hab)).hom
                  ((comulPow A B a (b - a)).hom (MvPolynomial.X y))))) =
            (iterFreeCast A B (Nat.add_sub_of_le (le_trans hab hbc'))).hom
              ((comulPow A B a (c - a)).hom (MvPolynomial.X y)) := by
          intro a b c hab hbc' y
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hbc'
          have hda : a + d - a = d := Nat.add_sub_cancel_left a d
          have heb : a + d + e - (a + d) = e := Nat.add_sub_cancel_left (a + d) e
          have hdea : a + d + e - a = d + e := by omega
          have hsimp : ∀ (n1 n2 n3 : ℕ) (hn1 : n1 = d) (hn2 : n2 = e) (hn3 : n3 = d + e)
              (hs1 : a + n1 = a + d) (hs2 : a + d + n2 = a + d + e) (hs3 : a + n3 = a + d + e),
              (iterFreeCast A B hs2).hom
                ((comulPow A B (a + d) n2).hom (MvPolynomial.X
                  ((iterFreeCast A B hs1).hom ((comulPow A B a n1).hom (MvPolynomial.X y))))) =
              (iterFreeCast A B hs3).hom ((comulPow A B a n3).hom (MvPolynomial.X y)) := by
            intro n1 n2 n3 hn1 hn2 hn3 hs1 hs2 hs3
            subst hn1; subst hn2; subst hn3
            cases n2 with
            | zero =>
              simp only [comulPow_zero_X, iterFreeCast_refl]
              rfl
            | succ e =>
              cases n1 with
              | zero =>
                simp only [Nat.add_zero, comulPow_zero_X, iterFreeCast_refl]
                have h0 : (0 : ℕ) + (e + 1) = e + 1 := Nat.zero_add (e + 1)
                have hgen0 : ∀ (t : ℕ) (ht : t = e + 1) (hs : a + t = a + (e + 1)),
                    (comulPow A B a (e + 1)).hom (MvPolynomial.X y) =
                      (iterFreeCast A B hs).hom ((comulPow A B a t).hom (MvPolynomial.X y)) := by
                  intro t ht hs; subst ht; rfl
                exact hgen0 (0 + (e + 1)) h0 hs3
              | succ d =>
                rw [comulPow_succ_X, comulPow_succ_X]
                have h3 : (comulPow A B a (d + 1 + (e + 1))).hom (MvPolynomial.X y) =
                    iterX A B a (d + 1 + (e + 1)) y :=
                  comulPow_succ_X a (d + 1 + e) y
                rw [h3]
                have hx := iterX_add a (d + 1) (e + 1) y
                have hx' := congrArg (iterFreeCast A B (Nat.add_assoc a (d + 1) (e + 1)).symm).hom hx
                change ((iterFreeCast A B (Nat.add_assoc a (d + 1) (e + 1)) ≫
                  iterFreeCast A B (Nat.add_assoc a (d + 1) (e + 1)).symm).hom _) = _ at hx'
                rw [iterFreeCast_comp] at hx'
                simpa [iterFreeCast_refl] using hx'
          exact hsimp (a + d - a) (a + d + e - (a + d)) (a + d + e - a) hda heb hdea _ _ _
        rw [hcase m1 k1 k (belowCount_le f1 m) hk1 y1]
        have htrans : ∀ (n1 n2 : ℕ) (h12 : n1 = n2) (hn1 : n1 ≤ k) (hn2 : n2 ≤ k)
            (z1 : iterFree A B n1) (z2 : iterFree A B n2)
            (hz : (iterFreeCast A B h12).hom z1 = z2),
            (iterFreeCast A B (Nat.add_sub_of_le hn1)).hom
                ((comulPow A B n1 (k - n1)).hom (MvPolynomial.X z1)) =
              (iterFreeCast A B (Nat.add_sub_of_le hn2)).hom
                ((comulPow A B n2 (k - n2)).hom (MvPolynomial.X z2)) := by
          intro n1 n2 h12 hn1 hn2 z1 z2 hz
          subst h12; change z1 = z2 at hz; subst hz; rfl
        exact htrans m1 m0 hbc (le_trans (belowCount_le f1 m) hk1) (belowCount_le f m) y1 y0 hy
  have barMap_comp : ∀ (l : ℕ) {k m : ℕ} (f : Fin k →o Fin m) (g : Fin m →o Fin l),
      barMap A B (g.comp f) = barMap A B g ≫ barMap A B f := by
    intro l
    induction l with
    | zero =>
      intro k m f g
      cases m with
      | zero =>
        cases k with
        | zero => simp [barMap]
        | succ _ => exact Fin.elim0 (f 0)
      | succ _ => exact Fin.elim0 (g 0)
    | succ l ih =>
      intro k m f g
      rw [barMap_succ g, Category.assoc, Category.assoc]
      set m0 := belowCount g l
      have hm0 : m0 + (m - m0) = m := Nat.add_sub_of_le (belowCount_le g l)
      let f' : Fin k →o Fin (m0 + (m - m0)) :=
        (Fin.castOrderIso hm0.symm).toOrderEmbedding.toOrderHom.comp f
      have hcomp_eq : iterFreeCast A B hm0 ≫ barMap A B f = barMap A B f' := by
        have : ∀ (s : ℕ) (hs : s = m) (f0 : Fin k →o Fin s)
            (hf0 : ∀ i : Fin k, (f0 i).val = (f i).val),
            iterFreeCast A B hs ≫ barMap A B f = barMap A B f0 := by
          intro s hs f0 hf0
          subst hs
          have : f0 = f := by ext i; exact hf0 i
          subst this; simp [iterFreeCast_refl]
        exact this _ hm0 f' (fun _ => rfl)
      rw [hcomp_eq, barMap_comp_comulPow (m - m0) f', ← Category.assoc, ← Category.assoc, renameHom_comp]
      have hbc_eq : belowCount f' m0 = belowCount (g.comp f) l := by
        rw [belowCount_comp]; rfl
      have hih := ih (restrictBelow f' m0) (restrictBelow g l)
      rw [← hih]
      have hgf : ∀ (i : Fin (belowCount f' m0)),
          ((restrictBelow g l).comp (restrictBelow f' m0)) i =
            restrictBelow (g.comp f) l (Fin.cast hbc_eq i) := by
        intro i; ext
        change (restrictBelow g l (restrictBelow f' m0 i)).val = _
        exact congrArg (fun j => (g j).val) (Fin.ext rfl)
      have hinner : barMap A B ((restrictBelow g l).comp (restrictBelow f' m0)) ≫
          iterFreeCast A B hbc_eq = barMap A B (restrictBelow (g.comp f) l) :=
        barMap_congr_dom hbc_eq _ _ hgf
      have hfinal : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ k) (hb : b ≤ k)
          (φ1 : iterFree A B l ⟶ iterFree A B a)
          (φ2 : iterFree A B l ⟶ iterFree A B b)
          (hφ : φ1 ≫ iterFreeCast A B hab = φ2),
          renameHom φ1 ≫ comulPow A B a (k - a) ≫ iterFreeCast A B (Nat.add_sub_of_le ha) =
          renameHom φ2 ≫ comulPow A B b (k - b) ≫ iterFreeCast A B (Nat.add_sub_of_le hb) := by
        intro a b hab ha hb φ1 φ2 hφ
        subst hab
        simp only [iterFreeCast_refl, Category.comp_id] at hφ
        subst hφ; rfl
      rw [barMap_succ (g.comp f), Category.assoc]
      exact (hfinal _ _ hbc_eq (belowCount_le f' m0) (belowCount_le (g.comp f) l) _ _ hinner).symm
  have stdAug_comp_barMap : ∀ {k l : ℕ} (f : Fin k →o Fin l),
      (stdAug A B k).comp (barMap A B f).hom = stdAug A B l := by
    intro k l f
    have h := barMap_comp l (finZeroOrderHom k) f
    have hf : f.comp (finZeroOrderHom k) = finZeroOrderHom l := by ext i; exact Fin.elim0 i
    rw [hf] at h
    exact (congrArg CommAlgCat.Hom.hom h).symm
  have augmentedCotangentMap_tmul_D : ∀ {S T : Type u} [CommRing S] [Algebra A S]
      [CommRing T] [Algebra A T] {augS : S →ₐ[A] B} {augT : T →ₐ[A] B}
      (φ : S →ₐ[A] T) (hφ : augT.comp φ = augS) (b : B) (s : S),
      let : Algebra S B := augS.toRingHom.toAlgebra
      let : Algebra T B := augT.toRingHom.toAlgebra
      (augmentedCotangentMap φ hφ).hom (b ⊗ₜ[S] KaehlerDifferential.D A S s) =
        b ⊗ₜ[T] KaehlerDifferential.D A T (φ s) := by
    intro S T _ _ _ _ augS augT φ hφ b s
    let : Algebra S B := augS.toRingHom.toAlgebra
    let : Algebra T B := augT.toRingHom.toAlgebra
    simp only [augmentedCotangentMap, ModuleCat.hom_ofHom,
      TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
      LinearMap.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    change b • ((1 : B) ⊗ₜ[T] KaehlerDifferential.D A T (φ s)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have augmentedCotangentMap_ext : ∀ {S T : Type u} [CommRing S] [Algebra A S]
      [CommRing T] [Algebra A T] {augS : S →ₐ[A] B} {augT : T →ₐ[A] B}
      (f g : augmentedCotangentModuleCat A B S augS ⟶ augmentedCotangentModuleCat A B T augT),
      (∀ (b : B) (s : S),
        let : Algebra S B := augS.toRingHom.toAlgebra
        f.hom (b ⊗ₜ[S] KaehlerDifferential.D A S s) = g.hom (b ⊗ₜ[S] KaehlerDifferential.D A S s)) →
      f = g := by
    intro S T _ _ _ _ augS augT f g h
    let : Algebra S B := augS.toRingHom.toAlgebra
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b ω =>
      obtain ⟨w, rfl⟩ := KaehlerDifferential.linearCombination_surjective A S ω
      induction w using Finsupp.induction_linear with
      | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
      | add u v hu hv => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hu, hv]
      | single s1 s2 =>
        simp only [Finsupp.linearCombination_single]
        rw [← TensorProduct.smul_tmul]
        exact h (s2 • b) s1
  exact
    { obj := fun Δ => augmentedCotangentModuleCat A B (iterFree A B (Δ.unop.len + 1))
        (stdAug A B (Δ.unop.len + 1))
      map := fun f => augmentedCotangentMap (barMap A B f.unop.toOrderHom).hom
        (stdAug_comp_barMap f.unop.toOrderHom)
      map_id := fun Δ => by
        have h1 : barMap A B (𝟙 Δ).unop.toOrderHom = 𝟙 (iterFree A B (Δ.unop.len + 1)) :=
          barMap_id (Δ.unop.len + 1)
        apply augmentedCotangentMap_ext
        intro b s
        rw [augmentedCotangentMap_tmul_D, h1]
        rfl
      map_comp := fun f g => by
        have h1 : barMap A B (f ≫ g).unop.toOrderHom =
            barMap A B f.unop.toOrderHom ≫ barMap A B g.unop.toOrderHom :=
          barMap_comp _ g.unop.toOrderHom f.unop.toOrderHom
        apply augmentedCotangentMap_ext
        intro b s
        rw [augmentedCotangentMap_tmul_D, h1, ModuleCat.hom_comp, LinearMap.comp_apply,
          augmentedCotangentMap_tmul_D, augmentedCotangentMap_tmul_D]
        rfl }

/-- The canonical cotangent chain complex `Alt(B ⊗_{P_.} Ω_{P_./A})` of `B` over `A`. -/
noncomputable def andreQuillenComplex (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ChainComplex (ModuleCat.{u} B) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} B)).obj (cotangentSimplicial A B)

/-- The `n`-th Andre-Quillen homology module `H_n(A, B, B)` of a commutative `A`-algebra `B`. -/
noncomputable def AndreQuillenHomology (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) : ModuleCat.{u} B :=
  (andreQuillenComplex A B).homology n

/-- **MathOverflow #172977**: Let `(A, m, k)` be a commutative local ring. If the Andre-Quillen
homology modules `H_n(A, k, k)` vanish for all `n >= 3`, does `A` necessarily have finite
injective dimension over itself? -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A],
      (∀ n : ℕ, 3 ≤ n → Subsingleton (AndreQuillenHomology A (IsLocalRing.ResidueField A) n)) →
      ∃ d : ℕ, CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of A A) d := by
  sorry

end OMA.S_mo_172977
