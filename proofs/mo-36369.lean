import OMAStatements.S_mo_36369
import Mathlib

open OMA.S_mo_36369

namespace RelativeBound

variable {K : Type*} {G : Type*} [Field K] [Group G] {m n : ℕ}

abbrev orbitSet (ρ : Representation K G (Fin n → K)) (S : Set (CoordinateRing K n)) :=
  {y | ∃ (g : G) (x : CoordinateRing K n), x ∈ S ∧ coordinateAction ρ g x = y}

lemma actLinear (ρ : Representation K G (Fin n → K)) (g : G)
    (u : Module.Dual K (Fin n → K)) :
    coordinateAction ρ g (SymmetricAlgebra.ι K _ u) =
      SymmetricAlgebra.ι K _ ((ρ g⁻¹).dualMap u) :=
  SymmetricAlgebra.lift_ι_apply _ _

lemma actOne (ρ : Representation K G (Fin n → K)) (x : CoordinateRing K n) :
    coordinateAction ρ 1 x = x := by
  have h : coordinateAction ρ 1 = AlgHom.id K (CoordinateRing K n) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro u
    change coordinateAction ρ 1 (SymmetricAlgebra.ι K _ u) = SymmetricAlgebra.ι K _ u
    rw [actLinear, inv_one, map_one] <;> rfl
  rw [h] <;> rfl

lemma actMul (ρ : Representation K G (Fin n → K)) (g h : G)
    (x : CoordinateRing K n) :
    coordinateAction ρ (g * h) x = coordinateAction ρ g (coordinateAction ρ h x) := by
  have he : coordinateAction ρ (g * h) =
      (coordinateAction ρ g).comp (coordinateAction ρ h) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro u
    change coordinateAction ρ (g * h) (SymmetricAlgebra.ι K _ u) =
      coordinateAction ρ g (coordinateAction ρ h (SymmetricAlgebra.ι K _ u))
    rw [actLinear, actLinear, actLinear, mul_inv_rev, map_mul] <;> rfl
  rw [he] <;> rfl

lemma orbitClosed (ρ : Representation K G (Fin n → K)) {S : Set (CoordinateRing K n)}
    (g : G) {x : CoordinateRing K n} (hx : x ∈ orbitSet ρ S) :
    coordinateAction ρ g x ∈ orbitSet ρ S := by
  obtain ⟨h, y, hy, rfl⟩ := hx
  exact ⟨g * h, y, hy, actMul ρ g h y⟩

lemma orbitContains (ρ : Representation K G (Fin n → K)) (S : Set (CoordinateRing K n)) :
    S ⊆ orbitSet ρ S :=
  fun x hx => ⟨1, x, hx, actOne ρ x⟩

lemma degreeImage {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F : A →ₐ[K] B) {S : Set A} {T : Set B} (h : ∀ x ∈ S, F x ∈ insert 0 T)
    {d : ℕ} {x : A} (hx : x ∈ degreeAtMost K A S d) :
    F x ∈ degreeAtMost K B T d := by
  unfold degreeAtMost at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, hs, rfl⟩ := hz
    rw [map_list_prod]
    by_cases h0 : (0 : B) ∈ l.map F
    · rw [List.prod_eq_zero h0]
      exact Submodule.zero_mem _
    apply Submodule.subset_span
    refine ⟨l.map F, by simpa only [List.length_map] using hl, ?_, rfl⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    rcases Set.mem_insert_iff.mp (h a (hs a ha)) with he | he
    · rw [he] at hb
      exact (h0 hb).elim
    · exact he
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

abbrev stationary {B : Type*} [CommRing B] [Algebra K B] (a : G → B →ₐ[K] B)
    (J : Subgroup G) : Set B := {x | ∀ g ∈ J, a g x = x}

lemma stationaryJoin {A : Type*} [CommRing A] [Algebra K A]
    (a : G → A →ₐ[K] A) (J : Subgroup G) {T : Set A}
    (ht : T ⊆ stationary a J) : (Algebra.adjoin K T : Set A) ⊆ stationary a J := by
  intro x hx g hg
  change x ∈ Algebra.adjoin K T at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact ht hz g hg
  | algebraMap r => exact (a g).commutes r
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]

lemma averageLift [Finite G] [CharZero K]
    {A : Type*} [CommRing A] [Algebra K A]
    {B : Type*} [CommRing B] [Algebra K B] (a : G → A →ₐ[K] A)
    (ham : ∀ g h x, a (g * h) x = a g (a h x))
    {b : G → B →ₐ[K] B} (F : A →ₐ[K] B) (he : ∀ g x, F (a g x) = b g (F x))
    (J : Subgroup G) (L : Submodule K A)
    (hl : ∀ g x, x ∈ L → a g x ∈ L)
    (x : A) (hx : x ∈ L) (hb : F x ∈ stationary b J) :
    ∃ y ∈ stationary a J, y ∈ L ∧ F y = F x := by
  classical
  letI := Fintype.ofFinite J
  let r := (Fintype.card J : K)⁻¹
  refine ⟨r • ∑ j : J, a (j : G) x, ?_, ?_, ?_⟩
  · intro g hg
    rw [map_smul, map_sum]
    simp only [← ham]
    exact congrArg (fun t : A => r • t)
      ((Group.mulLeft_bijective (⟨g, hg⟩ : J)).sum_comp (fun j : J => a (j : G) x))
  · exact L.smul_mem _ (L.sum_mem (fun j _ => hl _ _ hx))
  · have hf (j : J) : F (a (j : G) x) = F x := (he _ x).trans (hb _ j.property)
    have hc : (Fintype.card J : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [map_smul, map_sum, hf, Finset.sum_const, Finset.card_univ]
    dsimp only [r]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma invariantLift [Finite G] [CharZero K]
    {B : Type*} [CommRing B] [Algebra K B] {a : G → B →ₐ[K] B}
    {σ : Representation K G (Fin m → K)}
    (F : CoordinateRing K m →ₐ[K] B)
    (he : ∀ (g : G) x, F (coordinateAction σ g x) = a g (F x))
    (J : Subgroup G) {y : B} (hy : y ∈ F.range)
    (hj : y ∈ stationary a J) :
    ∃ z ∈ invariants σ J, F z = y := by
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨z, hz, _, hez⟩ := averageLift (coordinateAction σ) (actMul σ) F he J ⊤
    (fun _ _ _ => by simp) x (by simp) hj
  exact ⟨z, hz, hez⟩

lemma preimageGenerators {σ : Representation K G (Fin m → K)} (J : Subgroup G)
    {B : Type*} [CommRing B] [Algebra K B] (F : CoordinateRing K m →ₐ[K] B)
    (T : Set B)
    (h : ∀ x ∈ invariants σ J, F x ∈ Algebra.adjoin K (F '' invariants σ J ∩ T)) :
    (Algebra.adjoin K (invariants σ J ∩ F ⁻¹' (insert 0 T)) : Set (CoordinateRing K m)) =
      invariants σ J := by
  let S := invariants σ J ∩ F ⁻¹' (insert 0 T)
  let A := Algebra.adjoin K S
  have ha : (A : Set (CoordinateRing K m)) ⊆ invariants σ J :=
    stationaryJoin (coordinateAction σ) J Set.inter_subset_left
  refine Set.Subset.antisymm ha ?_
  intro x hx
  have hle : Algebra.adjoin K (F '' invariants σ J ∩ T) ≤ A.map F := by
    apply Algebra.adjoin_le
    rintro y ⟨⟨z, hz, rfl⟩, hT⟩
    exact Subalgebra.mem_map.mpr ⟨z, Algebra.subset_adjoin
      (show z ∈ S from ⟨hz, Set.mem_insert_of_mem _ hT⟩), rfl⟩
  obtain ⟨z, hz, he⟩ := Subalgebra.mem_map.mp (hle (h x hx))
  have hr : x - z ∈ S := by
    constructor
    · intro g hg
      rw [map_sub, hx g hg, ha hz g hg]
    · change F (x - z) ∈ insert 0 T
      rw [map_sub, he, sub_self]
      exact Set.mem_insert _ _
  change x ∈ A
  have heq := A.add_mem (Algebra.subset_adjoin hr) hz
  rwa [sub_add_cancel] at heq

set_option maxHeartbeats 700000 in
lemma descend [Finite G] [CharZero K]
    {B : Type*} [CommRing B] [Algebra K B] {a : G → B →ₐ[K] B}
    {σ : Representation K G (Fin m → K)}
    {J : Subgroup G} {d : ℕ} (hd : IsRelativeNoetherBound K J d)
    (F : CoordinateRing K m →ₐ[K] B)
    (he : ∀ (g : G) x, F (coordinateAction σ g x) = a g (F x))
    (T : Set B)
    (ht : ∀ (g : G) y, y ∈ T → a g y ∈ T)
    (h : ∀ x ∈ invariants σ J, F x ∈ Algebra.adjoin K (F '' invariants σ J ∩ T))
    {y : B} (hy : y ∈ F.range) (hg : y ∈ stationary a ⊤) :
    y ∈ Algebra.adjoin K (stationary a ⊤ ∩ ↑(degreeAtMost K B T d)) := by
  let S := invariants σ J ∩ F ⁻¹' (insert 0 T)
  let L := Algebra.adjoin K (stationary a ⊤ ∩ ↑(degreeAtMost K B T d))
  obtain ⟨z, hz, rfl⟩ := invariantLift F he ⊤ hy hg
  have hb : (Algebra.adjoin K
      (invariants σ ⊤ ∩ ↑(degreeAtMost K (CoordinateRing K m) (orbitSet σ S) d)) :
      Set (CoordinateRing K m)) = invariants σ ⊤ :=
    hd m σ S (preimageGenerators J F T h)
  have hS : ∀ u ∈ orbitSet σ S, F u ∈ insert 0 T := by
    rintro u ⟨g, x, hx, rfl⟩
    rw [he]
    have hxt : F x ∈ insert 0 T := hx.2
    rcases Set.mem_insert_iff.mp hxt with h0 | h1
    · rw [h0, map_zero]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (ht g _ h1)
  have hle : Algebra.adjoin K
      (invariants σ ⊤ ∩ ↑(degreeAtMost K (CoordinateRing K m) (orbitSet σ S) d)) ≤
      L.comap F := by
    apply Algebra.adjoin_le
    rintro x ⟨hx, hx'⟩
    change F x ∈ L
    apply Algebra.subset_adjoin
    refine ⟨?_, degreeImage F hS hx'⟩
    intro g hg'
    rw [← he, hx g hg']
  exact hle (show z ∈ Algebra.adjoin K
    (invariants σ ⊤ ∩ ↑(degreeAtMost K (CoordinateRing K m) (orbitSet σ S) d)) from
      (Set.ext_iff.mp hb z).mpr hz)

set_option maxHeartbeats 1200000 in
lemma permutationCover {B : Type*} [CommRing B] [Algebra K B] (a : G → B →ₐ[K] B)
    (ha1 : ∀ y, a 1 y = y) (ham : ∀ (g h : G) y, a (g * h) y = a g (a h y))
    (T : Set B) (hf : T.Finite)
    (ht : ∀ (g : G) y, y ∈ T → a g y ∈ T) :
    ∃ (k : ℕ) (σ : Representation K G (Fin k → K))
        (F : CoordinateRing K k →ₐ[K] B),
      (∀ (g : G) x, F (coordinateAction σ g x) = a g (F x)) ∧
      F.range = Algebra.adjoin K T := by
  classical
  letI := hf.fintype
  let k := Fintype.card T
  let e : Fin k ≃ T := (Fintype.equivFin T).symm
  let v : Fin k → B := fun i => (e i).val
  let p : G → Fin k → Fin k := fun g i =>
    e.symm ⟨a g (v i), ht g (v i) (e i).property⟩
  have hp (g : G) (i : Fin k) : v (p g i) = a g (v i) := by
    dsimp only [v, p]
    rw [e.apply_symm_apply]
  have hv : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  have h1 (i : Fin k) : p 1 i = i := hv ((hp 1 i).trans (ha1 (v i)))
  have hm (g h : G) (i : Fin k) : p (g * h) i = p g (p h i) := by
    apply hv
    rw [hp, hp, hp, ham g h (v i)]
  let σ : Representation K G (Fin k → K) :=
    { toFun := fun g =>
        { toFun := fun x i => x (p g⁻¹ i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext
        intro x
        funext i
        change x (p (1 : G)⁻¹ i) = x i
        rw [inv_one, h1]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        funext i
        change x (p (g * h)⁻¹ i) = x (p h⁻¹ (p g⁻¹ i))
        rw [mul_inv_rev, hm] }
  let b := (Pi.basisFun K (Fin k)).dualBasis
  have hb (i : Fin k) (x : Fin k → K) : b i x = x i := by
    exact ((Pi.basisFun K (Fin k)).dualBasis_apply i x).trans (Pi.basisFun_repr K (Fin k) x i)
  have hb' (g : G) (i : Fin k) : (σ g⁻¹).dualMap (b i) = b (p g i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.dualMap_apply, hb, hb]
    change x (p g⁻¹⁻¹ i) = x (p g i)
    rw [inv_inv]
  let F : CoordinateRing K k →ₐ[K] B :=
    SymmetricAlgebra.lift (b.constr K v)
  have hF (i : Fin k) : F (SymmetricAlgebra.ι K _ (b i)) = v i := by
    exact (SymmetricAlgebra.lift_ι_apply (b.constr K v) (b i)).trans (b.constr_basis K v i)
  refine ⟨k, σ, F, ?_, le_antisymm ?_ ?_⟩
  · intro g x
    have hh : F.comp (coordinateAction σ g) = (a g).comp F := by
      apply SymmetricAlgebra.algHom_ext
      apply b.ext
      intro i
      change F (coordinateAction σ g (SymmetricAlgebra.ι K _ (b i))) =
        a g (F (SymmetricAlgebra.ι K _ (b i)))
      rw [actLinear, hb', hF, hp, hF]
    exact DFunLike.congr_fun hh x
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    change F x ∈ Algebra.adjoin K T
    induction x using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes F r]
      exact Subalgebra.algebraMap_mem _ _
    | ι u =>
      rw [← b.sum_repr u, map_sum, map_sum]
      apply Subalgebra.sum_mem
      intro i _
      rw [map_smul, map_smul, hF]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (e i).property) _
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · apply Algebra.adjoin_le
    intro y hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact ⟨SymmetricAlgebra.ι K _ (b i), (hF i).trans (congrArg Subtype.val hi)⟩

set_option maxHeartbeats 700000 in
theorem finiteAlgebraTransfer [Finite G] [CharZero K]
    {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (a : G → A →ₐ[K] A) (ha1 : ∀ y, a 1 y = y)
    (ham : ∀ (g h : G) y, a (g * h) y = a g (a h y))
    {J : Subgroup G} {d : ℕ} (hd : IsRelativeNoetherBound K J d)
    (T : Set A) (ht : ∀ (g : G) y, y ∈ T → a g y ∈ T)
    (hgen : stationary a J ⊆ Algebra.adjoin K (stationary a J ∩ T)) :
    stationary a ⊤ ⊆ Algebra.adjoin K (stationary a ⊤ ∩ ↑(degreeAtMost K A T d)) := by
  classical
  obtain ⟨V, hv, hg⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := K) (A := A))
  let U := ⋃ g : G, a g '' V
  have hu : U.Finite := Set.finite_iUnion fun g => hv.image (a g)
  have hs (g : G) (y : A) (hy : y ∈ U) : a g y ∈ U := by
    obtain ⟨h, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨g * h, z, hz, ham g h z⟩
  obtain ⟨m, σ, F, he, hr⟩ := permutationCover a ha1 ham U hu hs
  have hall (x : A) : x ∈ F.range := by
    have hV : V ⊆ U := fun z hz => Set.mem_iUnion.mpr ⟨1, z, hz, ha1 _⟩
    rw [hr]
    exact Algebra.adjoin_mono hV (show x ∈ Algebra.adjoin K V by rw [hg]; trivial)
  intro y hy
  refine descend hd F he T ht ?_ (hall y) hy
  intro x hx
  have hi : F x ∈ stationary a J := by
    intro g hg
    rw [← he, hx g hg]
  refine Algebra.adjoin_mono ?_ (hgen hi)
  rintro z ⟨hz, hzT⟩
  exact ⟨invariantLift F he J (hall z) hz, hzT⟩

end RelativeBound

namespace RelativeBound

variable {K : Type*} {G : Type*} {A : Type*} [Field K] [Group G] [CommRing A] [Algebra K A]

lemma dualOutside {V : Type*} [AddCommGroup V] [Module K V] {F : Submodule K V}
    {x : V} (hx : x ∉ F) :
    ∃ ψ : Module.Dual K V, ψ x ≠ 0 ∧ ∀ z ∈ F, ψ z = 0 := by
  obtain ⟨ψ, hn, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨ψ, hn, ?_⟩
  intro z hz
  have hm : ψ z ∈ F.map ψ := ⟨z, hz, rfl⟩
  rwa [he, Submodule.mem_bot] at hm

abbrev orbitDual (a : G → A →ₐ[K] A) (J : Subgroup G) [Fintype J] (ψ : Module.Dual K A) :=
  ∑ j : J, ψ.comp (a (j : G)).toLinearMap

lemma orbitDualEval (a : G → A →ₐ[K] A) (J : Subgroup G) [Fintype J]
    (ψ : Module.Dual K A) (x : A) : orbitDual a J ψ x = ∑ j : J, ψ (a (j : G) x) := by
  simp only [orbitDual, LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

lemma orbitDualFixed (a : G → A →ₐ[K] A)
    (ham : ∀ (g h : G) y, a (g * h) y = a g (a h y)) {J : Subgroup G} [Fintype J]
    (ψ : Module.Dual K A) {g : G} (hg : g ∈ J) (x : A) :
    orbitDual a J ψ (a g x) = orbitDual a J ψ x := by
  rw [orbitDualEval, orbitDualEval]
  simp only [← ham]
  exact (Group.mulRight_bijective (⟨g, hg⟩ : J)).sum_comp (fun j : J => ψ (a (j : G) x))

set_option maxHeartbeats 700000 in
lemma interpolateFinite {X : Type*} [Finite X] (P : Subalgebra K (X → K))
    {u : X → K} (hs : ∀ s t, u s ≠ u t → ∃ p ∈ P, p s ≠ p t) : u ∈ P := by
  classical
  have he (V : Finset X) : ∃ p ∈ P, ∀ s ∈ V, p s = u s := by
    induction V using Finset.induction_on with
    | empty => exact ⟨0, P.zero_mem, by simp⟩
    | @insert t V _ ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      by_cases ht : v t = u t
      · refine ⟨v, hv, ?_⟩
        intro s h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact ht
        · exact hv' s h
      have hf (s : X) (h : s ∈ V) : ∃ p ∈ P, p t ≠ p s := by
        by_cases hts : u t = u s
        · exact ⟨v, hv, by rw [hv' s h, ← hts]; exact ht⟩
        · exact hs t s hts
      choose! p hp hne using hf
      let q : X → X → K := fun s => (p s t - p s s)⁻¹ • (p s - algebraMap K _ (p s s))
      have hq (s : X) (h : s ∈ V) : q s ∈ P :=
        P.smul_mem (P.sub_mem (hp s h) (P.algebraMap_mem _)) _
      have hq1 (s : X) (h : s ∈ V) : q s t = 1 := by
        change (p s t - p s s)⁻¹ * (p s t - p s s) = 1
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (hne _ h))
      have hq0 (s : X) : q s s = 0 := by
        change (p s t - p s s)⁻¹ * (p s s - p s s) = 0
        rw [sub_self, mul_zero]
      refine ⟨v + (u t - v t) • ∏ s ∈ V, q s,
        P.add_mem hv (P.smul_mem (P.prod_mem hq) _), ?_⟩
      intro s h
      rw [Pi.add_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [Finset.prod_eq_one hq1]
        ring
      · have hz : (∏ c ∈ V, q c s) = 0 :=
          Finset.prod_eq_zero (f := fun c => q c s) h (hq0 s)
        rw [hz, mul_zero, add_zero, hv' s h]
  letI := Fintype.ofFinite X
  obtain ⟨p, hp, hu⟩ := he Finset.univ
  have heq : p = u := funext fun s => hu s (Finset.mem_univ s)
  rwa [heq] at hp

def leftShift (K : Type*) [Field K] (g : G) : (G → K) →ₐ[K] (G → K) where
  toFun f s := f (g⁻¹ * s)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma leftShiftFixed {J : Subgroup G} {x : G → K}
    (hx : x ∈ stationary (leftShift K) J) {s t : G} (h : s * t⁻¹ ∈ J) :
    x s = x t := by
  have he := congrFun (hx _ (J.inv_mem h)) t
  change x ((s * t⁻¹)⁻¹⁻¹ * t) = x t at he
  rwa [inv_inv, inv_mul_cancel_right] at he

open TrivSqZeroExt

def dualShift (K : Type*) [Field K] (g : G) :
    DualNumber (G → K) →ₐ[K] DualNumber (G → K) where
  toFun x := (leftShift K g x.fst, leftShift K g x.snd)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma dualShift_fixed {J : Subgroup G} {x : DualNumber (G → K)} :
    x ∈ stationary (dualShift K) J ↔
      x.fst ∈ stationary (leftShift K) J ∧ x.snd ∈ stationary (leftShift K) J := by
  constructor
  · intro h
    exact ⟨fun g hg => congrArg TrivSqZeroExt.fst (h g hg),
      fun g hg => congrArg TrivSqZeroExt.snd (h g hg)⟩
  · intro h g hg
    exact TrivSqZeroExt.ext (h.1 g hg) (h.2 g hg)

def dualLetters (W : Set (G → K)) (r : G → K) : Set (DualNumber (G → K)) :=
  TrivSqZeroExt.inl '' W ∪ {x | ∃ a : K, TrivSqZeroExt.inr (a • r) = x}

lemma dualLetters_stable {W : Set (G → K)} {r : G → K}
    (hw : ∀ (g : G) x, x ∈ W → leftShift K g x ∈ W)
    (hr : ∀ g, ∃ c : K, leftShift K g r = c • r)
    (g : G) (x : DualNumber (G → K)) (hx : x ∈ dualLetters W r) :
    dualShift K g x ∈ dualLetters W r := by
  rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨leftShift K g y, hw g y hy, rfl⟩
  · obtain ⟨c, hc⟩ := hr g
    refine Or.inr ⟨a * c, TrivSqZeroExt.ext rfl ?_⟩
    change (a * c) • r = leftShift K g (a • r)
    rw [map_smul, hc, smul_smul]

set_option maxHeartbeats 700000 in
lemma dualLetters_generate [Finite G] {J : Subgroup G} {W : Set (G → K)} {r : G → K}
    (hs : ∀ s t : G, s * t⁻¹ ∉ J → ∃ p ∈ stationary (leftShift K) J ∩ W, p s ≠ p t)
    (hr : r ∈ stationary (leftShift K) J) (hn : ∀ g, r g ≠ 0) :
    stationary (dualShift K) J ⊆
      Algebra.adjoin K (stationary (dualShift K) J ∩ dualLetters W r) := by
  let D := Algebra.adjoin K (stationary (dualShift K) J ∩ dualLetters W r)
  have hz : (0 : G → K) ∈ stationary (leftShift K) J := fun g _ => map_zero (leftShift K g)
  have hl {f : G → K} (hf : f ∈ stationary (leftShift K) J) :
      (inl f : DualNumber (G → K)) ∈ D := by
    change f ∈ D.comap (inlAlgHom K (G → K) (G → K))
    apply interpolateFinite
    intro s t hst
    obtain ⟨p, hp, he⟩ := hs s t (fun hj => hst (leftShiftFixed hf hj))
    refine ⟨p, ?_, he⟩
    change (inl p : DualNumber (G → K)) ∈ D
    exact Algebra.subset_adjoin
      ⟨dualShift_fixed.mpr ⟨hp.1, hz⟩, Or.inl ⟨p, hp.2, rfl⟩⟩
  have hd : (inr r : DualNumber (G → K)) ∈ D :=
    Algebra.subset_adjoin ⟨dualShift_fixed.mpr ⟨hz, hr⟩, Or.inr ⟨1, by rw [one_smul]⟩⟩
  intro x hx
  obtain ⟨hf, ht⟩ := dualShift_fixed.mp hx
  let y := x.snd / r
  have hy : y ∈ stationary (leftShift K) J := by
    intro g hg
    funext s
    change x.snd (g⁻¹ * s) / r (g⁻¹ * s) = x.snd s / r s
    exact congrArg₂ (· / ·) (congrFun (ht g hg) s) (congrFun (hr g hg) s)
  have he : y * r = x.snd := funext fun g => div_mul_cancel₀ _ (hn g)
  have hm := D.mul_mem (hl hy) hd
  rw [inl_mul_inr, smul_eq_mul, he] at hm
  have ha := D.add_mem (hl hf) hm
  rwa [inl_fst_add_inr_snd_eq] at ha

set_option maxHeartbeats 700000 in
lemma dual_word {W : Set (G → K)} {r : G → K} (l : List (DualNumber (G → K)))
    (hl : ∀ x ∈ l, x ∈ dualLetters W r) :
    (∃ p : List (G → K), (∀ f ∈ p, f ∈ W) ∧ p.length = l.length ∧ l.prod = inl p.prod) ∨
    ∃ (p : List (G → K)) (a : K), (∀ f ∈ p, f ∈ W) ∧ p.length < l.length ∧
      l.prod = inr (a • (r * p.prod)) := by
  induction l with
  | nil => exact Or.inl ⟨[], by simp, rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hl
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · rcases ih ht with ⟨p, hp, he, hv⟩ | ⟨p, a, hp, he, hv⟩
      · refine Or.inl ⟨f :: p, List.forall_mem_cons.mpr ⟨hf, hp⟩, ?_, ?_⟩
        · simp only [List.length_cons, he]
        · rw [List.prod_cons, hv, inl_mul_inl, List.prod_cons]
      · refine Or.inr ⟨f :: p, a, List.forall_mem_cons.mpr ⟨hf, hp⟩, ?_, ?_⟩
        · exact Nat.succ_lt_succ he
        · rw [List.prod_cons, hv, inl_mul_inr, smul_eq_mul, mul_smul_comm,
            mul_left_comm f r, List.prod_cons]
    · rcases ih ht with ⟨p, hp, he, hv⟩ | ⟨p, b, _, _, hv⟩
      · refine Or.inr ⟨p, a, hp,
          by simpa only [List.length_cons, he] using Nat.lt_succ_self l.length, ?_⟩
        rw [List.prod_cons, hv, mul_comm, inl_mul_inr, smul_eq_mul, mul_smul_comm,
          mul_comm p.prod r]
      · refine Or.inr ⟨[], 0, by simp, Nat.succ_pos _, ?_⟩
        rw [List.prod_cons, hv, inr_mul_inr, zero_smul, inr_zero]

lemma dual_average [Fintype G] {W : Set (G → K)} {r : G → K} {d : ℕ}
    (hm : ∀ p : List (G → K), (∀ f ∈ p, f ∈ W) → p.length < d →
      ∑ g, r g * p.prod g = 0)
    {x : DualNumber (G → K)} (hx : x ∈ degreeAtMost K _ (dualLetters W r) d) :
    ∑ g, x.snd g = 0 := by
  unfold degreeAtMost at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, ht, rfl⟩ := hy
    rcases dual_word l ht with ⟨p, _, _, h⟩ | ⟨p, a, hp, he, h⟩
    · simp only [h, snd_inl, Pi.zero_apply, Finset.sum_const_zero]
    · simp only [h, snd_inr, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      rw [← Finset.mul_sum, hm p hp (he.trans_le hl), mul_zero]
  | zero => simp only [snd_zero, Pi.zero_apply, Finset.sum_const_zero]
  | add y z _ _ hy hz =>
    simp only [snd_add, Pi.add_apply, Finset.sum_add_distrib, hy, hz, zero_add]
  | smul a y _ hy =>
    simp only [snd_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hy, mul_zero]

lemma dual_low [Fintype G] [CharZero K] {W : Set (G → K)} {r : G → K} {d : ℕ}
    (hm : ∀ p : List (G → K), (∀ f ∈ p, f ∈ W) → p.length < d →
      ∑ g, r g * p.prod g = 0)
    {x : DualNumber (G → K)}
    (hx : x ∈ Algebra.adjoin K (stationary (dualShift K) ⊤ ∩
      ↑(degreeAtMost K _ (dualLetters W r) d))) : x.snd = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    have hs := (dualShift_fixed.mp hy.1).2
    have he : y.snd = fun _ => y.snd 1 :=
      funext fun g => leftShiftFixed hs (s := g) (t := 1) (Subgroup.mem_top _)
    have hz := dual_average hm hy.2
    rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
    have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 := (mul_eq_zero.mp hz).resolve_left hn
    rw [he, h1] <;> rfl
  | algebraMap a => rfl
  | add y z _ _ hy hz => rw [snd_add, hy, hz, zero_add]
  | mul y z _ _ hy hz => rw [DualNumber.snd_mul, hy, hz, mul_zero, zero_mul, add_zero]

set_option maxHeartbeats 1200000 in
theorem dual_obstruction [Fintype G] [CharZero K] {J : Subgroup G} {d : ℕ}
    {W : Set (G → K)} {r : G → K}
    (hw : ∀ (g : G) x, x ∈ W → leftShift K g x ∈ W)
    (hs : ∀ s t : G, s * t⁻¹ ∉ J → ∃ p ∈ stationary (leftShift K) J ∩ W, p s ≠ p t)
    (hr : r ∈ stationary (leftShift K) J) (hn : ∀ g, r g ≠ 0)
    (hc : ∀ g, ∃ c : K, leftShift K g r = c • r)
    (hm : ∀ p : List (G → K), (∀ f ∈ p, f ∈ W) → p.length < d →
      ∑ g, r g * p.prod g = 0) : ¬IsRelativeNoetherBound K J d := by
  intro hd
  letI : Module.Finite K (DualNumber (G → K)) :=
    inferInstanceAs (Module.Finite K ((G → K) × (G → K)))
  have h1 (x : G → K) : leftShift K (1 : G) x = x := by
    funext t
    change x ((1 : G)⁻¹ * t) = x t
    rw [inv_one, one_mul]
  have h2 (g h : G) (x : G → K) :
      leftShift K (g * h) x = leftShift K g (leftShift K h x) := by
    funext t
    change x ((g * h)⁻¹ * t) = x (h⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, mul_assoc]
  have hfix : (inr 1 : DualNumber (G → K)) ∈ stationary (dualShift K) ⊤ :=
    dualShift_fixed.mpr ⟨fun g _ => map_zero (leftShift K g), fun g _ => map_one (leftShift K g)⟩
  have he := finiteAlgebraTransfer (dualShift K)
    (fun x => TrivSqZeroExt.ext (h1 x.fst) (h1 x.snd))
    (fun g h x => TrivSqZeroExt.ext (h2 g h x.fst) (h2 g h x.snd))
    hd (dualLetters W r) (dualLetters_stable hw hc) (dualLetters_generate hs hr hn) hfix
  exact one_ne_zero (show (1 : K) = 0 from congrFun (dual_low hm he) 1)

end RelativeBound

namespace RelativeBound

variable {K : Type*} {G : Type*} [Field K] [Group G] {n : ℕ}

lemma coordinateBasis (ρ : Representation K G (Fin n → K)) :
    ∃ S : Set (CoordinateRing K n), S.Finite ∧
      (Algebra.adjoin K S : Set (CoordinateRing K n)) = invariants ρ ⊥ := by
  let b := (Pi.basisFun K (Fin n)).dualBasis
  let v (i : Fin n) := SymmetricAlgebra.ι K _ (b i)
  refine ⟨Set.range v, Set.finite_range v, Set.Subset.antisymm ?_ ?_⟩
  · intro x _ g hg
    rw [Subgroup.mem_bot.mp hg, actOne]
  · intro x hx
    clear hx
    change x ∈ Algebra.adjoin K (Set.range v)
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => exact Subalgebra.algebraMap_mem _ _
    | ι u =>
      rw [← b.sum_repr u, map_sum]
      apply Subalgebra.sum_mem
      intro i _
      rw [map_smul]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
    | add x y hx hy => exact add_mem hx hy
    | mul x y hx hy => exact mul_mem hx hy

lemma traceFixed [Fintype G] (ρ : Representation K G (Fin n → K))
    (x : CoordinateRing K n) : (∑ g : G, coordinateAction ρ g x) ∈ invariants ρ ⊤ := by
  intro h _
  rw [map_sum]
  simp only [← actMul]
  exact (Group.mulLeft_bijective h).sum_comp (fun g => coordinateAction ρ g x)

lemma coordinateFiniteType (ρ : Representation K G (Fin n → K)) :
    Algebra.FiniteType K (CoordinateRing K n) := by
  obtain ⟨S, hs, hS⟩ := coordinateBasis ρ
  refine ⟨Subalgebra.fg_def.mpr ⟨S, hs, top_unique ?_⟩⟩
  intro x _
  exact (Set.ext_iff.mp hS x).mpr (by
    intro g hg
    rw [Subgroup.mem_bot.mp hg, actOne])

set_option maxHeartbeats 1200000 in
lemma finiteFiber {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (D : Subalgebra K A) [Module.Finite D A] (p : Ideal D) [p.IsMaximal] :
    Module.Finite K (A ⧸ p.map (algebraMap D A)) := by
  letI : Algebra.FiniteType K D :=
    ⟨fg_of_fg_of_fg K D A (Algebra.FiniteType.out) (Module.Finite.fg_top)
      Subtype.val_injective⟩
  letI := Ideal.Quotient.field p
  letI := finite_of_finite_type_of_isJacobsonRing K (D ⧸ p)
  letI : IsScalarTower K (D ⧸ p) (A ⧸ p.map (algebraMap D A)) :=
    IsScalarTower.to₁₃₄ K D (D ⧸ p) _
  letI : Module.Finite (D ⧸ p) (A ⧸ p.map (algebraMap D A)) :=
    Module.Finite.of_restrictScalars_finite D (D ⧸ p) _
  exact Module.Finite.trans (D ⧸ p) _

set_option maxHeartbeats 1200000 in
lemma traceProper [Fintype G] [CharZero K] (ρ : Representation K G (Fin n → K))
    (D : Subalgebra K (CoordinateRing K n))
    (hd : (D : Set (CoordinateRing K n)) ⊆ invariants ρ ⊤)
    [Module.Finite D (CoordinateRing K n)]
    (h : ¬ invariants ρ ⊤ ⊆ D) :
    ∃ p : Ideal D, p.IsMaximal ∧ ∃ x ∈ invariants ρ ⊤,
      ∀ y ∈ D, x - y ∉ p.map (algebraMap D (CoordinateRing K n)) := by
  classical
  let A := CoordinateRing K n
  let T : A → A := fun x => ∑ g : G, coordinateAction ρ g x
  have trace_of_fixed (x : A) (hx : x ∈ invariants ρ ⊤) :
      T x = (Fintype.card G : K) • x := by
    have he (g : G) := hx g (Subgroup.mem_top g)
    simp only [T, he, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  let L : Submodule D A :=
    { carrier := {x | T x ∈ D}
      zero_mem' := by simp [T]
      add_mem' := by
        intro x y hx hy
        change T (x + y) ∈ D
        have he : T (x + y) = T x + T y := by simp [T, Finset.sum_add_distrib]
        rw [he]
        exact D.add_mem hx hy
      smul_mem' := by
        intro d x hx
        have hfix (g : G) := hd d.property g (Subgroup.mem_top g)
        have he : T (d.val * x) = d.val * T x := by
          simp only [T, map_mul, hfix, Finset.mul_sum]
        change T (d.val * x) ∈ D
        rw [he]
        exact D.mul_mem d.property hx }
  have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : L ≠ ⊤ := by
    intro hl
    apply h
    intro x hx
    have ht : T x ∈ D := Submodule.eq_top_iff'.mp hl x
    rw [trace_of_fixed x hx] at ht
    exact (D.toSubmodule.smul_mem_iff hc).mp ht
  obtain ⟨E, he, hle⟩ := (eq_top_or_exists_le_coatom L).resolve_left hL
  letI : IsSimpleModule D (A ⧸ E) := isSimpleModule_iff_isCoatom.mpr he
  let p := Module.annihilator D (A ⧸ E)
  have hp : p.IsMaximal := IsSimpleModule.annihilator_isMaximal
  have hip : (p.map (algebraMap D A)).restrictScalars D ≤ E := by
    rw [← Ideal.smul_top_eq_map, Submodule.smul_le]
    intro r hr x _
    apply (Submodule.Quotient.mk_eq_zero E).mp
    rw [Submodule.Quotient.mk_smul]
    exact Module.mem_annihilator.mp hr (Submodule.Quotient.mk x)
  have hn : ∃ x ∈ invariants ρ ⊤, x ∉ E := by
    by_contra! hh
    apply he.1
    apply Submodule.eq_top_iff'.mpr
    intro x
    have htx := traceFixed ρ x
    have hlow : x - (Fintype.card G : K)⁻¹ • T x ∈ L := by
      change T (x - (Fintype.card G : K)⁻¹ • T x) ∈ D
      have hs (y : A) : T (x - y) = T x - T y := by
        simp only [T, map_sub, Finset.sum_sub_distrib]
      have hcT (c : K) (y : A) : T (c • y) = c • T y := by
        simp only [T, map_smul, Finset.smul_sum]
      rw [hs, hcT, trace_of_fixed (T x) htx, smul_smul, inv_mul_cancel₀ hc, one_smul,
        sub_self]
      exact D.zero_mem
    have ht := E.add_mem (hle hlow)
      (E.smul_of_tower_mem (Fintype.card G : K)⁻¹ (hh (T x) htx))
    rwa [sub_add_cancel] at ht
  obtain ⟨x, hx, hxe⟩ := hn
  refine ⟨p, hp, x, hx, ?_⟩
  intro y hy hxy
  have hyL : y ∈ L := by
    change T y ∈ D
    rw [trace_of_fixed y (hd hy)]
    exact D.smul_mem hy _
  have heq := E.add_mem (hip hxy) (hle hyL)
  rw [sub_add_cancel] at heq
  exact hxe heq

set_option maxHeartbeats 1200000 in
lemma quotientAction (ρ : Representation K G (Fin n → K))
    (D : Subalgebra K (CoordinateRing K n))
    (hd : (D : Set (CoordinateRing K n)) ⊆ invariants ρ ⊤) (p : Ideal D)
    (I : Ideal (CoordinateRing K n))
    (hi : I = p.map (algebraMap D (CoordinateRing K n))) :
    ∃ a : G → (CoordinateRing K n ⧸ I) →ₐ[K] (CoordinateRing K n ⧸ I),
      (∀ g x, Ideal.Quotient.mkₐ K I (coordinateAction ρ g x) =
        a g (Ideal.Quotient.mkₐ K I x)) ∧
      (∀ z, a 1 z = z) ∧ ∀ g h z, a (g * h) z = a g (a h z) := by
  have hle (g : G) : I ≤ I.comap (coordinateAction ρ g) := by
    have htop : p • (⊤ : Submodule D (CoordinateRing K n)) = I.restrictScalars D :=
      by rw [hi, Ideal.smul_top_eq_map]
    intro x hx
    have hx' : x ∈ p • (⊤ : Submodule D (CoordinateRing K n)) := by
      rw [htop]
      exact hx
    change coordinateAction ρ g x ∈ I
    refine Submodule.smul_induction_on hx' ?_ ?_
    · intro d hdp y _
      change coordinateAction ρ g (d.val * y) ∈ I
      rw [map_mul, hd d.property g (Subgroup.mem_top g)]
      have hh := Submodule.smul_mem_smul hdp
        (show coordinateAction ρ g y ∈ (⊤ : Submodule D (CoordinateRing K n)) from
          Submodule.mem_top)
      rw [htop] at hh
      exact hh
    · intro y z hy hz
      rw [map_add]
      exact I.add_mem hy hz
  let a := fun g => Ideal.quotientMapₐ I (coordinateAction ρ g) (hle g)
  let F := Ideal.Quotient.mkₐ K I
  have he (g : G) (x : CoordinateRing K n) :
      F (coordinateAction ρ g x) = a g (F x) := rfl
  refine ⟨a, he, ?_, ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K I z
    change F x = z at hx
    rw [← hx, ← he, actOne]
  · intro g h z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K I z
    change F x = z at hx
    rw [← hx, ← he, ← he, ← he, actMul]

lemma degreePreimage {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F : A →ₐ[K] B) (T : Set A) {x : B} {d : ℕ}
    (hx : x ∈ degreeAtMost K B (F '' T) d) :
    ∃ y ∈ degreeAtMost K A T d, F y = x := by
  have hl (l : List B) (h : ∀ z ∈ l, z ∈ F '' T) :
      ∃ a : List A, a.length = l.length ∧ (∀ u ∈ a, u ∈ T) ∧ F a.prod = l.prod := by
    induction l with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons y l ih =>
      obtain ⟨z, hz, rfl⟩ := h y List.mem_cons_self
      obtain ⟨a, he, ht, ha⟩ := ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))
      refine ⟨z :: a, by rw [List.length_cons, List.length_cons, he], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hz
        · exact ht u hu
      · rw [List.prod_cons, map_mul, ha, List.prod_cons]
  unfold degreeAtMost at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hlen, h, rfl⟩ := hz
    obtain ⟨a, he, ht, ha⟩ := hl l h
    exact ⟨a.prod, Submodule.subset_span ⟨a, he.le.trans hlen, ht, rfl⟩, ha⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero F⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨u + v, add_mem hu hv, map_add F _ _⟩
  | smul r y _ hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨r • u, Submodule.smul_mem _ r hu, map_smul F _ _⟩

end RelativeBound

namespace RelativeBound

universe u v

def algebraTest (K : Type u) [Field K] {G : Type v} [Group G] (H : Subgroup G) (d : ℕ) :
    Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B]
    (a : G → B →ₐ[K] B), (∀ x, a 1 x = x) →
    (∀ g h x, a (g * h) x = a g (a h x)) →
    ∀ T : Set B, (∀ g y, y ∈ T → a g y ∈ T) →
      stationary a H ⊆ Algebra.adjoin K (stationary a H ∩ T) →
      stationary a ⊤ ⊆ Algebra.adjoin K (stationary a ⊤ ∩ ↑(degreeAtMost K B T d))

variable {K : Type u} [Field K] {G : Type v} [Group G] {A : Type*} [CommRing A] [Algebra K A]

abbrev shortAlgebra (a : G → A →ₐ[K] A) (T : Set A) (d : ℕ) :=
  Algebra.adjoin K (stationary a ⊤ ∩ ↑(degreeAtMost K A T d))

lemma systemImage [Finite G] [CharZero K]
    {B : Type*} [CommRing B] [Algebra K B] (a : G → A →ₐ[K] A)
    (ham : ∀ g h x, a (g * h) x = a g (a h x))
    {b : G → B →ₐ[K] B} (F : A →ₐ[K] B) (hs : Function.Surjective F)
    (he : ∀ g x, F (a g x) = b g (F x)) {H : Subgroup G} {T : Set A}
    (hg : stationary a H ⊆ Algebra.adjoin K (stationary a H ∩ T)) :
    stationary b H ⊆ Algebra.adjoin K (stationary b H ∩ F '' T) := by
  intro z hz
  obtain ⟨x, rfl⟩ := hs z
  obtain ⟨y, hy, _, hyx⟩ := averageLift a ham F he H ⊤
    (fun _ _ _ => by simp) x (by simp) hz
  rw [← hyx]
  have h : Algebra.adjoin K (stationary a H ∩ T) ≤
      (Algebra.adjoin K (stationary b H ∩ F '' T)).comap F := by
    apply Algebra.adjoin_le
    rintro t ⟨ht, hT⟩
    change F t ∈ Algebra.adjoin K (stationary b H ∩ F '' T)
    apply Algebra.subset_adjoin
    refine ⟨?_, ⟨t, hT, rfl⟩⟩
    intro g h
    rw [← he, ht g h]
  exact h (hg hy)

lemma shortImage [Finite G] [CharZero K]
    {B : Type*} [CommRing B] [Algebra K B] (a : G → A →ₐ[K] A)
    (ham : ∀ g h x, a (g * h) x = a g (a h x))
    {b : G → B →ₐ[K] B} (F : A →ₐ[K] B) (he : ∀ g x, F (a g x) = b g (F x))
    {T : Set A} (ht : ∀ g x, x ∈ T → a g x ∈ T) (d : ℕ) :
    shortAlgebra b (F '' T) d ≤ (shortAlgebra a T d).map F := by
  apply Algebra.adjoin_le
  rintro z ⟨hz, hl⟩
  obtain ⟨x, hx, rfl⟩ := degreePreimage F T hl
  obtain ⟨y, hy, hyl, hey⟩ := averageLift a ham F he ⊤ (degreeAtMost K A T d)
    (fun g _ h => degreeImage (a g) (fun _ hu => Set.mem_insert_of_mem _ (ht g _ hu)) h)
    x hx hz
  exact Subalgebra.mem_map.mpr ⟨y, Algebra.subset_adjoin ⟨hy, hyl⟩, hey⟩

def detectsQuotients (a : G → A →ₐ[K] A) (D : Subalgebra K A) : Prop :=
  ∀ I : Ideal A, I ≠ ⊥ → (∀ g x, x ∈ I → a g x ∈ I) →
    ∀ x ∈ stationary a ⊤, ∃ y ∈ D, x - y ∈ I

def detectsProducts (a : G → A →ₐ[K] A) (D : Subalgebra K A) : Prop :=
  ∀ ψ : Module.Dual K A, (∀ g x, ψ (a g x) = ψ x) → (∀ z ∈ D, ψ z = 0) →
    (∃ z, ψ z ≠ 0) → ∀ x, (∀ y, ψ (x * y) = 0) → x = 0

set_option maxHeartbeats 700000 in
lemma nondegenerateOfQuotients [Finite G] [CharZero K] (a : G → A →ₐ[K] A)
    (ha1 : ∀ x, a 1 x = x) (ham : ∀ g h x, a (g * h) x = a g (a h x))
    {D : Subalgebra K A} (hq : detectsQuotients a D) : detectsProducts a D := by
  classical
  intro ψ hi hz hn x hx
  let I : Ideal A :=
    { carrier := {r | ∀ y, ψ (r * y) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro r s hr hs y
        rw [add_mul, map_add, hr y, hs y, add_zero]
      smul_mem' := by
        intro r s hs y
        change ψ (r * s * y) = 0
        rw [mul_comm r s, mul_assoc, hs (r * y)] }
  have hst (g : G) (r : A) (hr : r ∈ I) : a g r ∈ I := by
    intro t
    change ∀ y, ψ (r * y) = 0 at hr
    have he := hi g (r * a g⁻¹ t)
    rw [map_mul, ← ham, mul_inv_cancel, ha1, hr] at he
    exact he
  by_contra hne
  have hI : I ≠ ⊥ := by
    intro he
    have h : x ∈ I := hx
    rw [he, Ideal.mem_bot] at h
    exact hne h
  obtain ⟨z, hz'⟩ := hn
  letI := Fintype.ofFinite G
  let t := ∑ g : G, a g z
  have ht : t ∈ stationary a ⊤ := by
    intro s _
    simp only [t, map_sum, ← ham]
    exact (Group.mulLeft_bijective s).sum_comp (fun g : G => a g z)
  obtain ⟨y, hy, hty⟩ := hq I hI hst t ht
  change ∀ z, ψ ((t - y) * z) = 0 at hty
  have h0 := hty (1 : A)
  rw [mul_one, map_sub, hz y hy, sub_zero] at h0
  simp only [t, map_sum, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hz' h0

lemma formOutside [Finite G] [CharZero K] (a : G → A →ₐ[K] A)
    (ham : ∀ g h x, a (g * h) x = a g (a h x))
    {D : Subalgebra K A} (hd : (D : Set A) ⊆ stationary a ⊤)
    (h : ¬ stationary a ⊤ ⊆ D) :
    ∃ ψ : Module.Dual K A, (∀ g x, ψ (a g x) = ψ x) ∧
      (∀ z ∈ D, ψ z = 0) ∧ ∃ z, ψ z ≠ 0 := by
  classical
  letI := Fintype.ofFinite (⊤ : Subgroup G)
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp h
  obtain ⟨φ, hφ, hφ'⟩ := dualOutside (F := D.toSubmodule) hn
  refine ⟨orbitDual a ⊤ φ, fun g => orbitDualFixed a ham φ (Subgroup.mem_top g), ?_, x, ?_⟩
  · intro z hz
    rw [orbitDualEval]
    exact Finset.sum_eq_zero (fun g _ => by rw [hd hz g g.property, hφ' z hz])
  · have he (g : (⊤ : Subgroup G)) := hx g g.property
    simp only [orbitDualEval, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hφ

lemma lowForm [Fintype G] [CharZero K] (a : G → A →ₐ[K] A)
    (ham : ∀ g h x, a (g * h) x = a g (a h x))
    {T : Set A} (ht : ∀ g x, x ∈ T → a g x ∈ T) {d : ℕ}
    (ψ : Module.Dual K A) (hi : ∀ g x, ψ (a g x) = ψ x)
    (hz : ∀ z ∈ shortAlgebra a T d, ψ z = 0)
    {x : A} (hx : x ∈ degreeAtMost K A T d) :
    ψ x = 0 := by
  let r := ∑ g : G, a g x
  have hr : r ∈ shortAlgebra a T d := by
    apply Algebra.subset_adjoin
    constructor
    · intro g _
      simp only [r, map_sum, ← ham]
      exact (Group.mulLeft_bijective g).sum_comp (fun t : G => a t x)
    · apply Submodule.sum_mem
      intro g _
      exact degreeImage (a g) (fun z h => Set.mem_insert_of_mem _ (ht g z h)) hx
  have he := hz _ hr
  simp only [r, map_sum, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def belowDimension (K : Type u) [Field K] {G : Type v} [Group G] (H : Subgroup G) (d n : ℕ) :
    Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B], Module.finrank K B < n →
    ∀ (a : G → B →ₐ[K] B), (∀ x, a 1 x = x) →
    (∀ g h x, a (g * h) x = a g (a h x)) →
    ∀ T : Set B, (∀ g y, y ∈ T → a g y ∈ T) →
      stationary a H ⊆ Algebra.adjoin K (stationary a H ∩ T) →
      stationary a ⊤ ⊆ shortAlgebra a T d

lemma smallerFactor {B : Type*} [CommRing B] [Algebra K B] [Module.Finite K B]
    {I : Ideal B} (hi : I ≠ ⊥) :
    Module.finrank K (B ⧸ I) < Module.finrank K B := by
  let L := I.restrictScalars K
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hp : 0 < Module.finrank K L :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨x, hx⟩, fun h => hn (congrArg Subtype.val h)⟩
  change Module.finrank K (B ⧸ L) < Module.finrank K B
  have h := L.finrank_quotient_add_finrank
  omega

set_option maxHeartbeats 700000 in
lemma detectByInduction [Finite G] [CharZero K]
    {B : Type u} [CommRing B] [Algebra K B] [Module.Finite K B]
    {H : Subgroup G} {d : ℕ} (ih : belowDimension K H d (Module.finrank K B))
    (a : G → B →ₐ[K] B) (ha1 : ∀ z, a 1 z = z)
    (ham : ∀ g h z, a (g * h) z = a g (a h z))
    {T : Set B} (ht : ∀ g z, z ∈ T → a g z ∈ T)
    (hg : stationary a H ⊆ Algebra.adjoin K (stationary a H ∩ T)) :
    detectsQuotients a (shortAlgebra a T d) := by
  intro I hi hst x hx
  have hle (g : G) : I ≤ I.comap (a g) := fun z hz => hst g z hz
  let b := fun g => Ideal.quotientMapₐ I (a g) (hle g)
  let F := Ideal.Quotient.mkₐ K I
  have hf : Function.Surjective F := Ideal.Quotient.mkₐ_surjective K I
  have he (g : G) (z : B) : F (a g z) = b g (F z) := rfl
  have hb1 (z : B ⧸ I) : b 1 z = z := by
    obtain ⟨w, rfl⟩ := hf z
    rw [← he, ha1]
  have hbm (g h : G) (z : B ⧸ I) : b (g * h) z = b g (b h z) := by
    obtain ⟨w, rfl⟩ := hf z
    rw [← he, ← he, ← he, ham]
  have hu (g : G) (z : B ⧸ I) (hz : z ∈ F '' T) : b g z ∈ F '' T := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨a g w, ht g w hw, he g w⟩
  have hfx : F x ∈ stationary b ⊤ := by
    intro g hg
    rw [← he, hx g hg]
  have hl := ih _ (smallerFactor (K := K) hi) b hb1 hbm _ hu
    (systemImage a ham F hf he hg) hfx
  obtain ⟨y, hy, hey⟩ := Subalgebra.mem_map.mp (shortImage a ham F he ht d hl)
  exact ⟨y, hy, Ideal.Quotient.eq.mp hey.symm⟩

def pairingTest (K : Type u) [Field K] {G : Type v} [Group G] (H : Subgroup G) (d : ℕ) :
    Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B] (a : G → B →ₐ[K] B),
    (∀ z, a 1 z = z) → (∀ g h z, a (g * h) z = a g (a h z)) →
    ∀ T : Set B, (∀ g z, z ∈ T → a g z ∈ T) →
      stationary a H ⊆ Algebra.adjoin K (stationary a H ∩ T) →
      detectsProducts a (shortAlgebra a T d) →
      ∀ ψ : Module.Dual K B, (∀ g z, ψ (a g z) = ψ z) →
        (∀ z ∈ shortAlgebra a T d, ψ z = 0) →
        (∀ x ∈ degreeAtMost K B T d, ψ x = 0) → (∃ z, ψ z ≠ 0) → False

theorem test_of_pairing [Finite G] [CharZero K] {H : Subgroup G} {d : ℕ}
    (h : pairingTest K H d) : algebraTest K H d := by
  classical
  letI := Fintype.ofFinite G
  have ind (n : ℕ) : belowDimension K H d n := by
    induction n with
    | zero =>
      intro B _ _ _ hl
      exact (Nat.not_lt_zero _ hl).elim
    | succ n ih =>
      intro B _ _ _ hl a ha1 ham T ht hg
      have ih' : belowDimension K H d (Module.finrank K B) := by
        intro E _ _ _ he
        exact ih E (he.trans_le (Nat.lt_succ_iff.mp hl))
      by_contra hbad
      have hs : (shortAlgebra a T d : Set B) ⊆ stationary a ⊤ :=
        stationaryJoin a ⊤ Set.inter_subset_left
      have hq := detectByInduction ih' a ha1 ham ht hg
      have hp := nondegenerateOfQuotients a ha1 ham hq
      obtain ⟨ψ, hi, hz, hn⟩ := formOutside a ham hs hbad
      exact h B a ha1 ham T ht hg hp ψ hi hz
        (fun _ hx => lowForm a ham ht ψ hi hz hx) hn
  intro B _ _ _
  exact ind (Module.finrank K B + 1) B (Nat.lt_succ_self _)

end RelativeBound

namespace RelativeBound

variable {K : Type*} {G : Type*} [Field K] [Group G] {n : ℕ}

set_option maxHeartbeats 1200000 in
lemma finiteByIntegrality [Finite G] (H : Subgroup G)
    (ρ : Representation K G (Fin n → K))
    (S : Set (CoordinateRing K n))
    (hS : (Algebra.adjoin K S : Set (CoordinateRing K n)) = invariants ρ H)
    (D : Subalgebra K (CoordinateRing K n))
    (hint : ∀ x ∈ S, IsIntegral D x) : Module.Finite D (CoordinateRing K n) := by
  let A := CoordinateRing K n
  let C := integralClosure D A
  letI : Algebra D A := Subalgebra.toAlgebra (R := K) (A := A) (α := A) D
  letI : Algebra C A := Subalgebra.toAlgebra (R := D) (A := A) (α := A) C
  letI : Algebra D C := Subalgebra.algebra C
  haveI : IsScalarTower D C A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc (x : A) (hx : x ∈ invariants ρ H) : x ∈ C := by
    have h : x ∈ Algebra.adjoin K S := (Set.ext_iff.mp hS x).mpr hx
    clear hx
    induction h using Algebra.adjoin_induction with
    | mem z hz => exact hint z hz
    | algebraMap r =>
      exact isIntegral_algebraMap (A := A) (x := (⟨_, D.algebraMap_mem r⟩ : D))
    | add z w _ _ hz hw => exact C.add_mem hz hw
    | mul z w _ _ hz hw => exact C.mul_mem hz hw
  letI : MulSemiringAction H A :=
    { smul := fun g x => coordinateAction ρ (g : G) x
      one_smul := actOne ρ
      mul_smul := fun g h x => actMul ρ g h x
      smul_add := fun g => map_add (coordinateAction ρ (g : G))
      smul_zero := fun g => map_zero (coordinateAction ρ (g : G))
      smul_one := fun g => map_one (coordinateAction ρ (g : G))
      smul_mul := fun g => map_mul (coordinateAction ρ (g : G)) }
  letI : Algebra.IsInvariant C A H :=
    ⟨fun x hx => ⟨⟨x, hc x (fun g hg => hx ⟨g, hg⟩)⟩, rfl⟩⟩
  letI : Algebra.IsIntegral C A := Algebra.IsInvariant.isIntegral C A H
  haveI : Algebra.IsIntegral D C := integralClosure.AlgebraIsIntegral (R := D) (A := A)
  letI : Algebra.IsIntegral D A := Algebra.IsIntegral.trans (R := D) (A := C) (B := A)
  letI := coordinateFiniteType ρ
  letI : Algebra.FiniteType D A := Algebra.FiniteType.of_restrictScalars_finiteType K D _
  exact Algebra.IsIntegral.finite

universe u v

set_option maxHeartbeats 1500000 in
theorem integralReduction {K : Type u} [Field K] [CharZero K] {G : Type v} [Group G] [Finite G]
    {H : Subgroup G} {d : ℕ}
    (hint : ∀ (n : ℕ) (ρ : Representation K G (Fin n → K))
      (S : Set (CoordinateRing K n)) (x : CoordinateRing K n), x ∈ S →
      IsIntegral (shortAlgebra (coordinateAction ρ) (orbitSet ρ S) d) x)
    (htest : algebraTest K H d) : IsRelativeNoetherBound K H d := by
  classical
  letI := Fintype.ofFinite G
  intro n ρ S hS
  let A := CoordinateRing K n
  let T := orbitSet ρ S
  let D := shortAlgebra (coordinateAction ρ) T d
  change (D : Set A) = invariants ρ ⊤
  have hdg : (D : Set A) ⊆ invariants ρ ⊤ :=
    stationaryJoin (coordinateAction ρ) ⊤ Set.inter_subset_left
  refine Set.Subset.antisymm hdg ?_
  by_contra hbad
  letI : Module.Finite D A := finiteByIntegrality H ρ S hS D (hint n ρ S)
  letI := coordinateFiniteType ρ
  obtain ⟨p, hp, x, hx, hdiff⟩ := traceProper ρ D hdg hbad
  letI : p.IsMaximal := hp
  let I := p.map (algebraMap D A)
  letI : Module.Finite K (A ⧸ I) := finiteFiber D p
  obtain ⟨a, ha, ha1, ham⟩ := quotientAction ρ D hdg p I rfl
  let F := Ideal.Quotient.mkₐ K I
  have hf : Function.Surjective F := Ideal.Quotient.mkₐ_surjective K I
  have ht (g : G) (z : A) (hz : z ∈ T) : coordinateAction ρ g z ∈ T :=
    orbitClosed ρ g hz
  have hgen : stationary (coordinateAction ρ) H ⊆ Algebra.adjoin K
      (stationary (coordinateAction ρ) H ∩ T) := by
    intro y hy
    refine Algebra.adjoin_mono ?_ (show y ∈ Algebra.adjoin K S from (Set.ext_iff.mp hS y).mpr hy)
    exact fun z hz => ⟨(Set.ext_iff.mp hS z).mp (Algebra.subset_adjoin hz), orbitContains ρ S hz⟩
  have hu (g : G) (z : A ⧸ I) (hz : z ∈ F '' T) : a g z ∈ F '' T := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨_, ht g w hw, ha g w⟩
  have hfx : F x ∈ stationary a ⊤ := by
    intro g hg
    exact (ha g x).symm.trans (congrArg F (hx g hg))
  have hlow := htest _ a ha1 ham _ hu
    (systemImage (coordinateAction ρ) (actMul ρ) F hf ha hgen) hfx
  obtain ⟨y, hy, hxy⟩ := Subalgebra.mem_map.mp
    (shortImage (coordinateAction ρ) (actMul ρ) F ha ht d hlow)
  exact hdiff y hy (Ideal.Quotient.eq.mp hxy.symm)


end RelativeBound

namespace RelativeBound.Triad

open Fin.CommRing

universe u v

abbrev Position := Fin 3

abbrev Entry := Fin 4

abbrev Weight := Entry × Entry

def dot (p x : Weight) : Entry := p.1 * x.1 + p.2 * x.2

def turn (i : Position) (p : Weight) : Weight :=
  if i = 0 then p else if i = 1 then (-p.2, p.1 - p.2) else (p.2 - p.1, -p.1)

def spin (i : Position) (x : Weight) : Weight :=
  if i = 0 then x else if i = 1 then (-x.1 - x.2, x.1) else (x.2, -x.1 - x.2)

set_option maxHeartbeats 500000 in
lemma spin_add : ∀ (i j : Position) (x : Weight), spin (i + j) x = spin i (spin j x) :=
  by decide

set_option maxHeartbeats 800000 in
lemma spin_sum : ∀ (i : Position) (x y : Weight), spin i (x + y) = spin i x + spin i y :=
  by decide

lemma spin_zero : ∀ i, spin i 0 = 0 := by decide

lemma spin_id (x : Weight) : spin 0 x = x := rfl

set_option maxHeartbeats 500000 in
lemma turn_add : ∀ (i j : Position) (p : Weight), turn (i + j) p = turn i (turn j p) :=
  by decide

lemma turn_zero : ∀ i, turn i 0 = 0 := by decide

lemma turn_trace : ∀ p : Weight, p + turn 1 p + turn 2 p = 0 := by decide

lemma dot_zero (x : Weight) : dot 0 x = 0 := by simp [dot]

lemma zero_dot (p : Weight) : dot p 0 = 0 := by simp [dot]

lemma add_dot (p q x : Weight) : dot (p + q) x = dot p x + dot q x := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

lemma dot_add (p x y : Weight) : dot p (x + y) = dot p x + dot p y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

set_option maxHeartbeats 1200000 in
lemma dot_turn : ∀ (i : Position) (p x : Weight), dot (turn i p) x = dot p (spin (-i) x) :=
  by decide

set_option maxHeartbeats 500000 in
lemma dot_separates : ∀ p : Weight, p ≠ 0 → ∃ x : Weight, dot p x ≠ 0 := by decide

lemma dot_symm (x y : Weight) : dot x y = dot y x := by unfold dot; ring

structure Wheel : Type v where
  vec : Weight
  tag : Position

lemma wheel_eq {g h : Wheel.{v}} (hv : g.vec = h.vec) (ht : g.tag = h.tag) : g = h := by
  obtain ⟨a, i⟩ := g
  obtain ⟨b, j⟩ := h
  change a = b at hv
  change i = j at ht
  rw [hv, ht]

instance : Finite Wheel.{v} :=
  Finite.of_injective (fun g : Wheel.{v} => (g.vec, g.tag)) fun _ _ h =>
    wheel_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Group Wheel.{v} where
  one := ⟨0, 0⟩
  mul g h := ⟨g.vec + spin g.tag h.vec, g.tag + h.tag⟩
  inv g := ⟨-spin (-g.tag) g.vec, -g.tag⟩
  mul_assoc g h k := by
    apply wheel_eq
    · change g.vec + spin g.tag h.vec + spin (g.tag + h.tag) k.vec =
        g.vec + spin g.tag (h.vec + spin h.tag k.vec)
      rw [spin_add, spin_sum, add_assoc]
    · exact add_assoc _ _ _
  one_mul g := wheel_eq (zero_add g.vec) (zero_add g.tag)
  mul_one g := by
    apply wheel_eq
    · change g.vec + spin g.tag 0 = g.vec
      rw [spin_zero, add_zero]
    · exact add_zero g.tag
  inv_mul_cancel g := wheel_eq (neg_add_cancel (spin (-g.tag) g.vec)) (neg_add_cancel g.tag)

def move (x : Weight) : Wheel.{v} := ⟨x, 0⟩

def cycle (i : Position) : Wheel.{v} := ⟨0, i⟩

lemma tag_mul (g h : Wheel.{v}) : (g * h).tag = g.tag + h.tag := rfl

lemma vec_mul (g h : Wheel.{v}) : (g * h).vec = g.vec + spin g.tag h.vec := rfl

lemma tag_inv (g : Wheel.{v}) : (g⁻¹).tag = -g.tag := rfl

lemma move_sum (x y : Weight) : move.{v} (x + y) = move x * move y := rfl

lemma cycle_sum (i j : Position) : cycle.{v} (i + j) = cycle i * cycle j := by
  apply wheel_eq
  · change 0 = (0 : Weight) + spin i 0
    rw [spin_zero, add_zero]
  · rfl

lemma split_wheel (g : Wheel.{v}) : move g.vec * cycle g.tag = g :=
  wheel_eq (add_zero g.vec) (zero_add g.tag)

lemma move_right (x : Weight) (g : Wheel.{v}) :
    move x * g = g * move (spin (-g.tag) x) := by
  apply wheel_eq
  · change x + g.vec = g.vec + spin g.tag (spin (-g.tag) x)
    rw [← spin_add, add_neg_cancel, spin_id, add_comm]
  · exact (zero_add _).trans (add_zero _).symm

lemma move_left (g : Wheel.{v}) (x : Weight) : g * move x = move (spin g.tag x) * g := by
  apply wheel_eq
  · exact add_comm _ _
  · exact (add_zero _).trans (zero_add _).symm

def large : Subgroup Wheel.{v} where
  carrier := {g | g.tag = 0 ∧ g.vec.1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh
    change g.tag = 0 ∧ g.vec.1 = 0 at hg
    change h.tag = 0 ∧ h.vec.1 = 0 at hh
    change (g * h).tag = 0 ∧ (g * h).vec.1 = 0
    rw [tag_mul, vec_mul, hg.1, hh.1, spin_id, Prod.fst_add, hg.2, hh.2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  inv_mem' := by
    intro g hg
    change g.tag = 0 ∧ g.vec.1 = 0 at hg
    change -g.tag = 0 ∧ (-spin (-g.tag) g.vec).1 = 0
    rw [hg.1, neg_zero, spin_id, Prod.fst_neg, hg.2, neg_zero]
    exact ⟨rfl, rfl⟩

def small : Subgroup Wheel.{v} where
  carrier := {g | g ∈ large.{v} ∧ g.vec + g.vec = 0}
  one_mem' := ⟨large.{v}.one_mem, zero_add _⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨large.{v}.mul_mem hg.1 hh.1, ?_⟩
    rw [vec_mul, show g.tag = 0 from hg.1.1, spin_id, add_add_add_comm, hg.2, hh.2, add_zero]
  inv_mem' := by
    intro g hg
    refine ⟨large.{v}.inv_mem hg.1, ?_⟩
    change -spin (-g.tag) g.vec + -spin (-g.tag) g.vec = 0
    rw [show g.tag = 0 from hg.1.1, neg_zero, spin_id, ← neg_add, hg.2, neg_zero]

lemma inclusion : small.{v} ≤ large := fun _ h => h.1

lemma large_iff (g h : Wheel.{v}) :
    g * h⁻¹ ∈ large ↔ g.tag = h.tag ∧ g.vec.1 = h.vec.1 := by
  change g.tag + -h.tag = 0 ∧ (g.vec + spin g.tag (-spin (-h.tag) h.vec)).1 = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]
  apply and_congr_right
  intro e
  have neg_spin : ∀ i p, spin i (-p) = -spin i p := by decide
  rw [e, neg_spin, ← spin_add, add_neg_cancel, spin_id, ← sub_eq_add_neg,
    Prod.fst_sub, sub_eq_zero]


variable {K : Type u} [Field K]

lemma hasChar [CharZero K] [IsAlgClosed K] (n : ℕ) [NeZero n] :
    ∃ χ : AddChar (Fin n) K, Function.Injective χ := by
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  let χ : AddChar (Fin n) K :=
    { toFun := fun i => x ^ i.val
      map_zero_eq_one' := by simp only [Fin.val_zero, pow_zero]
      map_add_eq_mul' := by
        intro i j
        change x ^ ((i.val + j.val) % n) = x ^ i.val * x ^ j.val
        rw [← pow_add]
        exact (show ∀ k : ℕ, x ^ (k % n) = x ^ k by
          intro k
          rw [hx.eq_orderOf, pow_mod_orderOf]) _ }
  refine ⟨χ, ?_⟩
  intro i j he
  exact Fin.ext (hx.pow_inj i.isLt j.isLt he)

lemma char_ne {D : Type*} [AddGroup D] (χ : AddChar D K) (t : D) : χ t ≠ 0 := by
  intro h
  have e : χ (t + -t) = χ t * χ (-t) := χ.map_add_eq_mul _ _
  rw [add_neg_cancel, χ.map_zero_eq_one, h, zero_mul] at e
  exact one_ne_zero e

def axis (i : Position) : Weight := turn i (1, 0)

lemma axis_turn (i j : Position) : turn i (axis j) = axis (i + j) :=
  (turn_add i j _).symm

def Signal (χ : AddChar Entry K) (ξ : AddChar Position K)
    (p : Weight) (r : Position) (f : Wheel.{v} → K) : Prop :=
  (∀ n g, f (move n * g) = χ (dot p n) * f g) ∧
  ∀ i g, f (g * cycle i) = ξ (r * i) * f g

def signals (χ : AddChar Entry K) (ξ : AddChar Position K) : Set (Wheel.{v} → K) :=
  {f | ∃ i, Signal χ ξ (axis i) 1 f}

lemma signal_shift (χ : AddChar Entry K) (ξ : AddChar Position K)
    (g : Wheel.{v}) (f : Wheel.{v} → K) (h : f ∈ signals χ ξ) :
    leftShift K g f ∈ signals χ ξ := by
  obtain ⟨i, hN, hc⟩ := h
  refine ⟨g.tag + i, ?_, ?_⟩
  · intro n t
    change f (g⁻¹ * (move n * t)) = χ (dot _ _) * f (g⁻¹ * t)
    rw [← mul_assoc, move_left, mul_assoc, hN, tag_inv, ← axis_turn, dot_turn]
  · intro j t
    change f (g⁻¹ * (t * cycle j)) = ξ (1 * j) * f (g⁻¹ * t)
    rw [← mul_assoc, hc]

lemma cube_char (ξ : AddChar Position K) (i : Position) : ξ i ^ 4 = ξ i := by
  rw [← ξ.map_nsmul_eq_pow, show (4 : ℕ) • i = i from
    (by decide : ∀ j : Position, (4 : ℕ) • j = j) i]

lemma quart_char (χ : AddChar Entry K) (i : Entry) : χ i ^ 4 = 1 := by
  rw [← χ.map_nsmul_eq_pow, show (4 : ℕ) • i = 0 from
    (by decide : ∀ j : Entry, (4 : ℕ) • j = 0) i, χ.map_zero_eq_one]

set_option maxHeartbeats 700000 in
lemma signal_separate {χ : AddChar Entry K} {ξ : AddChar Position K}
    (hi : Function.Injective χ) (hj : Function.Injective ξ)
    (g h : Wheel.{v}) (hn : g * h⁻¹ ∉ large) :
    ∃ f ∈ stationary (leftShift K) large ∩ signals χ ξ, f g ≠ f h := by
  let f := fun t : Wheel.{v} => ξ t.tag * χ t.vec.1
  have hs : Signal χ ξ (axis 0) 1 f := by
    constructor
    · intro n t
      change ξ (0 + t.tag) * χ (n.1 + t.vec.1) = χ (1 * n.1 + 0 * n.2) * (ξ t.tag * χ t.vec.1)
      rw [zero_add, χ.map_add_eq_mul, one_mul, zero_mul, add_zero]
      ring
    · intro i t
      unfold f
      rw [tag_mul, vec_mul]
      change ξ (t.tag + i) * χ (t.vec + spin t.tag 0).1 = ξ (1 * i) * _
      rw [spin_zero, add_zero, ξ.map_add_eq_mul, one_mul]
      ring
  refine ⟨f, ⟨?_, 0, hs⟩, ?_⟩
  · intro x hx
    funext t
    have he := large.inv_mem hx
    change f (x⁻¹ * t) = f t
    unfold f
    rw [tag_mul, vec_mul, show (x⁻¹).tag = 0 from he.1, spin_id, Prod.fst_add,
      show (x⁻¹).vec.1 = 0 from he.2, zero_add, zero_add]
  · intro he
    change ξ g.tag * χ g.vec.1 = ξ h.tag * χ h.vec.1 at he
    have hu := congrArg (fun r : K => r ^ 4) he
    simp only [mul_pow, quart_char, cube_char, mul_one] at hu
    apply hn
    apply (large_iff g h).mpr
    rw [hu] at he
    exact ⟨hj hu, hi (mul_left_cancel₀ (char_ne ξ h.tag) he)⟩


def countWeight (a b d : ℕ) : Weight :=
  ((a : Entry) - (d : Entry), (b : Entry) - (d : Entry))

set_option maxHeartbeats 700000 in
lemma signal_word (χ : AddChar Entry K) (ξ : AddChar Position K) (l : List (Wheel.{v} → K))
    (hl : ∀ f ∈ l, f ∈ signals χ ξ) :
    ∃ a b d, l.length = a + b + d ∧ Signal χ ξ (countWeight a b d) l.length l.prod := by
  induction l with
  | nil =>
    refine ⟨0, 0, 0, rfl, ?_, ?_⟩
    · intro n g
      change (1 : K) = χ (dot 0 n) * 1
      rw [dot_zero, χ.map_zero_eq_one, one_mul]
    · intro i g
      change (1 : K) = ξ ((↑(0 : ℕ) : Position) * i) * 1
      rw [Nat.cast_zero, zero_mul, ξ.map_zero_eq_one, one_mul]
  | cons f l ih =>
    obtain ⟨a, b, d, h, hN, hc⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨j, hfN, hfc⟩ := hl f List.mem_cons_self
    have hh : Signal χ ξ (axis j + countWeight a b d) (f :: l).length (f :: l).prod := by
      constructor
      · intro n g
        simp only [List.prod_cons, Pi.mul_apply, hfN, hN, add_dot, χ.map_add_eq_mul]
        ring
      · intro i g
        simp only [List.prod_cons, Pi.mul_apply, List.length_cons, hfc, hc,
          Nat.cast_succ, add_mul, ξ.map_add_eq_mul]
        ring
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 from
      (by decide : ∀ i : Position, i = 0 ∨ i = 1 ∨ i = 2) j) with rfl | rfl | rfl
    · refine ⟨a + 1, b, d, ?_, ?_⟩
      · rw [List.length_cons, h]; omega
      · rw [show countWeight (a + 1) b d = axis 0 + countWeight a b d by
          change _ = ((1, 0) : Weight) + _
          unfold countWeight
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> ring]
        exact hh
    · refine ⟨a, b + 1, d, ?_, ?_⟩
      · rw [List.length_cons, h]; omega
      · rw [show countWeight a (b + 1) d = axis 1 + countWeight a b d by
          change _ = ((0, 1) : Weight) + _
          unfold countWeight
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> ring]
        exact hh
    · refine ⟨a, b, d + 1, ?_, ?_⟩
      · rw [List.length_cons, h, Nat.add_assoc (a + b) d 1]
      · rw [show countWeight a b (d + 1) = axis 2 + countWeight a b d by
          change _ = ((-1, -1) : Weight) + _
          unfold countWeight
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> ring]
        exact hh

set_option maxHeartbeats 1500000 in
lemma count_bound : ∀ a b d : Fin 8, a.val + b.val + d.val ≤ 7 →
    countWeight a.val b.val d.val = 0 →
    ((↑(a.val + b.val + d.val) : Position) + 1) ≠ 0 := by decide

def moment [Fintype Wheel.{v}] (ξ : AddChar Position K) (f : Wheel.{v} → K) : K :=
  ∑ g, ξ g.tag * f g

set_option maxHeartbeats 700000 in
lemma moment_vanish [Fintype Wheel.{v}] {χ : AddChar Entry K} {ξ : AddChar Position K}
    (hi : Function.Injective χ) (hj : Function.Injective ξ)
    (l : List (Wheel.{v} → K)) (hl : ∀ f ∈ l, f ∈ signals χ ξ)
    (hle : l.length ≤ 7) : moment ξ l.prod = 0 := by
  obtain ⟨a, b, d, hab, hN, hc⟩ := signal_word χ ξ l hl
  by_contra h
  have ht : countWeight a b d = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := dot_separates _ hne
    have he : χ (dot (countWeight a b d) n) * moment ξ l.prod = 1 * moment ξ l.prod := by
      unfold moment
      rw [one_mul, Finset.mul_sum]
      refine Fintype.sum_bijective _ (Group.mulLeft_bijective (move.{v} n)) _ _ ?_
      intro g
      rw [hN, tag_mul, show (move.{v} n).tag = 0 from rfl, zero_add]
      ring
    exact hn (hi ((mul_right_cancel₀ h he).trans χ.map_zero_eq_one.symm))
  have he : ξ ((l.length : Position) + 1) * moment ξ l.prod = 1 * moment ξ l.prod := by
    unfold moment
    rw [one_mul, Finset.mul_sum]
    refine Fintype.sum_bijective _ (Group.mulRight_bijective (cycle.{v} 1)) _ _ ?_
    intro g
    rw [hc, tag_mul, show (cycle.{v} 1).tag = 1 from rfl, mul_one,
      ξ.map_add_eq_mul, ξ.map_add_eq_mul]
    ring
  have hz := hj ((mul_right_cancel₀ h he).trans ξ.map_zero_eq_one.symm)
  rw [hab] at hle hz
  exact count_bound ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ hle ht hz

theorem large_fails [CharZero K] [IsAlgClosed K] :
    ¬ IsRelativeNoetherBound K large.{v} 8 := by
  classical
  letI := Fintype.ofFinite Wheel.{v}
  obtain ⟨χ, hi⟩ := hasChar (K := K) 4
  obtain ⟨ξ, hj⟩ := hasChar (K := K) 3
  let r : Wheel.{v} → K := fun g => ξ g.tag
  refine dual_obstruction (r := r) (signal_shift χ ξ) (signal_separate hi hj) ?_
    (fun g => char_ne ξ g.tag) ?_ ?_
  · intro g hg
    funext t
    change ξ (g⁻¹ * t).tag = ξ t.tag
    rw [tag_mul, tag_inv, show g.tag = 0 from hg.1, neg_zero, zero_add]
  · intro g
    refine ⟨ξ (-g.tag), ?_⟩
    funext t
    change ξ (g⁻¹ * t).tag = ξ (-g.tag) * ξ t.tag
    rw [tag_mul, tag_inv, ξ.map_add_eq_mul]
  · intro p hp hl
    exact moment_vanish hi hj p hp (by omega)

end RelativeBound.Triad

namespace RelativeBound.Triad

open Fin.CommRing

universe u v w

variable {K : Type u} [Field K] {A : Type w} [CommRing A] [Algebra K A]

lemma degreeTimes {x y : A} {T : Set A} {m n : ℕ}
    (hx : x ∈ degreeAtMost K A T m) (hy : y ∈ degreeAtMost K A T n) :
    x * y ∈ degreeAtMost K A T (m + n) := by
  unfold degreeAtMost at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hs, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, ht, rfl⟩ := hy
      refine Submodule.subset_span ⟨l ++ r, ?_, ?_, by rw [List.prod_append]⟩
      · rw [List.length_append]
        exact Nat.add_le_add hl hr
      · intro z hz
        exact (List.mem_append.mp hz).elim (hs z) (ht z)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul t y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ t h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul t x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t h

lemma degreeGrow {x : A} {T : Set A} {m n : ℕ} (hm : m ≤ n)
    (hx : x ∈ degreeAtMost K A T m) : x ∈ degreeAtMost K A T n := by
  refine Submodule.span_mono ?_ hx
  rintro y ⟨l, hl, hs, he⟩
  exact ⟨l, hl.trans hm, hs, he⟩


def side (i : Position) : Weight := axis i + axis i

lemma side_ne : ∀ i, side i ≠ 0 := by decide

lemma side_double : ∀ i, side i + side i = 0 := by decide

lemma side_rotate : ∀ i j, turn i (side j) = side (i + j) := by decide

lemma turn_sum : ∀ i p, turn i p + turn i p = turn i (p + p) := by decide

lemma even_cases : ∀ p : Weight, p + p = 0 → p = 0 ∨ ∃ i, p = side i := by decide

lemma all_directions : ∀ p : Weight, p + p = 0 ∨ ∃ i, p + p = side i := by decide

lemma side_inj : Function.Injective side := by
  intro i j
  exact (by decide : ∀ i j, side i = side j → i = j) i j

lemma position_cases : ∀ i : Position, i = 0 ∨ i = 1 ∨ i = 2 := by decide

lemma sum_four : ∀ p : Weight, p + p + (p + p) = 0 := by decide

structure Stage.{k,g,b} (K : Type k) (A : Type b)
    [Field K] [CommRing A] [Algebra K A] where
  act : Wheel.{g} → A →ₐ[K] A
  ident : ∀ x, act 1 x = x
  comp : ∀ g h x, act (g * h) x = act g (act h x)
  T : Set A
  stable : ∀ g x, x ∈ T → act g x ∈ T
  χ : AddChar Entry K
  inj : Function.Injective χ

namespace Stage

variable (S : Stage.{u,v,w} K A)

abbrev shift (n : Weight) := S.act (move n)

abbrev rot (i : Position) := S.act (cycle i)

abbrev c := S.rot 1

abbrev d := S.rot 2

abbrev words (n : ℕ) := degreeAtMost K A S.T n

abbrev low := shortAlgebra S.act S.T 8

lemma shift_zero (x : A) : S.shift 0 x = x := S.ident x

lemma shift_shift (m n : Weight) (x : A) :
    S.shift m (S.shift n x) = S.shift (m + n) x := by
  unfold shift
  rw [← S.comp, move_sum]

lemma rot_zero (x : A) : S.rot 0 x = x := S.ident x

lemma rot_rot (i j : Position) (x : A) :
    S.rot i (S.rot j x) = S.rot (i + j) x := by
  unfold rot
  rw [← S.comp, cycle_sum]

lemma shift_rot (n : Weight) (i : Position) (x : A) :
    S.shift n (S.rot i x) = S.rot i (S.shift (spin (-i) n) x) := by
  unfold rot shift
  rw [← S.comp, move_right, S.comp] <;> rfl

lemma cc (x : A) : S.c (S.c x) = S.d x := S.rot_rot 1 1 x

lemma cd (x : A) : S.c (S.d x) = x := (S.rot_rot 1 2 x).trans (S.rot_zero x)

lemma dc (x : A) : S.d (S.c x) = x := (S.rot_rot 2 1 x).trans (S.rot_zero x)

lemma dd (x : A) : S.d (S.d x) = S.c x := S.rot_rot 2 2 x

lemma actWords (g : Wheel.{v}) {x : A} {n : ℕ} (hx : x ∈ S.words n) :
    S.act g x ∈ S.words n :=
  degreeImage (S.act g) (fun y hy => Set.mem_insert_of_mem _ (S.stable g y hy)) hx

lemma rotWords (i : Position) {x : A} {n : ℕ} (hx : x ∈ S.words n) :
    S.rot i x ∈ S.words n := S.actWords _ hx

lemma letter {x : A} (h : x ∈ S.T) : x ∈ S.words 1 := by
  apply Submodule.subset_span
  refine ⟨[x], le_rfl, ?_, by simp⟩
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact h

lemma scalarWord (a : K) (n : ℕ) : algebraMap K A a ∈ S.words n := by
  have ho : (1 : A) ∈ S.words n :=
    Submodule.subset_span ⟨[], Nat.zero_le _, by simp, rfl⟩
  simpa only [Algebra.smul_def, mul_one] using (S.words n).smul_mem a ho

def wt (p : Weight) (x : A) : Prop :=
  ∀ n : Weight, S.shift n x = S.χ (dot p n) • x

abbrev neutral (x : A) := S.wt 0 x

lemma neutral_iff {x : A} : S.neutral x ↔ ∀ n, S.shift n x = x := by
  simp only [neutral, wt, dot_zero, AddChar.map_zero_eq_one, one_smul]

lemma wt_zero (p : Weight) : S.wt p 0 := by
  intro n
  rw [map_zero, smul_zero]

lemma wt_scalar (a : K) : S.neutral (algebraMap K A a) :=
  S.neutral_iff.mpr fun n => (S.shift n).commutes a

lemma wt_one : S.neutral 1 := S.neutral_iff.mpr fun n => map_one (S.shift n)

lemma wt_mul {p q : Weight} {x y : A} (h : S.wt p x) (k : S.wt q y) :
    S.wt (p + q) (x * y) := by
  intro n
  rw [map_mul, h n, k n, smul_mul_assoc, mul_smul_comm, smul_smul, add_dot, S.χ.map_add_eq_mul]

lemma wt_rot {p : Weight} {x : A} (i : Position) (h : S.wt p x) :
    S.wt (turn i p) (S.rot i x) := by
  intro n
  rw [S.shift_rot, h _, map_smul, dot_turn]

lemma wt_add {p : Weight} {x y : A} (h : S.wt p x) (k : S.wt p y) :
    S.wt p (x + y) := by
  intro n
  rw [map_add, h n, k n, smul_add]

lemma wt_sub {p : Weight} {x y : A} (h : S.wt p x) (k : S.wt p y) :
    S.wt p (x - y) := by
  intro n
  rw [map_sub, h n, k n, smul_sub]

lemma wt_smul {p : Weight} {x : A} (a : K) (h : S.wt p x) : S.wt p (a • x) := by
  intro n
  rw [map_smul, h n, smul_comm]

lemma neutral_rot {x : A} (i : Position) (h : S.neutral x) : S.neutral (S.rot i x) := by
  have hh := S.wt_rot i h
  rw [turn_zero] at hh
  exact hh

lemma neutral_mul {x y : A} (h : S.neutral x) (k : S.neutral y) :
    S.neutral (x * y) := by
  have hh := S.wt_mul h k
  rw [add_zero] at hh
  exact hh

lemma fixed {x : A} (h : S.neutral x) (k : S.c x = x) : x ∈ stationary S.act ⊤ := by
  intro g _
  have ht : S.rot g.tag x = x := by
    rcases position_cases g.tag with e | e | e
    · rw [e, rot_zero]
    · rw [e]; exact k
    · rw [e]; exact (S.cc x).symm.trans (by rw [k, k])
  rw [← split_wheel g, S.comp]
  exact (congrArg (S.shift g.vec) ht).trans (S.neutral_iff.mp h g.vec)


def charOn (p : Weight) : AddChar Weight K where
  toFun n := S.χ (dot p n)
  map_zero_eq_one' := by rw [zero_dot, S.χ.map_zero_eq_one]
  map_add_eq_mul' := fun n m => by rw [dot_add, S.χ.map_add_eq_mul]

lemma orthogonal [CharZero K] {p : Weight} (hp : p ≠ 0) :
    ∑ n : Weight, S.χ (dot p n) = 0 := by
  apply (AddChar.sum_eq_zero_iff_ne_zero (ψ := S.charOn p)).mpr
  apply AddChar.ne_zero_iff.mpr
  obtain ⟨n, hn⟩ := dot_separates p hp
  refine ⟨n, ?_⟩
  change S.χ (dot p n) ≠ 1
  intro e
  exact hn (S.inj (e.trans S.χ.map_zero_eq_one.symm))

lemma dot_neg (p n : Weight) : dot p (-n) = -dot p n := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

lemma neg_dot (p n : Weight) : dot (-p) n = -dot p n := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

def part (p : Weight) : A →ₗ[K] A where
  toFun x := (Fintype.card Weight : K)⁻¹ • ∑ n, S.χ (dot p (-n)) • S.shift n x
  map_add' x y := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, map_smul]
    rw [smul_comm a]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_comm]

lemma part_apply (p : Weight) (x : A) :
    S.part p x = (Fintype.card Weight : K)⁻¹ • ∑ n, S.χ (dot p (-n)) • S.shift n x := rfl

lemma wt_part (p : Weight) (x : A) : S.wt p (S.part p x) := by
  intro m
  rw [part_apply, map_smul, smul_comm (S.χ _), map_sum]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_bijective _ (AddGroup.addLeft_bijective m) _ _ ?_
  intro n
  rw [map_smul, shift_shift, smul_smul, ← S.χ.map_add_eq_mul, ← dot_add,
    show m + -(m + n) = -n by abel]

lemma part_mem {L : Submodule K A} (hs : ∀ n, ∀ y ∈ L, S.shift n y ∈ L)
    (p : Weight) {x : A} (h : x ∈ L) : S.part p x ∈ L := by
  rw [part_apply]
  exact L.smul_mem _ (L.sum_mem fun n _ => L.smul_mem _ (hs n _ h))

lemma part_words (p : Weight) {n : ℕ} {x : A} (h : x ∈ S.words n) :
    S.part p x ∈ S.words n :=
  S.part_mem (fun _ _ ht => S.actWords _ ht) p h

lemma part_own [CharZero K] {p : Weight} {x : A} (h : S.wt p x) : S.part p x = x := by
  have he (n : Weight) : S.χ (dot p (-n)) • S.shift n x = x := by
    rw [h n, smul_smul, ← S.χ.map_add_eq_mul, ← dot_add, neg_add_cancel,
      zero_dot, S.χ.map_zero_eq_one, one_smul]
  rw [part_apply]
  simp only [he, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma part_other [CharZero K] {p q : Weight} {x : A} (h : S.wt q x) (hne : q ≠ p) :
    S.part p x = 0 := by
  have he (n : Weight) : S.χ (dot p (-n)) • S.shift n x = S.χ (dot (q - p) n) • x := by
    rw [h n, smul_smul, ← S.χ.map_add_eq_mul, dot_neg, sub_eq_add_neg, add_dot,
      neg_dot, add_comm]
  rw [part_apply]
  simp only [he, ← Finset.sum_smul, S.orthogonal (sub_ne_zero.mpr hne), zero_smul, smul_zero]

lemma parts [CharZero K] (x : A) : ∑ p, S.part p x = x := by
  have hn (n : Weight) (h : n ≠ 0) : ∑ p, S.χ (dot p (-n)) = 0 := by
    simp_rw [fun p => dot_symm p (-n)]
    exact S.orthogonal (neg_ne_zero.mpr h)
  simp only [part_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (0 : Weight) (Finset.mem_univ _)]
  · simp only [neg_zero, zero_dot, AddChar.map_zero_eq_one, one_smul, shift_zero,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · intro n _ h
    rw [← Finset.sum_smul, hn n h, zero_smul]

end Stage

open Polynomial

lemma cubicIntegral (D : Subalgebra K A) (x y z : A)
    (hs : x + y + z ∈ D) (ht : x * y + y * z + z * x ∈ D) (hp : x * y * z ∈ D) :
    IsIntegral D x := by
  let s : D := ⟨_, hs⟩
  let t : D := ⟨_, ht⟩
  let p : D := ⟨_, hp⟩
  refine ⟨X ^ 3 + (C (-s) * X ^ 2 + C t * X + C (-p)), ?_, ?_⟩
  · exact monic_X_pow_add degree_quadratic_lt
  · rw [← aeval_def]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_neg]
    change x ^ 3 + (-(x + y + z) * x ^ 2 + (x * y + y * z + z * x) * x + -(x * y * z)) = 0
    ring

namespace Stage

variable (S : Stage.{u,v,w} K A)

abbrev tr (x : A) := x + S.c x + S.d x

abbrev tri (x : A) := x * S.c x * S.d x

lemma tr_neutral {x : A} (h : S.neutral x) : S.neutral (S.tr x) :=
  S.wt_add (S.wt_add h (S.neutral_rot 1 h)) (S.neutral_rot 2 h)

lemma tr_c (x : A) : S.c (S.tr x) = S.tr x := by
  unfold tr
  rw [map_add, map_add, cc, cd]
  ac_rfl

lemma tr_fixed {x : A} (h : S.neutral x) : S.tr x ∈ stationary S.act ⊤ :=
  S.fixed (S.tr_neutral h) (S.tr_c x)

lemma tr_words {x : A} {n : ℕ} (h : x ∈ S.words n) : S.tr x ∈ S.words n :=
  (S.words n).add_mem ((S.words n).add_mem h (S.rotWords 1 h)) (S.rotWords 2 h)

lemma tri_fixed {p : Weight} {x : A} (h : S.wt p x) : S.tri x ∈ stationary S.act ⊤ := by
  apply S.fixed
  · have hu := S.wt_mul (S.wt_mul h (S.wt_rot 1 h)) (S.wt_rot 2 h)
    rw [turn_trace] at hu
    exact hu
  · unfold tri
    rw [map_mul, map_mul, cc, cd]
    ac_rfl

lemma tri_words {x : A} {n : ℕ} (h : x ∈ S.words n) : S.tri x ∈ S.words (n + n + n) :=
  degreeTimes (degreeTimes h (S.rotWords 1 h)) (S.rotWords 2 h)

lemma tr_pair (x : A) : S.tr (x * S.c x) = x * S.c x + S.c x * S.d x + S.d x * x := by
  unfold tr
  rw [map_mul, cc, map_mul, dc]

lemma wt_four {p : Weight} {x : A} (h : S.wt p x) : S.neutral (x ^ 4) := by
  have hu := S.wt_mul (S.wt_mul h h) (S.wt_mul h h)
  rw [sum_four, show x * x * (x * x) = x ^ 4 by ring] at hu
  exact hu

lemma four_words {x : A} {n : ℕ} (h : x ∈ S.words n) :
    x ^ 4 ∈ S.words (n + n + (n + n)) := by
  rw [show x ^ 4 = x * x * (x * x) by ring]
  exact degreeTimes (degreeTimes h h) (degreeTimes h h)

set_option maxHeartbeats 6000000 in
lemma low_of_words {y : A} (hy : y ∈ stationary S.act ⊤) (hw : y ∈ S.words 8) :
    y ∈ S.low :=
  Algebra.subset_adjoin (s := stationary S.act ⊤ ∩ ↑(degreeAtMost K A S.T 8)) ⟨hy, hw⟩

set_option maxHeartbeats 4000000 in
lemma integral_weight {p : Weight} {x : A} (h : S.wt p x) (hx : x ∈ S.words 1) :
    IsIntegral S.low x := by
  apply IsIntegral.of_pow (n := 4) (by decide)
  have hm := S.wt_four h
  have hw : x ^ 4 ∈ S.words 4 := S.four_words hx
  apply cubicIntegral S.low (x ^ 4) (S.c (x ^ 4)) (S.d (x ^ 4))
  · exact S.low_of_words (S.tr_fixed hm) (degreeGrow (by decide : 4 ≤ 8) (S.tr_words hw))
  · rw [← S.tr_pair]
    exact S.low_of_words (S.tr_fixed (S.neutral_mul hm (S.neutral_rot 1 hm)))
      (S.tr_words (degreeTimes (T := S.T) (m := 4) (n := 4) hw (S.rotWords 1 hw)))
  · have htw : S.tri x ∈ S.words (1 + 1 + 1) := S.tri_words (n := 1) hx
    have hp : S.tri x ∈ S.low := S.low_of_words (S.tri_fixed h)
      (degreeGrow (by decide : 1 + 1 + 1 ≤ 8) htw)
    rw [map_pow, map_pow, ← mul_pow, ← mul_pow]
    exact pow_mem hp 4

set_option maxHeartbeats 4000000 in
lemma integral [CharZero K] {x : A} (h : x ∈ S.words 1) : IsIntegral S.low x := by
  have hu : ∀ p, IsIntegral S.low (S.part p x) :=
    fun p => S.integral_weight (S.wt_part p x) (S.part_words p h)
  have he := IsIntegral.sum (s := Finset.univ) (fun p => S.part p x) (fun p _ => hu p)
  rwa [S.parts] at he

end Stage

theorem upperReduction [CharZero K] [IsAlgClosed K]
    (h : pairingTest K small.{v} 8) : IsRelativeNoetherBound K small.{v} 8 := by
  refine integralReduction ?_ (test_of_pairing h)
  intro n ρ V x hx
  obtain ⟨χ, hi⟩ := hasChar (K := K) 4
  let S : Stage.{u,v,u} K (CoordinateRing K n) :=
    ⟨coordinateAction ρ, actOne ρ, actMul ρ, orbitSet ρ V, fun g _ => orbitClosed ρ g, χ, hi⟩
  exact S.integral (S.letter (orbitContains ρ V hx))

end RelativeBound.Triad

namespace RelativeBound.Triad

open Fin.CommRing

universe u v w

variable {A : Type w}

abbrev Bag (A : Type*) := Multiset (Weight × A)

def mass (m : Bag A) : Weight := (m.map Prod.fst).sum

def uses (P : Weight → A → Prop) (m : Bag A) : Prop := ∀ a ∈ m, P a.1 a.2

@[simp] lemma mass_zero : mass (0 : Bag A) = 0 := by simp [mass]

@[simp] lemma mass_cons (a : Weight × A) (m : Bag A) :
    mass (a ::ₘ m) = a.1 + mass m := by simp [mass]

lemma mass_add (m n : Bag A) : mass (m + n) = mass m + mass n := by
  unfold mass
  rw [Multiset.map_add, Multiset.sum_add]

lemma uses_cons {P : Weight → A → Prop} {a : Weight × A} {m : Bag A} :
    uses P (a ::ₘ m) ↔ P a.1 a.2 ∧ uses P m := by
  constructor
  · intro h
    exact ⟨h a (Multiset.mem_cons_self _ _), fun b hb => h b (Multiset.mem_cons_of_mem hb)⟩
  · rintro ⟨ha, hm⟩ b hb
    rcases Multiset.mem_cons.mp hb with rfl | ht
    · exact ha
    · exact hm b ht

lemma uses_add {P : Weight → A → Prop} {m n : Bag A} :
    uses P (m + n) ↔ uses P m ∧ uses P n := by
  simp only [uses, Multiset.mem_add, or_imp, forall_and]

lemma uses_none {P : Weight → A → Prop} : uses P (0 : Bag A) := by simp [uses]

lemma uses.mono {P Q : Weight → A → Prop} {m : Bag A} (h : uses P m)
    (e : ∀ i x, P i x → Q i x) : uses Q m :=
  fun a ha => e _ _ (h a ha)

lemma even_mass {m : Bag A} (h : ∀ a ∈ m, a.1 + a.1 = 0) :
    mass m + mass m = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [mass_cons, add_add_add_comm, h _ (Multiset.mem_cons_self _ _), zero_add]
    exact ih fun b hb => h b (Multiset.mem_cons_of_mem hb)

def doubleIn (p : Weight) (m : Bag A) : Prop :=
  ∃ (x y : A) (r : Bag A), m = (p, x) ::ₘ (p, y) ::ₘ r

def slot (p : Weight) : Option A → Bag A
  | none => 0
  | some x => (p, x) ::ₘ 0

lemma pop_side (p : Weight) (m : Bag A) (h : ¬doubleIn p m) :
    ∃ (a : Option A) (r : Bag A), m = slot p a + r ∧ ∀ x, (p, x) ∉ r := by
  by_cases he : ∃ x, (p, x) ∈ m
  · obtain ⟨x, hx⟩ := he
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
    refine ⟨some x, r, by rw [slot, Multiset.cons_add, zero_add], ?_⟩
    intro y hy
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
    exact h ⟨x, y, s, rfl⟩
  · exact ⟨none, m, (zero_add m).symm, fun x hx => he ⟨x, hx⟩⟩

lemma doubleIn.lift {m n : Bag A} {p : Weight} (h : doubleIn p m) : doubleIn p (n + m) := by
  obtain ⟨x, y, r, rfl⟩ := h
  exact ⟨x, y, n + r, by rw [Multiset.add_cons, Multiset.add_cons]⟩

set_option maxHeartbeats 700000 in
lemma split_even {m : Bag A} (he : ∀ a ∈ m, a.1 + a.1 = 0) (hm : mass m = 0) :
    m = 0 ∨
    (∃ (x : A) (r : Bag A), m = (0, x) ::ₘ r) ∨
    (∃ i, doubleIn (side i) m) ∨
    ∃ x y z : A, m = (side 0, x) ::ₘ (side 1, y) ::ₘ (side 2, z) ::ₘ 0 := by
  by_cases h0 : ∃ x, (0, x) ∈ m
  · obtain ⟨x, hx⟩ := h0
    exact Or.inr (Or.inl ⟨x, Multiset.exists_cons_of_mem hx⟩)
  by_cases hh : ∃ i, doubleIn (side i) m
  · exact Or.inr (Or.inr (Or.inl hh))
  obtain ⟨a, r, rfl, ha⟩ := pop_side (side 0) m (fun h => hh ⟨0, h⟩)
  obtain ⟨b, s, rfl, hb⟩ := pop_side (side 1) r (fun h => hh ⟨1, h.lift⟩)
  obtain ⟨d, t, rfl, hd⟩ := pop_side (side 2) s (fun h => hh ⟨2, h.lift.lift⟩)
  have ht : t = 0 := by
    by_contra hn
    obtain ⟨⟨p, x⟩, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hn)
    have hm2 := Multiset.mem_add.mpr (Or.inr hx :
      (p, x) ∈ slot (side 2) d ∨ (p, x) ∈ t)
    have hm1 := Multiset.mem_add.mpr (Or.inr hm2 :
      (p, x) ∈ slot (side 1) b ∨ (p, x) ∈ slot (side 2) d + t)
    have hx' : (p, x) ∈ slot (side 0) a + (slot (side 1) b + (slot (side 2) d + t)) :=
      Multiset.mem_add.mpr (Or.inr hm1)
    rcases even_cases p (he _ hx') with rfl | ⟨i, rfl⟩
    · exact h0 ⟨x, hx'⟩
    rcases position_cases i with rfl | rfl | rfl
    · exact ha x hm1
    · exact hb x hm2
    · exact hd x hx
  subst t
  cases a <;> cases b <;> cases d <;>
    simp only [slot, Multiset.cons_add, zero_add, mass_cons, mass_zero, add_zero] at hm
  · exact Or.inl (by simp [slot])
  · exact (side_ne 2 hm).elim
  · exact (side_ne 1 hm).elim
  · exact ((by decide : side 1 + side 2 ≠ 0) hm).elim
  · exact (side_ne 0 hm).elim
  · exact ((by decide : side 0 + side 2 ≠ 0) hm).elim
  · exact ((by decide : side 0 + side 1 ≠ 0) hm).elim
  · rename_i x y z
    refine Or.inr (Or.inr (Or.inr ⟨x, y, z, ?_⟩))
    simp [slot]
    exact Multiset.cons_swap _ _ _

def score (m : Bag A) : ℕ := (m.map fun a => if a.1 = 0 then 2 else 1).sum

@[simp] lemma score_zero : score (0 : Bag A) = 0 := by simp [score]

@[simp] lemma score_cons (p : Weight) (x : A) (m : Bag A) :
    score ((p, x) ::ₘ m) = (if p = 0 then 2 else 1) + score m := by simp [score]

lemma score_add (m n : Bag A) : score (m + n) = score m + score n := by
  unfold score
  rw [Multiset.map_add, Multiset.sum_add]

lemma score_ge (m : Bag A) : m.card ≤ score m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    obtain ⟨p, x⟩ := a
    rw [Multiset.card_cons, score_cons]
    split <;> omega

lemma score_one {m : Bag A} {p : Weight} (h : score m ≤ 1) (hm : mass m = p)
    (hp : p ≠ 0) : ∃ x, m = (p, x) ::ₘ 0 := by
  have he : m ≠ 0 := fun e => hp (hm.symm.trans (by rw [e, mass_zero]))
  have hc := Multiset.card_pos.mpr he
  have hb := score_ge m
  obtain ⟨⟨q, x⟩, rfl⟩ := Multiset.card_eq_one.mp (show m.card = 1 by omega)
  change mass ((q, x) ::ₘ 0) = p at hm
  simp only [mass_cons, mass_zero, add_zero] at hm
  subst q
  exact ⟨x, rfl⟩

set_option maxHeartbeats 700000 in
lemma score_odd {m : Bag A} (he : ∀ a ∈ m, a.1 + a.1 = 0)
    (hm : mass m = 0) (hs : score m = 5) (i : Position) :
    ∃ x, (side i, x) ∈ m := by
  suffices ∀ n : ℕ, ∀ t : Bag A, (∀ a ∈ t, a.1 + a.1 = 0) →
      mass t = 0 → score t = 2 * n + 1 → ∃ x, (side i, x) ∈ t from
    this 2 m he hm hs
  intro n
  induction n with
  | zero =>
    intro t _ ht h
    have hc := score_ge t
    have hp : t ≠ 0 := by intro e; rw [e, score_zero] at h; omega
    have hv := Multiset.card_pos.mpr hp
    obtain ⟨⟨p, x⟩, rfl⟩ := Multiset.card_eq_one.mp (show t.card = 1 by omega)
    change mass ((p, x) ::ₘ 0) = 0 at ht
    simp only [mass_cons, mass_zero, add_zero] at ht
    subst p
    change score (((0 : Weight), x) ::ₘ 0) = _ at h
    simp [score] at h
  | succ n ih =>
    intro t h ht hh
    rcases split_even h ht with rfl | ⟨x, r, rfl⟩ | ⟨j, x, y, r, rfl⟩ | ⟨x, y, z, rfl⟩
    · rw [score_zero] at hh; omega
    · simp only [mass_cons, zero_add] at ht
      rw [score_cons, if_pos rfl] at hh
      obtain ⟨b, hb⟩ := ih r (fun _ ha => h _ (Multiset.mem_cons_of_mem ha)) ht (by omega)
      exact ⟨b, Multiset.mem_cons_of_mem hb⟩
    · simp only [mass_cons, ← add_assoc, side_double, zero_add] at ht
      simp only [score_cons, if_neg (side_ne j)] at hh
      obtain ⟨b, hb⟩ := ih r
        (fun _ ha => h _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha))) ht (by omega)
      exact ⟨b, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hb)⟩
    · rcases position_cases i with rfl | rfl | rfl
      · exact ⟨x, Multiset.mem_cons_self _ _⟩
      · exact ⟨y, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
      · exact ⟨z, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (Multiset.mem_cons_self _ _))⟩

variable [CommRing A]

def value (m : Bag A) : A := (m.map Prod.snd).prod

@[simp] lemma value_zero : value (0 : Bag A) = 1 := by simp [value]

@[simp] lemma value_cons (a : Weight × A) (m : Bag A) :
    value (a ::ₘ m) = a.2 * value m := by simp [value]

lemma value_add (m n : Bag A) : value (m + n) = value m * value n := by
  unfold value
  rw [Multiset.map_add, Multiset.prod_add]

variable {K : Type u} [Field K] [Algebra K A]

def built (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (P : Weight → A → Prop) (p : Weight) : Submodule K A :=
  Submodule.span K {x | ∃ m : Bag A, uses P m ∧ mass m = p ∧ value m = x}

lemma built_one {P : Weight → A → Prop} : (1 : A) ∈ built K P 0 :=
  Submodule.subset_span ⟨0, uses_none, mass_zero, value_zero⟩

lemma built_self {P : Weight → A → Prop} {p : Weight} {x : A} (h : P p x) :
    x ∈ built K P p := by
  refine Submodule.subset_span ⟨(p, x) ::ₘ 0, uses_cons.mpr ⟨h, uses_none⟩, ?_, ?_⟩
  · simp only [mass_cons, mass_zero, add_zero]
  · simp only [value_cons, value_zero, mul_one]

lemma built_mul {P : Weight → A → Prop} {p q : Weight} {x y : A}
    (hx : x ∈ built K P p) (hy : y ∈ built K P q) : x * y ∈ built K P (p + q) := by
  unfold built at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, hmp, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, hn, hnq, rfl⟩ := hy
      exact Submodule.subset_span ⟨m + n, uses_add.mpr ⟨hm, hn⟩,
        (mass_add m n).trans (congrArg₂ (· + ·) hmp hnq), value_add m n⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul r z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul r z _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

lemma built_le {P : Weight → A → Prop} {p : Weight} {L : Submodule K A}
    (h : ∀ m, uses P m → mass m = p → value m ∈ L) : built K P p ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, hp, rfl⟩
  exact h m hm hp

lemma built_extend {P Q : Weight → A → Prop} (h : ∀ p x, P p x → x ∈ built K Q p)
    (p : Weight) : built K P p ≤ built K Q p := by
  apply built_le
  intro m hm he
  subst p
  induction m using Multiset.induction_on with
  | empty => rw [mass_zero, value_zero]; exact built_one
  | cons a m ih =>
    obtain ⟨ha, ht⟩ := uses_cons.mp hm
    rw [value_cons, mass_cons]
    exact built_mul (h _ _ ha) (ih ht)

lemma pick_word {P : Weight → A → Prop} {p : Weight} {x : A}
    (h : x ∈ built K P p) (φ : Module.Dual K A) (hx : φ x ≠ 0) :
    ∃ m, uses P m ∧ mass m = p ∧ φ (value m) ≠ 0 := by
  by_contra! he
  have hl : built K P p ≤ LinearMap.ker φ :=
    built_le fun m hm hp => LinearMap.mem_ker.mpr (he m hm hp)
  exact hx (LinearMap.mem_ker.mp (hl h))

namespace Stage

variable (S : Stage.{u,v,w} K A)

lemma wt_value {m : Bag A} (h : uses S.wt m) : S.wt (mass m) (value m) := by
  induction m using Multiset.induction_on with
  | empty => rw [mass_zero, value_zero]; exact S.wt_one
  | cons a m ih =>
    obtain ⟨ha, hm⟩ := uses_cons.mp h
    rw [mass_cons, value_cons]
    exact S.wt_mul ha (ih hm)

lemma part_rule [CharZero K] {P : Weight → A → Prop} {x : A} {p : Weight} (h : S.wt p x)
    (he : x ∈ built K P p) (q : Weight) : S.part q x ∈ built K P q := by
  by_cases hp : p = q
  · subst q
    rwa [S.part_own h]
  · rw [S.part_other h hp]
    exact Submodule.zero_mem _

lemma built_adjoin [CharZero K] {U : Set A} {P : Weight → A → Prop} (i : Position)
    (h : ∀ x ∈ U, ∀ p, S.part p (S.rot i x) ∈ built K P p)
    {x : A} (hx : x ∈ Algebra.adjoin K U) (p : Weight) :
    S.part p (S.rot i x) ∈ built K P p := by
  induction hx using Algebra.adjoin_induction generalizing p with
  | mem y hy => exact h y hy p
  | algebraMap r =>
    rw [AlgHom.commutes]
    apply S.part_rule (S.wt_scalar r)
    simpa only [Algebra.smul_def, mul_one] using (built K P 0).smul_mem r built_one
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ (ha p) (hb p)
  | mul a b _ _ ha hb =>
    rw [map_mul, ← S.parts (S.rot i a), ← S.parts (S.rot i b), Finset.sum_mul, map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [Finset.mul_sum, map_sum]
    apply Submodule.sum_mem
    intro s _
    exact S.part_rule (S.wt_mul (S.wt_part r _) (S.wt_part s _)) (built_mul (ha r) (hb s)) p


abbrev generates : Prop :=
  stationary S.act small ⊆ Algebra.adjoin K (stationary S.act small ∩ S.T)

def raw (i : Position) (p : Weight) (x : A) : Prop :=
  S.wt p x ∧ x ∈ S.words 1 ∧ (p + p = 0 ∨ p + p = side i)

def paired (i : Position) (p : Weight) (x : A) : Prop :=
  (S.wt p x ∧ x ∈ S.words 1 ∧ p + p = 0) ∨
  ∃ (q r : Weight) (y z : A), q + q = side i ∧ r + r = side i ∧ q + r = p ∧
    S.wt q y ∧ S.wt r z ∧ y ∈ S.words 1 ∧ z ∈ S.words 1 ∧ y * z = x

def factor (p : Weight) (x : A) : Prop :=
  S.wt p x ∧ x ∈ S.words 2 ∧ p + p = 0

set_option maxHeartbeats 2000000 in
lemma paired_factor {i : Position} {p : Weight} {x : A} (h : S.paired i p x) :
    S.factor p x := by
  rcases h with ⟨ht, hw, hp⟩ | ⟨q, r, y, z, hq, hr, rfl, hy, hz, h1, h2, rfl⟩
  · exact ⟨ht, degreeGrow (by decide : 1 ≤ 2) hw, hp⟩
  · exact ⟨S.wt_mul hy hz, degreeTimes (T := S.T) (m := 1) (n := 1) h1 h2,
      by rw [add_add_add_comm, hq, hr, side_double]⟩

lemma shift_part (p n : Weight) (x : A) :
    S.shift n (S.part p x) = S.part p (S.shift n x) := by
  rw [part_apply, part_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul, shift_shift, shift_shift, add_comm n m]

lemma compatible : ∀ i p, dot p (spin i (0, 2)) = 0 →
    p + p = 0 ∨ p + p = side i := by decide

lemma fixed_even {p : Weight} {x : A} (h : S.wt p x) (he : p + p = 0) :
    x ∈ stationary S.act small := by
  intro g hg
  have ht : g.tag = 0 := hg.1.1
  have hm : g = move g.vec := wheel_eq rfl ht
  have hd : dot p g.vec = 0 :=
    (by decide : ∀ p n : Weight, p + p = 0 → n + n = 0 → dot p n = 0) _ _ he hg.2
  have hw := h g.vec
  rw [hd, S.χ.map_zero_eq_one, one_smul] at hw
  exact (congrArg (fun l => S.act l x) hm).trans hw

lemma raw_letter (i : Position) {x : A} (hx : x ∈ stationary S.act small ∩ S.T)
    (p : Weight) : S.part p (S.rot i x) ∈ built K (S.raw i) p := by
  by_cases hz : S.part p (S.rot i x) = 0
  · rw [hz]; exact Submodule.zero_mem _
  have h := S.wt_part p (S.rot i x) (spin i (0, 2))
  have he : S.shift (0, 2) x = x :=
    hx.1 (move (0, 2)) ⟨⟨rfl, rfl⟩, rfl⟩
  rw [shift_part, shift_rot, ← spin_add, neg_add_cancel, spin_id, he] at h
  apply built_self
  refine ⟨S.wt_part _ _, S.part_words _ (S.rotWords i (S.letter hx.2)), compatible i p ?_⟩
  apply S.inj
  rw [S.χ.map_zero_eq_one]
  exact smul_left_injective K hz (h.symm.trans (one_smul K _).symm)

set_option maxHeartbeats 700000 in
lemma raw_even {i : Position} {m : Bag A} (hm : uses (S.raw i) m)
    (he : mass m + mass m = 0) : value m ∈ built K (S.paired i) (mass m) := by
  suffices ∀ n : ℕ, ∀ l : Bag A, l.card ≤ n → uses (S.raw i) l →
      mass l + mass l = 0 → value l ∈ built K (S.paired i) (mass l) from
    this _ m le_rfl hm he
  intro n
  induction n with
  | zero =>
    intro l hl _ _
    have h : l = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
    rw [h, mass_zero, value_zero]
    exact built_one
  | succ n ih =>
    intro l hl hu hz
    by_cases heven : ∀ a ∈ l, a.1 + a.1 = 0
    · apply Submodule.subset_span
      refine ⟨l, ?_, rfl, rfl⟩
      intro a ha
      exact Or.inl ⟨(hu a ha).1, (hu a ha).2.1, heven a ha⟩
    push Not at heven
    obtain ⟨a, ha, hpa⟩ := heven
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hn : ¬∀ b ∈ r, b.1 + b.1 = 0 := by
      intro h
      rw [mass_cons, add_add_add_comm, even_mass h, add_zero] at hz
      exact hpa hz
    push Not at hn
    obtain ⟨b, hb, hpb⟩ := hn
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨hax, hrest⟩ := uses_cons.mp hu
    obtain ⟨hbx, hs⟩ := uses_cons.mp hrest
    have hqa := hax.2.2.resolve_left hpa
    have hqb := hbx.2.2.resolve_left hpb
    have hh : S.paired i (a.1 + b.1) (a.2 * b.2) :=
      Or.inr ⟨_, _, _, _, hqa, hqb, rfl, hax.1, hbx.1, hax.2.1, hbx.2.1, rfl⟩
    have heq := (S.paired_factor hh).2.2
    rw [mass_cons, mass_cons, ← add_assoc a.1 b.1, add_add_add_comm, heq, zero_add] at hz
    rw [Multiset.card_cons, Multiset.card_cons] at hl
    rw [mass_cons, mass_cons, value_cons, value_cons, ← add_assoc, ← mul_assoc]
    exact built_mul (built_self hh) (ih s (by omega) hs hz)

lemma generate_even [CharZero K] (hg : S.generates) (i : Position) {p : Weight} {x : A}
    (h : S.wt p x) (he : p + p = 0) : x ∈ built K (S.paired i) p := by
  have ht := S.wt_rot (-i) h
  have hv := S.fixed_even ht (by rw [turn_sum, he, turn_zero])
  have hm := S.built_adjoin i (fun _ hx => S.raw_letter i hx) (hg hv) p
  rw [rot_rot, add_neg_cancel, rot_zero, S.part_own h] at hm
  refine built_le (P := S.raw i) (fun m hu hem => ?_) hm
  subst p
  exact S.raw_even hu he

lemma generate_factor [CharZero K] (hg : S.generates) {p : Weight} {x : A}
    (h : S.wt p x) (he : p + p = 0) : x ∈ built K S.factor p := by
  refine built_le (P := S.paired 0) ?_ (S.generate_even hg 0 h he)
  intro m hu hm
  exact Submodule.subset_span ⟨m, hu.mono (fun _ _ ha => S.paired_factor ha), hm, rfl⟩

def sector (p : Weight) (k : ℕ) : Submodule K A where
  carrier := {x | S.wt p x ∧ x ∈ S.words k}
  zero_mem' := ⟨S.wt_zero p, Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨S.wt_add hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' a _ hx := ⟨S.wt_smul a hx.1, Submodule.smul_mem _ a hx.2⟩

abbrev U := S.sector 0 2

abbrev line (i : Position) := S.sector (side i) 2

lemma sector_grow {p : Weight} {m n : ℕ} {x : A} (h : m ≤ n)
    (hx : x ∈ S.sector p m) : x ∈ S.sector p n :=
  ⟨hx.1, degreeGrow h hx.2⟩

lemma sector_rot {p : Weight} {m : ℕ} {x : A} (i : Position)
    (h : x ∈ S.sector p m) : S.rot i x ∈ S.sector (turn i p) m :=
  ⟨S.wt_rot i h.1, S.rotWords i h.2⟩

lemma sector_mul {p q : Weight} {m n : ℕ} {x y : A}
    (h : x ∈ S.sector p m) (k : y ∈ S.sector q n) :
    x * y ∈ S.sector (p + q) (m + n) := ⟨S.wt_mul h.1 k.1, degreeTimes h.2 k.2⟩

lemma prod_line {p q : Weight} {x y : A} {i : Position}
    (h : x ∈ S.sector p 1) (k : y ∈ S.sector q 1) (e : p + q = side i) :
    x * y ∈ S.line i := by
  have hu := S.sector_mul h k
  rw [e] at hu
  exact hu

lemma line_rot {j : Position} {x : A} (i : Position) (h : x ∈ S.line j) :
    S.rot i x ∈ S.line (i + j) := by
  have hu := S.sector_rot i h
  rw [side_rotate] at hu
  exact hu

lemma line_from {x : A} (i : Position) (h : x ∈ S.line 0) : S.rot i x ∈ S.line i := by
  simpa only [add_zero] using S.line_rot i h

lemma line_to {x : A} {i : Position} (h : x ∈ S.line i) :
    ∃ y ∈ S.line 0, S.rot i y = x := by
  refine ⟨S.rot (-i) x, ?_, ?_⟩
  · simpa only [neg_add_cancel] using S.line_rot (-i) h
  · rw [rot_rot, add_neg_cancel, rot_zero]

lemma pair_sector {i : Position} {x y : A} (hx : x ∈ S.line i) (hy : y ∈ S.line i) :
    x * y ∈ S.sector 0 4 := by
  have h := S.sector_mul hx hy
  rw [side_double] at h
  exact h

lemma trip_sector {x y z : A} (hx : x ∈ S.line 0) (hy : y ∈ S.line 1) (hz : z ∈ S.line 2) :
    x * y * z ∈ S.sector 0 6 := by
  have h := S.sector_mul (S.sector_mul hx hy) hz
  rw [show side 0 + side 1 + side 2 = 0 by decide] at h
  exact h

set_option maxHeartbeats 700000 in
lemma all_neutral [CharZero K] (hg : S.generates) (D : Subalgebra K A)
    (hu : ∀ x ∈ S.U, x ∈ D)
    (hp : ∀ i, ∀ x ∈ S.line i, ∀ y ∈ S.line i, x * y ∈ D)
    (ht : ∀ x ∈ S.line 0, ∀ y ∈ S.line 1, ∀ z ∈ S.line 2, x * y * z ∈ D)
    {b : A} (hb : S.neutral b) : b ∈ D := by
  have hword (n : ℕ) : ∀ m : Bag A, m.card ≤ n → uses S.factor m →
      mass m = 0 → value m ∈ D := by
    induction n with
    | zero =>
      intro m hl _ _
      rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hl), value_zero]
      exact D.one_mem
    | succ n ih =>
      intro m hl h hz
      rcases split_even (fun a ha => (h a ha).2.2) hz with
        rfl | ⟨x, r, rfl⟩ | ⟨i, x, y, r, rfl⟩ | ⟨x, y, z, rfl⟩
      · rw [value_zero]; exact D.one_mem
      · obtain ⟨hx, hr⟩ := uses_cons.mp h
        rw [Multiset.card_cons] at hl
        rw [mass_cons, zero_add] at hz
        rw [value_cons]
        exact D.mul_mem (hu _ ⟨hx.1, hx.2.1⟩) (ih r (by omega) hr hz)
      · obtain ⟨hx, h'⟩ := uses_cons.mp h
        obtain ⟨hy, hr⟩ := uses_cons.mp h'
        rw [Multiset.card_cons, Multiset.card_cons] at hl
        change mass ((side i, x) ::ₘ (side i, y) ::ₘ r) = 0 at hz
        simp only [mass_cons, ← add_assoc, side_double, zero_add] at hz
        simp only [value_cons, ← mul_assoc]
        exact D.mul_mem (hp i x ⟨hx.1, hx.2.1⟩ y ⟨hy.1, hy.2.1⟩) (ih r (by omega) hr hz)
      · obtain ⟨hx, h'⟩ := uses_cons.mp h
        obtain ⟨hy, h''⟩ := uses_cons.mp h'
        obtain ⟨hz, _⟩ := uses_cons.mp h''
        simp only [value_cons, value_zero, mul_one, ← mul_assoc]
        exact ht x ⟨hx.1, hx.2.1⟩ y ⟨hy.1, hy.2.1⟩ z ⟨hz.1, hz.2.1⟩
  have hl : built K S.factor 0 ≤ D.toSubmodule :=
    built_le fun m hm hz => hword _ m le_rfl hm hz
  exact hl (S.generate_factor hg hb (zero_add 0))

end Stage

end RelativeBound.Triad

namespace RelativeBound.Triad

open Fin.CommRing

universe u v w

variable {K : Type u} [Field K] {A : Type w} [CommRing A] [Algebra K A]

structure Trial (S : Stage.{u,v,w} K A) where
  res : A →ₐ[K] K
  gen : S.generates
  form : Module.Dual K A
  symm : ∀ g x, form (S.act g x) = form x
  low : ∀ x ∈ S.words 8, form x = 0
  nd : ∀ x, (∀ y, form (x * y) = 0) → x = 0
  sc : ∀ x ∈ stationary S.act ⊤, form x = 0 → x = algebraMap K A (res x)

lemma has_point [Module.Finite K A] [Nontrivial A] [IsAlgClosed K] :
    Nonempty (A →ₐ[K] K) := by
  obtain ⟨m, h⟩ := Ideal.exists_maximal A
  letI : m.IsMaximal := h
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI : Module.Finite K (A ⧸ m) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K m).toLinearMap (Ideal.Quotient.mkₐ_surjective K m)
  let φ : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ K m)⟩

lemma res_map (f : A →ₐ[K] K) (a : K) : f (algebraMap K A a) = a := f.commutes a

set_option maxHeartbeats 1400000 in
lemma scalar_of_pairs [Module.Finite K A] (S : Stage.{u,v,w} K A)
    (f : A →ₐ[K] K) (hp : detectsProducts S.act S.low)
    (ψ : Module.Dual K A) (hi : ∀ g z, ψ (S.act g z) = ψ z)
    (hz : ∀ z ∈ S.low, ψ z = 0) (hn : ∃ z, ψ z ≠ 0)
    {x : A} (hx : x ∈ stationary S.act ⊤) (hk : ∀ b ∈ S.low, ψ (x * b) = 0) :
    x = algebraMap K A (f x) := by
  let z := x - algebraMap K A (f x)
  have h0 : f z = 0 := by dsimp only [z]; rw [map_sub, res_map, sub_self]
  by_contra ne
  have hnz : z ≠ 0 := sub_ne_zero.mpr ne
  let φ := ψ.comp (LinearMap.mulLeft K z)
  have hφ (g : Wheel.{v}) (b : A) : φ (S.act g b) = φ b := by
    change ψ (z * S.act g b) = ψ (z * b)
    have he := hi g (z * b)
    have hez : S.act g z = z := by
      dsimp only [z]
      rw [map_sub, hx g (Subgroup.mem_top _), AlgHom.commutes]
    rwa [map_mul, hez] at he
  have hφ0 (b : A) (hb : b ∈ S.low) : φ b = 0 := by
    change ψ ((x - algebraMap K A (f x)) * b) = 0
    rw [sub_mul, map_sub, hk b hb, ← Algebra.smul_def, map_smul, hz b hb, smul_zero, sub_zero]
  have hex : ∃ b, φ b ≠ 0 := by
    by_contra! h
    exact hnz (hp ψ hi hz hn z h)
  have hin : Function.Injective (LinearMap.mulLeft K z) := by
    intro a b he
    have hh : z * (a - b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr he
    apply sub_eq_zero.mp
    apply hp φ hφ hφ0 hex
    intro t
    change ψ (z * ((a - b) * t)) = 0
    rw [← mul_assoc, hh, zero_mul, map_zero]
  obtain ⟨t, ht⟩ := LinearMap.surjective_of_injective hin 1
  have he := congrArg f (show z * t = 1 from ht)
  rw [map_mul, h0, zero_mul, map_one] at he
  exact zero_ne_one he

lemma build_trial [Module.Finite K A] [IsAlgClosed K]
    (S : Stage.{u,v,w} K A) (hg : S.generates)
    (hp : detectsProducts S.act S.low)
    (ψ : Module.Dual K A) (hi : ∀ g z, ψ (S.act g z) = ψ z)
    (hz : ∀ z ∈ S.low, ψ z = 0)
    (hk : ∀ x ∈ S.words 8, ψ x = 0)
    (hn : ∃ z, ψ z ≠ 0) : Nonempty (Trial S) := by
  letI : Nontrivial A := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨⟨x, 0, fun h => hx ((congrArg ψ h).trans (map_zero ψ))⟩⟩
  obtain ⟨f⟩ := has_point (A := A) (K := K)
  have hd (z : A) (h : z ∈ S.low) : z = algebraMap K A (f z) :=
    scalar_of_pairs S f hp ψ hi hz hn (stationaryJoin S.act ⊤ Set.inter_subset_left h)
      fun b hb => hz _ (S.low.mul_mem h hb)
  refine ⟨⟨f, hg, ψ, hi, hk, hp ψ hi hz hn, ?_⟩⟩
  intro x hx hx0
  apply scalar_of_pairs S f hp ψ hi hz hn hx
  intro b hb
  rw [hd b hb, mul_comm, ← Algebra.smul_def, map_smul, hx0, smul_zero]

theorem noTrial_suffices [CharZero K] [IsAlgClosed K]
    (h : ∀ (R : Type u) [CommRing R] [Algebra K R] [Module.Finite K R]
      (S : Stage.{u,v,u} K R), Trial S → False) :
    IsRelativeNoetherBound K small.{v} 8 := by
  apply upperReduction
  intro R _ _ _ a ha1 ham T ht hg hp ψ hi hz hk hn
  obtain ⟨χ, hχ⟩ := hasChar (K := K) 4
  let S : Stage.{u,v,u} K R := ⟨a, ha1, ham, T, ht, χ, hχ⟩
  obtain ⟨F⟩ := build_trial S hg hp ψ hi hz hk hn
  exact h R S F


lemma nil_add {x y : A} (h : IsNilpotent x) (k : IsNilpotent y) : IsNilpotent (x + y) :=
  (nilradical A).add_mem h k

lemma nil_sub {x y : A} (h : IsNilpotent x) (k : IsNilpotent y) : IsNilpotent (x - y) :=
  (nilradical A).sub_mem h k

lemma nil_left {x : A} (h : IsNilpotent x) (y : A) : IsNilpotent (x * y) :=
  (nilradical A).mul_mem_right y h

lemma nil_right (x : A) {y : A} (h : IsNilpotent y) : IsNilpotent (x * y) :=
  (nilradical A).mul_mem_left x h

lemma nil_pow {x : A} {n : ℕ} (h : IsNilpotent (x ^ n)) : IsNilpotent x := by
  obtain ⟨m, he⟩ := h
  exact ⟨n * m, (pow_mul x n m).trans he⟩

lemma nil_unit {x : A} {a : K} (h : IsNilpotent x) (ha : a ≠ 0) :
    IsUnit (algebraMap K A a - x) := by
  rw [sub_eq_add_neg]
  exact h.neg.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K A))
    (Commute.all _ _)

namespace Trial

variable {S : Stage.{u,v,w} K A} (F : Trial S)

lemma scalar_form (a : K) : F.form (algebraMap K A a) = 0 :=
  F.low _ (S.scalarWord _ _)

lemma short {x : A} {n : ℕ} (hx : x ∈ S.words n) (h : n ≤ 8) : F.form x = 0 :=
  F.low _ (degreeGrow h hx)

lemma kills {p : Weight} {x : A} (h : S.wt p x) (hp : p ≠ 0) : F.form x = 0 := by
  obtain ⟨m, hm⟩ := dot_separates p hp
  have he : S.χ (dot p m) * F.form x = 1 * F.form x := by
    rw [one_mul, ← smul_eq_mul, ← map_smul, ← h m]
    exact F.symm _ _
  by_contra hn
  exact hm (S.inj ((mul_right_cancel₀ hn he).trans S.χ.map_zero_eq_one.symm))

lemma res_nil {x : A} (h : IsNilpotent x) : F.res x = 0 :=
  (h.map F.res).eq_zero

lemma nontriv (F : Trial S) : (1 : A) ≠ 0 := by
  intro h
  have he := congrArg F.res h
  rw [map_one, map_zero] at he
  exact one_ne_zero he

lemma c_form (x : A) : F.form (S.c x) = F.form x := F.symm _ _

lemma d_form (x : A) : F.form (S.d x) = F.form x := F.symm _ _

lemma scalar_fixed {x : A} {n : ℕ} (h : x ∈ stationary S.act ⊤)
    (hw : x ∈ S.words n) (hn : n ≤ 8) : x = algebraMap K A (F.res x) :=
  F.sc x h (F.short hw hn)

lemma trace_eq {x : A} {n : ℕ} (h : x ∈ S.sector 0 n) (hn : n ≤ 8) :
    S.tr x = algebraMap K A (F.res (S.tr x)) :=
  F.scalar_fixed (S.tr_fixed h.1) (S.tr_words h.2) hn

lemma triangle_eq {p : Weight} {x : A} (h : x ∈ S.sector p 2) :
    S.tri x = algebraMap K A (F.res (S.tri x)) :=
  F.scalar_fixed (S.tri_fixed h.1) (S.tri_words h.2) (by decide)

lemma nil_killed {x : A} (hx : x ∈ stationary S.act ⊤)
    (hn : IsNilpotent x) (hψ : F.form x = 0) : x = 0 := by
  have h := F.sc x hx hψ
  rwa [F.res_nil hn, map_zero] at h

lemma nil_pair (F : Trial S) {x y : A} (hx : x ∈ stationary S.act ⊤) (hy : y ∈ stationary S.act ⊤)
    (hn : IsNilpotent x) (hm : IsNilpotent y) : x * y = 0 := by
  by_cases h : F.form y = 0
  · rw [F.nil_killed hy hm h, mul_zero]
  let a := F.form (x * y) / F.form y
  have hv : (algebraMap K A a - x) * y = 0 := by
    refine F.nil_killed ?_ (nil_right _ hm) ?_
    · intro g hg
      rw [map_mul, map_sub, AlgHom.commutes, hx g hg, hy g hg]
    · rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ h)
  by_cases ha : a = 0
  · rw [ha, map_zero, zero_sub, neg_mul, neg_eq_zero] at hv
    exact hv
  · have hz : y = 0 := (nil_unit hn ha).mul_left_cancel (hv.trans (mul_zero _).symm)
    rw [hz, mul_zero]

lemma tr_nil {x : A} (h : IsNilpotent x) : IsNilpotent (S.tr x) :=
  nil_add (nil_add h (h.map S.c)) (h.map S.d)

abbrev positive (S : Stage.{u,v,w} K A) (x : A) : Prop := S.neutral x ∧ IsNilpotent x

lemma pos_add {x y : A} (h : positive S x) (k : positive S y) :
    positive S (x + y) := ⟨S.wt_add h.1 k.1, nil_add h.2 k.2⟩

lemma pos_mul {x y : A} (h : positive S x) (k : positive S y) :
    positive S (x * y) := ⟨S.neutral_mul h.1 k.1, nil_left h.2 y⟩

lemma separate [CharZero K] {x : A} (hx : S.neutral x)
    (h : ∀ y, S.neutral y → F.form (x * y) = 0) : x = 0 := by
  apply F.nd
  intro t
  rw [← S.parts t, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p = 0
  · subst p; exact h _ (S.wt_part _ _)
  · exact F.kills (S.wt_mul hx (S.wt_part p t)) (by rwa [zero_add])

lemma forbid [CharZero K] (h : ∀ b, S.neutral b → F.form b = 0) : False := by
  apply F.nontriv
  apply F.separate S.wt_one
  intro b hb
  rw [one_mul]
  exact h _ hb

lemma socle [CharZero K] (F : Trial S) {s x : A} (hs : s ∈ stationary S.act ⊤) (hn : IsNilpotent s)
    (hx : S.neutral x) (hxn : IsNilpotent x) : s * x = 0 := by
  have ht : S.neutral s := S.neutral_iff.mpr fun n => hs (move n) (Subgroup.mem_top _)
  apply F.separate (S.neutral_mul ht hx)
  intro y hy
  have hz := F.nil_pair hs (S.tr_fixed (S.neutral_mul hx hy)) hn
    (tr_nil (S := S) (nil_left hxn y))
  have he : S.tr (s * (x * y)) = 0 := by
    unfold Stage.tr
    rw [map_mul, map_mul S.d s, show S.c s = s from hs (cycle 1) (Subgroup.mem_top _),
      show S.d s = s from hs (cycle 2) (Subgroup.mem_top _), ← mul_add, ← mul_add]
    exact hz
  have hu := congrArg F.form he
  simp only [Stage.tr, map_add, F.c_form, F.d_form, map_zero] at hu
  rw [mul_assoc]
  refine (mul_eq_zero.mp (show (3 : K) * F.form (s * (x * y)) = 0 from ?_)).resolve_left
    (by norm_num)
  linear_combination hu


lemma sum_annihilates [CharZero K] (F : Trial S) {x y : A} (h : positive S x) (k : positive S y) :
    S.tr x * y = 0 := F.socle (S.tr_fixed h.1) (tr_nil h.2) k.1 k.2

lemma cube_annihilates [CharZero K] (F : Trial S) {x y : A} (h : positive S x) (k : positive S y) :
    x ^ 3 * y = 0 := by
  have h' : positive S (S.c x) := ⟨S.neutral_rot 1 h.1, h.2.map S.c⟩
  have h1 := F.sum_annihilates h (pos_mul h (pos_mul h k))
  have h2 := F.sum_annihilates (pos_mul h h') (pos_mul h k)
  have h3 := F.socle (S.tri_fixed h.1) (nil_left (nil_left h.2 _) _) k.1 k.2
  rw [Stage.tr_pair] at h2
  unfold Stage.tr at h1
  unfold Stage.tri at h3
  linear_combination h1 - h2 + h3

set_option maxHeartbeats 800000 in
lemma four_zero [CharZero K] (F : Trial S) {x y z b : A} (hx : positive S x) (hy : positive S y)
    (hz : positive S z) (hb : positive S b) : x * y * z * b = 0 := by
  have hh : (6 : A) * (x * y * z * b) = 0 := by
    linear_combination F.cube_annihilates (pos_add (pos_add hx hy) hz) hb -
      F.cube_annihilates (pos_add hx hy) hb - F.cube_annihilates (pos_add hx hz) hb -
      F.cube_annihilates (pos_add hy hz) hb + F.cube_annihilates hx hb +
      F.cube_annihilates hy hb + F.cube_annihilates hz hb
  have hm : (6 : K) • (x * y * z * b) = 0 := by
    rw [Algebra.smul_def, map_ofNat]
    exact hh
  exact (smul_eq_zero.mp hm).resolve_left (by norm_num)

end Trial

end RelativeBound.Triad

namespace RelativeBound.Triad

open Fin.CommRing

universe u v w

variable {K : Type u} [Field K] {A : Type w} [CommRing A] [Algebra K A]

namespace Stage

variable (S : Stage.{u,v,w} K A)

def ripe (p : Weight) (x : A) : Prop := S.factor p x ∧ IsNilpotent x

def clean (i : Position) (p : Weight) (x : A) : Prop :=
  S.ripe p x ∧ (p = 0 ∨ S.paired i p x)

lemma ripe_even {m : Bag A} (h : uses S.ripe m) : ∀ a ∈ m, a.1 + a.1 = 0 :=
  fun _ ha => (h _ ha).1.2.2

lemma ripe_pos {m : Bag A} (h : uses S.ripe m) (hm : mass m = 0) (hs : 0 < score m) :
    Trial.positive S (value m) := by
  have hw := S.wt_value (h.mono (fun _ _ he => he.1.1))
  rw [hm] at hw
  refine ⟨hw, ?_⟩
  have ht : m ≠ 0 := by intro e; rw [e, score_zero] at hs; omega
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr ht)
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [value_cons]
  exact nil_left (h _ ha).2 _

lemma peel {m : Bag A} (h : uses S.ripe m) (hm : mass m = 0) (hs : 4 ≤ score m) :
    ∃ (x : A) (r : Bag A), Trial.positive S x ∧ uses S.ripe r ∧ mass r = 0 ∧
      score m = 2 + score r ∧ value m = x * value r := by
  rcases split_even (S.ripe_even h) hm with
    rfl | ⟨x, r, rfl⟩ | ⟨i, x, y, r, rfl⟩ | ⟨x, y, z, rfl⟩
  · rw [score_zero] at hs; omega
  · obtain ⟨hx, hr⟩ := uses_cons.mp h
    simp only [mass_cons, zero_add] at hm
    exact ⟨x, r, ⟨hx.1.1, hx.2⟩, hr, hm, by simp, value_cons _ _⟩
  · obtain ⟨hx, h'⟩ := uses_cons.mp h
    obtain ⟨hy, hr⟩ := uses_cons.mp h'
    simp only [mass_cons, ← add_assoc, side_double, zero_add] at hm
    have hh := S.wt_mul hx.1.1 hy.1.1
    change S.wt (side i + side i) (x * y) at hh
    rw [side_double] at hh
    refine ⟨x * y, r, ⟨hh, nil_left hx.2 _⟩, hr, hm, ?_, ?_⟩
    · simp only [score_cons, if_neg (side_ne i)]; omega
    · simp only [value_cons, mul_assoc]
  · simp only [score_cons, if_neg (side_ne 0), if_neg (side_ne 1),
      if_neg (side_ne 2), score_zero] at hs
    omega

end Stage

structure Price (S : Stage.{u,v,w} K A) where
  fee : A → ℕ
  cheap : ∀ x ∈ S.words 1, fee x = 1
  dear : ∀ x, x ∉ S.words 1 → fee x = 2

namespace Price

variable {S : Stage.{u,v,w} K A} (P : Price S)

lemma exists_price (S : Stage.{u,v,w} K A) : Nonempty (Price S) := by
  classical
  exact ⟨⟨fun x => if x ∈ S.words 1 then 1 else 2, fun _ hx => if_pos hx,
    fun _ hx => if_neg hx⟩⟩

def spend (m : Bag A) : ℕ := (m.map fun a => P.fee a.2).sum

@[simp] lemma spend_zero : P.spend 0 = 0 := by simp [spend]

@[simp] lemma spend_cons (p : Weight) (x : A) (m : Bag A) :
    P.spend ((p, x) ::ₘ m) = P.fee x + P.spend m := by simp [spend]

lemma limit (x : A) : P.fee x ≤ 2 := by
  by_cases h : x ∈ S.words 1
  · rw [P.cheap x h]; decide
  · exact le_of_eq (P.dear x h)

lemma rot_fee (i : Position) (x : A) : P.fee (S.rot i x) = P.fee x := by
  by_cases h : x ∈ S.words 1
  · rw [P.cheap x h, P.cheap _ (S.rotWords i h)]
  · rw [P.dear x h, P.dear]
    intro he
    have hu := S.rotWords (-i) he
    rw [Stage.rot_rot, neg_add_cancel, Stage.rot_zero] at hu
    exact h hu

lemma spend_bound {m : Bag A} (h : P.spend m > score m) :
    ∃ (p : Weight) (x : A) (r : Bag A), m = (p, x) ::ₘ r ∧ p ≠ 0 ∧ P.fee x = 2 := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons a m ih =>
    obtain ⟨p, x⟩ := a
    by_cases ht : P.spend m > score m
    · obtain ⟨q, y, r, rfl, hq, hy⟩ := ih ht
      exact ⟨q, y, (p, x) ::ₘ r, Multiset.cons_swap _ _ _, hq, hy⟩
    have hl := P.limit x
    rw [spend_cons, score_cons] at h
    by_cases hp : p = 0
    · rw [if_pos hp] at h
      omega
    · rw [if_neg hp] at h
      exact ⟨p, x, m, rfl, hp, by omega⟩

lemma priced {m : Bag A} (h : uses S.ripe m) : value m ∈ S.words (P.spend m) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [value_zero]
    simpa only [map_one] using S.scalarWord 1 (P.spend 0)
  | cons a m ih =>
    obtain ⟨p, x⟩ := a
    obtain ⟨hx, ht⟩ := uses_cons.mp h
    rw [spend_cons, value_cons]
    refine degreeTimes ?_ (ih ht)
    by_cases he : x ∈ S.words 1
    · rw [P.cheap _ he]; exact he
    · rw [P.dear _ he]; exact hx.1.2.1

end Price

namespace Trial

variable {S : Stage.{u,v,w} K A} (F : Trial S)

structure Origin (F : Trial S) : Prop where
  centered : ∀ b ∈ S.U, IsNilpotent (b - algebraMap K A (F.res b))
  vanishing : ∀ p, p ≠ 0 → ∀ x ∈ S.sector p 1, IsNilpotent x

lemma normalize (H : F.Origin) (i : Position) {p : Weight} {x : A}
    (h : S.paired i p x) : x ∈ built K (S.clean i) p := by
  have hf := S.paired_factor h
  by_cases hp : p = 0
  · subst p
    have hs : algebraMap K A (F.res x) ∈ built K (S.clean i) 0 := by
      simpa only [Algebra.smul_def, mul_one] using
        (built K (S.clean i) 0).smul_mem (F.res x) built_one
    have ht : S.clean i 0 (x - algebraMap K A (F.res x)) :=
      ⟨⟨⟨S.wt_sub hf.1 (S.wt_scalar _), (S.words 2).sub_mem hf.2.1 (S.scalarWord _ _),
        zero_add _⟩, H.centered x ⟨hf.1, hf.2.1⟩⟩, Or.inl rfl⟩
    simpa only [sub_add_cancel] using (built K (S.clean i) 0).add_mem (built_self ht) hs
  apply built_self
  refine ⟨⟨hf, ?_⟩, Or.inr h⟩
  rcases h with ⟨hw, hv, _⟩ | ⟨q, r, y, z, hq, _, _, hy, _, hy', _, rfl⟩
  · exact H.vanishing p hp x ⟨hw, hv⟩
  · have hn : q ≠ 0 := by
      intro he
      rw [he, add_zero] at hq
      exact side_ne i hq.symm
    exact nil_left (H.vanishing q hn y ⟨hy, hy'⟩) z

def good (m : Bag A) : Prop := uses S.ripe m ∧ mass m = 0 ∧ F.form (value m) ≠ 0

def optimal (P : Price S) (m : Bag A) : Prop :=
  F.good m ∧ ∀ n, F.good n →
    score n ≤ score m ∧ (score n = score m → P.spend m ≤ P.spend n)

lemma spend_high (P : Price S) {m : Bag A} (h : F.good m) : 9 ≤ P.spend m := by
  by_contra! hl
  exact h.2.2 (F.short (P.priced h.1) (by omega))

lemma optimal_transfer {P : Price S} {m n : Bag A} (h : F.optimal P m)
    (hn : F.good n) (he : score m = score n) (hs : P.spend m = P.spend n) :
    F.optimal P n := by
  refine ⟨hn, ?_⟩
  intro t ht
  rw [← he, ← hs]
  exact h.2 t ht

lemma normalized [CharZero K] (H : F.Origin) (i : Position) {p : Weight} {x : A}
    (h : S.wt p x) (hp : p + p = 0) : x ∈ built K (S.clean i) p :=
  built_extend (P := S.paired i) (fun _ _ ht => F.normalize H i ht) p
    (S.generate_even F.gen i h hp)

lemma some_good [CharZero K] (H : F.Origin) : ∃ m, F.good m := by
  by_contra he
  apply F.forbid
  intro b hb
  by_contra hn
  obtain ⟨m, hm, hp, hv⟩ := pick_word (F.normalized H 0 hb (zero_add 0)) F.form hn
  exact he ⟨m, hm.mono (fun _ _ h => h.1), hp, hv⟩

lemma score_low [CharZero K] {m : Bag A} (h : F.good m) : score m ≤ 7 := by
  by_contra! he
  obtain ⟨x, r, hx, hr, hr0, hr1, hev⟩ := S.peel h.1 h.2.1 (by omega)
  obtain ⟨y, s, hy, hs, hs0, hs1, hev'⟩ := S.peel hr hr0 (by omega)
  obtain ⟨z, t, hz, ht, ht0, ht1, hev''⟩ := S.peel hs hs0 (by omega)
  have hk := F.four_zero hx hy hz (S.ripe_pos ht ht0 (by omega))
  apply h.2.2
  rw [hev, hev', hev'', ← mul_assoc, ← mul_assoc, hk, map_zero]

lemma get_optimal [CharZero K] (H : F.Origin) (P : Price S) : ∃ m, F.optimal P m := by
  classical
  let B := fun k => ∃ m, F.good m ∧ score m = k
  let k := Nat.findGreatest B 7
  obtain ⟨m, hm⟩ := F.some_good H
  have hk : B k := Nat.findGreatest_spec (P := B) (F.score_low hm) ⟨m, hm, rfl⟩
  obtain ⟨n, hn, he⟩ := hk
  have hh : ∃ d, ∃ t, F.good t ∧ score t = k ∧ P.spend t = d :=
    ⟨P.spend n, n, hn, he, rfl⟩
  obtain ⟨t, ht, ht', ht''⟩ := Nat.find_spec hh
  refine ⟨t, ht, ?_⟩
  intro l hl
  rw [ht', ht'']
  exact ⟨Nat.le_findGreatest (P := B) (F.score_low hl) ⟨l, hl, rfl⟩,
    fun hl' => Nat.find_min' hh ⟨l, hl, hl', rfl⟩⟩

lemma swap_letter [CharZero K] (H : F.Origin) {P : Price S} {p : Weight} {x : A} {r : Bag A}
    (h : F.optimal P ((p, x) ::ₘ r)) (hp : p ≠ 0) (hx : P.fee x = 2) (i : Position) :
    ∃ y, S.paired i p y ∧ P.fee y = 2 ∧ F.optimal P ((p, y) ::ₘ r) := by
  obtain ⟨hf, hr⟩ := uses_cons.mp h.1.1
  let φ := F.form.comp (LinearMap.mulLeft K (value r))
  have hn : φ x ≠ 0 := by
    change F.form (value r * x) ≠ 0
    rw [mul_comm]
    simpa only [value_cons] using h.1.2.2
  obtain ⟨l, hl, hlp, hlv⟩ := pick_word (F.normalized H i hf.1.1 hf.1.2.2) φ hn
  have hg : F.good (l + r) := by
    refine ⟨uses_add.mpr ⟨hl.mono (fun _ _ he => he.1), hr⟩, ?_, ?_⟩
    · rw [mass_add, hlp]
      simpa only [mass_cons] using h.1.2.1
    · rw [value_add, mul_comm]
      exact hlv
  have hb := (h.2 _ hg).1
  rw [score_add, score_cons, if_neg hp] at hb
  obtain ⟨y, rfl⟩ := score_one (by omega : score l ≤ 1) hlp hp
  rw [Multiset.cons_add, zero_add] at hg
  have he : score ((p, y) ::ₘ r) = score ((p, x) ::ₘ r) := by simp only [score_cons]
  have ht := (h.2 _ hg).2 he
  have hlim := P.limit y
  rw [Price.spend_cons, Price.spend_cons, hx] at ht
  have hy : P.fee y = 2 := by omega
  refine ⟨y, (uses_cons.mp hl).1.2.resolve_left hp, hy, F.optimal_transfer h hg he.symm ?_⟩
  rw [Price.spend_cons, Price.spend_cons, hx, hy]

lemma pair_split {P : Price S} {p : Weight} {x : A} {i : Position}
    (h : S.paired i p x) (hx : P.fee x = 2) :
    ∃ (q r : Weight) (y z : A), q + q = side i ∧ r + r = side i ∧ q + r = p ∧
      y ∈ S.sector q 1 ∧ z ∈ S.sector r 1 ∧ y * z = x := by
  rcases h with ⟨_, h1, _⟩ | ⟨q, r, y, z, hq, hr, he, hy, hz, h1, h2, h3⟩
  · rw [P.cheap x h1] at hx
    exact ((by decide : (1 : ℕ) ≠ 2) hx).elim
  · exact ⟨q, r, y, z, hq, hr, he, ⟨hy, h1⟩, ⟨hz, h2⟩, h3⟩

lemma split_ripe (H : F.Origin) {i : Position} {p q : Weight} {x y : A}
    (hp : p + p = side i) (hq : q + q = side i)
    (hx : x ∈ S.sector p 1) (hy : y ∈ S.sector q 1) : S.ripe (p + q) (x * y) := by
  have ht := S.sector_mul hx hy
  have hn : p ≠ 0 := by
    intro e
    rw [e, add_zero] at hp
    exact side_ne i hp.symm
  exact ⟨⟨ht.1, ht.2, by rw [add_add_add_comm, hp, hq, side_double]⟩,
    nil_left (H.vanishing p hn x hx) y⟩

end Trial

lemma side_four : ∀ i j : Position, i ≠ j → ∀ k : Position,
    side k = side i ∨ side k = side j ∨ side k = side i + side j := by decide

lemma third_side {p q : Weight} (hp : p + p = 0) (hq : q + q = 0)
    (hne : p ≠ q) : ∃ i, side i = p + q := by
  have he : p + q ≠ 0 := by
    intro h
    exact hne (add_left_cancel (hp.trans h.symm))
  obtain ⟨i, hi⟩ := (even_cases (p + q)
    (by rw [add_add_add_comm, hp, hq, add_zero])).resolve_left he
  exact ⟨i, hi.symm⟩

lemma opposite {p q a b d e : Weight} (hp : p + p = 0) (hq : q + q = 0)
    (h0 : p ≠ 0) (h1 : q ≠ 0) (hne : p ≠ q)
    (ha : a + a = p + q) (hb : b + b = p + q) (hd : d + d = p + q)
    (h₀ : a + b = p) (h₁ : d + e = q) :
    a + d = 0 ∨ b + e = 0 ∨ a + e = 0 ∨ b + d = 0 := by
  have he : a + d + (a + d) = 0 := by
    rw [add_add_add_comm, ha, hd, add_add_add_comm, hp, hq, add_zero]
  have hv : a + d = 0 ∨ a + d = p ∨ a + d = q ∨ a + d = p + q := by
    obtain ⟨i, rfl⟩ := (even_cases p hp).resolve_left h0
    obtain ⟨j, rfl⟩ := (even_cases q hq).resolve_left h1
    rcases even_cases (a + d) he with h | ⟨k, h⟩
    · exact Or.inl h
    · rw [h]
      exact Or.inr (side_four i j (fun hh => hne (congrArg side hh)) k)
  have ht : a + d + (b + e) = p + q := by rw [add_add_add_comm, h₀, h₁]
  have ht' : b + d + (a + e) = p + q := by
    rw [add_add_add_comm, add_comm b a, h₀, h₁]
  rcases hv with h | h | h | h
  · exact Or.inl h
  · have hh : d = b := add_left_cancel (h.trans h₀.symm)
    rw [hh, hb] at ht'
    exact Or.inr (Or.inr (Or.inl (add_left_cancel (ht'.trans (add_zero _).symm))))
  · have hh : a = e := add_right_cancel (h.trans (h₁.symm.trans (add_comm _ _)))
    rw [← hh, ha] at ht'
    exact Or.inr (Or.inr (Or.inr (add_right_cancel (ht'.trans (zero_add _).symm))))
  · rw [h] at ht
    exact Or.inr (Or.inl (add_left_cancel (ht.trans (add_zero _).symm)))

namespace Trial

variable {S : Stage.{u,v,w} K A} (F : Trial S)

lemma no_improvement {P : Price S} {p q a b : Weight} {x y z t : A} {r : Bag A}
    (h : F.optimal P ((p, x) ::ₘ (q, y) ::ₘ r)) (hp : p ≠ 0) (hq : q ≠ 0)
    (hz : S.ripe a z) (ht : S.ripe b t) (hw : a + b = p + q) (hv : z * t = x * y) :
    a ≠ 0 ∧ b ≠ 0 := by
  have hh : F.good ((a, z) ::ₘ (b, t) ::ₘ r) := by
    refine ⟨uses_cons.mpr ⟨hz, uses_cons.mpr ⟨ht, (uses_cons.mp
      (uses_cons.mp h.1.1).2).2⟩⟩, ?_, ?_⟩
    · simpa only [mass_cons, ← add_assoc, hw] using h.1.2.1
    · simpa only [value_cons, ← mul_assoc, hv] using h.1.2.2
  have hb := (h.2 _ hh).1
  simp only [score_cons, if_neg hp, if_neg hq] at hb
  by_cases ha : a = 0 <;> by_cases hc : b = 0 <;> simp [ha, hc] at hb ⊢ <;> omega

set_option maxHeartbeats 800000 in
lemma same_side [CharZero K] (H : F.Origin) {P : Price S} {p q : Weight} {x y : A} {r : Bag A}
    (h : F.optimal P ((p, x) ::ₘ (q, y) ::ₘ r)) (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : P.fee x = 2) (hy : P.fee y = 2) : p = q := by
  by_contra hne
  have hep : p + p = 0 := (uses_cons.mp h.1.1).1.1.2.2
  have heq : q + q = 0 := (uses_cons.mp (uses_cons.mp h.1.1).2).1.1.2.2
  obtain ⟨i, hi⟩ := third_side hep heq hne
  obtain ⟨u, hu, hu', h'⟩ := F.swap_letter H h hp hx i
  rw [Multiset.cons_swap] at h'
  obtain ⟨v, hv, hv', hh⟩ := F.swap_letter H h' hq hy i
  rw [Multiset.cons_swap] at hh
  obtain ⟨a, b, a', b', ha, hb, hab, ha', hb', rfl⟩ := pair_split hu hu'
  obtain ⟨d, e, d', e', hd, he, hde, hd', he', rfl⟩ := pair_split hv hv'
  have h0 := F.no_improvement hh hp hq (F.split_ripe H ha hd ha' hd')
    (F.split_ripe H hb he hb' he') (by rw [add_add_add_comm, hab, hde]) (mul_mul_mul_comm _ _ _ _)
  have h1 := F.no_improvement hh hp hq (F.split_ripe H ha he ha' he')
    (F.split_ripe H hb hd hb' hd') (by rw [add_add_add_comm, hab, add_comm e d, hde]) (by ring)
  rcases opposite hep heq hp hq hne (ha.trans hi) (hb.trans hi) (hd.trans hi) hab hde with
    h' | h' | h' | h'
  · exact h0.1 h'
  · exact h0.2 h'
  · exact h1.1 h'
  · exact h1.2 h'

set_option maxHeartbeats 700000 in
lemma take_three [CharZero K] (H : F.Origin) (P : Price S) :
    ∃ (i : Position) (x y z : A) (r : Bag A),
      F.optimal P ((side i, x) ::ₘ (side i, y) ::ₘ (side i, z) ::ₘ r) ∧
      P.fee x = 2 ∧ P.fee z = 2 := by
  obtain ⟨m, hm⟩ := F.get_optimal H P
  have hl := F.spend_high P hm.1
  have hu := F.score_low hm.1
  obtain ⟨p, x, t, rfl, hp, hx⟩ := P.spend_bound (by omega : P.spend m > score m)
  rw [Price.spend_cons, hx] at hl
  rw [score_cons, if_neg hp] at hu
  obtain ⟨q, z, r, rfl, hq, hz⟩ := P.spend_bound (by omega : P.spend t > score t)
  have he := F.same_side H hm hp hq hx hz
  subst q
  obtain ⟨i, rfl⟩ := (even_cases p (uses_cons.mp hm.1.1).1.1.2.2).resolve_left hp
  have hs : ∃ y, (side i, y) ∈ r := by
    by_cases ht : P.spend r > score r
    · obtain ⟨a, y, s, rfl, ha, hy⟩ := P.spend_bound ht
      rw [Multiset.cons_swap (side i, z) (a, y)] at hm
      have hh := F.same_side H hm hp ha hx hy
      subst a
      exact ⟨y, Multiset.mem_cons_self _ _⟩
    · rw [Price.spend_cons, hz] at hl
      rw [score_cons, if_neg hp] at hu
      have hr := hm.1.2.1
      simp only [mass_cons, ← add_assoc, side_double, zero_add] at hr
      exact score_odd (S.ripe_even (uses_cons.mp (uses_cons.mp hm.1.1).2).2) hr (by omega) i
  obtain ⟨y, hy⟩ := hs
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.cons_swap (side i, z) (side i, y)] at hm
  exact ⟨i, x, y, z, s, hm, hx, hz⟩

lemma rotate_ripe {i : Position} {x : A} (j : Position) (h : S.ripe (side i) x) :
    S.ripe (side (j + i)) (S.rot j x) := by
  have hl := S.line_rot j (show x ∈ S.line i from ⟨h.1.1, h.1.2.1⟩)
  exact ⟨⟨hl.1, hl.2, side_double _⟩, h.2.map (S.rot j)⟩

set_option maxHeartbeats 800000 in
lemma no_origin [CharZero K] (H : F.Origin) : False := by
  obtain ⟨P⟩ := Price.exists_price S
  obtain ⟨i, x, y, z, r, hm, hx, hz⟩ := F.take_three H P
  obtain ⟨hx', hm'⟩ := uses_cons.mp hm.1.1
  obtain ⟨hy', hr⟩ := uses_cons.mp hm'
  let t := (side i, z) ::ₘ r
  have ht : mass t = 0 := by
    have he : mass ((side i, x) ::ₘ (side i, y) ::ₘ t) = 0 := hm.1.2.1
    simpa only [mass_cons, ← add_assoc, side_double, zero_add] using he
  have hv := S.ripe_pos hr ht (by
    rw [score_cons, if_neg (side_ne i)]; omega)
  have hu : positive S (x * y) := by
    have he : S.wt (side i + side i) (x * y) := S.wt_mul hx'.1.1 hy'.1.1
    rw [side_double] at he
    exact ⟨he, nil_left hx'.2 _⟩
  have hrot (j : Position) (hj : j ≠ 0) : F.form (S.rot j (x * y) * value t) = 0 := by
    by_contra hn
    let m := (side (j + i), S.rot j x) ::ₘ (side (j + i), S.rot j y) ::ₘ t
    have hg : F.good m := by
      refine ⟨uses_cons.mpr ⟨rotate_ripe j hx', uses_cons.mpr ⟨rotate_ripe j hy', hr⟩⟩,
        ?_, ?_⟩
      · dsimp only [m]
        rw [mass_cons, mass_cons, ← add_assoc, side_double, zero_add, ht]
      · simpa only [m, value_cons, map_mul, mul_assoc] using hn
    have hopt : F.optimal P m := F.optimal_transfer hm hg
      (by simp only [m, t, score_cons, if_neg (side_ne i), if_neg (side_ne (j + i))])
      (by simp only [m, t, Price.spend_cons, P.rot_fee])
    dsimp only [m, t] at hopt
    rw [Multiset.cons_swap (side (j + i), S.rot j y) (side i, z)] at hopt
    have he := F.same_side H hopt (side_ne _) (side_ne _) ((P.rot_fee j _).trans hx) hz
    exact hj (add_right_cancel ((side_inj he).trans (zero_add i).symm))
  have hh := congrArg F.form (F.sum_annihilates hu hv)
  rw [Stage.tr, add_mul, add_mul, map_add, map_add, hrot 1 (by decide),
    hrot 2 (by decide), add_zero, add_zero, map_zero] at hh
  exact hm.1.2.2 (by simpa only [t, value_cons, mul_assoc] using hh)

end Trial

end RelativeBound.Triad

namespace RelativeBound.Triad

open Fin.CommRing

universe u v w

variable {K : Type u} [Field K] {A : Type w} [CommRing A] [Algebra K A]

lemma member_of_sub {D : Subalgebra K A} {x y : A} (h : x - y ∈ D) (k : y ∈ D) :
    x ∈ D := by
  simpa only [sub_add_cancel] using D.add_mem h k

lemma member_of_scale {D : Subalgebra K A} {x : A} {a : K} (ha : a ≠ 0)
    (h : algebraMap K A a * x ∈ D) : x ∈ D := by
  rw [← Algebra.smul_def] at h
  simpa only [inv_smul_smul₀ ha] using D.smul_mem h a⁻¹

lemma scalar_unit {a : K} (ha : a ≠ 0) : IsUnit (algebraMap K A a) :=
  (isUnit_iff_ne_zero.mpr ha).map (algebraMap K A)

lemma quad_kill (x y z d p q : A) (h : x + y + z = d + p + q)
    (j : x * y + y * z + z * x = d * p + p * q + q * d) (k : x * y * z = d * p * q) :
    (x - d) * (x - p) * (x - q) = 0 := by
  linear_combination x ^ 2 * h - x * j + k

set_option maxHeartbeats 600000 in
lemma quad_cross (x y z d p q : A) (h : x + y + z = d + p + q)
    (j : x * y + y * z + z * x = d * p + p * q + q * d) (k : x * y * z = d * p * q) :
    (x - p) * (x - q) * ((y - p) * (y - q)) = 0 := by
  have he := quad_kill x y z d p q h j k
  have hu : (x - p) * (x - q) * (y + z - (p + q)) = 0 := by
    linear_combination (x - p) * (x - q) * h - he
  have hv : (x - p) * (x - q) * (y * z - p * q) = 0 := by
    linear_combination (x - p) * (x - q) * j - x * hu - (p + q) * he
  linear_combination y * hu - hv

namespace Stage

variable (S : Stage.{u,v,w} K A)

lemma sector_turn {x : A} {n : ℕ} (i : Position)
    (h : x ∈ S.sector 0 n) : S.rot i x ∈ S.sector 0 n :=
  ⟨S.neutral_rot i h.1, S.rotWords i h.2⟩

lemma sector_times {x y : A} {m n : ℕ} (h : x ∈ S.sector 0 m)
    (k : y ∈ S.sector 0 n) : x * y ∈ S.sector 0 (m + n) :=
  ⟨S.neutral_mul h.1 k.1, degreeTimes h.2 k.2⟩

lemma sector_scalar (a : K) (n : ℕ) : algebraMap K A a ∈ S.sector 0 n :=
  ⟨S.wt_scalar a, S.scalarWord a n⟩

lemma sector_scale {p : Weight} {x : A} {n : ℕ}
    (a : K) (h : x ∈ S.sector p n) : algebraMap K A a * x ∈ S.sector p n := by
  rw [← Algebra.smul_def]
  exact (S.sector p n).smul_mem a h

lemma sector_unscale {p : Weight} {x : A} {n : ℕ}
    {a : K} (ha : a ≠ 0) (h : algebraMap K A a * x ∈ S.sector p n) :
    x ∈ S.sector p n := by
  rw [← Algebra.smul_def] at h
  simpa only [inv_smul_smul₀ ha] using (S.sector p n).smul_mem a⁻¹ h

lemma tr_scale (a : K) (x : A) :
    S.tr (algebraMap K A a * x) = algebraMap K A a * S.tr x := by
  unfold tr
  rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, ← mul_add, ← mul_add]

lemma tr_rot (i : Position) (x : A) : S.tr (S.rot i x) = S.tr x := by
  rcases position_cases i with rfl | rfl | rfl
  · rw [rot_zero]
  · change S.tr (S.c x) = _
    unfold tr
    rw [cc, dc]
    ac_rfl
  · change S.tr (S.d x) = _
    unfold tr
    rw [cd, dd]
    ac_rfl

lemma tri_rot (i : Position) (x : A) : S.tri (S.rot i x) = S.tri x := by
  rcases position_cases i with rfl | rfl | rfl
  · rw [rot_zero]
  · change S.tri (S.c x) = _
    unfold tri
    rw [cc, dc]
    ac_rfl
  · change S.tri (S.d x) = _
    unfold tri
    rw [cd, dd]
    ac_rfl

lemma rot_comm (i j : Position) (x : A) : S.rot i (S.rot j x) = S.rot j (S.rot i x) := by
  rw [rot_rot, rot_rot, add_comm i]

end Stage

namespace Trial

variable {S : Stage.{u,v,w} K A} (F : Trial S)

abbrev scalar (x : A) : Prop := x = algebraMap K A (F.res x)

lemma scale_const {x : A} {a : K} (ha : a ≠ 0) (hx : F.scalar (algebraMap K A a * x)) :
    F.scalar x := by
  apply (scalar_unit (A := A) ha).mul_left_cancel
  unfold scalar at hx
  rwa [map_mul F.res, res_map, map_mul] at hx

lemma scalar_of_eq {x : A} {a : K} (h : x = algebraMap K A a) : F.scalar x := by
  unfold scalar
  rw [h, res_map]

lemma scalar_mem {x : A} (h : F.scalar x) (D : Subalgebra K A) : x ∈ D := by
  rw [h]
  exact D.algebraMap_mem _

structure Roots (F : Trial S) (x : A) : Prop where
  sum : F.scalar (S.tr x)
  pair : F.scalar (S.tr (x * S.c x))
  prod : F.scalar (S.tri x)

def flat (x : A) : Prop := F.res (S.c x) = F.res x ∧ F.res (S.d x) = F.res x

def unique (x : A) : Prop := F.res x ≠ F.res (S.c x) ∧ F.res x ≠ F.res (S.d x)

lemma rotate_unique {x : A} (h : ¬F.flat x) : ∃ i, F.unique (S.rot i x) := by
  by_cases hc : F.res (S.c x) = F.res x
  · have hd : F.res (S.d x) ≠ F.res x := fun e => h ⟨hc, e⟩
    refine ⟨2, ?_⟩
    change F.unique (S.d x)
    rw [unique, S.cd, S.dd, hc]
    exact ⟨hd, hd⟩
  by_cases hd : F.res (S.d x) = F.res x
  · refine ⟨1, ?_⟩
    change F.unique (S.c x)
    rw [unique, S.cc, S.dc, hd]
    exact ⟨hc, hc⟩
  exact ⟨0, by rw [Stage.rot_zero]; exact ⟨Ne.symm hc, Ne.symm hd⟩⟩

lemma roots_turn {x : A} (h : F.Roots x) (i : Position) : F.Roots (S.rot i x) := by
  constructor
  · rw [S.tr_rot]; exact h.sum
  · rw [S.rot_comm 1 i, ← map_mul, S.tr_rot]; exact h.pair
  · rw [S.tri_rot]; exact h.prod

lemma roots_small {x : A} (h : x ∈ S.U) : F.Roots x :=
  ⟨F.trace_eq h (by decide), F.trace_eq (S.sector_times h (S.sector_turn 1 h)) (by decide),
    F.triangle_eq h⟩

lemma roots_square {i : Position} {x : A} (h : x ∈ S.line i) : F.Roots (x * x) := by
  have hs := S.pair_sector h h
  refine ⟨F.trace_eq hs (by decide), F.trace_eq (S.sector_times hs
    (S.sector_turn 1 hs)) (by decide), ?_⟩
  have he : S.tri (x * x) = S.tri x * S.tri x := by
    unfold Stage.tri
    rw [map_mul, map_mul]
    ring
  exact F.scalar_of_eq (a := F.res (S.tri x) * F.res (S.tri x))
    (he.trans ((congrArg₂ (· * ·) (F.triangle_eq h) (F.triangle_eq h)).trans
      (map_mul (algebraMap K A) _ _).symm))

lemma roots_equations {x : A} (h : F.Roots x) :
    let d := algebraMap K A (F.res x)
    let p := algebraMap K A (F.res (S.c x))
    let q := algebraMap K A (F.res (S.d x))
    x + S.c x + S.d x = d + p + q ∧
    x * S.c x + S.c x * S.d x + S.d x * x = d * p + p * q + q * d ∧
    x * S.c x * S.d x = d * p * q := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [scalar, Stage.tr, map_add] using h.sum
  · simpa only [scalar, Stage.tr_pair, map_add, map_mul] using h.pair
  · simpa only [scalar, Stage.tri, map_mul] using h.prod

lemma nil_center {x : A} (hr : F.Roots x) (he : F.flat x) :
    IsNilpotent (x - algebraMap K A (F.res x)) := by
  obtain ⟨h, j, k⟩ := F.roots_equations hr
  have hv := quad_kill _ _ _ _ _ _ h j k
  rw [he.1, he.2] at hv
  exact ⟨3, by rw [pow_succ, sq]; exact hv⟩

lemma nil_vanish {x : A} (hr : F.Roots x) (h : ∀ i, F.res (S.rot i x) = 0) :
    IsNilpotent x := by
  have hz := h 0
  rw [Stage.rot_zero] at hz
  have ht := F.nil_center hr ⟨(h 1).trans hz.symm, (h 2).trans hz.symm⟩
  rwa [hz, map_zero, sub_zero] at ht

def quad (x : A) :=
  (x - algebraMap K A (F.res (S.c x))) * (x - algebraMap K A (F.res (S.d x)))

lemma quad_ortho {x : A} (h : F.Roots x) : F.quad x * S.c (F.quad x) = 0 := by
  obtain ⟨h, j, k⟩ := F.roots_equations h
  unfold quad
  rw [map_mul, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
  exact quad_cross _ _ _ _ _ _ h j k

lemma quad_ne {x : A} (h : F.unique x) : F.res (F.quad x) ≠ 0 := by
  unfold quad
  rw [map_mul, map_sub, map_sub, res_map, res_map]
  exact mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2)

structure Cut (F : Trial S) (n : ℕ) where
  e : A
  deg : e ∈ S.sector 0 n
  point : F.res e = 1
  cross : e * S.c e = 0
  total : S.tr e = 1

lemma make_cut {n : ℕ} {a : A} (h : a ∈ S.sector 0 n) (hn : n ≤ 8)
    (hv : F.res a ≠ 0) (he : a * S.c a = 0) : Nonempty (F.Cut n) := by
  let e := algebraMap K A (F.res a)⁻¹ * a
  have hd : e ∈ S.sector 0 n := S.sector_scale _ h
  have hp : F.res e = 1 := by
    dsimp only [e]
    rw [map_mul, res_map, inv_mul_cancel₀ hv]
  have hc : e * S.c e = 0 := by
    dsimp only [e]
    rw [map_mul, AlgHom.commutes, mul_mul_mul_comm, he, mul_zero]
  have hj : e * S.d e = 0 := by
    have hm := congrArg S.d hc
    rwa [map_mul, S.dc, map_zero, mul_comm] at hm
  have h0 : F.res (S.c e) = 0 := by
    have hm := congrArg F.res hc
    rwa [map_mul, hp, one_mul, map_zero] at hm
  have h1 : F.res (S.d e) = 0 := by
    have hm := congrArg F.res hj
    rwa [map_mul, hp, one_mul, map_zero] at hm
  refine ⟨⟨e, hd, hp, hc, ?_⟩⟩
  rw [F.trace_eq hd hn]
  simp only [Stage.tr, map_add, hp, h0, h1, add_zero, map_one]

lemma small_cut {n : ℕ} {x : A} (h : x ∈ S.sector 0 n) (hn : n ≤ 2)
    (hv : F.unique x) : Nonempty (F.Cut (n + n)) := by
  have hu := S.sector_grow hn h
  have hq : F.quad x ∈ S.sector 0 (n + n) :=
    S.sector_times ((S.sector 0 n).sub_mem h (S.sector_scalar (F.res (S.c x)) n))
      ((S.sector 0 n).sub_mem h (S.sector_scalar (F.res (S.d x)) n))
  exact F.make_cut hq (by omega) (F.quad_ne hv) (F.quad_ortho (F.roots_small hu))

lemma if_scalars [CharZero K] (h : ∀ x ∈ stationary S.act ⊤, F.scalar x) : False := by
  apply F.forbid
  intro b hb
  have he : F.form (S.tr b) = 0 := by
    rw [h _ (S.tr_fixed hb), F.scalar_form]
  simp only [Stage.tr, map_add, F.c_form, F.d_form] at he
  refine (mul_eq_zero.mp (show (3 : K) * F.form b = 0 from ?_)).resolve_left (by norm_num)
  linear_combination he

namespace Cut

variable {F} {n : ℕ} (E : F.Cut n)

def here : Subalgebra K A where
  carrier := {x | E.e * x = E.e * algebraMap K A (F.res x)}
  algebraMap_mem' a := by
    change E.e * algebraMap K A a = E.e * algebraMap K A (F.res (algebraMap K A a))
    rw [res_map]
  add_mem' := by
    intro x y hx hy
    change E.e * x = E.e * algebraMap K A (F.res x) at hx
    change E.e * y = E.e * algebraMap K A (F.res y) at hy
    change E.e * (x + y) = E.e * algebraMap K A (F.res (x + y))
    rw [map_add, map_add, mul_add, mul_add, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change E.e * x = E.e * algebraMap K A (F.res x) at hx
    change E.e * y = E.e * algebraMap K A (F.res y) at hy
    change E.e * (x * y) = E.e * algebraMap K A (F.res (x * y))
    rw [map_mul F.res, map_mul, ← mul_assoc, hx, mul_right_comm, hy, mul_assoc, mul_comm
      (algebraMap K A (F.res y))]

lemma eq_here {x : A} (h : x ∈ E.here) : E.e * x = E.e * algebraMap K A (F.res x) := h

lemma of_zero {x : A} (h : E.e * x = 0) : x ∈ E.here := by
  have he := congrArg F.res h
  rw [map_mul, E.point, one_mul, map_zero] at he
  change E.e * x = E.e * algebraMap K A (F.res x)
  rw [h, he, map_zero, mul_zero]

lemma move_scalar {x : A} (h : x ∈ E.here) (y : A) :
    x * y - algebraMap K A (F.res x) * y ∈ E.here := by
  apply E.of_zero
  rw [mul_sub, ← mul_assoc, E.eq_here h, mul_assoc, sub_self]

lemma cross' : E.e * S.d E.e = 0 := by
  have he := congrArg S.d E.cross
  rwa [map_mul, S.dc, map_zero, mul_comm] at he

lemma idem : E.e * E.e = E.e := by
  have he := congrArg (fun a => E.e * a) E.total
  change E.e * (E.e + S.c E.e + S.d E.e) = E.e * 1 at he
  rwa [mul_add, mul_add, E.cross, E.cross', add_zero, add_zero, mul_one] at he

lemma capture {b : A} {m : ℕ} (h : b ∈ S.sector 0 m) (hn : n + m ≤ 8) :
    b ∈ E.here := by
  have he := F.trace_eq (S.sector_times E.deg h) hn
  have hc : E.e * S.tr (E.e * b) = E.e * b := by
    unfold Stage.tr
    rw [map_mul, map_mul, mul_add, mul_add, ← mul_assoc, E.idem, ← mul_assoc E.e (S.c E.e),
      E.cross, zero_mul, add_zero, ← mul_assoc E.e (S.d E.e), E.cross', zero_mul, add_zero]
  have hv := congrArg F.res hc
  rw [map_mul, map_mul, E.point, one_mul, one_mul] at hv
  change E.e * b = E.e * algebraMap K A (F.res b)
  rw [← hc, he, hv]

lemma impossible [CharZero K] (h : ∀ b, S.neutral b → b ∈ E.here) : False := by
  apply F.if_scalars
  intro x hx
  have he := E.eq_here (h x (S.neutral_iff.mpr fun p => hx (move p) (Subgroup.mem_top _)))
  have hc := congrArg S.c he
  have hd := congrArg S.d he
  rw [map_mul, map_mul, AlgHom.commutes, show S.c x = x from hx _ (Subgroup.mem_top _)] at hc
  rw [map_mul, map_mul, AlgHom.commutes, show S.d x = x from hx _ (Subgroup.mem_top _)] at hd
  have hh := congrArg₂ (· + ·) (congrArg₂ (· + ·) he hc) hd
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul] at hh
  change S.tr E.e * x = S.tr E.e * algebraMap K A (F.res x) at hh
  rw [E.total, one_mul, one_mul] at hh
  exact hh

end Cut

lemma flat_letter [CharZero K] {x : A} (h : x ∈ S.sector 0 1) : F.flat x := by
  by_contra hv
  obtain ⟨i, hi⟩ := F.rotate_unique hv
  obtain ⟨E⟩ := F.small_cut (S.sector_turn i h) (by decide) hi
  apply E.impossible
  intro b hb
  exact S.all_neutral F.gen E.here (fun _ h => E.capture h (by decide))
    (fun _ _ h _ k => E.capture (S.pair_sector h k) (by decide))
    (fun _ h _ k _ l => E.capture (S.trip_sector h k l) (by decide)) hb

namespace Cut

variable {F} (E : F.Cut 4)

lemma weighted {w t : A} (hw : w ∈ S.U) (hv : F.res (S.c w) ≠ F.res (S.d w))
    (ht : t ∈ S.sector 0 6) (h : t ∈ E.here) : S.c t ∈ E.here ∧ S.d t ∈ E.here := by
  have hs : S.c t + S.d t ∈ E.here := by
    have hh := F.scalar_mem (F.trace_eq ht (by decide)) E.here
    rw [Stage.tr, add_assoc, add_comm t] at hh
    simpa only [add_sub_cancel_right] using E.here.sub_mem hh h
  have hm : S.c w * S.c t + S.d w * S.d t ∈ E.here := by
    have hh := F.scalar_mem (F.trace_eq (S.sector_times hw ht) (by decide)) E.here
    rw [Stage.tr, map_mul, map_mul, add_assoc, add_comm (w * t)] at hh
    simpa only [add_sub_cancel_right] using E.here.sub_mem hh
      (E.here.mul_mem (E.capture hw (by decide)) h)
  have ha := E.move_scalar (E.capture (S.sector_turn 1 hw) (by decide)) (S.c t)
  have hb := E.move_scalar (E.capture (S.sector_turn 2 hw) (by decide)) (S.d t)
  have hu : S.c t ∈ E.here := by
    apply member_of_scale (sub_ne_zero.mpr hv)
    have he : algebraMap K A (F.res (S.c w) - F.res (S.d w)) * S.c t =
        S.c w * S.c t + S.d w * S.d t -
        ((S.c w * S.c t - algebraMap K A (F.res (S.c w)) * S.c t) +
          (S.d w * S.d t - algebraMap K A (F.res (S.d w)) * S.d t)) -
        algebraMap K A (F.res (S.d w)) * (S.c t + S.d t) := by
      rw [map_sub]; ring
    rw [he]
    exact E.here.sub_mem (E.here.sub_mem hm (E.here.add_mem ha hb))
      (E.here.mul_mem (E.here.algebraMap_mem _) hs)
  exact ⟨hu, by simpa only [add_sub_cancel_left] using E.here.sub_mem hs hu⟩

lemma fill {w t : A} (hw : w ∈ S.U) (hv : F.res (S.c w) ≠ F.res (S.d w))
    (ht : t ∈ S.sector 0 6) {i : Position} (h : S.rot i t ∈ E.here) : t ∈ E.here := by
  rcases position_cases i with rfl | rfl | rfl
  · rwa [S.rot_zero] at h
  · have he : S.d (S.c t) ∈ E.here := (E.weighted hw hv (S.sector_turn 1 ht) h).2
    rwa [S.dc] at he
  · have he : S.c (S.d t) ∈ E.here := (E.weighted hw hv (S.sector_turn 2 ht) h).1
    rwa [S.cd] at he

lemma line_vanish {i : Position} {x y : A} (hx : x ∈ S.line i) (hy : y ∈ S.line i)
    (hp : F.res x ≠ 0) (hz : F.res y = 0) : E.e * y = 0 := by
  have hh := E.eq_here (E.capture (S.pair_sector hy hx) (by decide))
  rw [map_mul F.res, hz, zero_mul, map_zero, mul_zero] at hh
  have hu := E.eq_here (E.capture (S.pair_sector hx hx) (by decide))
  have hn : F.res (x * x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hp hp
  apply (scalar_unit (A := A) hn).mul_right_cancel
  rw [mul_right_comm, ← hu, zero_mul, show E.e * (x * x) * y = E.e * (y * x) * x by ring,
    hh, zero_mul]

lemma adjust {i : Position} {x y : A} (hx : x ∈ S.line 0) (hy : y ∈ S.line 0)
    (hp : F.res (S.rot i x) ≠ 0) :
    ∃ a : K, E.e * S.rot i (y - algebraMap K A a * x) = 0 := by
  let a := F.res (S.rot i y) / F.res (S.rot i x)
  have hz : y - algebraMap K A a * x ∈ S.line 0 :=
    (S.line 0).sub_mem hy (S.sector_scale _ hx)
  refine ⟨a, E.line_vanish (S.line_from i hx) (S.line_from i hz) hp ?_⟩
  rw [map_sub, map_mul, AlgHom.commutes, map_sub, map_mul, res_map]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm

lemma any_rotation {w t : A} (hw : w ∈ S.U) (hv : F.res (S.c w) ≠ F.res (S.d w))
    (ht : t ∈ S.sector 0 6) (i : Position) (h : E.e * S.rot i t = 0) (j : Position) :
    S.rot j t ∈ E.here := by
  have hu := E.fill hw hv ht (E.of_zero h)
  rcases position_cases j with rfl | rfl | rfl
  · rwa [S.rot_zero]
  · exact (E.weighted hw hv ht hu).1
  · exact (E.weighted hw hv ht hu).2

lemma blanks {w a b d : A} {i : Position}
    (hw : w ∈ S.U) (hv : F.res (S.c w) ≠ F.res (S.d w))
    (ha : a ∈ S.line 0) (hb : b ∈ S.line 0) (hd : d ∈ S.line 0)
    (h : E.e * S.rot i a = 0) :
    a * S.c b * S.d d ∈ E.here ∧ d * S.c a * S.d b ∈ E.here ∧
      b * S.c d * S.d a ∈ E.here := by
  have hh := S.trip_sector ha (S.line_from 1 hb) (S.line_from 2 hd)
  have ht : E.e * S.rot i (a * S.c b * S.d d) = 0 := by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
  have he := E.any_rotation hw hv hh i ht
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Stage.rot_zero] using he 0
  · have hm : S.c (a * S.c b * S.d d) = d * S.c a * S.d b := by
      rw [map_mul, map_mul, S.cc, S.cd]; ring
    rw [← hm]
    exact he 1
  · have hm : S.d (a * S.c b * S.d d) = b * S.c d * S.d a := by
      rw [map_mul, map_mul, S.dc, S.dd]; ring
    rw [← hm]
    exact he 2

set_option maxHeartbeats 600000 in
lemma triples {w x : A} {i : Position}
    (hw : w ∈ S.U) (hv : F.res (S.c w) ≠ F.res (S.d w))
    (hx : x ∈ S.line 0) (hp : F.res (S.rot i x) ≠ 0)
    {a b d : A} (ha : a ∈ S.line 0) (hb : b ∈ S.line 0) (hd : d ∈ S.line 0) :
    a * S.c b * S.d d ∈ E.here := by
  obtain ⟨k, hk⟩ := E.adjust hx ha hp
  obtain ⟨l, hl⟩ := E.adjust hx hb hp
  obtain ⟨m, hm⟩ := E.adjust hx hd hp
  have he := (E.blanks hw hv ((S.line 0).sub_mem ha (S.sector_scale k hx)) hb hd hk).1
  have hf := (E.blanks hw hv ((S.line 0).sub_mem hb (S.sector_scale l hx)) hd hx hl).2.1
  have hg := (E.blanks hw hv ((S.line 0).sub_mem hd (S.sector_scale m hx)) hx hx hm).2.2
  rw [sub_mul, sub_mul] at he
  rw [map_sub, map_mul, AlgHom.commutes, mul_sub, sub_mul] at hf
  rw [map_sub, map_mul, AlgHom.commutes, mul_sub] at hg
  apply member_of_sub he
  rw [mul_assoc (algebraMap K A k), mul_assoc (algebraMap K A k)]
  apply E.here.mul_mem (E.here.algebraMap_mem _)
  apply member_of_sub hf
  rw [mul_left_comm x, mul_assoc (algebraMap K A l)]
  apply E.here.mul_mem (E.here.algebraMap_mem _)
  apply member_of_sub hg
  rw [mul_left_comm (x * S.c x)]
  exact E.here.mul_mem (E.here.algebraMap_mem _) (F.scalar_mem (F.triangle_eq hx) _)

lemma varying [CharZero K] (E : F.Cut 4) {w x : A} {i : Position}
    (hw : w ∈ S.U) (hv : F.res (S.c w) ≠ F.res (S.d w))
    (hx : x ∈ S.line 0) (hp : F.res (S.rot i x) ≠ 0) : False := by
  apply E.impossible
  intro b hb
  refine S.all_neutral F.gen E.here (fun _ h => E.capture h (by decide))
    (fun _ _ h _ k => E.capture (S.pair_sector h k) (by decide)) ?_ hb
  intro a ha y hy z hz
  obtain ⟨d, hd, rfl⟩ := S.line_to hy
  obtain ⟨f, hf, rfl⟩ := S.line_to hz
  exact E.triples hw hv hx hp ha hd hf

end Cut

lemma flat_rot {x : A} (h : F.flat x) (i : Position) : F.res (S.rot i x) = F.res x := by
  rcases position_cases i with rfl | rfl | rfl
  · rw [S.rot_zero]
  · exact h.1
  · exact h.2

lemma silent_nil (hh : ∀ i, ∀ x ∈ S.line i, F.res x = 0)
    (p : Weight) (hp : p ≠ 0) (x : A) (hx : x ∈ S.sector p 1) : IsNilpotent x := by
  have hk (i : Position) (y : A) (hy : y ∈ S.line i) : IsNilpotent y := by
    apply nil_pow (n := 2)
    rw [sq]
    apply F.nil_vanish (F.roots_square hy)
    intro j
    rw [map_mul, map_mul, hh _ _ (S.line_rot j hy), zero_mul]
  rcases all_directions p with he | ⟨i, hi⟩
  · obtain ⟨i, rfl⟩ := (even_cases p he).resolve_left hp
    exact hk i x (S.sector_grow (by decide : 1 ≤ 2) hx)
  · apply nil_pow (n := 2)
    rw [sq]
    exact hk i _ (S.prod_line hx hx hi)

lemma no_silence [CharZero K] (F : Trial S) : ∃ i, ∃ x ∈ S.line i, F.res x ≠ 0 := by
  by_contra! hh
  have hn := F.silent_nil hh
  have he (i : Position) (x : A) (hx : x ∈ S.T) : F.res (S.rot i x) = F.res x := by
    rw [← S.parts x, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    have ht : S.part p x ∈ S.sector p 1 := ⟨S.wt_part p x, S.part_words _ (S.letter hx)⟩
    by_cases hp : p = 0
    · subst p; exact F.flat_rot (F.flat_letter ht) i
    · have hz := hn _ hp _ ht
      rw [F.res_nil (hz.map (S.rot i)), F.res_nil hz]
  have hs (i : Position) (b : A) (hb : b ∈ S.U) : F.res (S.rot i b) = F.res b := by
    let D := AlgHom.equalizer (F.res.comp (S.rot i)) F.res
    have hl : S.words 2 ≤ D.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, _, h, rfl⟩
      exact D.list_prod_mem (L := l) (fun x hx => he i x (h x hx))
    exact hl hb.2
  exact F.no_origin ⟨fun b hb => F.nil_center (F.roots_small hb) ⟨hs 1 b hb, hs 2 b hb⟩, hn⟩

lemma flat_U [CharZero K] {b : A} (hb : b ∈ S.U) : F.flat b := by
  by_contra h
  obtain ⟨i, hi⟩ := F.rotate_unique h
  have hm := S.sector_turn i hb
  obtain ⟨E⟩ := F.small_cut hm (by decide) hi
  obtain ⟨j, x, hx, hn⟩ := F.no_silence
  obtain ⟨y, hy, rfl⟩ := S.line_to hx
  have he : F.res (S.c (S.d (S.rot i b))) ≠ F.res (S.d (S.d (S.rot i b))) := by
    rw [S.cd, S.dd]; exact hi.1
  exact E.varying (S.sector_turn 2 hm) he hy hn

lemma nil_U [CharZero K] {x : A} (h : x ∈ S.U) : IsNilpotent (x - algebraMap K A (F.res x)) :=
  F.nil_center (F.roots_small h) (F.flat_U h)

def dark : Prop := ∀ i, ∀ x ∈ S.sector (side i) 1, F.res x = 0

lemma active_outside [CharZero K] (i : Position) {p : Weight} (hp : p + p = 0)
    {j : Position} {x : A} (hx : x ∈ S.line j) (hn : F.res x ≠ 0)
    (hj : side j ≠ p) :
    ∃ q y, S.paired i q y ∧ F.res y ≠ 0 ∧ q ≠ 0 ∧ q ≠ p := by
  obtain ⟨m, hm, he, hv⟩ := pick_word
    (S.generate_even F.gen i hx.1 (side_double j)) F.res.toLinearMap hn
  by_contra hf
  have hs (t : Bag A) : uses (S.paired i) t → F.res (value t) ≠ 0 →
      mass t = 0 ∨ mass t = p := by
    induction t using Multiset.induction_on with
    | empty => intro _ _; exact Or.inl mass_zero
    | cons a t ih =>
      intro ht h
      obtain ⟨ha, hb⟩ := uses_cons.mp ht
      rw [value_cons, map_mul] at h
      have hu := left_ne_zero_of_mul h
      have hw := right_ne_zero_of_mul h
      have hd : a.1 = 0 ∨ a.1 = p := by
        by_cases h0 : a.1 = 0
        · exact Or.inl h0
        exact Or.inr (Classical.byContradiction fun hh => hf ⟨_, _, ha, hu, h0, hh⟩)
      rw [mass_cons]
      rcases hd with ha | ha <;> rcases ih hb hw with hb | hb <;>
        simp [ha, hb, hp]
  rcases hs m hm hv with h | h
  · exact side_ne _ (he.symm.trans h)
  · exact hj (he.symm.trans h)

lemma active_pair [CharZero K] (h : F.dark) (i : Position) {p : Weight} (hp : p + p = 0)
    {j : Position} {x : A} (hx : x ∈ S.line j) (hn : F.res x ≠ 0)
    (hj : side j ≠ p) :
    ∃ (a b : Weight) (u v : A), a + a = side i ∧ b + b = side i ∧
      a + b ≠ 0 ∧ a + b ≠ p ∧ u ∈ S.sector a 1 ∧ v ∈ S.sector b 1 ∧
      F.res u ≠ 0 ∧ F.res v ≠ 0 := by
  obtain ⟨q, y, hy, hv, hq, hr⟩ := F.active_outside i hp hx hn hj
  rcases hy with ⟨ht, he, hh⟩ | ⟨a, b, u, v, ha, hb, rfl, hu, hw, h1, h2, rfl⟩
  · obtain ⟨l, rfl⟩ := (even_cases q hh).resolve_left hq
    exact (hv (h l y ⟨ht, he⟩)).elim
  · rw [map_mul] at hv
    exact ⟨a, b, u, v, ha, hb, hq, hr, ⟨hu, h1⟩, ⟨hw, h2⟩,
      left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩

lemma active_linear [CharZero K] (h : ¬F.dark) :
    ∃ x ∈ S.sector (side 0) 1, ∀ i, F.res (S.rot i x) ≠ 0 := by
  unfold dark at h
  push Not at h
  obtain ⟨i, x, hx, hp⟩ := h
  have hu : x * x ∈ S.U := by
    have he := S.sector_mul hx hx
    rw [side_double] at he
    exact he
  refine ⟨S.rot (-i) x, ?_, ?_⟩
  · have he := S.sector_rot (-i) hx
    rwa [side_rotate, neg_add_cancel] at he
  intro j h0
  rw [S.rot_rot] at h0
  have hh := F.flat_rot (F.flat_U hu) (j + -i)
  rw [map_mul, map_mul, map_mul, h0, zero_mul] at hh
  exact mul_ne_zero hp hp hh.symm

lemma blend [CharZero K] {x y : A} (hx : x ∈ S.line 0) (hy : y ∈ S.line 0) :
    ∃ z ∈ S.line 0, ∀ i, (F.res (S.rot i x) ≠ 0 ∨ F.res (S.rot i y) ≠ 0) →
      F.res (S.rot i z) ≠ 0 := by
  let bad := fun i => -F.res (S.rot i x) / F.res (S.rot i y)
  obtain ⟨a, ha⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨x + algebraMap K A a * y, (S.line 0).add_mem hx (S.sector_scale a hy), ?_⟩
  intro i hi hn
  rw [map_add, map_mul, AlgHom.commutes, map_add, map_mul, res_map] at hn
  by_cases he : F.res (S.rot i y) = 0
  · rw [he, mul_zero, add_zero] at hn
    exact hi.elim (fun h => h hn) (fun h => h he)
  apply ha
  refine ⟨i, (div_eq_iff he).mpr ?_⟩
  linear_combination -hn

lemma all_active [CharZero K] (F : Trial S) : ∃ x ∈ S.line 0, ∀ i, F.res (S.rot i x) ≠ 0 := by
  by_cases h : F.dark
  · obtain ⟨j, x, hx, hn⟩ := F.no_silence
    have hv (i : Position) : ∃ y ∈ S.line 0, F.res (S.rot i y) ≠ 0 := by
      obtain ⟨a, _, u, _, ha, _, _, _, hu, _, hp, _⟩ :=
        F.active_pair h i (zero_add 0) hx hn (side_ne j)
      obtain ⟨y, hy, he⟩ := S.line_to (S.prod_line hu hu ha)
      exact ⟨y, hy, by rw [he, map_mul]; exact mul_ne_zero hp hp⟩
    obtain ⟨a, ha, h0⟩ := hv 0
    obtain ⟨b, hb, h1⟩ := hv 1
    obtain ⟨d, hd, h2⟩ := hv 2
    obtain ⟨u, hu, h3⟩ := F.blend ha hb
    obtain ⟨v, hvt, h4⟩ := F.blend hu hd
    refine ⟨v, hvt, ?_⟩
    intro i
    rcases position_cases i with rfl | rfl | rfl
    · exact h4 _ (Or.inl (h3 _ (Or.inl h0)))
    · exact h4 _ (Or.inl (h3 _ (Or.inr h1)))
    · exact h4 _ (Or.inr h2)
  · obtain ⟨y, hy, hp⟩ := F.active_linear h
    exact ⟨y, S.sector_grow (by decide : 1 ≤ 2) hy, hp⟩

end Trial

end RelativeBound.Triad

namespace RelativeBound.Triad.Trial

open Fin.CommRing

universe u v w

variable {K : Type u} [Field K] {A : Type w} [CommRing A] [Algebra K A]
variable {S : Stage.{u,v,w} K A} {F : Trial S}

structure Frame (F : Trial S) where
  x : A
  hx : x ∈ S.line 0
  nz : ∀ i, F.res (S.rot i x) ≠ 0

namespace Frame

variable (X : F.Frame)

abbrev entry (i : Position) := S.rot i X.x

abbrev square (i : Position) := X.entry i * X.entry i

lemma zero_entry : X.entry 0 = X.x := S.rot_zero _

lemma entry_mem (i : Position) : X.entry i ∈ S.line i := S.line_from i X.hx

lemma square_mem (i : Position) : X.square i ∈ S.sector 0 4 :=
  S.pair_sector (X.entry_mem i) (X.entry_mem i)

lemma turn_entry (i j : Position) : S.rot i (X.entry j) = X.entry (i + j) :=
  S.rot_rot _ _ _

lemma turn_square (i j : Position) : S.rot i (X.square j) = X.square (i + j) := by
  unfold square
  rw [map_mul, turn_entry]

lemma zero_nz : F.res X.x ≠ 0 := by simpa only [Stage.rot_zero] using X.nz 0

lemma square_nz (i : Position) : F.res (X.square i) ≠ 0 := by
  unfold square
  rw [map_mul]
  exact mul_ne_zero (X.nz i) (X.nz i)

lemma prod_nz : F.res (S.tri X.x) ≠ 0 := by
  unfold Stage.tri
  rw [map_mul, map_mul]
  exact mul_ne_zero (mul_ne_zero X.zero_nz (X.nz 1)) (X.nz 2)

lemma prod : S.tri X.x = algebraMap K A (F.res (S.tri X.x)) := F.triangle_eq X.hx

lemma prod_at (i : Position) :
    X.entry i * X.entry (1 + i) * X.entry (2 + i) = algebraMap K A (F.res (S.tri X.x)) := by
  rw [← X.turn_entry 1, ← X.turn_entry 2]
  exact (S.tri_rot i X.x).trans X.prod

lemma base_unit : IsUnit X.x := by
  have hu : IsUnit (S.tri X.x) := by rw [X.prod]; exact scalar_unit X.prod_nz
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)

lemma unit (i : Position) : IsUnit (X.entry i) := X.base_unit.map (S.rot i)

lemma square_unit (i : Position) : IsUnit (X.square i) := (X.unit i).mul (X.unit i)

lemma remove_square {D : Subalgebra K A} (h : ∀ i, X.square i ∈ D)
    {i : Position} {b : A} (hb : X.square i * b ∈ D) : b ∈ D := by
  apply member_of_scale (mul_ne_zero X.prod_nz X.prod_nz)
  rw [map_mul, ← X.prod_at i, show
    X.entry i * X.entry (1 + i) * X.entry (2 + i) *
      (X.entry i * X.entry (1 + i) * X.entry (2 + i)) * b =
      X.square i * b * X.square (1 + i) * X.square (2 + i) by unfold square; ring]
  exact D.mul_mem (D.mul_mem hb (h _)) (h _)

lemma cover [CharZero K] (D : Subalgebra K A) (hu : ∀ b ∈ S.U, b ∈ D)
    (hp : ∀ i, ∀ y ∈ S.line i, X.entry i * y ∈ D)
    {b : A} (hb : S.neutral b) : b ∈ D := by
  refine S.all_neutral F.gen D hu ?_ ?_ hb
  · intro i a ha d hd
    apply X.remove_square (fun j => hp _ _ (X.entry_mem j)) (i := i)
    unfold square
    rw [mul_mul_mul_comm]
    exact D.mul_mem (hp i _ ha) (hp i _ hd)
  · intro a ha d hd t ht
    apply member_of_scale X.prod_nz
    rw [← X.prod, show S.tri X.x * (a * d * t) =
      X.entry 0 * a * (X.entry 1 * d) * (X.entry 2 * t) by
        rw [X.zero_entry]; unfold Stage.tri entry Stage.c Stage.d; ring]
    exact D.mul_mem (D.mul_mem (hp 0 _ ha) (hp 1 _ hd)) (hp 2 _ ht)

lemma forbid_cut [CharZero K] (X : F.Frame) (E : F.Cut 4) : False := by
  apply E.impossible
  intro b hb
  exact X.cover E.here (fun _ ht => E.capture ht (by decide))
    (fun i _ ht => E.capture (S.pair_sector (X.entry_mem i) ht) (by decide)) hb

lemma trace_ratio {r : A} (h : S.tri X.x * r ∈ S.sector 0 6) : F.scalar (S.tr r) := by
  have he := F.trace_eq h (by decide)
  rw [X.prod, S.tr_scale] at he
  exact F.scale_const X.prod_nz he

lemma ratio_roots {r : A} (h : X.x * r ∈ S.line 0) : F.Roots r := by
  constructor
  · apply X.trace_ratio
    rw [show S.tri X.x * r = X.x * r * S.c X.x * S.d X.x by unfold Stage.tri; ring]
    exact S.trip_sector h (X.entry_mem 1) (X.entry_mem 2)
  · apply X.trace_ratio
    rw [show S.tri X.x * (r * S.c r) = X.x * r * S.c (X.x * r) * S.d X.x by
      rw [map_mul]; unfold Stage.tri; ring]
    exact S.trip_sector h (S.line_from 1 h) (X.entry_mem 2)
  · apply F.scale_const X.prod_nz
    rw [← X.prod, show S.tri X.x * S.tri r = S.tri (X.x * r) by
      unfold Stage.tri; rw [map_mul, map_mul]; ring]
    exact F.triangle_eq h

lemma ratio_flat [CharZero K] {r : A} (h : X.x * r ∈ S.line 0) : F.flat r := by
  by_contra hn
  obtain ⟨i, hi⟩ := F.rotate_unique hn
  have ht : X.entry i * S.rot i r ∈ S.line i := by
    simpa only [map_mul] using S.line_from i h
  have hs (k : K) : X.entry i * (S.rot i r - algebraMap K A k) ∈ S.line i := by
    rw [mul_sub, mul_comm _ (algebraMap K A k)]
    exact (S.line i).sub_mem ht (S.sector_scale k (X.entry_mem i))
  have hm : X.square i * F.quad (S.rot i r) ∈ S.sector 0 4 := by
    unfold square quad
    rw [mul_mul_mul_comm]
    exact S.pair_sector (hs _) (hs _)
  have hp : F.res (X.square i * F.quad (S.rot i r)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (X.square_nz i) (F.quad_ne hi)
  have he := F.quad_ortho (F.roots_turn (X.ratio_roots h) i)
  have hz : X.square i * F.quad (S.rot i r) *
      S.c (X.square i * F.quad (S.rot i r)) = 0 := by
    rw [map_mul, mul_mul_mul_comm, he, mul_zero]
  obtain ⟨E⟩ := F.make_cut hm (by decide) hp hz
  exact X.forbid_cut E

lemma ratio [CharZero K] {y : A} (h : y ∈ S.line 0) :
    ∃ r, y = X.x * r ∧ F.Roots r ∧ F.flat r := by
  obtain ⟨r, hr⟩ := X.base_unit.dvd (a := y)
  rw [hr] at h
  exact ⟨r, hr, X.ratio_roots h, X.ratio_flat h⟩

lemma decompose [CharZero K] (X : F.Frame) {i : Position} {y : A} (h : y ∈ S.line i) :
    ∃ a : K, IsNilpotent (y - algebraMap K A a * X.entry i) := by
  obtain ⟨b, hb, rfl⟩ := S.line_to h
  obtain ⟨r, rfl, hr, he⟩ := X.ratio hb
  refine ⟨F.res r, ?_⟩
  rw [map_mul, mul_comm (algebraMap K A _)]
  change IsNilpotent (S.rot i X.x * S.rot i r - S.rot i X.x * algebraMap K A (F.res r))
  rw [← mul_sub]
  have hn := (F.nil_center hr he).map (S.rot i)
  rw [map_sub, AlgHom.commutes] at hn
  exact nil_right _ hn

lemma zero_nil [CharZero K] (X : F.Frame) {i : Position} {y : A} (h : y ∈ S.line i)
    (h0 : F.res y = 0) : IsNilpotent y := by
  obtain ⟨a, ha⟩ := X.decompose h
  have he := F.res_nil ha
  rw [map_sub, map_mul, res_map, h0, zero_sub, neg_eq_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_right (X.nz i)
  rwa [hz, map_zero, zero_mul, sub_zero] at ha

lemma promote [CharZero K] (X : F.Frame) {y : A} (h : y ∈ S.line 0)
    (hp : F.res y ≠ 0) : ∀ i, F.res (S.rot i y) ≠ 0 := by
  obtain ⟨r, rfl, _, he⟩ := X.ratio h
  rw [map_mul] at hp
  intro i
  rw [map_mul, map_mul, F.flat_rot he]
  exact mul_ne_zero (X.nz i) (right_ne_zero_of_mul hp)

end Frame

lemma adjoin_test {T : Set A} {L : Submodule K A}
    (h : ∀ l : List A, (∀ a ∈ l, a ∈ T) → l.prod ∈ L) :
    (Algebra.adjoin K T).toSubmodule ≤ L := by
  let M : Submonoid A := {
    carrier := {x | ∃ l : List A, (∀ a ∈ l, a ∈ T) ∧ l.prod = x}
    one_mem' := ⟨[], by simp, rfl⟩
    mul_mem' := by
      rintro _ _ ⟨l, hl, rfl⟩ ⟨t, ht, rfl⟩
      exact ⟨l ++ t, (fun a ha => (List.mem_append.mp ha).elim (hl a) (ht a)),
        by rw [List.prod_append]⟩ }
  have hs : Submonoid.closure T ≤ M := by
    apply Submonoid.closure_le.mpr
    intro a ha
    exact ⟨[a], by simpa using ha, by simp⟩
  rw [Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hs hx
  exact h l hl

lemma nil_recenter (F : Trial S) {x : A} {a : K}
    (h : IsNilpotent (x - algebraMap K A a)) :
    IsNilpotent (x - algebraMap K A (F.res x)) := by
  have he := F.res_nil h
  rw [map_sub, res_map, sub_eq_zero] at he
  rwa [he]

lemma member_center {D : Subalgebra K A} {x : A} {a : K}
    (h : x - algebraMap K A a ∈ D) : x ∈ D := member_of_sub h (D.algebraMap_mem _)

lemma shifted_mem {D : Subalgebra K A} {x y : A} {a : K}
    (h : x - algebraMap K A a * y ∈ D) (hy : y ∈ D) : x ∈ D :=
  member_of_sub h (D.mul_mem (D.algebraMap_mem _) hy)

namespace Frame

variable (X : F.Frame)

def steady : Prop := F.flat (X.x * X.x)

lemma square_res (h : X.steady) (i : Position) :
    F.res (X.square i) = F.res (X.x * X.x) := by
  unfold square entry
  simpa only [map_mul] using F.flat_rot h i

lemma square_nil (h : X.steady) (i : Position) :
    IsNilpotent (X.square i - algebraMap K A (F.res (X.x * X.x))) := by
  have he := (F.nil_center (F.roots_square X.hx) h).map (S.rot i)
  rw [map_sub, map_mul, AlgHom.commutes] at he
  exact he

lemma pair_nil [CharZero K] (h : X.steady) {i : Position} {y : A} (hy : y ∈ S.line i) :
    IsNilpotent (X.entry i * y - algebraMap K A (F.res (X.entry i * y))) := by
  obtain ⟨a, ha⟩ := X.decompose hy
  apply F.nil_recenter (a := a * F.res (X.x * X.x))
  have he := nil_add (nil_right (X.entry i) ha) (nil_right (algebraMap K A a) (X.square_nil h i))
  rw [map_mul, show X.entry i * y - algebraMap K A a * algebraMap K A (F.res (X.x * X.x)) =
    X.entry i * (y - algebraMap K A a * X.entry i) +
      algebraMap K A a * (X.square i - algebraMap K A (F.res (X.x * X.x))) by
        unfold square
        ring]
  exact he

def block (S : Stage.{u,v,w} K A) : Set A :=
  {b | positive S b ∧ b ∈ S.words 4}

lemma through_blocks [CharZero K] (h : X.steady) {b : A} (hb : S.neutral b) :
    b ∈ Algebra.adjoin K (block S) := by
  refine X.cover _ ?_ ?_ hb
  · intro a ha
    apply member_center (a := F.res a)
    have he := (S.U).sub_mem ha (S.sector_scalar (F.res a) 2)
    exact Algebra.subset_adjoin (show _ ∈ block S from
      ⟨⟨he.1, F.nil_U ha⟩, degreeGrow (by decide : 2 ≤ 4) he.2⟩)
  · intro i y hy
    apply member_center (a := F.res (X.entry i * y))
    have he := (S.sector 0 4).sub_mem (S.pair_sector (X.entry_mem i) hy)
      (S.sector_scalar (F.res (X.entry i * y)) 4)
    exact Algebra.subset_adjoin (show _ ∈ block S from ⟨⟨he.1, X.pair_nil h hy⟩, he.2⟩)

lemma delta_pos [CharZero K] {i : Position} {z : A} (hz : z ∈ S.line i) (h0 : F.res z = 0) :
    positive S (X.entry i * z) :=
  ⟨(S.pair_sector (X.entry_mem i) hz).1, nil_right _ (X.zero_nil hz h0)⟩

set_option maxHeartbeats 700000 in
lemma thin_zero [CharZero K] (h : X.steady) {i : Position} {y z : A}
    (hy : y ∈ S.line i) (h0 : F.res y = 0) (hz : z ∈ S.line i) (h1 : F.res z = 0) :
    y * z = 0 := by
  have ht := S.pair_sector hy hz
  have hk (a b : A) (ha : positive S a) (hb : positive S b) : y * z * a * b = 0 := by
    apply (X.square_unit i).mul_left_cancel
    rw [mul_zero, show X.square i * (y * z * a * b) =
      X.entry i * y * (X.entry i * z) * a * b by unfold square; ring]
    exact F.four_zero (X.delta_pos hy h0) (X.delta_pos hz h1) ha hb
  let φ := F.form.comp (LinearMap.mulLeft K (y * z))
  have hl : (Algebra.adjoin K (block S)).toSubmodule ≤ LinearMap.ker φ := by
    apply adjoin_test
    intro l he
    change F.form (y * z * l.prod) = 0
    cases l with
    | nil =>
      rw [List.prod_nil, mul_one]
      exact F.short ht.2 (by decide)
    | cons a l =>
      obtain ⟨ha, he'⟩ := List.forall_mem_cons.mp he
      cases l with
      | nil =>
        rw [List.prod_cons, List.prod_nil, mul_one]
        exact F.short (degreeTimes ht.2 ha.2) (by decide)
      | cons b l =>
        obtain ⟨hb, _⟩ := List.forall_mem_cons.mp he'
        rw [List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, hk a b ha.1 hb.1,
          zero_mul, map_zero]
  apply F.separate ht.1
  intro b hb
  exact LinearMap.mem_ker.mp (hl (X.through_blocks h hb))

def delta (i : Position) (b : A) : Prop :=
  ∃ z ∈ S.line i, F.res z = 0 ∧ X.entry i * z = b

lemma delta_info [CharZero K] {i : Position} {b : A} (h : X.delta i b) :
    positive S b ∧ b ∈ S.sector 0 4 := by
  obtain ⟨z, hz, h0, rfl⟩ := h
  exact ⟨X.delta_pos hz h0, S.pair_sector (X.entry_mem i) hz⟩

set_option maxHeartbeats 700000 in
lemma delta_words [CharZero K] {i : Position} {b : A} (h : X.delta i b) :
    b ∈ S.words 4 := by
  have he := X.delta_info h
  exact he.2.2

lemma delta_turn [CharZero K] {i : Position} {b : A} (j : Position) (h : X.delta i b) :
    X.delta (j + i) (S.rot j b) := by
  obtain ⟨z, hz, h0, rfl⟩ := h
  refine ⟨S.rot j z, S.line_rot j hz, F.res_nil ((X.zero_nil hz h0).map (S.rot j)), ?_⟩
  rw [map_mul, X.turn_entry]

lemma delta_sum [CharZero K] {i : Position} {b : A} (h : X.delta i b) : S.tr b = 0 := by
  obtain ⟨hp, ht⟩ := X.delta_info h
  exact F.nil_killed (S.tr_fixed hp.1) (tr_nil hp.2) (F.short (S.tr_words ht.2) (by decide))

lemma delta_diag [CharZero K] (h : X.steady) {i : Position} {a b : A}
    (ha : X.delta i a) (hb : X.delta i b) : a * b = 0 := by
  obtain ⟨y, hy, h0, rfl⟩ := ha
  obtain ⟨z, hz, h1, rfl⟩ := hb
  rw [mul_mul_mul_comm, X.thin_zero h hy h0 hz h1, mul_zero]

set_option maxHeartbeats 4000000 in
lemma delta_next [CharZero K] (h : X.steady) {i : Position} {a b : A}
    (ha : X.delta i a) (hb : X.delta (1 + i) b) : a * b = 0 := by
  have hd : X.delta i (S.d b) := by
    have he := X.delta_turn 2 hb
    rwa [← add_assoc, show (2 : Position) + 1 = 0 by decide, zero_add] at he
  have hc : X.delta (2 + i) (S.c b) := by
    have he := X.delta_turn 1 hb
    rw [← add_assoc] at he
    exact he
  have he := X.delta_diag h ha hd
  have hj := X.delta_diag h (X.delta_turn 2 ha) hc
  have hi : S.c (a * b) = a * b := by
    have h1 := X.delta_sum ha
    have h2 := X.delta_sum hb
    unfold Stage.tr at h1 h2
    rw [map_mul]
    linear_combination S.c b * h1 - hj - a * h2 + he
  obtain ⟨ha', ha4⟩ := X.delta_info ha
  obtain ⟨hb', hb4⟩ := X.delta_info hb
  exact F.nil_killed (S.fixed (S.neutral_mul ha'.1 hb'.1) hi)
    (nil_left ha'.2 b)
    (F.short (degreeTimes (T := S.T) (m := 4) (n := 4)
      (X.delta_words ha) (X.delta_words hb)) (by decide))

lemma delta_zero [CharZero K] (h : X.steady) {i j : Position} {a b : A}
    (ha : X.delta i a) (hb : X.delta j b) : a * b = 0 := by
  have ht : ∀ i j : Position, j = i ∨ j = 1 + i ∨ i = 1 + j := by decide
  rcases ht i j with rfl | rfl | rfl
  · exact X.delta_diag h ha hb
  · exact X.delta_next h ha hb
  · rw [mul_comm]; exact X.delta_next h hb ha

def seeds : Set A := {a | (positive S a ∧ a ∈ S.words 2) ∨ ∃ i, X.delta i a}

abbrev bunch := Algebra.adjoin K X.seeds

lemma seed_info [CharZero K] {a : A} (h : a ∈ X.seeds) : positive S a ∧ a ∈ S.words 4 := by
  rcases h with ⟨ha, ht⟩ | ⟨i, hi⟩
  · exact ⟨ha, degreeGrow (by decide : 2 ≤ 4) ht⟩
  · have he := X.delta_info hi
    exact ⟨he.1, he.2.2⟩

set_option maxHeartbeats 3000000 in
lemma seed_three [CharZero K] (h : X.steady) {a b d : A} (ha : a ∈ X.seeds)
    (hb : b ∈ X.seeds) (hd : d ∈ X.seeds) : F.form (a * b * d) = 0 := by
  rcases ha with ⟨_, ha⟩ | ⟨i, hi⟩
  · rcases hb with ⟨_, hb⟩ | ⟨j, hj⟩
    · exact F.short (degreeTimes (degreeTimes ha hb) (X.seed_info hd).2) (by decide)
    rcases hd with ⟨_, hd⟩ | ⟨l, hl⟩
    · exact F.short (degreeTimes (degreeTimes ha (X.delta_words hj)) hd) (by decide)
    · rw [mul_assoc, X.delta_zero h hj hl, mul_zero, map_zero]
  · rcases hb with ⟨_, hb⟩ | ⟨j, hj⟩
    · rcases hd with ⟨_, hd⟩ | ⟨l, hl⟩
      · exact F.short (degreeTimes (degreeTimes (X.delta_words hi) hb) hd) (by decide)
      · rw [mul_right_comm, X.delta_zero h hi hl, zero_mul, map_zero]
    · rw [X.delta_zero h hi hj, zero_mul, map_zero]

set_option maxHeartbeats 6000000 in
lemma bunch_zero [CharZero K] (h : X.steady) {b : A} (hb : b ∈ X.bunch) : F.form b = 0 := by
  have hk : X.bunch.toSubmodule ≤ LinearMap.ker F.form := by
    apply adjoin_test
    intro l hl
    change F.form l.prod = 0
    cases l with
    | nil =>
      rw [List.prod_nil]
      simpa only [map_one] using F.scalar_form 1
    | cons a l =>
      obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨pa, wa⟩ := X.seed_info ha
      cases l with
      | nil =>
        rw [List.prod_cons, List.prod_nil, mul_one]
        exact F.short wa (by decide)
      | cons b l =>
        obtain ⟨hb, hl⟩ := List.forall_mem_cons.mp hl
        obtain ⟨pb, wb⟩ := X.seed_info hb
        cases l with
        | nil =>
          rw [List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
          exact F.short (degreeTimes wa wb) (by decide)
        | cons d l =>
          obtain ⟨hd, hl⟩ := List.forall_mem_cons.mp hl
          cases l with
          | nil =>
            simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
            exact X.seed_three h ha hb hd
          | cons f l =>
            have hf := (List.forall_mem_cons.mp hl).1
            have he := F.four_zero pa pb (X.seed_info hd).1 (X.seed_info hf).1
            simp only [List.prod_cons, ← mul_assoc, he, zero_mul, map_zero]
  exact LinearMap.mem_ker.mp (hk hb)

lemma bunch_U [CharZero K] (X : F.Frame) {x : A} (h : x ∈ S.U) : x ∈ X.bunch := by
  apply member_center (a := F.res x)
  apply Algebra.subset_adjoin
  have he := S.U.sub_mem h (S.sector_scalar (F.res x) 2)
  exact Or.inl ⟨⟨he.1, F.nil_U h⟩, he.2⟩

lemma bunch_delta {i : Position} {x : A} (h : X.delta i x) : x ∈ X.bunch :=
  Algebra.subset_adjoin (show x ∈ X.seeds from Or.inr ⟨i, h⟩)

set_option maxHeartbeats 4000000 in
lemma no_steady [CharZero K] (h : X.steady) (hs : ∀ i, X.square i ∈ X.bunch) : False := by
  apply F.forbid
  intro b hb
  apply X.bunch_zero h
  refine X.cover _ (fun _ hu => X.bunch_U hu) ?_ hb
  intro i y hy
  obtain ⟨a, ha⟩ := X.decompose hy
  have he := (S.line i).sub_mem hy (S.sector_scale a (X.entry_mem i))
  have ht : X.delta i (X.entry i * (y - algebraMap K A a * X.entry i)) :=
    ⟨_, he, F.res_nil ha, rfl⟩
  have hh := X.bunch_delta ht
  rw [mul_sub, mul_left_comm (X.entry i) (algebraMap K A a)] at hh
  exact shifted_mem hh (hs i)

end Frame

lemma must_dark [CharZero K] (F : Trial S) : F.dark := by
  by_contra hn
  obtain ⟨x, hx, h⟩ := F.active_linear hn
  let X : F.Frame := ⟨x, S.sector_grow (by decide : 1 ≤ 2) hx, h⟩
  have ht : x * x ∈ S.U := by
    have he := S.sector_mul hx hx
    rwa [side_double] at he
  apply X.no_steady (F.flat_U ht)
  intro i
  apply X.bunch_U
  have he := S.sector_turn i ht
  rw [map_mul] at he
  exact he

structure Duo (F : Trial S) where
  X : F.Frame
  u : A
  v : A
  p : Weight
  j : Position
  other : j ≠ 0
  u_mem : u ∈ S.sector p 1
  v_mem : v ∈ S.words 1
  base : u * u = X.x
  v_squared : v * v ∈ S.line 0
  mixed : u * v ∈ S.line j
  a : K
  b : K
  na : a ≠ 0
  nb : b ≠ 0
  err : IsNilpotent (v * v - algebraMap K A a * X.entry 0)
  err' : IsNilpotent (u * v - algebraMap K A b * X.entry j)

lemma get_duo [CharZero K] (F : Trial S) : Nonempty (F.Duo) := by
  obtain ⟨x, hx, hn⟩ := F.all_active
  let Y : F.Frame := ⟨x, hx, hn⟩
  obtain ⟨p, q, u, v, hp, hq, h0, h1, hu, hv, hnu, hnv⟩ :=
    F.active_pair F.must_dark 0 (side_double 0) (Y.entry_mem 1) (Y.nz 1) (by decide)
  have he : p + q + (p + q) = 0 := by rw [add_add_add_comm, hp, hq, side_double]
  obtain ⟨j, hj⟩ := (even_cases (p + q) he).resolve_left h0
  have hj' : j ≠ 0 := by intro h; rw [h] at hj; exact h1 hj
  have hu' := S.prod_line hu hu hp
  have hv' := S.prod_line hv hv hq
  have hw := S.prod_line hu hv hj
  have hn' : F.res (u * u) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hnu hnu
  let X : F.Frame := ⟨u * u, hu', Y.promote hu' hn'⟩
  obtain ⟨a, ha⟩ := X.decompose hv'
  obtain ⟨b, hb⟩ := X.decompose hw
  have na : a ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, sub_zero] at ha
    exact mul_ne_zero hnv hnv ((map_mul F.res _ _).symm.trans (F.res_nil ha))
  have nb : b ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, sub_zero] at hb
    exact mul_ne_zero hnu hnv ((map_mul F.res _ _).symm.trans (F.res_nil hb))
  exact ⟨⟨X, u, v, p, j, hj', hu, hv.2, rfl, hv', hw, a, b, na, nb, ha, hb⟩⟩

namespace Duo

variable (D : F.Duo)

abbrev z := D.v * D.v - algebraMap K A D.a * D.X.entry 0

abbrev t := D.u * D.v - algebraMap K A D.b * D.X.entry D.j

lemma z_mem : D.z ∈ S.line 0 :=
  (S.line 0).sub_mem D.v_squared (S.sector_scale _ (D.X.entry_mem 0))

lemma t_mem : D.t ∈ S.line D.j :=
  (S.line D.j).sub_mem D.mixed (S.sector_scale _ (D.X.entry_mem D.j))

lemma z_delta : D.X.delta 0 (D.X.entry 0 * D.z) := ⟨_, D.z_mem, F.res_nil D.err, rfl⟩

lemma t_delta : D.X.delta D.j (D.X.entry D.j * D.t) := ⟨_, D.t_mem, F.res_nil D.err', rfl⟩

lemma square_u (i : Position) : S.rot i D.u * S.rot i D.u = D.X.entry i := by
  rw [← map_mul, D.base] <;> rfl

lemma sq_relative : D.X.entry 0 * (D.v * D.v) = D.u * D.v * (D.u * D.v) := by
  rw [D.X.zero_entry, ← D.base, mul_mul_mul_comm]

set_option maxHeartbeats 700000 in
lemma relation :
    algebraMap K A D.a * D.X.square 0 - algebraMap K A (D.b * D.b) * D.X.square D.j =
      (algebraMap K A (2 * D.b) * (D.X.entry D.j * D.t) + D.t * D.t) -
        D.X.entry 0 * D.z := by
  unfold Frame.square t z
  rw [map_mul, map_mul, map_ofNat]
  linear_combination D.sq_relative

lemma coeff (i : Position) :
    D.a * F.res (D.X.square i) = D.b * D.b * F.res (D.X.square (i + D.j)) := by
  have hn : IsNilpotent (algebraMap K A D.a * D.X.square 0 -
      algebraMap K A (D.b * D.b) * D.X.square D.j) := by
    rw [D.relation]
    exact nil_sub (nil_add (nil_right _ (nil_right _ D.err')) (nil_left D.err' _))
      (nil_right _ D.err)
  have he := F.res_nil (hn.map (S.rot i))
  rw [map_sub (S.rot i), map_mul (S.rot i) (algebraMap K A D.a),
    map_mul (S.rot i) (algebraMap K A (D.b * D.b)), AlgHom.commutes, AlgHom.commutes,
    D.X.turn_square, D.X.turn_square, add_zero] at he
  rwa [map_sub F.res, map_mul F.res (algebraMap K A D.a),
    map_mul F.res (algebraMap K A (D.b * D.b)), res_map, res_map, sub_eq_zero] at he

lemma order (i : Position) :
    S.tr (D.X.square i) =
      D.X.square i + D.X.square (i + D.j) + D.X.square (i + D.j + D.j) := by
  change D.X.square i + S.rot 1 (D.X.square i) + S.rot 2 (D.X.square i) = _
  rw [D.X.turn_square, D.X.turn_square, add_assoc i D.j]
  rcases position_cases D.j with he | he | he
  · exact (D.other he).elim
  · rw [he, show (1 : Position) + 1 = 2 by decide, add_comm i 1, add_comm i 2]
  · rw [he, show (2 : Position) + 2 = 1 by decide, add_comm i 2, add_comm i 1]
    ac_rfl

lemma equal_coeff (h : D.X.steady) : D.a = D.b * D.b := by
  have he := D.coeff 0
  rw [D.X.square_res h, D.X.square_res h] at he
  have hn : F.res (D.X.x * D.X.x) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero D.X.zero_nz D.X.zero_nz
  exact mul_right_cancel₀ hn he

lemma difference [CharZero K] (h : D.X.steady) (i : Position) :
    D.X.square i - D.X.square (i + D.j) ∈ D.X.bunch := by
  have ht := D.X.thin_zero h D.t_mem (F.res_nil D.err') D.t_mem (F.res_nil D.err')
  have he := D.relation
  rw [ht, add_zero, ← D.equal_coeff h, ← mul_sub] at he
  have hk := congrArg (S.rot i) he
  rw [map_mul (S.rot i) (algebraMap K A D.a), AlgHom.commutes, map_sub,
    D.X.turn_square, D.X.turn_square, add_zero, map_sub,
    map_mul (S.rot i) (algebraMap K A (2 * D.b)), AlgHom.commutes] at hk
  apply member_of_scale D.na
  rw [hk]
  exact D.X.bunch.sub_mem (D.X.bunch.mul_mem (D.X.bunch.algebraMap_mem _)
    (D.X.bunch_delta (D.X.delta_turn i D.t_delta))) (D.X.bunch_delta (D.X.delta_turn i D.z_delta))

lemma not_steady [CharZero K] (D : F.Duo) : ¬D.X.steady := by
  intro h
  apply D.X.no_steady h
  intro i
  have ht := F.scalar_mem (F.trace_eq (D.X.square_mem i) (by decide)) D.X.bunch
  have h1 := D.difference h i
  have h2 := D.difference h (i + D.j)
  apply member_of_scale (by norm_num : (3 : K) ≠ 0)
  rw [map_ofNat]
  have he : (3 : A) * D.X.square i = S.tr (D.X.square i) +
      (D.X.square i - D.X.square (i + D.j)) +
      ((D.X.square i - D.X.square (i + D.j)) +
        (D.X.square (i + D.j) - D.X.square (i + D.j + D.j))) := by
    rw [D.order]
    ring
  rw [he]
  exact D.X.bunch.add_mem (D.X.bunch.add_mem ht h1) (D.X.bunch.add_mem h1 h2)

lemma geometric_zero {a b x y z : K} (hb : b ≠ 0)
    (h0 : a * x = b * y) (h1 : a * y = b * z) (h2 : a * z = b * x)
    (hne : ¬(y = x ∧ z = x)) : x + y + z = 0 ∧ x * y + y * z + z * x = 0 := by
  have ha : a ≠ b := by
    intro he
    rw [he] at h0 h2
    exact hne ⟨(mul_left_cancel₀ hb h0).symm, mul_left_cancel₀ hb h2⟩
  have hs : x + y + z = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    linear_combination h0 + h1 + h2
  refine ⟨hs, ?_⟩
  apply mul_left_cancel₀ hb
  linear_combination b * y * hs + y * h0 - x * h1

abbrev s := D.X.x * D.X.x

lemma s_mem : D.s ∈ S.sector 0 4 := S.pair_sector D.X.hx D.X.hx

lemma s_unit : IsUnit D.s := D.X.base_unit.mul D.X.base_unit

lemma s_rot (i : Position) : S.rot i D.s = D.X.square i :=
  map_mul (S.rot i) D.X.x D.X.x

lemma s_zero : D.X.square 0 = D.s := by rw [← D.s_rot, S.rot_zero]

lemma direction (D : F.Duo) :
    ∃ a b : K, b ≠ 0 ∧ ∀ i, a * F.res (D.X.square i) = b * F.res (D.X.square (1 + i)) := by
  rcases position_cases D.j with h | h | h
  · exact (D.other h).elim
  · refine ⟨D.a, D.b * D.b, mul_ne_zero D.nb D.nb, ?_⟩
    intro i
    have he := D.coeff i
    rwa [h, add_comm i 1] at he
  · refine ⟨D.b * D.b, D.a, D.na, ?_⟩
    intro i
    have he := (D.coeff (1 + i)).symm
    rwa [h, add_right_comm (1 : Position) i 2, show (1 : Position) + 2 = 0 by decide,
      zero_add] at he

lemma sums [CharZero K] : S.tr D.s = 0 ∧ S.tr (D.s * S.c D.s) = 0 := by
  obtain ⟨a, b, hb, he⟩ := D.direction
  have h0 : a * F.res D.s = b * F.res (S.c D.s) := by
    have hh := he 0
    rw [add_zero, D.s_zero, ← D.s_rot 1] at hh
    exact hh
  have h1 : a * F.res (S.c D.s) = b * F.res (S.d D.s) := by
    have hh := he 1
    rw [show (1 : Position) + 1 = 2 by decide, ← D.s_rot 1, ← D.s_rot 2] at hh
    exact hh
  have h2 : a * F.res (S.d D.s) = b * F.res D.s := by
    have hh := he 2
    rw [show (1 : Position) + 2 = 0 by decide, D.s_zero, ← D.s_rot 2] at hh
    exact hh
  obtain ⟨hs, ht⟩ := geometric_zero hb h0 h1 h2 D.not_steady
  have hr := F.roots_square D.X.hx
  constructor
  · have hv : F.res (S.tr D.s) = 0 := by
      unfold Stage.tr
      rw [map_add, map_add]
      exact hs
    rw [hr.sum, hv, map_zero]
  · have hv : F.res (S.tr (D.s * S.c D.s)) = 0 := by
      rw [Stage.tr_pair, map_add, map_add]
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (map_mul F.res D.s (S.c D.s))
        (map_mul F.res (S.c D.s) (S.d D.s))) (map_mul F.res (S.d D.s) D.s)).trans ht
    rw [hr.pair, hv, map_zero]

lemma s_rel [CharZero K] : D.s * D.s = S.c D.s * S.d D.s := by
  obtain ⟨hs, ht⟩ := D.sums
  rw [Stage.tr_pair] at ht
  unfold Stage.tr at hs
  linear_combination D.s * hs - ht

lemma s_power [CharZero K] :
    D.s * D.s * D.s = algebraMap K A (F.res (S.tri D.X.x) * F.res (S.tri D.X.x)) := by
  rw [map_mul (algebraMap K A), ← D.X.prod]
  calc
    D.s * D.s * D.s = S.tri D.s := by
      change D.s * D.s * D.s = D.s * S.c D.s * S.d D.s
      rw [D.s_rel]; ring
    _ = S.tri D.X.x * S.tri D.X.x := by
      unfold Stage.tri s
      rw [map_mul, map_mul]
      ring

lemma s_square_trace [CharZero K] : S.tr (D.s * D.s) = 0 := by
  obtain ⟨hs, ht⟩ := D.sums
  rw [Stage.tr_pair] at ht
  unfold Stage.tr at hs ⊢
  rw [map_mul S.c D.s D.s, map_mul S.d D.s D.s]
  linear_combination (D.s + S.c D.s + S.d D.s) * hs - 2 * ht

set_option maxHeartbeats 800000 in
lemma interpolate [CharZero K] (w : A) :
    3 * (D.s * D.s) * w =
      D.s * D.s * S.tr w + D.s * S.tr (D.s * w) + S.tr (D.s * D.s * w) := by
  obtain ⟨hs, ht⟩ := D.sums
  rw [Stage.tr_pair] at ht
  unfold Stage.tr at hs ⊢
  rw [map_mul S.c D.s w, map_mul S.d D.s w,
    map_mul S.c (D.s * D.s) w, map_mul S.d (D.s * D.s) w,
    map_mul S.c D.s D.s, map_mul S.d D.s D.s]
  linear_combination S.c w * (ht - (D.s + S.c D.s) * hs) +
    S.d w * (ht - (D.s + S.d D.s) * hs)

lemma weighted_zero {m : ℕ} {w r : A} (h : w * r ∈ S.sector 0 m)
    (hm : m ≤ 8) (hz : S.tr w = 0) (hr : F.flat r) : S.tr (w * r) = 0 := by
  have he := congrArg F.res hz
  rw [Stage.tr, map_add, map_add, map_zero] at he
  rw [F.trace_eq h hm]
  have hv : F.res (S.tr (w * r)) = 0 := by
    rw [Stage.tr, map_mul S.c w r, map_mul S.d w r, map_add, map_add, map_mul F.res w r,
      map_mul F.res (S.c w), map_mul F.res (S.d w), hr.1, hr.2, ← add_mul, ← add_mul, he, zero_mul]
  rw [hv, map_zero]

set_option maxHeartbeats 4000000 in
lemma pure_ratio [CharZero K] {r : A} (hy : D.X.x * r ∈ S.line 0) (hr : F.Roots r) (hf : F.flat r) :
    F.scalar r := by
  have hs : D.s * r ∈ S.sector 0 4 := by
    change D.X.x * D.X.x * r ∈ _
    rw [mul_assoc]
    exact S.pair_sector D.X.hx hy
  have ht : D.s * D.s * r ∈ S.sector 0 8 := by
    rw [mul_assoc]
    constructor
    · exact S.neutral_mul D.s_mem.1 hs.1
    · exact degreeTimes (T := S.T) (m := 4) (n := 4) D.s_mem.2 hs.2
  have h1 := weighted_zero hs (by decide) D.sums.1 hf
  have h2 := weighted_zero ht (by decide) D.s_square_trace hf
  have he := D.interpolate r
  rw [h1, h2, mul_zero, add_zero, add_zero, mul_comm (3 : A), mul_assoc] at he
  have hk := (D.s_unit.mul D.s_unit).mul_left_cancel he
  apply F.scale_const (by norm_num : (3 : K) ≠ 0)
  rw [map_ofNat, hk]
  exact hr.sum

lemma exact_line [CharZero K] (D : F.Duo) {i : Position} {y : A} (h : y ∈ S.line i) :
    ∃ a : K, y = algebraMap K A a * D.X.entry i := by
  obtain ⟨x, hx, rfl⟩ := S.line_to h
  obtain ⟨r, rfl, hr, hf⟩ := D.X.ratio hx
  refine ⟨F.res r, ?_⟩
  calc
    S.rot i (D.X.x * r) = S.rot i (D.X.x * algebraMap K A (F.res r)) :=
      congrArg (fun t => S.rot i (D.X.x * t)) (D.pure_ratio hx hr hf)
    _ = _ := by rw [map_mul, AlgHom.commutes, mul_comm] <;> rfl

lemma exact_zero [CharZero K] (D : F.Duo) {i : Position} {y : A} (h : y ∈ S.line i)
    (hz : F.res y = 0) : y = 0 := by
  obtain ⟨a, ha⟩ := D.exact_line h
  rw [ha, map_mul, res_map] at hz
  have he := (mul_eq_zero.mp hz).resolve_right (D.X.nz i)
  rw [ha, he, map_zero, zero_mul]

lemma z_zero [CharZero K] : D.z = 0 := D.exact_zero D.z_mem (F.res_nil D.err)

lemma t_zero [CharZero K] : D.t = 0 := D.exact_zero D.t_mem (F.res_nil D.err')

lemma progression [CharZero K] (i : Position) :
    algebraMap K A D.a * D.X.square i =
      algebraMap K A (D.b * D.b) * D.X.square (i + D.j) := by
  have he := D.relation
  simp only [D.z_zero, D.t_zero, mul_zero, add_zero, sub_zero, sub_eq_zero] at he
  have ht := congrArg (S.rot i) he
  rwa [map_mul (S.rot i) (algebraMap K A D.a), map_mul (S.rot i) (algebraMap K A (D.b * D.b)),
    AlgHom.commutes, AlgHom.commutes, D.X.turn_square, D.X.turn_square, add_zero] at ht

lemma shifted_mix [CharZero K] :
    S.rot D.j D.u * S.rot D.j D.v = algebraMap K A D.b * (S.rot (-D.j) D.u * S.rot (-D.j) D.u) := by
  have he : D.u * D.v = algebraMap K A D.b * D.X.entry D.j := sub_eq_zero.mp D.t_zero
  rw [← map_mul, he, map_mul, AlgHom.commutes, D.X.turn_entry, D.square_u,
    show D.j + D.j = -D.j from (by decide : ∀ i : Position, i + i = -i) D.j]

lemma first_prod : D.u * S.rot D.j D.u * S.rot (-D.j) D.u = S.tri D.u := by
  rcases position_cases D.j with h | h | h
  · exact (D.other h).elim
  · rw [h, show -(1 : Position) = 2 by decide] <;> rfl
  · rw [h, show -(2 : Position) = 1 by decide, mul_right_comm] <;> rfl

lemma first_nz : F.res (S.tri D.u) ≠ 0 := by
  have he : S.tri D.X.x = S.tri D.u * S.tri D.u := by
    rw [← D.base]
    unfold Stage.tri
    rw [map_mul, map_mul]
    ring
  have hn := D.X.prod_nz
  rw [he, map_mul] at hn
  exact left_ne_zero_of_mul hn

set_option maxHeartbeats 6000000 in
lemma inverse_word [CharZero K] (D : F.Duo) :
    ∃ k : K, k ≠ 0 ∧ ∃ w ∈ S.words 5, w * D.s = algebraMap K A k := by
  let w := D.u * D.u * D.u * S.rot (-D.j) D.u * S.rot D.j D.v
  have hu := D.u_mem.2
  have hw : w ∈ S.words 5 :=
    degreeTimes (degreeTimes (degreeTimes (degreeTimes hu hu) hu)
      (S.rotWords (-D.j) hu)) (S.rotWords D.j D.v_mem)
  have he : w * D.X.square D.j = algebraMap K A D.b * (S.tri D.u) ^ 3 := by
    rw [← D.first_prod]
    unfold Frame.square
    rw [← D.square_u]
    dsimp only [w]
    linear_combination D.u ^ 3 * S.rot (-D.j) D.u * S.rot D.j D.u ^ 3 * D.shifted_mix
  have hf := F.triangle_eq (S.sector_grow (by decide : 1 ≤ 2) D.u_mem)
  rw [hf, ← map_pow (algebraMap K A), ← map_mul (algebraMap K A)] at he
  have hk := congrArg (S.rot (-D.j)) he
  rw [map_mul (S.rot (-D.j)), D.X.turn_square, neg_add_cancel, D.s_zero,
    AlgHom.commutes] at hk
  exact ⟨_, mul_ne_zero D.nb (pow_ne_zero 3 D.first_nz), _, S.rotWords (-D.j) hw, hk⟩

lemma short_square [CharZero K] : D.s * D.s ∈ S.sector 0 5 := by
  obtain ⟨k, hk, w, hw, he⟩ := D.inverse_word
  apply S.sector_unscale hk
  constructor
  · exact S.neutral_mul (S.wt_scalar _) (S.neutral_mul D.s_mem.1 D.s_mem.1)
  · rw [← he, mul_assoc w, ← mul_assoc D.s D.s D.s, D.s_power, mul_comm w,
      ← Algebra.smul_def]
    exact (S.words 5).smul_mem _ hw

abbrev ringS := Algebra.adjoin K ({D.s} : Set A)

lemma member : D.s ∈ D.ringS := Algebra.subset_adjoin (Set.mem_singleton _)

lemma include_U [CharZero K] {w : A} (hw : w ∈ S.U) : w ∈ D.ringS := by
  have h0 := F.scalar_mem (F.trace_eq hw (by decide)) D.ringS
  have h1 := F.scalar_mem (F.trace_eq (S.sector_times D.s_mem hw) (by decide)) D.ringS
  have h2 := F.scalar_mem (F.trace_eq (S.sector_times D.short_square hw) (by decide)) D.ringS
  have hs : D.s * D.s * w ∈ D.ringS := by
    apply member_of_scale (by norm_num : (3 : K) ≠ 0)
    rw [map_ofNat, ← mul_assoc, D.interpolate]
    exact D.ringS.add_mem (D.ringS.add_mem
      (D.ringS.mul_mem (D.ringS.mul_mem D.member D.member) h0)
      (D.ringS.mul_mem D.member h1)) h2
  have hh := D.ringS.mul_mem D.member hs
  rw [← mul_assoc, ← mul_assoc, D.s_power] at hh
  exact member_of_scale (mul_ne_zero D.X.prod_nz D.X.prod_nz) hh

lemma include_square [CharZero K] (i : Position) : D.X.square i ∈ D.ringS := by
  have hr (k : Position) (h : D.X.square k ∈ D.ringS) : D.X.square (k + D.j) ∈ D.ringS := by
    apply member_of_scale (mul_ne_zero D.nb D.nb)
    rw [← D.progression k]
    exact D.ringS.mul_mem (D.ringS.algebraMap_mem _) h
  have h0 : D.X.square 0 ∈ D.ringS := by rw [D.s_zero]; exact D.member
  have ht : ∀ i j : Position, j ≠ 0 → i = 0 ∨ i = 0 + j ∨ i = 0 + j + j := by decide
  rcases ht i D.j D.other with rfl | rfl | rfl
  · exact h0
  · exact hr _ h0
  · exact hr _ (hr _ h0)

lemma include_neutral [CharZero K] {b : A} (hb : S.neutral b) : b ∈ D.ringS := by
  refine D.X.cover _ (fun _ h => D.include_U h) ?_ hb
  intro i y hy
  obtain ⟨a, rfl⟩ := D.exact_line hy
  rw [mul_left_comm]
  exact D.ringS.mul_mem (D.ringS.algebraMap_mem _) (D.include_square i)

set_option maxHeartbeats 4000000 in
lemma powers_zero [CharZero K] (n : ℕ) : F.form (D.s ^ n) = 0 := by
  suffices ∀ k : ℕ, F.form (D.s ^ k) = 0 ∧ F.form (D.s ^ (k + 1)) = 0 ∧
      F.form (D.s ^ (k + 2)) = 0 from (this n).1
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa only [pow_zero, map_one] using F.scalar_form 1
    · simpa only [zero_add, pow_one] using F.short D.s_mem.2 (by decide)
    · simpa only [zero_add, pow_two] using
        F.short (degreeTimes D.s_mem.2 D.s_mem.2) (by decide)
  | succ k ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change F.form (D.s ^ (k + 3)) = 0
    rw [pow_add, show D.s ^ 3 = D.s * D.s * D.s by ring, D.s_power, mul_comm,
      ← Algebra.smul_def, map_smul, ih.1, smul_zero]

lemma reject [CharZero K] (D : F.Duo) : False := by
  have hl : D.ringS.toSubmodule ≤ LinearMap.ker F.form := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff x D.s).mp hx
    exact LinearMap.mem_ker.mpr (D.powers_zero n)
  exact F.forbid fun _ hb => LinearMap.mem_ker.mp (hl (D.include_neutral hb))

end Duo

end RelativeBound.Triad.Trial

namespace RelativeBound.Triad

universe u v

theorem small_holds {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] :
    IsRelativeNoetherBound K small.{v} 8 := by
  apply noTrial_suffices
  intro A _ _ _ S F
  obtain ⟨D⟩ := F.get_duo
  exact D.reject

lemma counterexample
    (h : ∀ (K : Type u) [Field K] [CharZero K] (G : Type v) [Group G] [Finite G]
      (H' H : Subgroup G), H' ≤ H →
      ∀ d : ℕ, IsRelativeNoetherBound K H' d → IsRelativeNoetherBound K H d) : False := by
  letI : CharZero (ULift.{u} ℚ) := by
    constructor
    intro m n he
    exact Nat.cast_injective (show (m : ℚ) = n from congrArg ULift.down he)
  exact large_fails (h (AlgebraicClosure (ULift.{u} ℚ)) Wheel.{v}
    small large inclusion 8 small_holds)

end RelativeBound.Triad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_36369.main) := by
  exact RelativeBound.Triad.counterexample
