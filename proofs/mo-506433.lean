import OMAStatements.S_mo_506433
import Mathlib

/-!
We extend YCor's construction for the $p$-local integers in the discussion of
https://mathoverflow.net/questions/506433. For each point of the closure of an infinite
cyclic subgroup, adjoining countably many power witnesses preserves the completion.
If all the resulting groups were isomorphic to the original group, the images of the
cyclic generator and the chosen point would give an injection of that closure into
the square of the original group, contradicting uncountability of the closure.
-/

open CategoryTheory CategoryTheory.Limits ProfiniteGrp.ProfiniteCompletion

private theorem not_countable_of_compact_group (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [Infinite G] : ¬ Countable G := by
  intro hc
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : G => ({x} : Set G)) (fun _ => isClosed_singleton) (by
      ext y
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨y, rfl⟩)
  have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  subst y
  have heq : interior ({x} : Set G) = {x} :=
    Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hy)
  have hopen : IsOpen ({x} : Set G) := heq ▸ isOpen_interior
  have hone : IsOpen ({1} : Set G) := by
    have h := isOpenMap_mul_left x⁻¹ _ hopen
    simpa using h
  let : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one hone
  let : Finite G := finite_of_compact_of_discrete
  exact not_finite G

private theorem cyclic_power_coset (P : ProfiniteGrp.{0}) (g : P)
    (x : (Subgroup.zpowers g).topologicalClosure) (n : ℕ) (hn : 0 < n) :
    ∃ (k : ℤ) (y : (Subgroup.zpowers g).topologicalClosure), x.val = g ^ k * y.val ^ n := by
  let H := (Subgroup.zpowers g).topologicalClosure
  let S (k : Fin n) : Set P := Set.range fun y : H => g ^ (k.val : ℤ) * y.val ^ n
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.zpowers g).isClosed_topologicalClosure.isCompact
  have hc : IsClosed (⋃ k, S k) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (by fun_prop : Continuous (fun y : H =>
      g ^ (k.val : ℤ) * y.val ^ n))).isClosed
  have hsub : (Subgroup.zpowers g : Set P) ⊆ ⋃ k, S k := by
    rintro z ⟨m, rfl⟩
    let r : ℤ := m % (n : ℤ)
    have h₀ : 0 ≤ r := Int.emod_nonneg _ (by positivity)
    have h₁ : r < (n : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    let k : Fin n := ⟨r.toNat, by omega⟩
    refine Set.mem_iUnion.mpr ⟨k, ⟨⟨g ^ (m / (n : ℤ)),
      (Subgroup.zpowers g).le_topologicalClosure ⟨_, rfl⟩⟩, ?_⟩⟩
    change g ^ (k.val : ℤ) * (g ^ (m / (n : ℤ))) ^ n = g ^ m
    rw [← zpow_natCast (g ^ _), ← zpow_mul, ← zpow_add]
    congr 1
    have hk : (k.val : ℤ) = r := Int.toNat_of_nonneg h₀
    rw [hk, mul_comm]
    exact Int.emod_add_mul_ediv m n
  obtain ⟨k, y, hy⟩ := Set.mem_iUnion.mp (closure_minimal hsub hc x.property)
  exact ⟨k.val, y, hy.symm⟩

private theorem countable_generated {G : Type} [Group G] (s : Set G) (hs : s.Countable) :
    Countable (Subgroup.closure s) := by
  let : Countable s := hs
  rw [FreeGroup.closure_eq_range]
  let : Countable (FreeGroup s) := (show Function.Surjective (@FreeGroup.mk s) from
    Quot.exists_rep).countable
  exact Set.countable_range _

/-- Close a single element under chosen witnesses for its power cosets. -/
private theorem countable_power_witnesses (P : ProfiniteGrp.{0}) (g : P)
    (x : (Subgroup.zpowers g).topologicalClosure) :
    ∃ S : Set (Subgroup.zpowers g).topologicalClosure, S.Countable ∧ x ∈ S ∧
      ∀ y ∈ S, ∀ n : ℕ, 0 < n →
        ∃ (k : ℤ) (z : (Subgroup.zpowers g).topologicalClosure),
          z ∈ S ∧ y.val = g ^ k * z.val ^ n := by
  classical
  let H := (Subgroup.zpowers g).topologicalClosure
  choose k z hz using fun (y : H) (n : ℕ) => cyclic_power_coset P g y (n + 1) (by omega)
  let A : ℕ → Set H := Nat.rec {x} fun _ T => T ∪ ⋃ y ∈ T, Set.range (z y)
  have hc : ∀ i, (A i).Countable := by
    intro i
    induction i with
    | zero => exact Set.countable_singleton _
    | succ i ih => exact ih.union (ih.biUnion fun _ _ => Set.countable_range _)
  refine ⟨⋃ i, A i, Set.countable_iUnion hc, Set.mem_iUnion.mpr ⟨0, rfl⟩, ?_⟩
  intro y hy n hn
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨k y m, z y m, Set.mem_iUnion.mpr ⟨i + 1, Or.inr ?_⟩, hz y m⟩
  exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hi, ⟨m, rfl⟩⟩⟩

private theorem lift_apply_eta {G : GrpCat.{0}} {P : ProfiniteGrp.{0}}
    (f : G ⟶ GrpCat.of P) (x : G) : lift f (etaFn G x) = f x :=
  ConcreteCategory.congr_hom (lift_eta f) x

private theorem completion_residuallyFinite (G : GrpCat.{0}) :
    Group.ResiduallyFinite (completion G) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨N, hN⟩ : ∃ N : FiniteIndexNormalSubgroup G, x.val N ≠ 1 := by
    by_contra! h
    apply hx
    exact Subtype.ext (funext h)
  let π := (ProfiniteGrp.limitCone (diagram G)).π.app N
  exact ⟨G ⧸ N.toSubgroup, inferInstance, inferInstance, π.hom.toMonoidHom, hN⟩

/-- A dense subgroup inducing all its finite quotient maps has the given completion. -/
private noncomputable def completionIso {P : ProfiniteGrp.{0}} (D : Subgroup P)
    (hd : DenseRange D.subtype)
    (he : ∀ (F : FiniteGrp.{0}) (f : D →* F), ∃ q : P ⟶ ProfiniteGrp.ofFiniteGrp F,
      ∀ d : D, q d.val = f d) : completion (GrpCat.of D) ≅ P := by
  let A := GrpCat.of D
  let l := lift (GrpCat.ofHom D.subtype)
  have hl (d : D) : l (etaFn A d) = d.val := lift_apply_eta (P := P) (GrpCat.ofHom D.subtype) d
  have hc : IsClosed (Set.range l) := (isCompact_range l.hom.continuous).isClosed
  have hs : Function.Surjective l := by
    have hr : Set.range D.subtype ⊆ Set.range l := by
      rintro _ ⟨d, rfl⟩
      exact ⟨_, hl d⟩
    have ht := closure_minimal hr hc
    rw [hd.closure_range] at ht
    exact fun y => ht (Set.mem_univ y)
  have hi : Function.Injective l := by
    intro x y hxy
    apply Subtype.ext
    funext N
    let π := (ProfiniteGrp.limitCone (diagram A)).π.app N
    obtain ⟨q, hq⟩ := he (FiniteGrp.of (A ⧸ N.toSubgroup)) (QuotientGroup.mk' N.toSubgroup)
    have hcomp : l ≫ q = π := by
      apply lift_unique
      ext d
      change q (l (etaFn A d)) = QuotientGroup.mk d
      rw [hl, hq]
      rfl
    exact ConcreteCategory.congr_hom hcomp x |>.symm |>.trans
      ((congrArg (fun z : P => q z) hxy).trans (ConcreteCategory.congr_hom hcomp y))
  letI : IsIso l := (ConcreteCategory.isIso_iff_bijective l).mpr ⟨hi, hs⟩
  exact asIso l

private theorem profiniteCompletion_apply_eta {A B : GrpCat.{0}} (f : A ⟶ B) (a : A) :
    ProfiniteGrp.profiniteCompletion.map f (etaFn A a) = etaFn B (f a) :=
  lift_apply_eta (f ≫ eta B) a

/-- Adjoining countably many power witnesses preserves the profinite completion. -/
private theorem exists_countable_subgroup (G : GrpCat.{0}) [Countable G] (a : G)
    (x : (Subgroup.zpowers (etaFn G a)).topologicalClosure) :
    ∃ (D : Subgroup (completion G)) (_ : Countable D)
      (e : completion (GrpCat.of D) ≅ completion G) (d₀ d₁ : D),
      e.hom (etaFn (GrpCat.of D) d₀) = etaFn G a ∧
      e.hom (etaFn (GrpCat.of D) d₁) = x.val := by
  let P := completion G
  let g := etaFn G a
  let H := (Subgroup.zpowers g).topologicalClosure
  obtain ⟨S, hcount, hx, hw⟩ := countable_power_witnesses P g x
  let T : Set P := Set.range (etaFn G) ∪ Subtype.val '' S
  let D : Subgroup P := Subgroup.closure T
  have hc : Countable D := countable_generated T
    ((Set.countable_range (etaFn G)).union (hcount.image Subtype.val))
  let j : G →* D := (eta G).hom.codRestrict D fun b =>
    Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)
  have hs {y : H} (hy : y ∈ S) : y.val ∈ D :=
    Subgroup.subset_closure (Or.inr ⟨y, hy, rfl⟩)
  have hd : DenseRange D.subtype := by
    apply Dense.mono _ (denseRange G)
    rintro _ ⟨b, hb⟩
    exact ⟨j b, hb⟩
  have he (F : FiniteGrp.{0}) (f : D →* F) :
      ∃ q : P ⟶ ProfiniteGrp.ofFiniteGrp F, ∀ d : D, q d.val = f d := by
    let Q := ProfiniteGrp.ofFiniteGrp F
    let q := lift (P := Q) (GrpCat.ofHom (f.comp j))
    have hη (b : G) : q (etaFn G b) = f (j b) :=
      lift_apply_eta (P := Q) (GrpCat.ofHom (f.comp j)) b
    refine ⟨q, ?_⟩
    let qF : P →* F := q.hom.toMonoidHom
    let E := (qF.comp D.subtype).eqLocus f
    have hle : D ≤ E.map D.subtype := by
      apply (Subgroup.closure_le _).mpr
      rintro _ (⟨b, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨j b, hη b, rfl⟩
      · obtain ⟨k, z, hz, hpow⟩ := hw y hy (Nat.card F) Nat.card_pos
        let dz : D := ⟨z.val, hs hz⟩
        let dy : D := ⟨y.val, hs hy⟩
        have hDy : dy = j a ^ k * dz ^ Nat.card F := Subtype.ext hpow
        refine ⟨dy, ?_, rfl⟩
        change qF dy.val = f dy
        rw [hDy]
        change qF (g ^ k * z.val ^ Nat.card F) = f (j a ^ k * dz ^ Nat.card F)
        simp only [map_mul, map_zpow, map_pow, pow_card_eq_one', mul_one]
        exact congrArg (fun w : F => w ^ k) (hη a)
    intro d
    obtain ⟨d', he', hd'⟩ := hle d.property
    have : d' = d := Subtype.ext hd'
    subst d'
    exact he'
  let e := completionIso D hd he
  refine ⟨D, hc, e, j a, ⟨x.val, hs hx⟩, ?_, ?_⟩
  · exact lift_apply_eta (P := P) (GrpCat.ofHom D.subtype) (j a)
  · exact lift_apply_eta (P := P) (GrpCat.ofHom D.subtype) ⟨x.val, hs hx⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506433.main) := by
  classical
  rintro ⟨Γ, hΓ, hcΓ, hiΓ, ht, hr, hrigid⟩
  let G := GrpCat.of Γ
  let P := completion G
  let : Countable G := hcΓ
  let : Group.ResiduallyFinite P := completion_residuallyFinite G
  obtain ⟨a, ha⟩ := exists_ne (1 : Γ)
  let g := etaFn G a
  let H := (Subgroup.zpowers g).topologicalClosure
  have he : Function.Injective (etaFn G) := (etaFn_injective_iff_residuallyFinite G).mpr hr
  have hg : ¬ IsOfFinOrder g := by
    intro h
    obtain ⟨n, hn, hp⟩ := h.exists_pow_eq_one
    apply ha (ht a n hn (he ?_))
    change (eta G).hom (a ^ n) = (eta G).hom 1
    rw [map_pow, map_one]
    exact hp
  let : Infinite H := Infinite.of_injective
    (fun n : ℕ => (⟨g ^ n, (Subgroup.zpowers g).le_topologicalClosure
      ⟨n, zpow_natCast g n⟩⟩ : H))
    (fun _ _ h => (injective_pow_iff_not_isOfFinOrder.mpr hg) (congrArg Subtype.val h))
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    (Subgroup.zpowers g).isClosed_topologicalClosure.isCompact
  have hex (x : H) : ∃ (e : P ≅ P) (u v : Γ),
      e.hom g = etaFn G u ∧ e.hom x.val = etaFn G v := by
    obtain ⟨D, hD, e, d₀, d₁, h₀, h₁⟩ := exists_countable_subgroup G a x
    obtain ⟨f⟩ := hrigid D inferInstance hD inferInstance ⟨e.symm⟩
    let j := f.symm.toGrpIso (X := GrpCat.of D) (Y := G)
    let i := e.symm ≪≫ ProfiniteGrp.profiniteCompletion.mapIso j
    have hi (d : D) : i.hom (e.hom (etaFn (GrpCat.of D) d)) = etaFn G (f.symm d) := by
      change ProfiniteGrp.profiniteCompletion.map j.hom
        (e.inv (e.hom (etaFn (GrpCat.of D) d))) = _
      rw [show e.inv (e.hom (etaFn (GrpCat.of D) d)) = etaFn (GrpCat.of D) d from
        ConcreteCategory.congr_hom e.hom_inv_id _]
      exact profiniteCompletion_apply_eta j.hom d
    refine ⟨i, f.symm d₀, f.symm d₁, ?_, ?_⟩
    · change i.hom (etaFn G a) = _
      rw [← h₀]
      exact hi d₀
    · rw [← h₁]
      exact hi d₁
  choose e u v h₀ h₁ using hex
  apply not_countable_of_compact_group H
  refine Function.Injective.countable (f := fun x => (u x, v x)) ?_
  intro x y heq
  have hgen : (e x).hom g = (e y).hom g :=
    (h₀ x).trans ((congrArg (etaFn G) (congrArg Prod.fst heq)).trans (h₀ y).symm)
  have hc : IsClosed {z : P | (e x).hom z = (e y).hom z} :=
    isClosed_eq (e x).hom.hom.continuous (e y).hom.hom.continuous
  have hsub : (Subgroup.zpowers g : Set P) ⊆ {z : P | (e x).hom z = (e y).hom z} := by
    rintro z ⟨n, rfl⟩
    change (e x).hom.hom (g ^ n) = (e y).hom.hom (g ^ n)
    rw [map_zpow, map_zpow]
    exact congrArg (fun w : P => w ^ n) hgen
  have hagree : (e x).hom x.val = (e y).hom x.val := closure_minimal hsub hc x.property
  apply Subtype.ext
  apply ((ConcreteCategory.isIso_iff_bijective (e y).hom).mp inferInstance).1
  exact hagree.symm.trans ((h₁ x).trans
    ((congrArg (etaFn G) (congrArg Prod.snd heq)).trans (h₁ y).symm))
