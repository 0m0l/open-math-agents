import FormalConjectures.OptimizationConstants.«6a»

/-! Smallest counterexamples and minimal covers by union-irreducible sets. -/

-- Reduction Constant6a.c6a_eq_half.R2 of Tao's Optimization Constant 6a / The Union-Closed Sets Conjecture — c6a eq half
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Constant6a_c6a_eq_half_R2

open Finset

lemma plentiful {A : Finset (Finset ℕ)} (he : ∅ ∈ A) (hne : A ≠ {∅})
    (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (bad : ∀ i : ℕ, 2 * (A.filter (fun X => i ∈ X)).card < A.card) :
    5 ≤ A.card := by
  have hx : ¬ A ⊆ {∅} := fun h => hne (Subset.antisymm h (singleton_subset_iff.mpr he))
  obtain ⟨X,hx,hx0⟩ := Finset.not_subset.mp hx
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mt mem_singleton.mpr hx0)
  have h1 := card_pos.mpr (show (A.filter (fun X => i ∈ X)).Nonempty from
    ⟨X, mem_filter.mpr ⟨hx, hi⟩⟩)
  have hi' := bad i
  have hc : (insert X {∅} : Finset (Finset ℕ)).card < A.card := by
    rw [card_insert_of_notMem hx0, card_singleton]
    omega
  obtain ⟨Y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hc
  have two (j : ℕ) (U V : Finset ℕ) (hU : U ∈ A) (hV : V ∈ A)
      (hUV : U ≠ V) (hu : j ∈ U) (hv : j ∈ V) : 5 ≤ A.card := by
    have h2 : 1 < (A.filter (fun X => j ∈ X)).card := one_lt_card.mpr
      ⟨U, mem_filter.mpr ⟨hU,hu⟩, V, mem_filter.mpr ⟨hV,hv⟩, hUV⟩
    have := bad j
    omega
  by_cases h : X = X ∪ Y
  · obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show Y ≠ ∅ from fun e =>
      hy' (mem_insert_of_mem (mem_singleton.mpr e)))
    exact two j Y X hy hx (fun e => hy' (mem_insert.mpr (Or.inl e))) hj
      (by rw [h]; exact mem_union_right _ hj)
  · exact two i X (X ∪ Y) hx (hu X hx Y hy) h hi (mem_union_left _ hi)

lemma generator_cover (A : Finset (Finset ℕ)) :
    let G := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    A.biUnion id ⊆ G.biUnion id := by
  intro G i hi
  obtain ⟨X,hx,hix⟩ := mem_biUnion.mp hi
  obtain ⟨Y,hy,least⟩ := exists_min_image (A.filter (fun U => i ∈ U)) Finset.card
    ⟨X,mem_filter.mpr ⟨hx,hix⟩⟩
  obtain ⟨hyA,hiY⟩ := mem_filter.mp hy
  refine mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨hyA, ⟨i,hiY⟩, ?_⟩, hiY⟩
  rintro U hu V hv rfl
  rcases mem_union.mp hiY with hiu | hiv
  · exact Or.inl (eq_of_subset_of_card_le subset_union_left (least U (mem_filter.mpr ⟨hu,hiu⟩)))
  · exact Or.inr (eq_of_subset_of_card_le subset_union_right (least V (mem_filter.mpr ⟨hv,hiv⟩)))

lemma after_delete {A : Finset (Finset ℕ)} (he : ∅ ∈ A)
    (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (size : 5 ≤ A.card)
    (bad : ∀ i : ℕ, 2 * (A.filter (fun X => i ∈ X)).card < A.card)
    (least : ∀ B ⊆ A, ∅ ∈ B → B ≠ {∅} → (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
      B.card < A.card → ∃ i : ℕ, B.card ≤ 2 * (B.filter (fun X => i ∈ X)).card) :
    let G := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    ∀ D ⊆ G, 0 < D.card → D.card ≤ 2 →
      ∃ i : ℕ, i ∉ D.biUnion id ∧
        A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card + D.card := by
  intro G D hd hd0 hd2
  have sub : D ⊆ A := hd.trans (filter_subset _ _)
  have hc := card_sdiff_of_subset sub
  have hem : ∅ ∈ A \ D := mem_sdiff.mpr ⟨he, fun h =>
    (mem_filter.mp (hd h)).2.1.ne_empty rfl⟩
  have hn : A \ D ≠ {∅} := by
    intro h
    rw [h,card_singleton] at hc
    omega
  have closed : ∀ X ∈ A \ D, ∀ Y ∈ A \ D, X ∪ Y ∈ A \ D := by
    intro X hx Y hy
    obtain ⟨hxA,hxD⟩ := mem_sdiff.mp hx
    obtain ⟨hyA,hyD⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hu X hxA Y hyA, fun h => ?_⟩
    rcases (mem_filter.mp (hd h)).2.2 X hxA Y hyA rfl with e | e
    · exact hxD (e.symm ▸ h)
    · exact hyD (e.symm ▸ h)
  obtain ⟨i,hi⟩ := least _ sdiff_subset hem hn closed (by omega)
  have hs : (A \ D).filter (fun X => i ∈ X) ⊆ A.filter (fun X => i ∈ X) :=
    filter_subset_filter _ sdiff_subset
  have hle := card_le_card hs
  refine ⟨i, ?_, by omega⟩
  intro hym
  obtain ⟨X,hX,hiX⟩ := mem_biUnion.mp hym
  have hlt := card_lt_card (show (A \ D).filter (fun X => i ∈ X) ⊂
      A.filter (fun X => i ∈ X) from ⟨hs, fun h =>
        (mem_sdiff.mp (mem_filter.mp (h (mem_filter.mpr ⟨sub hX,hiX⟩))).1).2 hX⟩)
  have := bad i
  omega


lemma critical_cover {A : Finset (Finset ℕ)} (he : ∅ ∈ A) (hne : A ≠ {∅})
    (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (bad : ∀ i : ℕ, 2 * (A.filter (fun X => i ∈ X)).card < A.card)
    (least : ∀ B ⊆ A, ∅ ∈ B → B ≠ {∅} → (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
      B.card < A.card → ∃ i : ℕ, B.card ≤ 2 * (B.filter (fun X => i ∈ X)).card) :
    let G := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    let F := (A.biUnion id).filter (fun i => 2 * (A.filter (fun X => i ∈ X)).card + 1 = A.card)
    Odd A.card ∧ ∃ C ⊆ G, 3 ≤ C.card ∧ F ⊆ C.biUnion id ∧
      (∀ D ⊆ G, F ⊆ D.biUnion id → C.card ≤ D.card) ∧
      (∀ X ∈ C, ∃ i ∈ F, i ∈ X ∧ ∀ Y ∈ C, i ∈ Y → Y = X) := by
  intro G F
  have size := plentiful he hne hu bad
  have step := after_delete he hu size bad least
  have cover : F ⊆ G.biUnion id := (filter_subset _ _).trans (generator_cover A)
  have ge : G.Nonempty := by
    have hx : ¬ A ⊆ {∅} := fun h => hne (Subset.antisymm h (singleton_subset_iff.mpr he))
    obtain ⟨X,hx,hx0⟩ := Finset.not_subset.mp hx
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mt mem_singleton.mpr hx0)
    obtain ⟨Y,hy,_⟩ := mem_biUnion.mp (generator_cover A
      (show i ∈ A.biUnion id from mem_biUnion.mpr ⟨X,hx,hi⟩))
    exact ⟨Y,hy⟩
  obtain ⟨U,huG⟩ := ge
  obtain ⟨z,_,hz⟩ := step {U} (singleton_subset_iff.mpr huG) (by simp) (by simp)
  rw [card_singleton] at hz
  have odd : A.card = 2 * (A.filter (fun X => z ∈ X)).card + 1 := by
    have := bad z
    omega
  have toF (i : ℕ) (hi : A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card + 2) :
      i ∈ F := by
    have := bad i
    have hp : 0 < (A.filter (fun X => i ∈ X)).card := by omega
    obtain ⟨X,hX,hiX⟩ := filter_nonempty_iff.mp (card_pos.mp hp)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨X,hX,hiX⟩, by omega⟩
  have zF := toF z (by omega)
  let choices := G.powerset.filter fun C => F ⊆ C.biUnion id
  have ex : choices.Nonempty := ⟨G, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, cover⟩⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image choices Finset.card ex
  obtain ⟨hc,fc⟩ := mem_filter.mp hC
  have cg := mem_powerset.mp hc
  have minC (D) (hd : D ⊆ G) (fd : F ⊆ D.biUnion id) : C.card ≤ D.card :=
    hmin D (mem_filter.mpr ⟨mem_powerset.mpr hd,fd⟩)
  have big : 3 ≤ C.card := by
    obtain ⟨X,hX,_⟩ := mem_biUnion.mp (fc zF)
    by_contra! h
    obtain ⟨i,hi,hle⟩ := step C cg (card_pos.mpr ⟨X,hX⟩) (by omega)
    exact hi (fc (toF i (by omega)))
  refine ⟨⟨_,odd⟩, C, cg, big, fc, minC, ?_⟩
  intro X hX
  have miss : ¬ F ⊆ (C.erase X).biUnion id := by
    intro h
    exact (Nat.not_le_of_lt (card_lt_card (erase_ssubset hX)))
      (minC _ ((erase_subset _ _).trans cg) h)
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp miss
  have alone (Y) (hy : Y ∈ C) (hiy : i ∈ Y) : Y = X :=
    Classical.byContradiction fun h => hi' (mem_biUnion.mpr ⟨Y,mem_erase.mpr ⟨h,hy⟩,hiy⟩)
  obtain ⟨Y,hy,hiy⟩ := mem_biUnion.mp (fc hi)
  exact ⟨i,hi,alone Y hy hiy ▸ (show i ∈ Y from hiy),alone⟩


lemma cube_estimate {A C : Finset (Finset ℕ)} (he : ∅ ∈ A)
    (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (bad : ∀ i : ℕ, 2 * (A.filter (fun X => i ∈ X)).card < A.card)
    (sub : C ⊆ A) (big : 3 ≤ C.card)
    (priv : ∀ X ∈ C, ∃ i ∈ X, ∀ Y ∈ C, i ∈ Y → Y = X) :
    let B := C.powerset.image (fun D => D.biUnion id)
    let E := A \ B
    B ⊆ A ∧ B.card = 2 ^ C.card ∧ 2 ^ C.card + 3 ≤ A.card ∧
      ∀ i ∈ C.biUnion id, 2 * (E.filter (fun X => i ∈ X)).card < E.card := by
  intro B E
  have reflect {D L : Finset (Finset ℕ)} (hd : D ⊆ C) (hl : L ⊆ C)
      (h : D.biUnion id ⊆ L.biUnion id) : D ⊆ L := by
    intro X hx
    obtain ⟨i,hi,alone⟩ := priv X (hd hx)
    obtain ⟨Y,hy,hiy⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨X,hx,hi⟩))
    exact alone Y (hl hy) hiy ▸ hy
  have inj : Set.InjOn (fun D : Finset (Finset ℕ) => D.biUnion id) ↑C.powerset := by
    intro D hd L hl h
    have hdl : D.biUnion id = L.biUnion id := h
    exact Subset.antisymm
      (reflect (mem_powerset.mp hd) (mem_powerset.mp hl) hdl.subset)
      (reflect (mem_powerset.mp hl) (mem_powerset.mp hd) hdl.symm.subset)
  have count : B.card = 2 ^ C.card := (card_image_of_injOn inj).trans (card_powerset C)
  have closed (D : Finset (Finset ℕ)) (hd : D ⊆ C) : D.biUnion id ∈ A := by
    induction D using Finset.induction_on with
    | empty => simpa using he
    | @insert X D _ ih =>
      rw [biUnion_insert]
      exact hu _ (sub (hd (mem_insert_self _ _))) _
        (ih ((subset_insert _ _).trans hd))
  have ba : B ⊆ A := by
    intro X hx
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hx
    exact closed D (mem_powerset.mp hD)
  have half (i : ℕ) (hi : i ∈ C.biUnion id) :
      B.card ≤ 2 * (B.filter (fun X => i ∈ X)).card := by
    obtain ⟨X,hx,hiX⟩ := mem_biUnion.mp hi
    let f (D : Finset (Finset ℕ)) := (insert X D).biUnion id
    have ins {D : Finset (Finset ℕ)} (hd : D ∈ (C.erase X).powerset) :
        insert X D ∈ C.powerset :=
      mem_powerset.mpr (insert_subset hx ((mem_powerset.mp hd).trans (erase_subset _ _)))
    have hc : (C.erase X).powerset.card ≤ (B.filter (fun X => i ∈ X)).card := by
      apply card_le_card_of_injOn f
      · intro D hd
        exact mem_filter.mpr ⟨mem_image.mpr ⟨_,ins hd,rfl⟩,
          mem_biUnion.mpr ⟨X,mem_insert_self _ _,hiX⟩⟩
      · intro D hd L hl h
        have heq : insert X D = insert X L := inj (ins hd) (ins hl) h
        have hD : X ∉ D := fun hm => (mem_erase.mp (mem_powerset.mp hd hm)).1 rfl
        have hL : X ∉ L := fun hm => (mem_erase.mp (mem_powerset.mp hl hm)).1 rfl
        simpa only [erase_insert hD,erase_insert hL] using congrArg (fun T => T.erase X) heq
    rw [card_powerset,card_erase_of_mem hx] at hc
    rw [count, show 2 ^ C.card = 2 * 2 ^ (C.card - 1) by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ C.card)]]
    omega
  have split : E.card = A.card - B.card := card_sdiff_of_subset ba
  have rare (i : ℕ) (hi : i ∈ C.biUnion id) :
      2 * (E.filter (fun X => i ∈ X)).card < E.card := by
    have hf : E.filter (fun X => i ∈ X) = A.filter (fun X => i ∈ X) \
        B.filter (fun X => i ∈ X) := by
      ext
      simp [E]
      tauto
    rw [hf, card_sdiff_of_subset (filter_subset_filter _ ba)]
    have hle := card_le_card (filter_subset_filter (fun X => i ∈ X) ba)
    have := half i hi
    have := bad i
    omega
  refine ⟨ba, count, ?_, rare⟩
  obtain ⟨X,hx⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨i,hi,_⟩ := priv X hx
  have hiT : i ∈ C.biUnion id := mem_biUnion.mpr ⟨X,hx,hi⟩
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < E.card by have := rare i hiT; omega)
  obtain ⟨hyA,hyB⟩ := mem_sdiff.mp hy
  have hit : ∃ j ∈ C.biUnion id, (E.filter (fun X => j ∈ X)).Nonempty := by
    by_cases h : Y ⊆ C.biUnion id
    · have hn : Y ≠ ∅ := fun e => hyB (mem_image.mpr
        ⟨∅,mem_powerset.mpr (empty_subset _),by simp [e]⟩)
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hn
      exact ⟨j,h hj,Y,mem_filter.mpr ⟨hy,hj⟩⟩
    · have no : X ∪ Y ∉ B := by
        intro hw
        obtain ⟨D,hD,hd⟩ := mem_image.mp hw
        apply h
        intro j hj
        have h' : j ∈ D.biUnion id := by rw [show D.biUnion id = X ∪ Y from hd]; exact mem_union_right _ hj
        obtain ⟨Z,hz,hjz⟩ := mem_biUnion.mp h'
        exact mem_biUnion.mpr ⟨Z,mem_powerset.mp hD hz,hjz⟩
      exact ⟨i,hiT,X ∪ Y,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hu _ (sub hx) _ hyA,no⟩,mem_union_left _ hi⟩⟩
  obtain ⟨j,hj,hj'⟩ := hit
  have := rare j hj
  have := card_pos.mpr hj'
  omega

-- G consists of the nonempty union-irreducibles. F is the set of
-- points exactly one count short after doubling. C is a smallest
-- cover of F by members of G, B the cube of unions, and E the rest.
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), ∅ ∈ A → (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → Odd A.card →
    let G := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    let F := (A.biUnion id).filter (fun i => 2 * (A.filter (fun X => i ∈ X)).card + 1 = A.card)
    ∀ C ⊆ G, C.card = 3 → F ⊆ C.biUnion id →
      (∀ D ⊆ G, F ⊆ D.biUnion id → C.card ≤ D.card) →
      (∀ X ∈ C, ∃ i ∈ F, i ∈ X ∧ ∀ Y ∈ C, i ∈ Y → Y = X) →
      let B := C.powerset.image (fun D => D.biUnion id)
      let E := A \ B
      B ⊆ A → B.card = 2 ^ C.card → 2 ^ C.card + 3 ≤ A.card →
      (∀ i ∈ C.biUnion id, 2 * (E.filter (fun X => i ∈ X)).card < E.card) →
      ∃ i : ℕ, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), ∅ ∈ A → (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → Odd A.card →
    let G := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    let F := (A.biUnion id).filter (fun i => 2 * (A.filter (fun X => i ∈ X)).card + 1 = A.card)
    ∀ C ⊆ G, 4 ≤ C.card → F ⊆ C.biUnion id →
      (∀ D ⊆ G, F ⊆ D.biUnion id → C.card ≤ D.card) →
      (∀ X ∈ C, ∃ i ∈ F, i ∈ X ∧ ∀ Y ∈ C, i ∈ Y → Y = X) →
      let B := C.powerset.image (fun D => D.biUnion id)
      let E := A \ B
      B ⊆ A → B.card = 2 ^ C.card → 2 ^ C.card + 3 ≤ A.card →
      (∀ i ∈ C.biUnion id, 2 * (E.filter (fun X => i ∈ X)).card < E.card) →
      ∃ i : ℕ, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

lemma sharp_bound (h₃ : H1) (h₄ : H2) (A : Finset (Finset ℕ))
    (he : ∅ ∈ A) (hne : A ≠ {∅}) (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ i : ℕ, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_contra! bad
    have least (B) (sub : B ⊆ A) (e : ∅ ∈ B) (ne : B ≠ {∅})
        (u : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) (lt : B.card < A.card) :
        ∃ i : ℕ, B.card ≤ 2 * (B.filter (fun X => i ∈ X)).card :=
      ih B ⟨sub, fun h => (not_le_of_gt lt) (card_le_card h)⟩ e ne u
    obtain ⟨odd,C,hc,big,cov,minC,priv⟩ := critical_cover he hne hu bad least
    have p (X) (hx : X ∈ C) : ∃ i ∈ X, ∀ Y ∈ C, i ∈ Y → Y = X := by
      obtain ⟨i,_,hix,hi⟩ := priv X hx
      exact ⟨i,hix,hi⟩
    obtain ⟨sub,cnt,size,rare⟩ := cube_estimate he hu bad (hc.trans (filter_subset _ _)) big p
    have good : ∃ i : ℕ, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card := by
      rcases big.eq_or_lt with eq | lt
      · exact h₃ A he hu odd C hc eq.symm cov minC priv sub cnt size rare
      · exact h₄ A he hu odd C hc lt cov minC priv sub cnt size rare
    obtain ⟨i,hi⟩ := good
    exact (not_le_of_gt (bad i)) hi

lemma sharp_all (h₃ : H1) (h₄ : H2) (A : Finset (Finset ℕ))
    (hne : A ≠ {∅}) (hu : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ i : ℕ, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card := by
  by_cases he : ∅ ∈ A
  · exact sharp_bound h₃ h₄ A he hne hu
  by_cases h0 : A = ∅
  · exact ⟨0, by simp [h0]⟩
  have ne : insert ∅ A ≠ ({∅} : Finset (Finset ℕ)) := by
    intro h
    have hh := congrArg Finset.card h
    rw [card_insert_of_notMem he,card_singleton] at hh
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    omega
  have closed : ∀ X ∈ insert ∅ A, ∀ Y ∈ insert ∅ A, X ∪ Y ∈ insert ∅ A := by
    intro X hx Y hy
    rcases mem_insert.mp hx with rfl | hx
    · simpa using hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [union_empty]; exact mem_insert_of_mem hx
    exact mem_insert_of_mem (hu X hx Y hy)
  obtain ⟨i,hi⟩ := sharp_bound h₃ h₄ _ (mem_insert_self _ _) ne closed
  rw [card_insert_of_notMem he,filter_insert,if_neg (notMem_empty i)] at hi
  exact ⟨i,by omega⟩

theorem main : H1 → H2 → type_of% @Constant6a.c6a_eq_half := by
  intro h₃ h₄
  let S := {c : ℝ | ∀ A : Finset (Finset ℕ), A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    ∃ i : ℕ, c * A.card ≤ (A.filter (fun X => i ∈ X)).card}
  have attained : (1/2 : ℝ) ∈ S := by
    intro A hne hu
    obtain ⟨i,hi⟩ := sharp_all h₃ h₄ A hne hu
    refine ⟨i,?_⟩
    have hh : (A.card : ℝ) ≤ 2 * (A.filter (fun X => i ∈ X)).card := by exact_mod_cast hi
    linarith
  have up (c : ℝ) (hc : c ∈ S) : c ≤ 1/2 := by
    let T : Finset (Finset ℕ) := {∅, {0}}
    obtain ⟨i,hi⟩ := hc T (by decide) (by decide)
    have hle : (T.filter (fun X => i ∈ X)).card ≤ 1 := by
      have hsub : T.filter (fun X => i ∈ X) ⊆ ({ {0} } : Finset (Finset ℕ)) := by
        intro X hx
        obtain ⟨hx,hix⟩ := mem_filter.mp hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (notMem_empty _ hix).elim
        · exact hx
      simpa using card_le_card hsub
    rw [show T.card = 2 by decide] at hi
    norm_num at hi
    have ht : ((T.filter (fun X => i ∈ X)).card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  change sSup S = 1/2
  exact le_antisymm (csSup_le ⟨_,attained⟩ up) (le_csSup ⟨_,up⟩ attained)

end OMA.R_Constant6a_c6a_eq_half_R2
