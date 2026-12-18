import OMAStatements.S_mo_445343

universe u v w

open CategoryTheory OMA.S_mo_445343 Set

private theorem uniformDepth (D : Word → Prop) (hD : ∀ a, ∃ n, D (pathPrefix a n)) :
    ∃ N : ℕ, ∀ a : Fin N → Bool, ∃ n : Fin (N + 1), D (shortPrefix a n) := by
  classical
  letI : TopologicalSpace Bool := ⊥
  haveI : DiscreteTopology Bool := ⟨rfl⟩
  choose length hit using hD
  let cylinder (a : ℕ → Bool) : Set (ℕ → Bool) :=
    (Set.Iio (length a)).pi (fun i => {a i})
  have hopen (a : ℕ → Bool) : IsOpen (cylinder a) :=
    isOpen_set_pi (Set.finite_Iio _) (fun _ _ => isOpen_discrete _)
  have hcover : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ a, cylinder a := by
    intro a _
    exact Set.mem_iUnion.mpr ⟨a, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover cylinder hopen hcover
  refine ⟨T.sup length, fun a => ?_⟩
  let extended (i : ℕ) : Bool := if hi : i < T.sup length then a ⟨i, hi⟩ else false
  obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ extended))
  have hle : length b ≤ T.sup length := Finset.le_sup hb
  refine ⟨⟨length b, Nat.lt_succ_of_le hle⟩, ?_⟩
  have heq : shortPrefix a ⟨length b, Nat.lt_succ_of_le hle⟩ = pathPrefix b (length b) := by
    refine congrArg (Sigma.mk (length b)) (funext fun i => ?_)
    have hlt : i.val < T.sup length := Nat.lt_of_lt_of_le i.isLt hle
    change a ⟨i.val, hlt⟩ = b i.val
    have h := hab i.val i.isLt
    change extended i.val = b i.val at h
    simpa only [extended, dif_pos hlt] using h
  rw [heq]
  exact hit b

variable {C : Type u} [Category.{v} C] {X : C} {J : GrothendieckTopology C}

private def inFiber (p : GrothendieckTopology.Point.{w} J) (x : p.fiber.obj X)
    (S : Sieve X) : Prop :=
  ∃ (Y : C) (f : Y ⟶ X), S f ∧ ∃ y : p.fiber.obj Y, p.fiber.map f y = x

private theorem inFiber_inter (p : GrothendieckTopology.Point.{w} J) (x : p.fiber.obj X)
    {S T : Sieve X} (hs : inFiber p x S) (ht : inFiber p x T) :
    inFiber p x (S ⊓ T) := by
  obtain ⟨Y, f, hf, y, hy⟩ := hs
  obtain ⟨Z, g, hg, z, hz⟩ := ht
  let fy := CategoryOfElements.homMk ⟨Y, y⟩ ⟨X, x⟩ f hy
  let gz := CategoryOfElements.homMk ⟨Z, z⟩ ⟨X, x⟩ g hz
  obtain ⟨U, l, r, e⟩ := IsCofiltered.cospan fy gz
  have he : l.val ≫ f = r.val ≫ g := congrArg Subtype.val e
  refine ⟨U.1, l.val ≫ f, ⟨S.downward_closed hf l.val, ?_⟩, U.2, ?_⟩
  · rw [he]
    exact T.downward_closed hg r.val
  · rw [p.fiber.map_comp]
    exact (congrArg (p.fiber.map f) l.property).trans hy

private theorem inFiber_finite (p : GrothendieckTopology.Point.{w} J) (x : p.fiber.obj X)
    {ι : Type*} (S : ι → Sieve X) (T : Finset ι)
    (h : ∀ i ∈ T, inFiber p x (S i)) :
    ∃ (Y : C) (f : Y ⟶ X), (∀ i ∈ T, S i f) ∧ ∃ y : p.fiber.obj Y, p.fiber.map f y = x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨X, 𝟙 X, by simp, x, by simp⟩
  | @insert i T hi ih =>
    let common : Sieve X :=
      { arrows := fun _ f => ∀ k ∈ T, S k f
        downward_closed := fun hf g k hk => (S k).downward_closed (hf k hk) g }
    have ht : inFiber p x common := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    obtain ⟨Y, f, ⟨hf, ht⟩, y, hy⟩ :=
      inFiber_inter p x (h i (Finset.mem_insert_self i T)) ht
    exact ⟨Y, f, fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hf
      · exact ht k hk, y, hy⟩

private theorem constantAtPoint (B : Word → Sieve X) (hB : IsBar J B)
    (p : GrothendieckTopology.Point.{w} J) (x : p.fiber.obj X) (a : ℕ → Bool) :
    ∃ n, inFiber p x (B (pathPrefix a n)) := by
  classical
  let emptyStage : Sieve X :=
    { arrows := fun Y _ => (⊥ : Sieve Y) ∈ J Y
      downward_closed := fun hf g => J.pullback_stable g hf }
  let path : Path J X :=
    { bit := fun i b => if a i = b then ⊤ else emptyStage
      closed := fun i b Y f hf => by
        by_cases he : a i = b
        · simp [he]
        · simp only [he, if_false] at hf ⊢
          exact J.transitive hf ⊥ (fun _ _ hg => hg)
      total := fun i => by
        cases ha : a i <;> simpa [ha] using J.top_mem X
      disjoint := fun i Y f hf ht => by
        cases ha : a i
        · simpa [ha, emptyStage] using ht
        · simpa [ha, emptyStage] using hf }
  obtain ⟨Y, f, ⟨⟨n, s⟩, hs, hp⟩, y, hy⟩ :=
    p.jointly_surjective _ (hB (𝟙 X) path) x
  have e : s = fun i : Fin n => a i.val := by
    funext i
    by_contra hne
    have hh : a i.val ≠ s i := Ne.symm hne
    have he : (⊥ : Sieve Y) ∈ J Y := by simpa [path, hh, emptyStage] using hp i
    obtain ⟨_, _, hfalse, _, _⟩ := p.jointly_surjective _ he y
    exact hfalse
  subst s
  exact ⟨n, Y, f, by simpa [Sieve.pullback, pathPrefix] using hs, y, hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_445343.main := by
  intro C _ X J hpoints B hB
  classical
  obtain ⟨P, hsmall, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty J
  letI : ObjectProperty.Small P := hsmall
  let R := finiteSubcover B
  let I := Σ Y : C, {f : Y ⟶ X // R f}
  let g (i : I) : i.1 ⟶ X := i.2.val
  apply J.superset_covering (S := Sieve.ofArrows _ g)
  · rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => i.2.property
  · apply (hP.jointly_reflect_ofArrows_mem_of_small g).mpr
    intro p x
    let D (s : Word) := inFiber p.obj x (B s)
    have hD (a : ℕ → Bool) : ∃ n, D (pathPrefix a n) :=
      constantAtPoint B hB p.obj x a
    obtain ⟨N, hN⟩ := uniformDepth D hD
    choose n hn using hN
    obtain ⟨Y, f, hf, y, hy⟩ := inFiber_finite p.obj x
      (fun a => B (shortPrefix a (n a))) Finset.univ (fun a _ => hn a)
    exact ⟨⟨Y, f, N, fun a => ⟨n a, hf a (Finset.mem_univ a)⟩⟩, y, hy⟩
