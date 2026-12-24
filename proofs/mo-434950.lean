import OMAStatements.S_mo_434950

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_434950

namespace MO434950

/-! ## Operations up to relabelling -/

/-- `y` is a relabelling of `x`. -/
def R (O : Operad) {A B : Type} [Finite A] [Finite B] (x : O.ops A) (y : O.ops B) : Prop :=
  ∃ e : A ≃ B, y = O.map e x

variable {O : Operad}

theorem R.of_map {A B : Type} [Finite A] [Finite B] (e : A ≃ B) (x : O.ops A) :
    R O x (O.map e x) :=
  ⟨e, rfl⟩

theorem R.symm' {A B : Type} [Finite A] [Finite B] {x : O.ops A} {y : O.ops B}
    (h : R O x y) : R O y x := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, by rw [← O.map_trans, Equiv.self_trans_symm, O.map_refl]⟩

theorem R.trans' {A B C : Type} [Finite A] [Finite B] [Finite C] {x : O.ops A} {y : O.ops B}
    {z : O.ops C} (h₁ : R O x y) (h₂ : R O y z) : R O x z := by
  obtain ⟨e, rfl⟩ := h₁
  obtain ⟨e', rfl⟩ := h₂
  exact ⟨e.trans e', (O.map_trans e e' x).symm⟩

theorem R.eq_punit {x y : O.ops PUnit} (h : R O x y) : x = y := by
  obtain ⟨e, rfl⟩ := h
  rw [show e = Equiv.refl _ from Equiv.ext (fun _ => Subsingleton.elim _ _), O.map_refl]

theorem R.comp_right {S : Type} [Finite S] {T T' : S → Type} [∀ s, Finite (T s)]
    [∀ s, Finite (T' s)] (o : O.ops S) {p : ∀ s, O.ops (T s)} {p' : ∀ s, O.ops (T' s)}
    (h : ∀ s, R O (p s) (p' s)) : R O (O.comp o p) (O.comp o p') := by
  have h' : ∀ s, ∃ e : T s ≃ T' s, p' s = O.map e (p s) := h
  choose τ hτ using h'
  have hp : p' = fun s => O.map (τ s) (p s) := funext hτ
  subst hp
  rw [O.comp_map_right]
  exact R.of_map _ _

theorem R.comp_left {S S' : Type} [Finite S] [Finite S'] {T : S' → Type} [∀ s, Finite (T s)]
    (σ : S ≃ S') (o : O.ops S) (p : ∀ s', O.ops (T s')) :
    R O (O.comp o (fun s => p (σ s))) (O.comp (O.map σ o) p) := by
  rw [O.comp_map_left]
  exact R.of_map _ _

theorem R.comp_left_const {S S' W : Type} [Finite S] [Finite S'] [Finite W] {o : O.ops S}
    {o' : O.ops S'} (h : R O o o') (w : O.ops W) :
    R O (O.comp (T := fun _ => W) o (fun _ => w)) (O.comp (T := fun _ => W) o' (fun _ => w)) := by
  obtain ⟨σ, rfl⟩ := h
  exact R.comp_left σ o (fun _ => w)

theorem R.assoc' {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)]
    {U : (Σ s, T s) → Type} [∀ x, Finite (U x)] (o : O.ops S) (p : ∀ s, O.ops (T s))
    (q : ∀ x, O.ops (U x)) :
    R O (O.comp o (fun s => O.comp (p s) (fun t => q ⟨s, t⟩))) (O.comp (O.comp o p) q) := by
  rw [O.assoc]
  exact R.of_map _ _

theorem R.comp_unit' {S : Type} [Finite S] (o : O.ops S) :
    R O o (O.comp o (fun _ => O.unit)) := by
  rw [O.comp_unit]
  exact R.of_map _ _

theorem R.unit_comp' {T : Type} [Finite T] (p : O.ops T) :
    R O p (O.comp (T := fun _ => T) O.unit (fun _ => p)) := by
  rw [O.unit_comp]
  exact R.of_map _ _

theorem R.empty_comp {S : Type} [Finite S] [IsEmpty S] {T : S → Type} [∀ s, Finite (T s)]
    (o : O.ops S) (p : ∀ s, O.ops (T s)) : R O o (O.comp o p) :=
  (R.comp_unit' o).trans' (R.comp_right o (fun s => isEmptyElim s))

/-! ## Plugging constants -/

theorem ins_spec {S : Type} [Finite S] (o : O.ops S) (s : S) (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    ∃ q : ∀ s', O.ops (PLift (s' = s)),
      (∀ s' (h : s' = s), q s' = O.map (Operad.eqUnit h) O.unit) ∧
      (∀ s' (h : ¬ s' = s), q s' = O.map (Operad.neEmpty h) (c s' h)) ∧
      O.ins o s c = O.map (Operad.sigmaEqUnit s) (O.comp o q) := by
  classical
  refine ⟨fun s' => if h : s' = s then O.map (Operad.eqUnit h) O.unit
    else O.map (Operad.neEmpty h) (c s' h), ?_, ?_, ?_⟩
  · intro s' h
    exact dif_pos h
  · intro s' h
    exact dif_neg h
  · rfl

theorem ins_unary (u : O.ops PUnit) (c : ∀ s' : PUnit, s' ≠ PUnit.unit → O.ops PEmpty) :
    O.ins u PUnit.unit c = u := by
  obtain ⟨q, hq1, -, hq⟩ := ins_spec u PUnit.unit c
  apply R.eq_punit
  rw [hq]
  refine (((R.comp_unit' u).trans' (R.comp_right u (fun s' => ?_))).trans' (R.of_map _ _)).symm'
  rw [hq1 s' (Subsingleton.elim _ _)]
  exact R.of_map _ _

theorem ins_map {S S' : Type} [Finite S] [Finite S'] (σ : S ≃ S') (o : O.ops S) (s' : S')
    (c : ∀ x : S', x ≠ s' → O.ops PEmpty) :
    ∃ c' : ∀ x : S, x ≠ σ.symm s' → O.ops PEmpty, O.ins (O.map σ o) s' c = O.ins o (σ.symm s') c' := by
  refine ⟨fun x hx => c (σ x) (fun h => hx (by rw [← h, Equiv.symm_apply_apply])), ?_⟩
  obtain ⟨q, hq1, hq2, hq⟩ := ins_spec (O.map σ o) s' c
  obtain ⟨r, hr1, hr2, hr⟩ := ins_spec o (σ.symm s')
    (fun x hx => c (σ x) (fun h => hx (by rw [← h, Equiv.symm_apply_apply])))
  apply R.eq_punit
  rw [hq, hr]
  refine ((R.of_map _ _).symm'.trans' ?_).trans' (R.of_map _ _)
  refine (R.comp_left σ o q).symm'.trans' (R.comp_right o (fun x => ?_))
  by_cases hx : x = σ.symm s'
  · have h' : σ x = s' := by rw [hx, Equiv.apply_symm_apply]
    rw [hq1 _ h', hr1 _ hx]
    exact (R.of_map _ _).symm'.trans' (R.of_map _ _)
  · have h' : ¬ σ x = s' := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
    rw [hq2 _ h', hr2 _ hx]
    exact (R.of_map _ _).symm'.trans' (R.of_map _ _)

/-- The constants for the outer operation: plug the given constants into `p s'`. -/
noncomputable def plugAll {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)]
    (p : ∀ s, O.ops (T s)) (s : S) (t : T s) (c : ∀ x : (Σ s, T s), x ≠ ⟨s, t⟩ → O.ops PEmpty)
    (s' : S) (h : s' ≠ s) : O.ops PEmpty :=
  haveI : IsEmpty (Σ _ : T s', PEmpty.{1}) := ⟨fun x => x.2.elim⟩
  O.map (Equiv.equivPEmpty _) (O.comp (T := fun _ => PEmpty.{1}) (p s')
    (fun t' => c ⟨s', t'⟩ (fun h' => h (congrArg Sigma.fst h'))))

/-- The constants for the inner operation. -/
def restrictC {S : Type} {T : S → Type} (s : S) (t : T s)
    (c : ∀ x : (Σ s, T s), x ≠ ⟨s, t⟩ → O.ops PEmpty) (t' : T s) (h : t' ≠ t) : O.ops PEmpty :=
  c ⟨s, t'⟩ (fun h' => h (sigma_mk_injective h'))

theorem ins_comp {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)] (o : O.ops S)
    (p : ∀ s, O.ops (T s)) (s : S) (t : T s) (c : ∀ x : (Σ s, T s), x ≠ ⟨s, t⟩ → O.ops PEmpty) :
    O.ins (O.comp o p) ⟨s, t⟩ c =
      O.mul (O.ins o s (plugAll p s t c)) (O.ins (p s) t (restrictC s t c)) := by
  obtain ⟨q, hq1, hq2, hq⟩ := ins_spec (O.comp o p) ⟨s, t⟩ c
  obtain ⟨r₁, hr1, hr2, hr⟩ := ins_spec o s (plugAll p s t c)
  obtain ⟨r₂, hs1, hs2, hs⟩ := ins_spec (p s) t (restrictC s t c)
  have hR1 : R O (O.comp o r₁) (O.ins o s (plugAll p s t c)) := by
    rw [hr]
    exact R.of_map _ _
  apply R.eq_punit
  rw [hq, Operad.mul]
  refine (R.of_map _ _).symm'.trans' ((R.assoc' o p q).symm'.trans' ?_)
  refine (R.comp_right o (fun s' => ?_)).trans' ((R.assoc' o r₁ (fun _ => O.ins (p s) t (restrictC s t c))).trans'
    ((R.comp_left_const hR1 _).trans' (R.of_map _ _)))
  by_cases hs' : s' = s
  · subst s'
    have hL : R O (O.comp (p s) (fun t' => q ⟨s, t'⟩)) (O.ins (p s) t (restrictC s t c)) := by
      rw [hs]
      refine (R.comp_right (p s) (fun t' => ?_)).trans' (R.of_map _ _)
      by_cases ht : t' = t
      · subst t'
        rw [hq1 _ rfl, hs1 _ rfl]
        exact (R.of_map _ _).symm'.trans' (R.of_map _ _)
      · have hne : ¬ (⟨s, t'⟩ : Σ s, T s) = ⟨s, t⟩ := fun h' => ht (sigma_mk_injective h')
        rw [hq2 _ hne, hs2 _ ht]
        exact (R.of_map _ _).symm'.trans' (R.of_map _ _)
    refine hL.trans' ?_
    rw [hr1 s rfl]
    exact (R.unit_comp' _).trans' (R.comp_left_const (R.of_map _ _) _)
  · have hL : R O (O.comp (p s') (fun t' => q ⟨s', t'⟩)) (plugAll p s t c s' hs') := by
      refine (R.comp_right (T' := fun _ => PEmpty.{1})
        (p' := fun t' => c ⟨s', t'⟩ (fun h' => hs' (congrArg Sigma.fst h'))) (p s') (fun t' => ?_)).trans'
        (R.of_map _ _)
      have hne : ¬ (⟨s', t'⟩ : Σ s, T s) = ⟨s, t⟩ := fun h' => hs' (congrArg Sigma.fst h')
      rw [hq2 _ hne]
      exact (R.of_map _ _).symm'
    refine hL.trans' ?_
    rw [hr2 s' hs']
    exact (R.empty_comp _ _).trans' (R.comp_left_const (R.of_map _ _) _)

/-! ## Algebras -/

section Alg

variable {D : Type 1} [Category.{0} D] [HasFiniteCoproducts D]

theorem act_ι_unit (A : Alg O D) :
    Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act O.unit = 𝟙 A.X := by
  rw [A.act_unit, Limits.Sigma.ι_desc]

theorem act_ι_map (A : Alg O D) {S S' : Type} [Finite S] [Finite S'] (σ : S ≃ S') (o : O.ops S)
    (s' : S') : Limits.Sigma.ι (fun _ : S' => A.X) s' ≫ A.act (O.map σ o) =
      Limits.Sigma.ι (fun _ : S => A.X) (σ.symm s') ≫ A.act o := by
  rw [A.act_map, Limits.Sigma.ι_desc_assoc]

theorem act_ι_comp (A : Alg O D) {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)]
    (o : O.ops S) (p : ∀ s, O.ops (T s)) (s : S) (t : T s) :
    Limits.Sigma.ι (fun _ : (Σ s, T s) => A.X) ⟨s, t⟩ ≫ A.act (O.comp o p) =
      Limits.Sigma.ι (fun _ : T s => A.X) t ≫ A.act (p s) ≫ Limits.Sigma.ι (fun _ : S => A.X) s ≫
        A.act o := by
  rw [A.act_comp, Limits.Sigma.ι_desc_assoc]
  simp only [Category.assoc]

/-- The endomorphism by which a unary operation acts. -/
noncomputable def phi (A : Alg O D) (u : O.ops PUnit) : A.X ⟶ A.X :=
  Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act u

theorem phi_ins (A : Alg O D) {S : Type} [Finite S] (o : O.ops S) (s : S)
    (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    phi A (O.ins o s c) = Limits.Sigma.ι (fun _ : S => A.X) s ≫ A.act o := by
  obtain ⟨q, hq1, -, hq⟩ := ins_spec o s c
  rw [phi, hq, act_ι_map]
  rw [show (Operad.sigmaEqUnit s).symm PUnit.unit = ⟨s, ⟨rfl⟩⟩ from rfl, act_ι_comp, hq1 s rfl,
    ← Category.assoc, act_ι_map]
  rw [show (Operad.eqUnit (rfl : s = s)).symm ⟨rfl⟩ = PUnit.unit from rfl, act_ι_unit,
    Category.id_comp]

theorem phi_mul (A : Alg O D) (u v : O.ops PUnit) : phi A (O.mul u v) = phi A v ≫ phi A u := by
  rw [phi, Operad.mul, act_ι_map]
  rw [show (Equiv.sigmaPUnit PUnit).symm PUnit.unit = ⟨PUnit.unit, PUnit.unit⟩ from rfl, act_ι_comp]
  simp only [phi, Category.assoc]

theorem const_avail
    (h1 : IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1)
    {S : Type} [Finite S] (o : O.ops S) (s : S) : Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty) := by
  by_cases he : IsEmpty (O.ops PEmpty)
  · have := (Nat.card_eq_one_iff_unique.mp (h1 he S ⟨o⟩)).1
    exact ⟨fun s' hs' => absurd (Subsingleton.elim s' s) hs'⟩
  · obtain ⟨c0⟩ := not_isEmpty_iff.mp he
    exact ⟨fun _ _ => c0⟩

theorem act_ι_trivial
    (h1 : IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1)
    (h2 : ∀ (N : Type) [Monoid N] (h : O.ops PUnit → N), h O.unit = 1 →
          (∀ u v, h (O.mul u v) = h u * h v) →
          (∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
            h (O.ins o s c) = h (O.ins o s c')) →
          ∀ u, h u = 1)
    (A : Alg O D) {S : Type} [Finite S] (o : O.ops S) (s : S) :
    Limits.Sigma.ι (fun _ : S => A.X) s ≫ A.act o = 𝟙 A.X := by
  obtain ⟨c⟩ := const_avail h1 o s
  rw [← phi_ins A o s c]
  exact h2 (End A.X) (fun u => phi A u) (act_ι_unit A) (fun u v => phi_mul A u v)
    (fun S _ o s c c' => by rw [phi_ins, phi_ins]) (O.ins o s c)

/-- The trivial algebra structure: every operation acts by the fold map. -/
noncomputable def fold (X : D) : Alg O D where
  X := X
  act := fun _ => Limits.Sigma.desc (fun _ => 𝟙 X)
  act_unit := rfl
  act_map := fun σ o => by
    apply Limits.Sigma.hom_ext
    intro s'
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
  act_comp := fun o p => by
    apply Limits.Sigma.hom_ext
    intro x
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Category.id_comp]

theorem hom_comm_of_trivial
    (h1 : IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1)
    (h2 : ∀ (N : Type) [Monoid N] (h : O.ops PUnit → N), h O.unit = 1 →
          (∀ u v, h (O.mul u v) = h u * h v) →
          (∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
            h (O.ins o s c) = h (O.ins o s c')) →
          ∀ u, h u = 1)
    (A B : Alg O D) (f : A.X ⟶ B.X) {S : Type} [Finite S] (o : O.ops S) :
    A.act o ≫ f = Limits.Sigma.map (fun _ => f) ≫ B.act o := by
  apply Limits.Sigma.hom_ext
  intro s
  rw [← Category.assoc, act_ι_trivial h1 h2 A o s, Category.id_comp, Limits.Sigma.ι_map_assoc,
    act_ι_trivial h1 h2 B o s, Category.comp_id]

theorem mpr_main
    (h1 : IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1)
    (h2 : ∀ (N : Type) [Monoid N] (h : O.ops PUnit → N), h O.unit = 1 →
          (∀ u v, h (O.mul u v) = h u * h v) →
          (∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
            h (O.ins o s c) = h (O.ins o s c')) →
          ∀ u, h u = 1) :
    (Alg.forget O D).IsEquivalence := by
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro A B f g hfg
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    change f = g at hfg
    subst hfg
    rfl
  · intro A B f
    exact ⟨(⟨f, fun o => hom_comm_of_trivial h1 h2 A B f o⟩ : Alg.Hom A B), rfl⟩
  · intro X
    exact (Alg.forget O D).obj_mem_essImage (fold X)

end Alg

/-! ## The converse: counterexamples in the category of types -/

theorem full_type
    (H : ∀ (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D], (Alg.forget O D).IsEquivalence)
    (B : Alg O Type) {S : Type} [Finite S] (o : O.ops S) (s : S) :
    Limits.Sigma.ι (fun _ : S => B.X) s ≫ B.act o = 𝟙 B.X := by
  have hE := H Type
  obtain ⟨g, hg⟩ := hE.full.map_surjective (X := fold B.X) (Y := B) (𝟙 B.X)
  have hgf : Alg.Hom.f g = 𝟙 B.X := hg
  have hc := Alg.Hom.comm g o
  rw [hgf] at hc
  change Limits.Sigma.desc (fun _ => 𝟙 B.X) ≫ 𝟙 B.X =
    Limits.Sigma.map (fun _ : S => 𝟙 B.X) ≫ B.act o at hc
  rw [Category.comp_id, Limits.Sigma.map_id, Category.id_comp] at hc
  rw [← hc, Limits.Sigma.ι_desc]

theorem nonempty_of_ops (he : IsEmpty (O.ops PEmpty)) {T : Type} [Finite T] (x : O.ops T) :
    Nonempty T := by
  by_contra hT
  rw [not_nonempty_iff] at hT
  exact he.false (O.map (Equiv.equivPEmpty T) x)

theorem card_sigma_one {S : Type} {T : S → Type} [Finite S] [∀ s, Finite (T s)] (s : S) (t : T s)
    (hS : Nat.card S = 1) (hT : Nat.card (T s) = 1) : Nat.card (Σ s, T s) = 1 := by
  obtain ⟨hS1, -⟩ := Nat.card_eq_one_iff_unique.mp hS
  obtain ⟨hT1, -⟩ := Nat.card_eq_one_iff_unique.mp hT
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩, ⟨⟨s, t⟩⟩⟩
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  have ha : a = s := Subsingleton.elim a s
  have hb : b = s := Subsingleton.elim b s
  subst ha hb
  rw [Subsingleton.elim x y]

theorem sigma_one_imp {S : Type} {T : S → Type} [Finite S] [∀ s, Finite (T s)]
    (hne : ∀ s, Nonempty (T s)) (h : Nat.card (Σ s, T s) = 1) (s : S) :
    Nat.card S = 1 ∧ Nat.card (T s) = 1 := by
  obtain ⟨h1, -⟩ := Nat.card_eq_one_iff_unique.mp h
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨s⟩⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩, hne s⟩⟩
  · obtain ⟨x⟩ := hne a
    obtain ⟨y⟩ := hne b
    exact congrArg Sigma.fst (Subsingleton.elim (⟨a, x⟩ : Σ s, T s) ⟨b, y⟩)
  · exact sigma_mk_injective (Subsingleton.elim (⟨s, x⟩ : Σ s, T s) ⟨s, y⟩)

/-- Without constants: operations of arity at least two act by a constant map, unary ones trivially. -/
noncomputable def idemAlg (he : IsEmpty (O.ops PEmpty)) : Alg O Type where
  X := Bool
  act := @fun S _ _ => Limits.Sigma.desc
    (fun _ : S => if Nat.card S = 1 then 𝟙 Bool else TypeCat.ofHom (fun _ : Bool => false))
  act_unit := by
    apply Limits.Sigma.hom_ext
    intro u
    simp only [Limits.Sigma.ι_desc]
    rw [if_pos Nat.card_unique]
  act_map := @fun S S' _ _ σ _ => by
    apply Limits.Sigma.hom_ext
    intro s'
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    rw [Nat.card_congr σ]
  act_comp := @fun S _ T _ _ p => by
    apply Limits.Sigma.hom_ext
    rintro ⟨s, t⟩
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Category.assoc]
    have hne : ∀ s, Nonempty (T s) := fun s => nonempty_of_ops he (p s)
    by_cases hS : Nat.card S = 1 <;> by_cases hT : Nat.card (T s) = 1
    · rw [if_pos (card_sigma_one s t hS hT), if_pos hS, if_pos hT, Category.comp_id]
    · rw [if_neg (fun h => hT (sigma_one_imp hne h s).2), if_pos hS, if_neg hT, Category.comp_id]
    · rw [if_neg (fun h => hS (sigma_one_imp hne h s).1), if_neg hS, if_pos hT, Category.id_comp]
    · rw [if_neg (fun h => hS (sigma_one_imp hne h s).1), if_neg hS, if_neg hT]
      rfl

theorem part1
    (H : ∀ (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D], (Alg.forget O D).IsEquivalence) :
    IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1 := by
  rintro he S _ ⟨o⟩
  obtain ⟨s⟩ := nonempty_of_ops he o
  by_contra hS
  have key := full_type H (idemAlg he) o s
  have k2 : (TypeCat.ofHom (fun _ : Bool => false) : Bool ⟶ Bool) = 𝟙 Bool := by
    have := (Limits.Sigma.ι_desc (fun _ : S => if Nat.card S = 1 then 𝟙 Bool
      else TypeCat.ofHom (fun _ : Bool => false)) s).symm.trans key
    rw [if_neg hS] at this
    exact this
  have k3 := congrArg (fun k : Bool ⟶ Bool => k true) k2
  simp at k3

/-- The value of a character on the unary operation obtained by plugging constants. -/
noncomputable def psi {N : Type} (h : O.ops PUnit → N)
    (hca : ∀ {S : Type} [Finite S], O.ops S → ∀ s : S,
      Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty))
    {S : Type} [Finite S] (o : O.ops S) (s : S) : N :=
  h (O.ins o s (Classical.choice (hca o s)))

theorem psi_eq {N : Type} (h : O.ops PUnit → N)
    (hca : ∀ {S : Type} [Finite S], O.ops S → ∀ s : S,
      Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty))
    (hinv : ∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
      h (O.ins o s c) = h (O.ins o s c'))
    {S : Type} [Finite S] (o : O.ops S) (s : S) (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    psi h hca o s = h (O.ins o s c) :=
  hinv S o s _ c

/-- A character of the unary operations gives an algebra structure on the monoid itself. -/
noncomputable def charAlg (N : Type) [Monoid N] (h : O.ops PUnit → N)
    (hca : ∀ {S : Type} [Finite S], O.ops S → ∀ s : S,
      Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty))
    (h1 : h O.unit = 1) (hmul : ∀ u v, h (O.mul u v) = h u * h v)
    (hinv : ∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
      h (O.ins o s c) = h (O.ins o s c')) : Alg O Type where
  X := N
  act := @fun S _ o => Limits.Sigma.desc (fun s : S => TypeCat.ofHom (fun x : N => psi h hca o s * x))
  act_unit := by
    apply Limits.Sigma.hom_ext
    intro u
    cases u
    simp only [Limits.Sigma.ι_desc]
    rw [psi_eq h hca hinv O.unit PUnit.unit (fun s' hs' => absurd (Subsingleton.elim s' _) hs'),
      ins_unary, h1]
    ext x
    simp
  act_map := @fun S S' _ _ σ o => by
    apply Limits.Sigma.hom_ext
    intro s'
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    have : psi h hca (O.map σ o) s' = psi h hca o (σ.symm s') := by
      obtain ⟨c'', hc''⟩ := ins_map σ o s' (Classical.choice (hca (O.map σ o) s'))
      rw [psi_eq h hca hinv o (σ.symm s') c'']
      exact congrArg h hc''
    rw [this]
  act_comp := @fun S _ T _ o p => by
    apply Limits.Sigma.hom_ext
    rintro ⟨s, t⟩
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Category.assoc]
    have : psi h hca (O.comp o p) ⟨s, t⟩ = psi h hca o s * psi h hca (p s) t := by
      change h (O.ins (O.comp o p) ⟨s, t⟩ _) = _
      rw [ins_comp, hmul, ← psi_eq h hca hinv o s, ← psi_eq h hca hinv (p s) t]
    rw [this]
    ext x
    simp [mul_assoc]

theorem part2
    (H : ∀ (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D], (Alg.forget O D).IsEquivalence)
    (N : Type) [Monoid N] (h : O.ops PUnit → N) (h1 : h O.unit = 1)
    (hmul : ∀ u v, h (O.mul u v) = h u * h v)
    (hinv : ∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
      h (O.ins o s c) = h (O.ins o s c')) (u : O.ops PUnit) : h u = 1 := by
  have hca : ∀ {S : Type} [Finite S] (o : O.ops S) (s : S),
      Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty) := fun o s => const_avail (part1 H) o s
  have key := full_type H (charAlg N h hca h1 hmul hinv) u PUnit.unit
  have k2 : TypeCat.ofHom (fun x : N => psi h hca u PUnit.unit * x) = 𝟙 N :=
    (Limits.Sigma.ι_desc (fun s : PUnit => TypeCat.ofHom (fun x : N => psi h hca u s * x))
      PUnit.unit).symm.trans key
  have k3 := congrArg (fun k : N ⟶ N => k 1) k2
  simp only [TypeCat.ofHom_apply, mul_one, types_id_apply] at k3
  rw [psi_eq h hca hinv u PUnit.unit (fun s' hs' => absurd (Subsingleton.elim s' _) hs'),
    ins_unary] at k3
  exact k3

/-! ## The example: the endomorphism operad of `Bool` -/

theorem end_ins (o : (Operad.endOperad Bool).ops Bool) (b : Bool)
    (c : ∀ s' : Bool, s' ≠ true → (Operad.endOperad Bool).ops PEmpty)
    (hc : ∀ h, c false h = fun _ => b) :
    (Operad.endOperad Bool).ins o true c = fun w => o (fun s' => if s' then w PUnit.unit else b) := by
  obtain ⟨q, hq1, hq2, hq⟩ := ins_spec o true c
  rw [hq]
  funext w
  show o (fun s' => q s' (fun t => w ((Operad.sigmaEqUnit true) ⟨s', t⟩))) = _
  congr 1
  funext s'
  cases s'
  · rw [hq2 false (by decide), hc]
    rfl
  · rw [hq1 true rfl]
    rfl

/-- The constant family with value the Boolean constant `b`. -/
def constB (b : Bool) : ∀ s' : Bool, s' ≠ true → (Operad.endOperad Bool).ops PEmpty :=
  fun _ _ _ => b

theorem end_h2 : ∀ (N : Type) [Monoid N] (h : (Operad.endOperad Bool).ops PUnit → N),
    h (Operad.endOperad Bool).unit = 1 →
    (∀ u v, h ((Operad.endOperad Bool).mul u v) = h u * h v) →
    (∀ (S : Type) [Finite S] (o : (Operad.endOperad Bool).ops S) (s : S)
      (c c' : ∀ s' : S, s' ≠ s → (Operad.endOperad Bool).ops PEmpty),
      h ((Operad.endOperad Bool).ins o s c) = h ((Operad.endOperad Bool).ins o s c')) →
    ∀ u, h u = 1 := by
  intro N _ h h1 _ hinv u
  let o : (Operad.endOperad Bool).ops Bool := fun v => if v false then u (fun _ => v true) else v true
  have k1 : (Operad.endOperad Bool).ins o true (constB true) = u := by
    rw [end_ins o true (constB true) (fun _ => rfl)]
    rfl
  have k2 : (Operad.endOperad Bool).ins o true (constB false) = (Operad.endOperad Bool).unit := by
    rw [end_ins o false (constB false) (fun _ => rfl)]
    rfl
  rw [← k1, hinv Bool o true (constB true) (constB false), k2, h1]

end MO434950

theorem OMA.solution : type_of% @OMA.S_mo_434950.main := by
  refine ⟨fun O => ?_, ?_, ?_⟩
  · constructor
    · intro H
      exact ⟨MO434950.part1 H, fun N _ h h1 hmul hinv u => MO434950.part2 H N h h1 hmul hinv u⟩
    · rintro ⟨h1, h2⟩ D _ _
      exact MO434950.mpr_main h1 h2
  · exact ⟨⟨fun _ => true, fun _ => false, fun h => absurd (congrFun h (fun _ => true)) (by decide)⟩⟩
  · intro D _ _
    exact MO434950.mpr_main (fun he => (he.false (fun _ => true)).elim) MO434950.end_h2
