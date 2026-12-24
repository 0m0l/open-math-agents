import OMAStatements.S_mo_434950
import Mathlib

-- Credit: @pankajarm


open CategoryTheory CategoryTheory.Limits

namespace OMA.X434950

open OMA.S_mo_434950

variable {O : Operad} {D : Type 1} [Category.{0} D] [HasFiniteCoproducts D]

noncomputable def codiag (O : Operad) (X : D) : Alg O D where
  X := X
  act := fun _ => Limits.Sigma.desc (fun _ => 𝟙 X)
  act_unit := rfl
  act_map := by
    intros
    apply Limits.Sigma.hom_ext; intro j; simp
  act_comp := by
    intros
    apply Limits.Sigma.hom_ext; intro j; simp

lemma act_map_unit (A : Alg O D) {S : Type} [Finite S] (e : PUnit ≃ S) (x : S) {Y : D}
    (g : A.X ⟶ Y) : Limits.Sigma.ι (fun _ : S => A.X) x ≫ A.act (O.map e O.unit) ≫ g = g := by
  rw [A.act_map, A.act_unit]
  simp

lemma act_ins (A : Alg O D) {S : Type} [Finite S] (o : O.ops S) (s : S)
    (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act (O.ins o s c) =
      Limits.Sigma.ι (fun _ : S => A.X) s ≫ A.act o := by
  classical
  unfold Operad.ins
  rw [A.act_map, A.act_comp]
  simp only [Limits.Sigma.ι_desc_assoc]
  generalize (Operad.sigmaEqUnit s).symm PUnit.unit = x
  obtain ⟨s', ⟨h⟩⟩ := x
  subst h
  simp only [dif_pos, Category.assoc]
  exact act_map_unit A (Operad.eqUnit rfl) _ _
def Cond1 (O : Operad) : Prop :=
  IsEmpty (O.ops PEmpty) → ∀ (S : Type) [Finite S], Nonempty (O.ops S) → Nat.card S = 1

def Cond2 (O : Operad) : Prop :=
  ∀ (N : Type) [Monoid N] (h : O.ops PUnit → N), h O.unit = 1 →
    (∀ u v, h (O.mul u v) = h u * h v) →
    (∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
      h (O.ins o s c) = h (O.ins o s c')) →
    ∀ u, h u = 1

lemma exists_c (h1 : Cond1 O) {S : Type} [Finite S] (o : O.ops S) (s : S) :
    Nonempty (∀ s' : S, s' ≠ s → O.ops PEmpty) := by
  by_cases hc : Nonempty (O.ops PEmpty)
  · exact ⟨fun _ _ => hc.some⟩
  · have hS := h1 (not_nonempty_iff.mp hc) S ⟨o⟩
    rw [Nat.card_eq_one_iff_unique] at hS
    obtain ⟨hsub, _⟩ := hS
    exact ⟨fun s' hs' => absurd (Subsingleton.elim s' s) hs'⟩

lemma act_mul (A : Alg O D) (u v : O.ops PUnit) :
    Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act (O.mul u v) =
      (Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act v) ≫
        (Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act u) := by
  unfold Operad.mul
  rw [A.act_map, A.act_comp]
  simp only [Limits.Sigma.ι_desc_assoc]
  generalize (Equiv.sigmaPUnit PUnit).symm PUnit.unit = x
  obtain ⟨⟨⟩, ⟨⟩⟩ := x
  simp only [Category.assoc]

lemma act_eq_codiag (h1 : Cond1 O) (h2 : Cond2 O) (A : Alg O D) {S : Type} [Finite S]
    (o : O.ops S) : A.act o = Limits.Sigma.desc (fun _ => 𝟙 A.X) := by
  apply Limits.Sigma.hom_ext
  intro s
  obtain ⟨c⟩ := exists_c h1 o s
  rw [Limits.Sigma.ι_desc, ← act_ins A o s c]
  let h : O.ops PUnit → End A.X := fun u => Limits.Sigma.ι (fun _ : PUnit => A.X) PUnit.unit ≫ A.act u
  have := h2 (End A.X) h (by simp only [h, A.act_unit, Limits.Sigma.ι_desc]; rfl)
    (fun u v => by simp only [h, act_mul, End.mul_def])
    (fun S _ o s c c' => by simp only [h, act_ins])
    (O.ins o s c)
  exact this

lemma suff (h1 : Cond1 O) (h2 : Cond2 O) (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D] :
    (Alg.forget O D).IsEquivalence where
  faithful := ⟨fun {A B} f g hfg => by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    change f = g at hfg
    subst hfg
    rfl⟩
  full := ⟨fun {A B} g => ⟨⟨g, fun o => by
    rw [act_eq_codiag h1 h2 A o, act_eq_codiag h1 h2 B o]
    apply Limits.Sigma.hom_ext; intro s; erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc]; exact (Category.id_comp (X := A.X) (Y := B.X) g).trans (Category.comp_id (X := A.X) (Y := B.X) g).symm⟩, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨codiag O Y, ⟨Iso.refl _⟩⟩⟩
open Classical in
lemma ins_end {S : Type} [Finite S] (o : (Operad.endOperad Bool).ops S) (s : S)
    (c : ∀ s' : S, s' ≠ s → (Operad.endOperad Bool).ops PEmpty) (v : PUnit → Bool) :
    (Operad.endOperad Bool).ins o s c v =
      o (fun s' => if h : s' = s then v PUnit.unit else c s' h (fun e => e.elim)) := by
  classical
  unfold Operad.ins
  simp only [Operad.endOperad]
  congr 1
  funext s'
  by_cases h : s' = s
  · subst h
    simp only [dif_pos]
    rfl
  · simp only [dif_neg h]
    congr 1
    funext e
    exact e.elim

def U (g : Bool → Bool) : (Operad.endOperad Bool).ops PUnit := fun v => g (v PUnit.unit)

def cb (b : Bool) : ∀ s' : Bool, s' ≠ true → (Operad.endOperad Bool).ops PEmpty := fun _ _ _ => b

lemma ins_bin (op : Bool → Bool → Bool) (b : Bool) :
    (Operad.endOperad Bool).ins (S := Bool) (fun w => op (w true) (w false)) true (cb b) =
      U (fun x => op x b) := by
  funext v
  refine (ins_end _ _ _ v).trans ?_
  simp [U, cb]

lemma cond2_end : Cond2 (Operad.endOperad Bool) := by
  intro N _ h hunit _ hins u
  have hid : U id = (Operad.endOperad Bool).unit := rfl
  have e := fun (op : Bool → Bool → Bool) =>
    hins Bool (fun w => op (w true) (w false)) true (cb true) (cb false)
  simp only [ins_bin] at e
  have h1 : h (U id) = 1 := by rw [hid, hunit]
  have hnot : h (U not) = 1 := by
    have := e xor
    have a : (fun x => xor x true) = not := by funext x; cases x <;> rfl
    have b : (fun x => xor x false) = id := by funext x; cases x <;> rfl
    rw [a, b] at this; rw [this, h1]
  have htt : h (U fun _ => true) = 1 := by
    have := e or
    have a : (fun x => or x true) = fun _ => true := by funext x; cases x <;> rfl
    have b : (fun x => or x false) = id := by funext x; cases x <;> rfl
    rw [a, b] at this; rw [this, h1]
  have hff : h (U fun _ => false) = 1 := by
    have := e and
    have a : (fun x => and x true) = id := by funext x; cases x <;> rfl
    have b : (fun x => and x false) = fun _ => false := by funext x; cases x <;> rfl
    rw [a, b] at this; rw [← this, h1]
  have hu : u = U (fun x => u (fun _ => x)) := by
    funext v
    simp only [U]
  rw [hu]
  generalize (fun x => u (fun _ => x)) = g
  rcases hgt : g true <;> rcases hgf : g false
  · have : g = fun _ => false := by funext x; cases x <;> simp [hgt, hgf]
    rw [this, hff]
  · have : g = not := by funext x; cases x <;> simp [hgt, hgf]
    rw [this, hnot]
  · have : g = id := by funext x; cases x <;> simp [hgt, hgf]
    rw [this, h1]
  · have : g = fun _ => true := by funext x; cases x <;> simp [hgt, hgf]
    rw [this, htt]

lemma part2 : Nontrivial ((Operad.endOperad Bool).ops PUnit) ∧
    ∀ (D : Type 1) [Category.{0} D] [HasFiniteCoproducts D],
      (Alg.forget (Operad.endOperad Bool) D).IsEquivalence := by
  refine ⟨⟨⟨fun _ => true, fun _ => false, fun h => ?_⟩⟩, fun D _ _ => suff ?_ cond2_end D⟩
  · have := congrFun h (fun _ => true)
    exact Bool.noConfusion this
  · intro h
    exact (h.false (fun _ => true)).elim
open Classical in
noncomputable def qf (O : Operad) {S : Type} (s : S) (c : ∀ s' : S, s' ≠ s → O.ops PEmpty)
    (s' : S) : O.ops (PLift (s' = s)) :=
  if h : s' = s then O.map (Operad.eqUnit h) O.unit else O.map (Operad.neEmpty h) (c s' h)

lemma ins_eq {S : Type} [Finite S] (o : O.ops S) (s : S) (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) :
    O.ins o s c = O.map (Operad.sigmaEqUnit s) (O.comp o (qf O s c)) := rfl

lemma qf_pos {S : Type} {s s' : S} (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) (h : s' = s) :
    qf O s c s' = O.map (Operad.eqUnit h) O.unit := dif_pos h

lemma qf_neg {S : Type} {s s' : S} (c : ∀ s' : S, s' ≠ s → O.ops PEmpty) (h : ¬ s' = s) :
    qf O s c s' = O.map (Operad.neEmpty h) (c s' h) := dif_neg h

lemma equiv_eq_of_sub {X Y : Type} [Subsingleton Y] (e e' : X ≃ Y) : e = e' :=
  Equiv.ext fun _ => Subsingleton.elim _ _

lemma equiv_eq_of_empty {X Y : Type} [IsEmpty X] (e e' : X ≃ Y) : e = e' :=
  Equiv.ext fun x => isEmptyElim x

lemma map_map {X Y Z : Type} [Finite X] [Finite Y] [Finite Z] (e : X ≃ Y) (e' : Y ≃ Z)
    (o : O.ops X) : O.map e' (O.map e o) = O.map (e.trans e') o := (O.map_trans e e' o).symm

lemma map_unit_eq {X : Type} [Finite X] (e e' : X ≃ PUnit) (o : O.ops X) :
    O.map e o = O.map e' o := by rw [equiv_eq_of_sub e e']

lemma L0 (u : O.ops PUnit) (c : ∀ s' : PUnit, s' ≠ PUnit.unit → O.ops PEmpty) :
    O.ins u PUnit.unit c = u := by
  rw [ins_eq]
  have hq : qf O PUnit.unit c = fun s' => O.map (Operad.eqUnit (Subsingleton.elim s' _)) O.unit :=
    funext fun s' => qf_pos c _
  rw [hq]
  have := O.comp_map_right (T := fun _ => PUnit) u
    (fun s' => Operad.eqUnit (Subsingleton.elim s' PUnit.unit)) (fun _ => O.unit)
  rw [this, O.comp_unit, map_map, map_map, map_unit_eq _ (Equiv.refl _), O.map_refl]

lemma L1 {S S' : Type} [Finite S] [Finite S'] (σ : S ≃ S') (o : O.ops S) (s' : S')
    (c : ∀ x : S', x ≠ s' → O.ops PEmpty) :
    O.ins (O.map σ o) s' c =
      O.ins o (σ.symm s') (fun s h => c (σ s) (fun e => h (by rw [← e]; simp))) := by
  rw [ins_eq, ins_eq, O.comp_map_left]
  let τ : ∀ s : S, PLift (s = σ.symm s') ≃ PLift (σ s = s') := fun s =>
    { toFun := fun h => ⟨by rw [h.down]; simp⟩
      invFun := fun h => ⟨by rw [← h.down]; simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : (fun s => qf O s' c (σ s)) =
      fun s => O.map (τ s) (qf O (σ.symm s') (fun s h => c (σ s) (fun e => h (by rw [← e]; simp))) s) := by
    funext s
    by_cases h : s = σ.symm s'
    · have h' : σ s = s' := by rw [h]; simp
      rw [qf_pos _ h, qf_pos _ h', map_map]
      congr 1
    · have h' : ¬ σ s = s' := fun e => h (by rw [← e]; simp)
      rw [qf_neg _ h, qf_neg _ h', map_map]
      congr 1
  rw [hq, O.comp_map_right, map_map, map_map]
  exact map_unit_eq _ _ _
lemma ex_map {X Y W : Type} [Finite X] [Finite Y] [Finite W] (x : O.ops X) (y : O.ops Y)
    (w : O.ops W) (e1 : W ≃ X) (e2 : W ≃ Y) (hx : x = O.map e1 w) (hy : y = O.map e2 w) :
    ∃ τ : X ≃ Y, y = O.map τ x :=
  ⟨e1.symm.trans e2, by rw [hx, hy, map_map]; congr 1; ext; simp⟩

def emptyEquiv {S : Type} {T : S → Type} (s0 : S) (t0 : T s0) (s : S) (h : s ≠ s0) :
    (Σ t : T s, PLift ((⟨s, t⟩ : Σ s, T s) = ⟨s0, t0⟩)) ≃ PEmpty :=
  @Equiv.equivPEmpty _ ⟨fun ⟨_, ⟨e⟩⟩ => h (congrArg Sigma.fst e)⟩

lemma L2 {S : Type} [Finite S] {T : S → Type} [∀ s, Finite (T s)] (o : O.ops S)
    (p : ∀ s, O.ops (T s)) (s0 : S) (t0 : T s0)
    (c : ∀ x : (Σ s, T s), x ≠ ⟨s0, t0⟩ → O.ops PEmpty) :
    ∃ c1 c2, O.ins (O.comp o p) ⟨s0, t0⟩ c = O.mul (O.ins o s0 c1) (O.ins (p s0) t0 c2) := by
  let c2 : ∀ t : T s0, t ≠ t0 → O.ops PEmpty :=
    fun t h => c ⟨s0, t⟩ (fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2))
  let c1 : ∀ s : S, s ≠ s0 → O.ops PEmpty := fun s h =>
    O.map (emptyEquiv s0 t0 s h) (O.comp (p s) (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s, t⟩))
  refine ⟨c1, c2, ?_⟩
  rw [ins_eq, ins_eq, ins_eq]
  unfold Operad.mul
  rw [O.assoc, O.comp_map_left, O.assoc]
  have hτ' : ∀ s, ∃ τ : (Σ t : T s, PLift ((⟨s, t⟩ : Σ s, T s) = ⟨s0, t0⟩)) ≃
      (Σ _ : PLift (s = s0), PUnit),
      O.comp (qf O s0 c1 s) (fun _ => O.map (Operad.sigmaEqUnit t0) (O.comp (p s0) (qf O t0 c2))) =
        O.map τ (O.comp (p s) (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s, t⟩)) := by
    intro s
    by_cases h : s = s0
    · subst s
      let κ : ∀ t : T s0, PLift (t = t0) ≃ PLift ((⟨s0, t⟩ : Σ s, T s) = ⟨s0, t0⟩) := fun t =>
        { toFun := fun h => ⟨by rw [h.down]⟩
          invFun := fun h => ⟨eq_of_heq (Sigma.mk.inj_iff.mp h.down).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hr : (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s0, t⟩) =
          fun t => O.map (κ t) (qf O t0 c2 t) := by
        funext t
        by_cases h : t = t0
        · have h' : (⟨s0, t⟩ : Σ s, T s) = ⟨s0, t0⟩ := by rw [h]
          rw [qf_pos c h', qf_pos c2 h, map_map]
          congr 1
        · have h' : ¬ (⟨s0, t⟩ : Σ s, T s) = ⟨s0, t0⟩ :=
            fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
          rw [qf_neg c h', qf_neg c2 h, map_map]
          congr 1
      obtain ⟨e2, he2⟩ : ∃ e2, O.comp (qf O s0 c1 s0)
          (fun _ => O.map (Operad.sigmaEqUnit t0) (O.comp (p s0) (qf O t0 c2))) =
          O.map e2 (O.comp (p s0) (qf O t0 c2)) := by
        rw [qf_pos c1 rfl, O.comp_map_left, O.unit_comp, map_map, map_map]
        exact ⟨_, rfl⟩
      have hx : O.comp (p s0) (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s0, t⟩) =
          O.map (Equiv.sigmaCongrRight κ) (O.comp (p s0) (qf O t0 c2)) := by
        rw [hr, O.comp_map_right]
      exact ex_map _ _ _ _ _ hx he2
    · obtain ⟨e2, he2⟩ : ∃ e2, O.comp (qf O s0 c1 s)
          (fun _ => O.map (Operad.sigmaEqUnit t0) (O.comp (p s0) (qf O t0 c2))) =
          O.map e2 (O.comp (p s) (fun t => qf O (⟨s0, t0⟩ : Σ s, T s) c ⟨s, t⟩)) := by
        have e1 : ∀ F : PEmpty → O.ops PUnit, O.comp (c1 s h) F = O.comp (c1 s h) (fun _ => O.unit) :=
          fun F => by congr 1; funext e; exact e.elim
        rw [qf_neg c1 h, O.comp_map_left, e1, O.comp_unit, map_map, map_map]
        exact ⟨_, rfl⟩
      exact ex_map _ _ _ (Equiv.refl _) _ (O.map_refl _).symm he2
  choose τ hτ using hτ'
  have hf := funext hτ
  rw [hf, O.comp_map_right, map_map, map_map, map_map, map_map]
  exact map_unit_eq _ _ _
lemma uniq_type (hE : (Alg.forget O Type).IsEquivalence) (A : Alg O Type) {S : Type} [Finite S]
    (o : O.ops S) : A.act o = Limits.Sigma.desc (fun _ => 𝟙 A.X) := by
  obtain ⟨f, hf⟩ := (Alg.forget O Type).map_surjective (X := A) (Y := codiag O A.X) (𝟙 A.X)
  have hc := f.comm o
  have hff : f.f = 𝟙 A.X := hf
  rw [hff] at hc
  refine (Category.comp_id _).symm.trans (hc.trans ?_)
  apply Limits.Sigma.hom_ext; intro j
  simp [codiag]

lemma sub_sigma {S : Type} {T : S → Type} (hT : ∀ s, Nonempty (T s)) (s : S) :
    Subsingleton (Σ s, T s) ↔ Subsingleton S ∧ Subsingleton (T s) := by
  constructor
  · intro hs
    refine ⟨⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩⟩
    · exact congrArg Sigma.fst (Subsingleton.elim (⟨a, (hT a).some⟩ : Σ s, T s) ⟨b, (hT b).some⟩)
    · exact eq_of_heq (Sigma.mk.inj_iff.mp (Subsingleton.elim (⟨s, a⟩ : Σ s, T s) ⟨s, b⟩)).2
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ => ?_⟩
    obtain rfl := Subsingleton.elim a s
    obtain rfl := Subsingleton.elim b a
    rw [Subsingleton.elim x y]

open Classical in
noncomputable def boolAlg (O : Operad) (hne : ∀ {X : Type} [Finite X], O.ops X → Nonempty X) :
    Alg O Type where
  X := Bool
  act := fun {S} _ _ => Limits.Sigma.desc
    (fun _ => TypeCat.ofHom (fun x : Bool => if Subsingleton S then x else false))
  act_unit := by
    apply Limits.Sigma.hom_ext; intro j
    ext x
    simp only [Limits.Sigma.ι_desc, if_pos (inferInstance : Subsingleton PUnit)]
    rfl
  act_map := by
    intro S S' _ _ σ o
    apply Limits.Sigma.hom_ext; intro j
    ext x
    simp [σ.subsingleton_congr]
  act_comp := by
    intro S _ T _ o p
    apply Limits.Sigma.hom_ext; rintro ⟨s, t⟩
    ext x
    have := sub_sigma (fun s => hne (p s)) s
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    by_cases hS : Subsingleton S <;> by_cases hT : Subsingleton (T s) <;> simp_all

lemma nec1 (hE : (Alg.forget O Type).IsEquivalence) : Cond1 O := by
  intro hemp S _ ⟨o⟩
  have hne : ∀ {X : Type} [Finite X], O.ops X → Nonempty X := by
    intro X _ x
    by_contra hX
    rw [not_nonempty_iff] at hX
    exact hemp.false (O.map (Equiv.equivPEmpty X) x)
  have hu := uniq_type hE (boolAlg O hne) o
  obtain ⟨s⟩ := hne o
  have := congrArg (fun f => Limits.Sigma.ι (fun _ : S => (boolAlg O hne).X) s ≫ f) hu
  simp only [Limits.Sigma.ι_desc] at this
  have h2 := congrArg (fun f => (f : Bool ⟶ Bool) true) this
  simp [boolAlg] at h2
  exact Nat.card_eq_one_iff_unique.mpr ⟨h2, ⟨s⟩⟩
noncomputable def nAlg (O : Operad) (h1 : Cond1 O) (N : Type) [Monoid N] (h : O.ops PUnit → N)
    (hunit : h O.unit = 1) (hmul : ∀ u v, h (O.mul u v) = h u * h v)
    (hins : ∀ (S : Type) [Finite S] (o : O.ops S) (s : S) (c c' : ∀ s' : S, s' ≠ s → O.ops PEmpty),
      h (O.ins o s c) = h (O.ins o s c')) : Alg O Type where
  X := N
  act := fun {S} _ o => Limits.Sigma.desc
    (fun s => TypeCat.ofHom (fun x : N => h (O.ins o s (exists_c h1 o s).some) * x))
  act_unit := by
    apply Limits.Sigma.hom_ext; intro j
    ext x
    simp only [Limits.Sigma.ι_desc]
    rw [L0, hunit]
    simp
  act_map := by
    intro S S' _ _ σ o
    apply Limits.Sigma.hom_ext; intro j
    ext x
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    rw [L1, hins _ o _ _ (exists_c h1 o (σ.symm j)).some]
  act_comp := by
    intro S _ T _ o p
    apply Limits.Sigma.hom_ext; rintro ⟨s, t⟩
    ext x
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    obtain ⟨c1, c2, he⟩ := L2 o p s t (exists_c h1 (O.comp o p) ⟨s, t⟩).some
    rw [he, hmul, hins _ o _ _ (exists_c h1 o s).some,
      hins _ (p s) _ _ (exists_c h1 (p s) t).some]
    simp [mul_assoc]

lemma nec2 (hE : (Alg.forget O Type).IsEquivalence) (h1 : Cond1 O) : Cond2 O := by
  intro N _ h hunit hmul hins u
  have hu := uniq_type hE (nAlg O h1 N h hunit hmul hins) u
  have := congrArg (fun f => Limits.Sigma.ι (fun _ : PUnit => (nAlg O h1 N h hunit hmul hins).X)
    PUnit.unit ≫ f) hu
  simp only [Limits.Sigma.ι_desc] at this
  have h2 := congrArg (fun f => (f : N ⟶ N) 1) this
  simp [nAlg] at h2
  rw [L0] at h2
  exact h2

end OMA.X434950

theorem OMA.solution : type_of% @OMA.S_mo_434950.main :=
  ⟨fun _ => ⟨fun hE => ⟨OMA.X434950.nec1 (hE Type), OMA.X434950.nec2 (hE Type)
      (OMA.X434950.nec1 (hE Type))⟩,
    fun ⟨h1, h2⟩ D _ _ => OMA.X434950.suff h1 h2 D⟩, OMA.X434950.part2⟩
