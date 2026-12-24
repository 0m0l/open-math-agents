import OMAStatements.S_mo_420480

/-!
HJRW's comment on MathOverflow 420480 suggests the connection with the word problem.
On a singleton with empty generator maps, an extension exists exactly when every generator
represents a nonidentity element. Adjoining a generator for the test word and shifting the old
generators by a common marker reduces the uniform word problem to this case.

The undecidable word problem below uses Stillwell's HNN construction for machine reachability
(https://doi.org/10.1090/S0273-0979-1982-14963-1). The separating representation uses a free
abelian group with one basis element per configuration, acted on by translations of the stacks.
-/

namespace OMA.Mo420480

open OMA.S_mo_420480

private abbrev Word (A : Type) := List (A × Bool)

private def wordValue {A G : Type} [Group G] (f : A → G) (w : Word A) : G :=
  FreeGroup.lift f (FreeGroup.mk w)

private theorem wordValue_cons {A G : Type} [Group G] (f : A → G) (a : A × Bool)
    (w : Word A) :
    wordValue f (a :: w) = (if a.2 then f a.1 else (f a.1)⁻¹) * wordValue f w := by
  cases h : a.2 <;> simp [wordValue, FreeGroup.lift_mk, h]

private theorem wordValue_append {A G : Type} [Group G] (f : A → G) (u v : Word A) :
    wordValue f (u ++ v) = wordValue f u * wordValue f v := by
  rw [wordValue, ← FreeGroup.mul_mk, map_mul]
  rfl

private theorem wordValue_hom {A G H : Type} [Group G] [Group H]
    (f : A → G) (g : G →* H) (w : Word A) :
    g (wordValue f w) = wordValue (g ∘ f) w := by
  induction w with
  | nil => simp [wordValue, ← FreeGroup.one_eq_mk]
  | cons a w ih => cases h : a.2 <;> simp [wordValue_cons, h, ih]

private theorem wordValue_of {A : Type} (R : Set (FreeGroup A)) (w : Word A) :
    wordValue (PresentedGroup.of (rels := R)) w = PresentedGroup.mk R (FreeGroup.mk w) := by
  have h : FreeGroup.lift (PresentedGroup.of (rels := R)) = PresentedGroup.mk R := by
    ext x
    simp [PresentedGroup.of]
  exact DFunLike.congr_fun h _

private def wordRels {A : Type} (rs : List (Word A)) : Set (FreeGroup A) :=
  {g | ∃ w ∈ rs, FreeGroup.mk w = g}

private theorem wordValue_rel {A : Type} {rs : List (Word A)} {w : Word A} (h : w ∈ rs) :
    wordValue (PresentedGroup.of (rels := wordRels rs)) w = 1 := by
  rw [wordValue_of]
  exact PresentedGroup.one_of_mem ⟨w, h, rfl⟩

private def writeWord {r : ℕ} (w : Word (Fin r)) : Word ℕ :=
  w.map fun a => (a.1.val, a.2)

private theorem read_write {r : ℕ} (w : Word (Fin r)) : readWord r (writeWord w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨⟨i, hi⟩, b⟩
    simpa [readWord, writeWord, hi] using congrArg (List.cons ((⟨i, hi⟩ : Fin r), b)) ih

private theorem relations_write {r : ℕ} (rs : List (Word (Fin r))) :
    relations r (rs.map writeWord) = wordRels rs := by
  ext g
  simp [relations, wordRels, read_write]

private theorem emptyPath {G I X : Type} [Group G] {s : I → G} {g : G} {x y : X}
    (h : Path s (fun _ _ _ => False) g x y) : g = 1 ∧ x = y := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | edge _ _ _ h => exact h.elim
  | rev _ ih => simp [ih.1, ih.2]
  | join _ _ ih ih' => simp [ih.1, ih'.1, ih.2, ih'.2]

private theorem emptyMaps_iff {G I X : Type} [Group G] [Nonempty X] (s : I → G) :
    GeneratedExtension (X := X) s (fun _ _ _ => False) ↔ ∀ i, s i ≠ 1 := by
  constructor
  · intro ⟨R, _, h1, _, _, hgen, _⟩ i hi
    let x : X := Classical.choice inferInstance
    exact (hgen i x x).mp (hi.symm ▸ (h1 x x).mpr rfl)
  · intro hs
    refine ⟨fun g x y => g = 1 ∧ x = y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ h h' => h.2.symm.trans h'.2
    · simp
    · intro g x y
      simp [eq_comm (a := x), inv_eq_one]
    · rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      simp
    · intro i x y
      simp [hs i]
    · intro g x y
      constructor
      · rintro ⟨hg, hxy⟩
        subst g
        subst y
        exact OMA.S_mo_420480.Path.refl x
      · exact emptyPath

private def emptyInput (r : ℕ) (rs : List (Word (Fin r))) : Input :=
  (r, rs.map writeWord, 1, [])

private theorem emptyInput_valid (r : ℕ) (rs : List (Word (Fin r))) :
    Valid (emptyInput r rs) := by
  refine ⟨?_, by simp [emptyInput], by simp [emptyInput]⟩
  rintro _ hw _ ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hw
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
  exact a.1.isLt

private theorem emptyInput_extends (r : ℕ) (rs : List (Word (Fin r))) :
    ExtendsInput (emptyInput r rs) ↔ ∀ i, PresentedGroup.of (rels := wordRels rs) i ≠ 1 := by
  unfold ExtendsInput
  change GeneratedExtension (X := Fin 1)
    (PresentedGroup.of (rels := relations r (rs.map writeWord)))
    (fun _ _ _ => _ ∈ ([] : List (ℕ × ℕ × ℕ))) ↔ _
  rw [relations_write]
  simp only [List.not_mem_nil]
  exact emptyMaps_iff (X := Fin 1) _

private abbrev marker (r : ℕ) : Fin (r + 2) := 0
private abbrev query (r : ℕ) : Fin (r + 2) := (0 : Fin (r + 1)).succ
private abbrev pad {r : ℕ} (i : Fin r) : Fin (r + 2) := i.succ.succ

private def paddedLetter {r : ℕ} (a : Fin r × Bool) : Word (Fin (r+2)) :=
  bif a.2 then [(pad a.1, true), (marker r, false)]
  else [(marker r, true), (pad a.1, false)]

private def padded {r : ℕ} (w : Word (Fin r)) : Word (Fin (r+2)) :=
  w.flatMap paddedLetter

private theorem value_padded {r : ℕ} {G : Type} [Group G] (f : Fin (r+2) → G)
    (w : Word (Fin r)) :
    wordValue f (padded w) = wordValue (fun i => f (pad i) * (f (marker r))⁻¹) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change wordValue f (paddedLetter a ++ padded w) = _
    rw [wordValue_append, ih]
    cases h : a.2 <;> simp [paddedLetter, h, wordValue]

private def queryRels {r : ℕ} (rs : List (Word (Fin r))) (w : Word (Fin r)) :
    List (Word (Fin (r+2))) :=
  ((query r, false) :: padded w) :: rs.map padded

private def extendGen {r : ℕ} {G : Type} (markerVal queryVal : G) (old : Fin r → G) :
    Fin (r + 2) → G :=
  Fin.cases markerVal (Fin.cases queryVal old)

private theorem lifts_query {r : ℕ} {G : Type} [Group G] {rs : List (Word (Fin r))}
    {w : Word (Fin r)} (f : Fin (r+2) → G)
    (h : ∀ u ∈ rs, wordValue (fun i => f (pad i) * (f (marker r))⁻¹) u = 1)
    (hq : f (query r) = wordValue (fun i => f (pad i) * (f (marker r))⁻¹) w) :
    ∀ x ∈ wordRels (queryRels rs w), FreeGroup.lift f x = 1 := by
  rintro _ ⟨u, hu, rfl⟩
  change wordValue f u = 1
  rcases List.mem_cons.mp hu with rfl | hu
  · simp [wordValue_cons, value_padded, ← hq]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (value_padded f v).trans (h v hv)

private theorem query_iff {r : ℕ} (rs : List (Word (Fin r))) (w : Word (Fin r)) :
    (∀ i, PresentedGroup.of (rels := wordRels (queryRels rs w)) i ≠ 1) ↔
      wordValue (PresentedGroup.of (rels := wordRels rs)) w ≠ 1 := by
  let old := PresentedGroup.of (rels := wordRels rs)
  let new := PresentedGroup.of (rels := wordRels (queryRels rs w))
  let mixed := fun i => new (pad i) * (new (marker r))⁻¹
  have eqQuery : new (query r) = wordValue mixed w := by
    have := wordValue_rel (rs := queryRels rs w) (w := (query r, false) :: padded w)
      (by simp [queryRels])
    change wordValue new ((query r, false) :: padded w) = 1 at this
    exact eq_of_inv_mul_eq_one (by simpa [wordValue_cons, value_padded, mixed] using this)
  let up : PresentedGroup (wordRels rs) →* PresentedGroup (wordRels (queryRels rs w)) :=
    PresentedGroup.toGroup (f := mixed) (by
      rintro _ ⟨u, hu, rfl⟩
      change wordValue mixed u = 1
      rw [← value_padded new]
      exact wordValue_rel (List.mem_cons_of_mem _ (List.mem_map_of_mem hu)))
  have up_eval : up (wordValue old w) = new (query r) := by
    rw [wordValue_hom, eqQuery]
    congr 1
  let f := extendGen (1 : PresentedGroup (wordRels rs)) (wordValue old w) old
  let down := PresentedGroup.toGroup (lifts_query f (rs := rs) (w := w)
    (by simpa [f, extendGen, old] using (fun u hu => wordValue_rel (rs := rs) (w := u) hu))
    (by change wordValue old w = _; simp [f, extendGen, old]))
  let grade := extendGen (Multiplicative.ofAdd (1 : ℤ)) 1
    (fun _ : Fin r => Multiplicative.ofAdd (1 : ℤ))
  have hg (i : Fin r) : grade (pad i) * (grade (marker r))⁻¹ = 1 :=
    mul_inv_cancel _
  have hgrade (u : Word (Fin r)) : wordValue
      (fun i => grade (pad i) * (grade (marker r))⁻¹) u = 1 := by
    induction u with
    | nil => simp [wordValue, ← FreeGroup.one_eq_mk]
    | cons a u ih => rw [wordValue_cons, ih, hg]; simp
  let weight := PresentedGroup.toGroup (lifts_query grade (rs := rs) (w := w)
    (fun u _ => hgrade u) (by exact (hgrade w).symm))
  constructor
  · intro h hw
    apply h (query r)
    change new (query r) = 1
    rw [← up_eval, hw, map_one]
  · intro h i
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · intro he
      have hh := congrArg weight he
      rw [map_one] at hh
      have hh' : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hh
      omega
    · intro he
      apply h
      have hh := congrArg down he
      rw [map_one] at hh
      change down (PresentedGroup.of (rels := wordRels (queryRels rs w)) (query r)) = 1 at hh
      have hd : down (PresentedGroup.of (rels := wordRels (queryRels rs w)) (query r)) =
          wordValue old w := PresentedGroup.toGroup.of _
      rwa [hd] at hh
    · intro j he
      have hh := congrArg weight he
      rw [map_one] at hh
      have hh' : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hh
      omega

private theorem prim_writeWord {r : ℕ} : Primrec (@writeWord r) :=
  Primrec.list_map Primrec.id
    (((Primrec.fin_val.comp Primrec.fst).pair Primrec.snd).comp Primrec.snd).to₂

private theorem prim_paddedLetter {r : ℕ} : Primrec (@paddedLetter r) := by
  have hp : Primrec (fun a : Fin r × Bool => (pad a.1, true)) :=
    ((Primrec.fin_succ.comp Primrec.fin_succ).comp Primrec.fst).pair (Primrec.const true)
  have hn : Primrec (fun a : Fin r × Bool => (pad a.1, false)) :=
    ((Primrec.fin_succ.comp Primrec.fin_succ).comp Primrec.fst).pair (Primrec.const false)
  exact Primrec.cond Primrec.snd
    (Primrec.list_cons.comp hp (Primrec.const [(marker r, false)]))
    (Primrec.list_cons.comp (Primrec.const (marker r, true))
      (Primrec.list_cons.comp hn (Primrec.const [])))

private theorem prim_wordInput {r : ℕ} (rs : List (Word (Fin r))) :
    Primrec (fun w : Word (Fin r) => emptyInput (r+2) (queryRels rs w)) := by
  have h : Primrec (@padded r) := Primrec.list_flatMap Primrec.id
    (prim_paddedLetter.comp Primrec.snd).to₂
  have hq : Primrec (fun w : Word (Fin r) => queryRels rs w) :=
    Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const (query r, false)) h)
      (Primrec.const (rs.map padded))
  exact (Primrec.const (r + 2)).pair
    ((Primrec.list_map hq (prim_writeWord.comp Primrec.snd).to₂).pair
      (Primrec.const (1, [])))

private theorem computable_word_problem (solve : Input → Bool) (hc : Computable solve)
    (hs : ∀ d, Valid d → (solve d = true ↔ ExtendsInput d))
    {r : ℕ} (rs : List (Word (Fin r))) :
    ComputablePred (fun w => wordValue (PresentedGroup.of (rels := wordRels rs)) w = 1) := by
  classical
  have h : Computable (fun w : Word (Fin r) => solve (emptyInput (r+2) (queryRels rs w))) :=
    hc.comp (prim_wordInput rs).to_comp
  apply ComputablePred.of_eq
    (ComputablePred.computable_iff.2 ⟨_, h, rfl⟩).not
  intro w
  change ¬ (solve (emptyInput (r+2) (queryRels rs w)) = true) ↔ _
  rw [hs _ (emptyInput_valid _ _), emptyInput_extends, query_iff, not_not]

/- An HNN extension that respects a subgroup extends that subgroup by the stable letter.
Britton's lemma identifies the intersection of this extension with the old base group. -/
open HNNExtension HNNExtension.NormalWord

private def restrictIso {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (J : Subgroup G) (h : ∀ a : A, (a : G) ∈ J ↔ (φ a : G) ∈ J) :
    A.comap J.subtype ≃* B.comap J.subtype where
  toFun x := ⟨⟨φ ⟨x.1, x.2⟩, (h ⟨x.1, x.2⟩).mp x.1.2⟩, (φ ⟨x.1, x.2⟩).2⟩
  invFun y := ⟨⟨φ.symm ⟨y.1, y.2⟩, (h (φ.symm ⟨y.1, y.2⟩)).mpr (by simp [y.1.2])⟩,
    (φ.symm ⟨y.1, y.2⟩).2⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun a : A => (a : G)) (φ.symm_apply_apply ⟨x.1, x.2⟩)
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun a : B => (a : G)) (φ.apply_symm_apply ⟨y.1, y.2⟩)
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun a : B => (a : G)) (map_mul φ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)

private theorem hnn_preserves_subgroup {G : Type} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) (J : Subgroup G) (h : ∀ a : A, (a : G) ∈ J ↔ (φ a : G) ∈ J) :
    ∃ J' : Subgroup (HNNExtension G A B φ),
      J'.comap HNNExtension.of = J ∧ HNNExtension.t ∈ J' := by
  classical
  let A' := A.comap J.subtype
  let B' := B.comap J.subtype
  let ψ := restrictIso φ J h
  let F : HNNExtension J A' B' ψ →* HNNExtension G A B φ :=
    HNNExtension.lift (HNNExtension.of.comp J.subtype) HNNExtension.t
      (fun a => HNNExtension.t_mul_of (φ := φ) ⟨a.1, a.2⟩)
  have f_of (x : J) : F (HNNExtension.of x) = HNNExtension.of (x : G) :=
    HNNExtension.lift_of _ _ _ _
  have f_t : F HNNExtension.t = HNNExtension.t := HNNExtension.lift_t _ _ _
  refine ⟨F.range, ?_, ⟨_, f_t⟩⟩
  ext g
  constructor
  · rintro ⟨z, hz⟩
    let d := Classical.choice (NormalWord.TransversalPair.nonempty J A' B')
    let w := NormalWord.equiv ψ d z
    let j : ℤˣ × J → ℤˣ × G := fun a => (a.1, a.2)
    have hchain : (w.toList.map j).IsChain
        (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      rw [List.isChain_map]
      refine w.chain.imp (fun a b hab hm => hab ?_)
      rcases Int.units_eq_one_or a.1 with h₁ | h₁
      · rw [h₁, toSubgroup_one] at hm ⊢
        exact hm
      · rw [h₁, toSubgroup_neg_one] at hm ⊢
        exact hm
    let W : ReducedWord G A B := ⟨w.head, w.toList.map j, hchain⟩
    have hw : w.prod ψ = z := (NormalWord.equiv ψ d).symm_apply_apply z
    have hW : W.prod φ = F z := by
      rw [← hw]
      change W.prod φ = F (w.toReducedWord.prod ψ)
      rw [ReducedWord.prod, ReducedWord.prod, map_mul F, f_of, map_list_prod F]
      simp only [W, List.map_map, Function.comp_def, j]
      congr 2
      apply List.map_congr_left
      intro a _
      rw [map_mul F, map_zpow F, f_t, f_of]
    have hn := ReducedWord.toList_eq_nil_of_mem_of_range φ W ⟨g, (hW.trans hz).symm⟩
    have hp : HNNExtension.of (φ := φ) (w.head : G) = HNNExtension.of g := by
      rw [← hz, ← hW]
      rw [ReducedWord.prod, hn]
      simp [W]
    exact (HNNExtension.of_injective φ hp) ▸ w.head.2
  · intro hg
    exact ⟨HNNExtension.of ⟨g, hg⟩, f_of ⟨g, hg⟩⟩

private theorem hnn_centralizer {G : Type} [Group G] (J : Subgroup G) (g : G) :
    Commute (HNNExtension.t : HNNExtension G J J (MulEquiv.refl J))
      (HNNExtension.of g) ↔ g ∈ J := by
  constructor
  · intro h
    by_contra hn
    let w : ReducedWord G J J :=
      ⟨1, [(1, g), (-1, 1)], by simp [List.isChain_pair, hn]⟩
    have hh : w.prod (MulEquiv.refl J) = HNNExtension.of g := by
      simpa [w, ReducedWord.prod, mul_assoc] using
        (show HNNExtension.t * HNNExtension.of g * HNNExtension.t⁻¹ = HNNExtension.of g by
          rw [h.eq, mul_inv_cancel_right])
    have := ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl J) w ⟨g, hh.symm⟩
    simp [w] at this
  · intro hg
    exact HNNExtension.t_mul_of (φ := MulEquiv.refl J) ⟨g, hg⟩

/- Translating the basis element at zero gives a separate element for each configuration.
The two sides of a rule embed a common semidirect product into this group. -/
section Lamps

open Multiplicative

variable {Q V : Type} [AddCommGroup V]

private def shift (v : V) (x : Q × V) : Q × V := (x.1, v + x.2)

private theorem shift_add (v w : V) :
    shift (Q := Q) (v + w) = shift v ∘ shift w := by
  funext x
  simp [shift, add_assoc]

private theorem shift_zero : shift (Q := Q) (0 : V) = id := by
  funext x
  simp [shift]

private noncomputable def shiftAut (v : V) : MulAut (Multiplicative ((Q × V) →₀ ℤ)) where
  toFun x := ofAdd (Finsupp.mapDomain (shift v) x.toAdd)
  invFun x := ofAdd (Finsupp.mapDomain (shift (-v)) x.toAdd)
  left_inv x := by
    change ofAdd (Finsupp.mapDomain (shift (-v)) (Finsupp.mapDomain (shift v) x.toAdd)) = x
    rw [← Finsupp.mapDomain_comp, ← shift_add, neg_add_cancel, shift_zero, Finsupp.mapDomain_id]
    rfl
  right_inv x := by
    change ofAdd (Finsupp.mapDomain (shift v) (Finsupp.mapDomain (shift (-v)) x.toAdd)) = x
    rw [← Finsupp.mapDomain_comp, ← shift_add, add_neg_cancel, shift_zero, Finsupp.mapDomain_id]
    rfl
  map_mul' x y := by
    change ofAdd (Finsupp.mapDomain (shift v) (x.toAdd + y.toAdd)) =
      ofAdd (Finsupp.mapDomain (shift v) x.toAdd + Finsupp.mapDomain (shift v) y.toAdd)
    rw [Finsupp.mapDomain_add]

private noncomputable def lampAction (Q V : Type) [AddCommGroup V] :
    Multiplicative V →* MulAut (Multiplicative ((Q × V) →₀ ℤ)) where
  toFun v := shiftAut v.toAdd
  map_one' := by
    apply MulEquiv.ext
    intro x
    change ofAdd (Finsupp.mapDomain (shift (0 : V)) x.toAdd) = x
    rw [shift_zero, Finsupp.mapDomain_id]
    rfl
  map_mul' v w := by
    apply MulEquiv.ext
    intro x
    change ofAdd (Finsupp.mapDomain (shift (v.toAdd + w.toAdd)) x.toAdd) =
      ofAdd (Finsupp.mapDomain (shift v.toAdd) (Finsupp.mapDomain (shift w.toAdd) x.toAdd))
    rw [shift_add, Finsupp.mapDomain_comp]

private abbrev Lamps (Q V : Type) [AddCommGroup V] :=
  Multiplicative ((Q × V) →₀ ℤ) ⋊[lampAction Q V] Multiplicative V

private noncomputable def lamp (x : Q × V) : Lamps Q V :=
  SemidirectProduct.inl (ofAdd (Finsupp.single x 1))

private noncomputable def transHom : Multiplicative V →* Lamps Q V :=
  SemidirectProduct.inr

private theorem lamp_shift (v : V) (x : Q × V) :
    lamp (shift v x) =
      transHom (ofAdd v) * lamp x * (transHom (ofAdd v))⁻¹ := by
  unfold lamp transHom
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  change _ = SemidirectProduct.inl
    (ofAdd (Finsupp.mapDomain (shift v) (Finsupp.single x 1)))
  rw [Finsupp.mapDomain_single]

private structure Side (Q V : Type) [AddCommGroup V] where
  state : Q
  offset : V
  dilate : V →+ V
  inj : Function.Injective dilate

private def Side.at (s : Side Q V) (v : V) : Q × V :=
  (s.state, s.offset + s.dilate v)

private theorem Side.at_injective (s : Side Q V) : Function.Injective s.at := by
  intro u v h
  exact s.inj (add_left_cancel (congrArg Prod.snd h))

private noncomputable def Side.hom (s : Side Q V) : Lamps Unit V →* Lamps Q V where
  toFun x := ⟨ofAdd (Finsupp.mapDomain (s.at ∘ Prod.snd) x.left.toAdd),
    ofAdd (s.dilate x.right.toAdd)⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change ofAdd (Finsupp.mapDomain _ (0 : (Unit × V) →₀ ℤ)) = ofAdd 0
      rw [Finsupp.mapDomain_zero]
    · exact s.dilate.map_zero
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change ofAdd (Finsupp.mapDomain (s.at ∘ Prod.snd)
        (x.left.toAdd + Finsupp.mapDomain (shift x.right.toAdd) y.left.toAdd)) =
        ofAdd (Finsupp.mapDomain (s.at ∘ Prod.snd) x.left.toAdd +
        Finsupp.mapDomain (shift (s.dilate x.right.toAdd))
          (Finsupp.mapDomain (s.at ∘ Prod.snd) y.left.toAdd))
      rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 3
      funext a
      simp [Side.at, shift, map_add, add_assoc, add_comm, add_left_comm]
    · exact s.dilate.map_add _ _

private theorem Side.hom_injective (s : Side Q V) : Function.Injective s.hom := by
  intro x y he
  apply SemidirectProduct.ext
  · have h := congrArg (fun g : Lamps Q V => g.left.toAdd) he
    change Finsupp.mapDomain (s.at ∘ Prod.snd) x.left.toAdd =
      Finsupp.mapDomain (s.at ∘ Prod.snd) y.left.toAdd at h
    apply toAdd.injective
    ext c
    have hi : Function.Injective (s.at ∘ (Prod.snd : Unit × V → V)) :=
      s.at_injective.comp (fun a b e => Prod.ext (Subsingleton.elim _ _) e)
    have hh := congrArg (fun f : (Q × V) →₀ ℤ => f ((s.at ∘ Prod.snd) c)) h
    change Finsupp.mapDomain (s.at ∘ Prod.snd) x.left.toAdd ((s.at ∘ Prod.snd) c) =
      Finsupp.mapDomain (s.at ∘ Prod.snd) y.left.toAdd ((s.at ∘ Prod.snd) c) at hh
    rwa [Finsupp.mapDomain_apply hi, Finsupp.mapDomain_apply hi] at hh
  · exact toAdd.injective (s.inj (congrArg (fun g : Lamps Q V => g.right.toAdd) he))

private theorem Side.hom_lamp (s : Side Q V) (v : V) :
    s.hom (lamp ((), v)) = lamp (s.at v) := by
  apply SemidirectProduct.ext
  · change ofAdd (Finsupp.mapDomain _ (Finsupp.single ((), v) 1)) = _
    rw [Finsupp.mapDomain_single]
    rfl
  · exact s.dilate.map_zero

private theorem Side.hom_trans (s : Side Q V) (v : V) :
    s.hom (transHom (ofAdd v)) = transHom (ofAdd (s.dilate v)) := by
  apply SemidirectProduct.ext
  · change ofAdd (Finsupp.mapDomain _ (0 : (Unit × V) →₀ ℤ)) = ofAdd 0
    rw [Finsupp.mapDomain_zero]
  · rfl

private noncomputable def litAlong (P : Q × V → Prop) : Subgroup (Lamps Q V) where
  carrier := {g | g.right = 1 ∧ ∀ x, ¬ P x → g.left.toAdd x = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simp [ha, hb], fun x hx => ?_⟩
    simp only [SemidirectProduct.mul_left, ha, map_one, MulAut.one_apply, toAdd_mul,
      Finsupp.add_apply, ha' x hx, hb' x hx, add_zero]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨by simp [ha], fun x hx => by simp [ha, ha' x hx]⟩

private theorem lamp_mem (P : Q × V → Prop) (x : Q × V) :
    lamp x ∈ litAlong P ↔ P x := by
  classical
  change ((1 : Multiplicative V) = 1 ∧ ∀ y, ¬ P y → Finsupp.single x (1 : ℤ) y = 0) ↔ _
  constructor
  · intro h
    by_contra hn
    simpa using h.2 x hn
  · intro h
    exact ⟨rfl, fun y hy => Finsupp.single_eq_of_ne (fun he => hy (he ▸ h))⟩

private theorem Side.hom_mem (s : Side Q V) (P : Q × V → Prop) (g : Lamps Unit V) :
    s.hom g ∈ litAlong P ↔ g ∈ litAlong (fun x => P (s.at x.2)) := by
  let f : Unit × V → Q × V := s.at ∘ Prod.snd
  have hf : Function.Injective f :=
    s.at_injective.comp (fun a b e => Prod.ext (Subsingleton.elim _ _) e)
  change (s.dilate g.right.toAdd = 0 ∧
    ∀ x, ¬ P x → Finsupp.mapDomain f g.left.toAdd x = 0) ↔ _
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨s.inj (h.trans s.dilate.map_zero.symm), fun x hnx => ?_⟩
    rw [← Finsupp.mapDomain_apply hf]
    exact hx (f x) hnx
  · rintro ⟨h, hx⟩
    refine ⟨by simpa only [h, toAdd_one] using s.dilate.map_zero, fun x hnx => ?_⟩
    by_cases hm : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hm
      rw [Finsupp.mapDomain_apply hf]
      exact hx y hnx
    · exact Finsupp.mapDomain_of_notMem_range _ _ hm

end Lamps

section Model

variable {Q V E : Type} [AddCommGroup V]

private structure RuleModel (L R : E → Side Q V) (P : Q × V → Prop) (s : Finset E) where
  G : Type
  [group : Group G]
  base : Lamps Q V →* G
  inj : Function.Injective base
  store : Subgroup G
  stable : E → G
  base_mem : ∀ a, base a ∈ store ↔ a ∈ litAlong P
  stable_mem : ∀ e ∈ s, stable e ∈ store
  relation : ∀ e ∈ s, ∀ a : Lamps Unit V,
    stable e * base ((L e).hom a) = base ((R e).hom a) * stable e

private theorem ruleModel_exists (L R : E → Side Q V) (P : Q × V → Prop)
    (hP : ∀ e v, P ((L e).at v) ↔ P ((R e).at v)) (s : Finset E) :
    Nonempty (RuleModel L R P s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨Lamps Q V, MonoidHom.id _, fun _ _ h => h, litAlong P,
      fun _ => 1, fun _ => Iff.rfl, by simp, by simp⟩⟩
  | @insert e s he ih =>
    obtain ⟨m⟩ := ih
    letI := m.group
    let l := m.base.comp (L e).hom
    let r := m.base.comp (R e).hom
    have hl := m.inj.comp (L e).hom_injective
    have hr := m.inj.comp (R e).hom_injective
    let el : Lamps Unit V ≃* l.range := MonoidHom.ofInjective hl
    let er : Lamps Unit V ≃* r.range := MonoidHom.ofInjective hr
    let φ := el.symm.trans er
    have hf (a : Lamps Unit V) : φ (el a) = er a := by simp [φ]
    have hmem (a : l.range) : (a : m.G) ∈ m.store ↔ (φ a : m.G) ∈ m.store := by
      obtain ⟨x, rfl⟩ := el.surjective a
      rw [hf]
      change m.base ((L e).hom x) ∈ m.store ↔ m.base ((R e).hom x) ∈ m.store
      rw [m.base_mem, m.base_mem, Side.hom_mem, Side.hom_mem]
      simp_rw [hP e]
    obtain ⟨J, hJ, ht⟩ := hnn_preserves_subgroup φ m.store hmem
    let f : m.G →* HNNExtension m.G l.range r.range φ := HNNExtension.of
    have hm (x : m.G) : f x ∈ J ↔ x ∈ m.store :=
      SetLike.ext_iff.mp hJ x
    have hf_inj : Function.Injective f := HNNExtension.of_injective φ
    refine ⟨⟨_, f.comp m.base, hf_inj.comp m.inj, J,
      fun k => if k = e then HNNExtension.t else f (m.stable k), ?_, ?_, ?_⟩⟩
    · exact fun a => (hm _).trans (m.base_mem a)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [if_pos rfl, if_true, MonoidHom.comp_apply] using ht
      · simpa only [if_neg (ne_of_mem_of_not_mem hk he)] using (hm _).mpr (m.stable_mem k hk)
    · intro k hk a
      rcases Finset.mem_insert.mp hk with rfl | hk
      · have h := HNNExtension.t_mul_of (φ := φ) (el a)
        rw [hf] at h
        simp only [if_pos rfl, if_true, MonoidHom.comp_apply]
        exact h
      · simpa only [if_neg (ne_of_mem_of_not_mem hk he), map_mul, MonoidHom.comp_apply] using
          congrArg f (m.relation k hk a)

end Model

/- Only finitely many relations are needed. A rule conjugates the finitely many translation
generators and the basis element at the offset of its affine domain. -/
section Diagram

open Multiplicative
open scoped BigOperators

variable {K Q E G : Type} [Group G]

private abbrev Coordinates (K : Type) := K → ℤ

private abbrev exponentHom (x : G) : Multiplicative ℤ →* G where
  toFun n := x ^ n.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

private abbrev vectorTag (K : Type) : Multiplicative (Coordinates K) →* K → Multiplicative ℤ where
  toFun v k := ofAdd (toAdd v k)
  map_one' := rfl
  map_mul' _ _ := rfl

private def vectorHom [DecidableEq K] [Fintype K] (x : K → G)
    (hx : ∀ i j, Commute (x i) (x j)) : Multiplicative (Coordinates K) →* G :=
  (MonoidHom.noncommPiCoprod (N := fun _ : K => Multiplicative ℤ) (fun i => exponentHom (x i))
    (fun i j _ a b => (hx i j).zpow_zpow a.toAdd b.toAdd)).comp (vectorTag K)

private theorem vectorHom_single [DecidableEq K] [Fintype K] (x : K → G)
    (hx : ∀ i j, Commute (x i) (x j)) (k : K) (n : ℤ) :
    vectorHom x hx (ofAdd (Pi.single k n)) = x k ^ n := by
  have hh : vectorTag K (ofAdd (Pi.single k n)) =
      Pi.mulSingle (M := fun _ : K => Multiplicative ℤ) k (ofAdd n) := by
    funext j
    by_cases h : j = k <;> simp [vectorTag, h, Pi.single_apply, Pi.mulSingle_apply]
  unfold vectorHom
  rw [MonoidHom.comp_apply, hh]
  exact MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : K => Multiplicative ℤ)
    (fun i => exponentHom (x i)) k (ofAdd n)

private theorem vector_hom_ext [DecidableEq K] [Fintype K]
    (f g : Multiplicative (Coordinates K) →* G)
    (h : ∀ k, f (ofAdd (Pi.single k 1)) = g (ofAdd (Pi.single k 1))) : f = g := by
  apply MonoidHom.ext
  intro v
  have hh : (∏ k : K, ofAdd (Pi.single k (1 : ℤ)) ^ (toAdd v k)) = v := by
    apply toAdd.injective
    rw [toAdd_prod]
    ext j
    simp [Finset.sum_apply, Pi.single_apply, apply_ite, mul_ite, zsmul_eq_mul]
  have hh' (s : Finset K) :
      f (∏ k ∈ s, ofAdd (Pi.single k (1 : ℤ)) ^ (toAdd v k)) =
        g (∏ k ∈ s, ofAdd (Pi.single k (1 : ℤ)) ^ (toAdd v k)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => simp only [Finset.prod_insert hk, map_mul, map_zpow, h, ih]
  exact hh ▸ hh' Finset.univ

private noncomputable def vectorProd [Fintype K] (x : K → G) (v : Coordinates K) : G :=
  (Finset.univ.toList.map (fun k => x k ^ v k)).prod

private theorem vectorProd_eq [DecidableEq K] [Fintype K] (x : K → G)
    (hx : ∀ i j, Commute (x i) (x j)) (v : Coordinates K) :
    vectorProd x v = vectorHom x hx (ofAdd v) := by
  classical
  have he := MonoidHom.noncommPiCoprod_apply (N := fun _ : K => Multiplicative ℤ)
    (fun i => exponentHom (x i))
    (hcomm := fun i j _ a b => (hx i j).zpow_zpow a.toAdd b.toAdd)
    (vectorTag K (ofAdd v))
  change vectorHom x hx (ofAdd v) = Finset.univ.noncommProd
    (fun k => x k ^ v k) (fun i _ j _ _ => (hx i j).zpow_zpow (v i) (v j)) at he
  rw [he]
  simpa [vectorProd] using
    (Finset.noncommProd_toFinset Finset.univ.toList (fun k => x k ^ v k)
      (fun i _ j _ _ => (hx i j).zpow_zpow (v i) (v j))
      (Finset.nodup_toList _)).symm

private theorem map_vectorProd [Fintype K] {H : Type} [Group H] (f : G →* H) (x : K → G)
    (v : Coordinates K) : f (vectorProd x v) = vectorProd (f ∘ x) v := by
  simp [vectorProd, map_list_prod, map_zpow, List.map_map, Function.comp_def]

private abbrev Alphabet (K Q E : Type) := K ⊕ Q ⊕ E ⊕ Unit
private abbrev xLabel (k : K) : Alphabet K Q E := .inl k
private abbrev qLabel (q : Q) : Alphabet K Q E := .inr (.inl q)
private abbrev tLabel (e : E) : Alphabet K Q E := .inr (.inr (.inl e))
private abbrev sLabel : Alphabet K Q E := .inr (.inr (.inr ()))

private noncomputable def configElt [Fintype K] (f : Alphabet K Q E → G)
    (c : Q × Coordinates K) : G :=
  let v := vectorProd (f ∘ xLabel) c.2
  v * f (qLabel c.1) * v⁻¹

private theorem map_configElt [Fintype K] {H : Type} [Group H] (g : G →* H)
    (f : Alphabet K Q E → G) (c : Q × Coordinates K) :
    g (configElt f c) = configElt (g ∘ f) c := by
  simp [configElt, map_vectorProd, Function.comp_def]

private abbrev Equation (K E : Type) := (K × K) ⊕ (E × K) ⊕ E ⊕ E ⊕ Unit

private noncomputable def instructionEq [DecidableEq K] [Fintype K]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K)
    (f : Alphabet K Q E → G) : Equation K E → G × G
  | .inl (i,j) =>
    (f (xLabel i) * f (xLabel j), f (xLabel j) * f (xLabel i))
  | .inr (.inl (e,i)) =>
    (f (tLabel e) * vectorProd (f ∘ xLabel) ((L e).dilate (Pi.single i 1)),
     vectorProd (f ∘ xLabel) ((R e).dilate (Pi.single i 1)) * f (tLabel e))
  | .inr (.inr (.inl e)) =>
    (f (tLabel e) * configElt f ((L e).at 0),
      configElt f ((R e).at 0) * f (tLabel e))
  | .inr (.inr (.inr (.inl e))) =>
    (f sLabel * f (tLabel e), f (tLabel e) * f sLabel)
  | .inr (.inr (.inr (.inr _))) =>
    (f sLabel * configElt f stop, configElt f stop * f sLabel)

private theorem map_instructionEq [DecidableEq K] [Fintype K] {H : Type} [Group H]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K)
    (g : G →* H) (f : Alphabet K Q E → G) (i : Equation K E) :
    Prod.map g g (instructionEq L R stop f i) = instructionEq L R stop (g ∘ f) i := by
  rcases i with ⟨i,j⟩ | ⟨e,i⟩ | e | e | u <;>
    simp [instructionEq, map_configElt, map_vectorProd, Function.comp_def]

private noncomputable def machineRels [DecidableEq K] [Fintype K]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K) :
    Set (FreeGroup (Alphabet K Q E)) :=
  Set.range fun i =>
    let p := instructionEq L R stop FreeGroup.of i
    p.1 * p.2⁻¹

private theorem machineRels_finite [DecidableEq K] [Fintype K] [Fintype E]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K) :
    (machineRels L R stop).Finite :=
  Set.finite_range _

private theorem instruction_eq_transfer [DecidableEq K] [Fintype K]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K)
    (g : FreeGroup (Alphabet K Q E) →* G) (i : Equation K E) :
    g ((instructionEq L R stop FreeGroup.of i).1 * (instructionEq L R stop FreeGroup.of i).2⁻¹)
        = 1 ↔
      (instructionEq L R stop (g ∘ FreeGroup.of) i).1 =
      (instructionEq L R stop (g ∘ FreeGroup.of) i).2 := by
  rw [map_mul, map_inv, mul_inv_eq_one]
  rw [← map_instructionEq L R stop g FreeGroup.of i]
  rfl

private theorem instruction_eq_of [DecidableEq K] [Fintype K]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K)
    (i : Equation K E) :
    let p := instructionEq L R stop (PresentedGroup.of (rels := machineRels L R stop)) i
    p.1 = p.2 :=
  (instruction_eq_transfer L R stop (PresentedGroup.mk _) i).mp
    (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private theorem lift_machine [DecidableEq K] [Fintype K]
    (L R : E → Side Q (Coordinates K)) (stop : Q × Coordinates K)
    (f : Alphabet K Q E → G)
    (h : ∀ i, let p := instructionEq L R stop f i; p.1 = p.2) :
    ∀ x ∈ machineRels L R stop, FreeGroup.lift f x = 1 := by
  rintro _ ⟨i, rfl⟩
  apply (instruction_eq_transfer L R stop (FreeGroup.lift f) i).mpr
  have hf : ⇑(FreeGroup.lift f) ∘ FreeGroup.of = f := by funext a; simp
  rw [hf]
  exact h i

end Diagram

/- A map to an iterated HNN extension separates the configurations that do not halt.
The extra stable letter centralizes the subgroup supported on the configurations that halt. -/
section Simulation

open Multiplicative Relation

variable {K Q E G : Type} [Group G] [DecidableEq K] [Fintype K]

private def machineStep (L R : E → Side Q (Coordinates K)) (a b : Q × Coordinates K) : Prop :=
  ∃ e v, (L e).at v = a ∧ (R e).at v = b

private theorem reach_step_iff {C : Type} {S : C → C → Prop} {stop a b : C}
    (hdet : ∀ ⦃x y z⦄, S x y → S x z → y = z) (hstop : ∀ z, ¬ S stop z)
    (h : S a b) : ReflTransGen S a stop ↔ ReflTransGen S b stop := by
  constructor
  · intro p
    rcases p.cases_head with rfl | ⟨c, hc, hp⟩
    · exact (hstop _ h).elim
    · rwa [hdet hc h] at hp
  · exact fun p => p.head h

private theorem configElt_shift (f : Alphabet K Q E → G)
    (h : ∀ i j, Commute (f (xLabel i)) (f (xLabel j))) (q : Q) (v w : Coordinates K) :
    configElt f (q, v + w) =
      vectorHom (f ∘ xLabel) h (ofAdd v) * configElt f (q, w) *
        (vectorHom (f ∘ xLabel) h (ofAdd v))⁻¹ := by
  unfold configElt
  simp only [vectorProd_eq (f ∘ xLabel) h]
  rw [show ofAdd (v + w) = ofAdd v * ofAdd w from rfl, map_mul, mul_inv_rev]
  simp [mul_assoc]

private theorem conjugate_instruction (L R : E → Side Q (Coordinates K))
    (stop : Q × Coordinates K) (f : Alphabet K Q E → G)
    (h : ∀ i, let p := instructionEq L R stop f i; p.1 = p.2)
    (e : E) (v : Coordinates K) :
    f (tLabel e) * configElt f ((L e).at v) = configElt f ((R e).at v) * f (tLabel e) := by
  have hc : ∀ i j, Commute (f (xLabel i)) (f (xLabel j)) :=
    fun i j => h (.inl (i,j))
  let X := vectorHom (f ∘ xLabel) hc
  let t := f (tLabel e)
  let xl := X.comp (L e).dilate.toMultiplicative
  let xr := X.comp (R e).dilate.toMultiplicative
  have hx : (MulAut.conj t).toMonoidHom.comp xl = xr := by
    apply vector_hom_ext
    intro k
    change t * X (ofAdd ((L e).dilate (Pi.single k 1))) * t⁻¹ =
      X (ofAdd ((R e).dilate (Pi.single k 1)))
    apply mul_inv_eq_iff_eq_mul.mpr
    simp only [X, ← vectorProd_eq (f ∘ xLabel) hc]
    exact h (.inr (.inl (e,k)))
  have ht (w : Coordinates K) :
      t * xl (ofAdd w) * t⁻¹ = xr (ofAdd w) :=
    DFunLike.congr_fun hx (ofAdd w)
  have hz : t * configElt f ((L e).at 0) * t⁻¹ = configElt f ((R e).at 0) :=
    mul_inv_eq_iff_eq_mul.mpr (h (.inr (.inr (.inl e))))
  have hshift (S : Side Q (Coordinates K)) :
      configElt f (S.at v) =
        X (ofAdd (S.dilate v)) * configElt f (S.at 0) * (X (ofAdd (S.dilate v)))⁻¹ := by
    have hh := configElt_shift f hc S.state (S.dilate v) S.offset
    simpa [Side.at, add_comm, X] using hh
  apply mul_inv_eq_iff_eq_mul.mp
  rw [hshift (L e), hshift (R e)]
  change t * (xl (ofAdd v) * configElt f ((L e).at 0) * (xl (ofAdd v))⁻¹) * t⁻¹ =
    xr (ofAdd v) * configElt f ((R e).at 0) * (xr (ofAdd v))⁻¹
  rw [← ht v, ← hz]
  group

private theorem halt_commutes [Fintype E] (L R : E → Side Q (Coordinates K))
    (stop c : Q × Coordinates K) (hdet : ∀ ⦃a b b'⦄, machineStep L R a b →
      machineStep L R a b' → b = b') (hstop : ∀ b, ¬ machineStep L R stop b) :
    let f := PresentedGroup.of (rels := machineRels L R stop)
    Commute (f sLabel) (configElt f c) ↔ ReflTransGen (machineStep L R) c stop := by
  classical
  let f := PresentedGroup.of (rels := machineRels L R stop)
  change Commute (f sLabel) (configElt f c) ↔ _
  constructor
  · intro hc
    let P := fun a => ReflTransGen (machineStep L R) a stop
    have hP (e : E) (v : Coordinates K) : P ((L e).at v) ↔ P ((R e).at v) :=
      reach_step_iff hdet hstop ⟨e, v, rfl, rfl⟩
    obtain ⟨m⟩ := ruleModel_exists L R P hP Finset.univ
    letI := m.group
    let H := HNNExtension m.G m.store m.store (MulEquiv.refl m.store)
    let β : Lamps Q (Coordinates K) →* H := HNNExtension.of.comp m.base
    let η : Alphabet K Q E → H
      | .inl k => β (transHom (ofAdd (Pi.single k 1)))
      | .inr (.inl q) => β (lamp (q, 0))
      | .inr (.inr (.inl e)) => HNNExtension.of (m.stable e)
      | .inr (.inr (.inr _)) => HNNExtension.t
    have hcomm (i j : K) : Commute (η (xLabel i)) (η (xLabel j)) :=
      (Commute.all _ _).map (β.comp transHom)
    have hvec (v : Coordinates K) : vectorProd (η ∘ xLabel) v = β (transHom (ofAdd v)) := by
      rw [vectorProd_eq (η ∘ xLabel) hcomm]
      have h := vector_hom_ext (vectorHom (η ∘ xLabel) hcomm) (β.comp transHom) (fun k => by
        rw [vectorHom_single, zpow_one]
        rfl)
      exact DFunLike.congr_fun h (ofAdd v)
    have he (a : Q × Coordinates K) : configElt η a = β (lamp a) := by
      rcases a with ⟨q,v⟩
      simp only [configElt, hvec]
      change β (transHom (ofAdd v)) * β (lamp (q,0)) * (β (transHom (ofAdd v)))⁻¹ =
        β (lamp (q,v))
      rw [← map_inv, ← map_mul, ← map_mul, ← lamp_shift]
      simp [shift]
    have eq (i : Equation K E) : let p := instructionEq L R stop η i; p.1 = p.2 := by
      rcases i with ⟨i,j⟩ | ⟨e,i⟩ | e | e | u
      · exact (hcomm i j).eq
      · simp only [instructionEq, hvec]
        have h := congrArg (HNNExtension.of : m.G →* H)
          (m.relation e (Finset.mem_univ e) (transHom (ofAdd (Pi.single i 1))))
        simpa only [η, β, MonoidHom.comp_apply, map_mul, Side.hom_trans] using h
      · simp only [instructionEq, he]
        have h := congrArg (HNNExtension.of : m.G →* H)
          (m.relation e (Finset.mem_univ e) (lamp ((), 0)))
        simpa only [η, β, MonoidHom.comp_apply, map_mul, Side.hom_lamp] using h
      · exact ((hnn_centralizer m.store _).mpr (m.stable_mem e (Finset.mem_univ e))).eq
      · simp only [instructionEq, he]
        exact ((hnn_centralizer m.store _).mpr ((m.base_mem _).mpr
          ((lamp_mem P stop).mpr .refl))).eq
    let lift : PresentedGroup (machineRels L R stop) →* H :=
      PresentedGroup.toGroup (lift_machine L R stop η eq)
    have hη : ⇑lift ∘ f = η := by
      funext a
      exact PresentedGroup.toGroup.of _
    have ht : lift (f sLabel) = HNNExtension.t := congrFun hη _
    have hh := hc.map lift
    rw [ht, map_configElt, hη, he] at hh
    exact (lamp_mem P c).mp ((m.base_mem _).mp ((hnn_centralizer m.store _).mp hh))
  · intro hr
    induction hr using ReflTransGen.head_induction_on with
    | refl => exact instruction_eq_of L R stop (.inr (.inr (.inr (.inr ()))))
    | head hab hb ih =>
      obtain ⟨e, v, rfl, rfl⟩ := hab
      have ht : Commute (f sLabel) (f (tLabel e)) :=
        instruction_eq_of L R stop (.inr (.inr (.inr (.inl e))))
      have eq := conjugate_instruction L R stop f (instruction_eq_of L R stop) e v
      have hb : configElt f ((L e).at v) =
          (f (tLabel e))⁻¹ * configElt f ((R e).at v) * f (tLabel e) := by
        rw [mul_assoc, ← eq, inv_mul_cancel_left]
      rw [hb]
      exact (ht.inv_right.mul_right ih).mul_right ht

end Simulation

/- The least significant base digit gives the top of a stack, with residue zero reserved
for the empty stack. A push or pop is encoded by an affine map on one coordinate. -/
section StackSimulation

open Function Relation

variable {K Γ Q : Type} [DecidableEq K]

private structure StackDigits (Γ : Type) where
  base : ℕ
  digit : Option Γ → ℕ
  zero : digit none = 0
  lt : ∀ a, digit a < base
  injective : Function.Injective digit

private def stackNum (d : StackDigits Γ) : List Γ → ℕ
  | [] => 0
  | a :: as => d.base * stackNum d as + d.digit (some a)

private theorem stackNum_head (d : StackDigits Γ) (xs : List Γ) :
    (stackNum d xs : ℤ) = (d.base : ℤ) * stackNum d xs.tail + d.digit xs.head? := by
  cases xs <;> simp [stackNum, d.zero]

private theorem StackDigits.same_digit (d : StackDigits Γ) {a b : Option Γ} {u v : ℤ}
    (h : (d.base : ℤ) * u + d.digit a = (d.base : ℤ) * v + d.digit b) : a = b := by
  have hh := congrArg (fun x : ℤ => x % (d.base : ℤ)) h
  simp only [mul_comm (d.base : ℤ), Int.mul_add_emod_self_right] at hh
  have ha : (d.digit a : ℤ) % (d.base : ℤ) = d.digit a :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast d.lt a)
  have hb : (d.digit b : ℤ) % (d.base : ℤ) = d.digit b :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast d.lt b)
  rw [ha, hb] at hh
  apply d.injective
  exact_mod_cast hh

private theorem stackNum_inj (d : StackDigits Γ) : Function.Injective (stackNum d) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    have hh := congrArg (Int.ofNat) h
    have hd := d.same_digit ((stackNum_head d []).symm.trans (hh.trans (stackNum_head d ys)))
    cases ys <;> simp_all
  | cons a xs ih =>
    intro ys h
    have hh := congrArg (Int.ofNat) h
    have hd := d.same_digit ((stackNum_head d (a :: xs)).symm.trans (hh.trans (stackNum_head d ys)))
    cases ys with
    | nil => simp at hd
    | cons b ys =>
      have he : a = b := Option.some.inj hd
      subst b
      congr 1
      apply ih
      have hh : d.base * stackNum d xs = d.base * stackNum d ys :=
        Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_left (by simpa [d.zero] using d.lt none) hh

private inductive Operation (K Γ Q : Type)
  | stop
  | go (q : Q)
  | push (k : K) (a : Γ) (q : Q)
  | read (k : K) (pop : Bool) (next : Option Γ → Q)

private abbrev StackCfg (K Γ Q : Type) := Q × (K → List Γ)

private def stackStep (op : Q → Operation K Γ Q) (c : StackCfg K Γ Q) :
    Option (StackCfg K Γ Q) :=
  match op c.1 with
  | .stop => none
  | .go q => some (q, c.2)
  | .push k a q => some (q, update c.2 k (a :: c.2 k))
  | .read k pop q => some (q (c.2 k).head?, if pop then update c.2 k (c.2 k).tail else c.2)

private def generalSide (q : Q) : Side Q (Coordinates K) :=
  ⟨q, 0, AddMonoidHom.id _, injective_id⟩

private def axisSide (d : StackDigits Γ) (q : Q) (k : K) (a : Option Γ) :
    Side Q (Coordinates K) where
  state := q
  offset := Pi.single k (d.digit a : ℤ)
  dilate :=
    { toFun := fun v i => if i = k then (d.base : ℤ) * v i else v i
      map_zero' := by ext i; by_cases h : i = k <;> simp [h]
      map_add' := by intros; ext i; by_cases h : i = k <;> simp [h, mul_add] }
  inj := by
    intro x y he
    funext i
    have h := congrFun he i
    by_cases hi : i = k
    · change (if i = k then (d.base : ℤ) * x i else x i) =
        (if i = k then (d.base : ℤ) * y i else y i) at h
      rw [if_pos hi, if_pos hi] at h
      have hn : (d.base : ℤ) ≠ 0 := by have := d.lt none; omega
      exact mul_left_cancel₀ hn h
    · simpa [hi] using h

private theorem general_at (q : Q) (v : Coordinates K) :
    (generalSide q).at v = (q, v) := by
  simp [generalSide, Side.at]

private theorem axis_at (d : StackDigits Γ) (q : Q) (k : K) (a : Option Γ)
    (v : Coordinates K) :
    (axisSide d q k a).at v = (q, update v k ((d.base : ℤ) * v k + d.digit a)) := by
  apply Prod.ext
  · rfl
  · funext i
    by_cases hi : i = k
    · subst i; simp [Side.at, axisSide, add_comm]
    · simp [Side.at, axisSide, Pi.single_apply, update_of_ne hi, hi]

private def enabled (op : Q → Operation K Γ Q) (q : Q) (a : Option Γ) : Prop :=
  match op q with
  | .stop => False
  | .go _ | .push _ _ _ => a = none
  | .read _ _ _ => True

private abbrev Rule (op : Q → Operation K Γ Q) := {e : Q × Option Γ // enabled op e.1 e.2}

private def stackLeft (d : StackDigits Γ) (op : Q → Operation K Γ Q) (e : Rule op) :
    Side Q (Coordinates K) :=
  let (q,a) := e.1
  match op q with
  | .read k _ _ => axisSide d q k a
  | _ => generalSide q

private def stackRight (d : StackDigits Γ) (op : Q → Operation K Γ Q) (e : Rule op) :
    Side Q (Coordinates K) :=
  let (q,a) := e.1
  match op q with
  | .stop => generalSide q
  | .go q' => generalSide q'
  | .push k b q' => axisSide d q' k (some b)
  | .read k pop q' => if pop && a.isSome then generalSide (q' a) else axisSide d (q' a) k a

private theorem left_state (d : StackDigits Γ) (op : Q → Operation K Γ Q) (e : Rule op)
    (v : Coordinates K) : ((stackLeft d op e).at v).1 = e.1.1 := by
  rcases e with ⟨⟨q,a⟩,_⟩
  cases h : op q <;> simp [stackLeft, h, axis_at, general_at]

private theorem stack_deterministic (d : StackDigits Γ) (op : Q → Operation K Γ Q) :
    ∀ ⦃x y z⦄, machineStep (stackLeft d op) (stackRight d op) x y →
      machineStep (stackLeft d op) (stackRight d op) x z → y = z := by
  rintro x y z ⟨e, v, rfl, rfl⟩ ⟨e', v', hs, rfl⟩
  have hq : e'.1.1 = e.1.1 := by
    simpa only [left_state] using congrArg Prod.fst hs
  obtain ⟨⟨q,a⟩,ha⟩ := e
  obtain ⟨⟨q',a'⟩,ha'⟩ := e'
  change q' = q at hq
  subst q'
  have haeq : a' = a := by
    cases h : op q with
    | stop => exact (by simpa [enabled, h] using ha : False).elim
    | go _ | push _ _ _ =>
      have ha₀ : a = none := by simpa [enabled, h] using ha
      simpa [enabled, h, ha₀] using ha'
    | read k pop next =>
      have hh := congrArg (fun c : Q × Coordinates K => c.2 k) hs
      simp only [stackLeft, h, axis_at, update_self] at hh
      exact d.same_digit hh
  subst a'
  have hv := (stackLeft d op ⟨(q,a),ha⟩).at_injective hs
  rw [hv]

private theorem stack_terminal (d : StackDigits Γ) (op : Q → Operation K Γ Q)
    {q : Q} (h : op q = .stop) (v : Coordinates K) :
    ∀ y, ¬ machineStep (stackLeft d op) (stackRight d op) (q,v) y := by
  rintro _ ⟨e, u, he, _⟩
  have hq : e.1.1 = q := by simpa only [left_state] using congrArg Prod.fst he
  have hp := e.2
  simp [enabled, hq, h] at hp

private def embedStack (d : StackDigits Γ) (c : StackCfg K Γ Q) : Q × Coordinates K :=
  (c.1, fun k => stackNum d (c.2 k))

private theorem embedStack_inj (d : StackDigits Γ) :
    Function.Injective (embedStack (K := K) (Q := Q) d) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun a : Q × Coordinates K => a.1) h
  · funext k
    apply stackNum_inj d
    have hh := congrArg (fun c : Q × Coordinates K => c.2 k) h
    change (stackNum d (x.2 k) : ℤ) = (stackNum d (y.2 k) : ℤ) at hh
    exact_mod_cast hh

private theorem embedStack_step (d : StackDigits Γ) (op : Q → Operation K Γ Q)
    {a b : StackCfg K Γ Q} (h : stackStep op a = some b) :
    machineStep (stackLeft d op) (stackRight d op) (embedStack d a) (embedStack d b) := by
  rcases a with ⟨q,S⟩
  rw [stackStep] at h
  cases ho : op q with
  | stop => simp [ho] at h
  | go q' =>
    simp only [ho, Option.some.injEq] at h
    subst b
    refine ⟨⟨(q,none), by simp [enabled, ho]⟩, fun k => stackNum d (S k), ?_, ?_⟩ <;>
      simp [stackLeft, stackRight, ho, general_at, embedStack]
  | push k a q' =>
    simp only [ho, Option.some.injEq] at h
    subst b
    refine ⟨⟨(q,none), by simp [enabled, ho]⟩, fun j => stackNum d (S j), ?_, ?_⟩
    · simp [stackLeft, ho, general_at, embedStack]
    · simp only [stackRight, ho, axis_at, embedStack]
      congr 1
      funext i
      by_cases hi : i = k
      · subst i; simp [stackNum]
      · simp [update_of_ne hi]
  | read k pop q' =>
    simp only [ho, Option.some.injEq] at h
    subst b
    let a := (S k).head?
    let v : Coordinates K := fun i => stackNum d (update S k (S k).tail i)
    have hv : update v k ((d.base : ℤ) * v k + d.digit a) = fun i => (stackNum d (S i) : ℤ) := by
      funext i
      by_cases hi : i = k
      · subst i; simpa [v, a] using (stackNum_head d (S k)).symm
      · simp [update_of_ne hi, v]
    refine ⟨⟨(q,a), by simp [enabled, ho]⟩, v, ?_, ?_⟩
    · simp [stackLeft, ho, axis_at, hv, embedStack]
    · simp only [stackRight, ho]
      cases hp : pop
      · simp [axis_at, hv, embedStack, a]
      · rcases hs : S k with _ | ⟨x,xs⟩
        · have hs' : update S k [] = S := by rw [← hs]; exact Function.update_eq_self k S
          have hn : a.isSome = false := by simp [a, hs]
          have hn' : a = none := by simp [a, hs]
          simp only [hp, Bool.true_and, hn, Bool.false_eq_true, if_false, axis_at, hv]
          simp [embedStack, hs, hs', hn']
        · simp [a, hs, general_at, v, embedStack]

private theorem stack_reach (d : StackDigits Γ) (op : Q → Operation K Γ Q)
    (a stop : StackCfg K Γ Q) :
    ReflTransGen (machineStep (stackLeft d op) (stackRight d op)) (embedStack d a) (embedStack d stop) ↔
      StateTransition.Reaches (stackStep op) a stop := by
  constructor
  · intro h
    generalize ha : embedStack d a = x at h
    induction h using ReflTransGen.head_induction_on generalizing a with
    | refl => exact (embedStack_inj d ha) ▸ .refl
    | @head x y hxy hyt ih =>
      subst x
      cases he : stackStep op a with
      | none =>
        have ho : op a.1 = .stop := by cases h : op a.1 <;> simp_all [stackStep]
        exact (stack_terminal d op ho _ y hxy).elim
      | some b =>
        have hb := embedStack_step d op he
        exact (ih b (stack_deterministic d op hb hxy)).head he
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.tail (embedStack_step d op h)

end StackSimulation

section TuringSimulation

open Function Relation StateTransition Turing

variable {K Γ Λ σ : Type} [DecidableEq K] [Inhabited Λ]

private abbrev Statement (K Γ Λ σ : Type) := TM2.Stmt (fun _ : K => Γ) Λ σ

variable (M : Λ → Statement K Γ Λ σ) (S : Finset Λ)

private abbrev Control := (↥(TM2.stmts M S)) × σ
private abbrev MicroCfg := StackCfg K Γ (Control M S)

private def microNone (v : σ) : Control M S :=
  (⟨none, Finset.none_mem_insertNone⟩, v)

private def microSome (p : Statement K Γ Λ σ) (h : some p ∈ TM2.stmts M S)
    (v : σ) : Control M S :=
  (⟨some p, h⟩, v)

private theorem microRoot_mem (l : Λ) (hl : l ∈ S) : some (M l) ∈ TM2.stmts M S := by
  classical
  simpa only [TM2.stmts, Finset.some_mem_insertNone, Finset.mem_biUnion] using
    (show ∃ x ∈ S, M l ∈ TM2.stmts₁ (M x) from ⟨l, hl, TM2.stmts₁_self⟩)

private def microEntry (c : TM2.Cfg (fun _ : K => Γ) Λ σ)
    (h : c.l ∈ Finset.insertNone S) : MicroCfg M S :=
  match c with
  | ⟨none, v, stk⟩ => (microNone M S v, stk)
  | ⟨some l, v, stk⟩ => (microSome M S (M l) (microRoot_mem M S l (Finset.some_mem_insertNone.mp h)) v, stk)

private noncomputable def microOp (hs : TM2.Supports M S) :
    Control M S → Operation K Γ (Control M S)
  | (⟨none, _⟩, _) => .stop
  | (⟨some (.push k f q), h⟩, v) =>
    .push k (f v) (microSome M S q (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) h) v)
  | (⟨some (.peek k f q), h⟩, v) =>
    .read k false (fun a =>
      microSome M S q (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) h) (f v a))
  | (⟨some (.pop k f q), h⟩, v) =>
    .read k true (fun a =>
      microSome M S q (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) h) (f v a))
  | (⟨some (.load f q), h⟩, v) =>
    .go (microSome M S q (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) h) (f v))
  | (⟨some (.branch f q r), h⟩, v) =>
    if f v then .go (microSome M S q (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) h) v)
    else .go (microSome M S r (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) h) v)
  | (⟨some (.goto f), h⟩, v) =>
    .go (microSome M S (M (f v)) (microRoot_mem M S _ (TM2.stmts_supportsStmt hs h v)) v)
  | (⟨some .halt, _⟩, v) => .go (microNone M S v)

private theorem micro_stmt (hs : TM2.Supports M S) (p : Statement K Γ Λ σ)
    (hp : some p ∈ TM2.stmts M S) (v : σ) (stk : K → List Γ) :
    ∃ h : (TM2.stepAux p v stk).l ∈ Finset.insertNone S,
      Reaches₁ (stackStep (microOp M S hs)) (microSome M S p hp v, stk)
        (microEntry M S (TM2.stepAux p v stk) h) := by
  classical
  induction p generalizing v stk with
  | push k f q ih =>
    obtain ⟨h, pth⟩ := ih (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) hp)
      v (update stk k (f v :: stk k))
    exact ⟨h, pth.head (by simp [stackStep, microSome, microOp])⟩
  | peek k f q ih =>
    obtain ⟨h, pth⟩ := ih (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) hp)
      (f v (stk k).head?) stk
    exact ⟨h, pth.head (by simp [stackStep, microSome, microOp])⟩
  | pop k f q ih =>
    obtain ⟨h, pth⟩ := ih (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) hp)
      (f v (stk k).head?) (update stk k (stk k).tail)
    exact ⟨h, pth.head (by simp [stackStep, microSome, microOp])⟩
  | load f q ih =>
    obtain ⟨h, pth⟩ := ih (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) hp) (f v) stk
    exact ⟨h, pth.head (by simp [stackStep, microSome, microOp])⟩
  | branch f q r ihq ihr =>
    cases hfv : f v with
    | false =>
      obtain ⟨h, pth⟩ := ihr (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) hp) v stk
      simp only [TM2.stepAux, hfv, Bool.cond_false]
      exact ⟨h, pth.head (by simp [stackStep, microSome, microOp, hfv])⟩
    | true =>
      obtain ⟨h, pth⟩ := ihq (TM2.stmts_trans (by simp [TM2.stmts₁_self, TM2.stmts₁]) hp) v stk
      simp only [TM2.stepAux, hfv, Bool.cond_true]
      exact ⟨h, pth.head (by simp [stackStep, microSome, microOp, hfv])⟩
  | goto f =>
    refine ⟨Finset.some_mem_insertNone.mpr (TM2.stmts_supportsStmt hs hp v), .single ?_⟩
    simp [stackStep, microSome, microOp, microEntry, TM2.stepAux]
  | halt =>
    refine ⟨Finset.none_mem_insertNone, .single ?_⟩
    simp [stackStep, microSome, microOp, microEntry, TM2.stepAux]

private def MicroRel (c : TM2.Cfg (fun _ : K => Γ) Λ σ) (b : MicroCfg M S) : Prop :=
  ∃ h : c.l ∈ Finset.insertNone S, b = microEntry M S c h

private theorem micro_respects (hs : TM2.Supports M S) :
    Respects (TM2.step M) (stackStep (microOp M S hs)) (MicroRel M S) := by
  rintro ⟨l,v,stk⟩ b ⟨hb,rfl⟩
  cases l with
  | none => simp [TM2.step, stackStep, microEntry, microNone, microOp]
  | some l =>
    simp only [TM2.step]
    obtain ⟨h, p⟩ := micro_stmt M S hs (M l)
      (microRoot_mem M S l (Finset.some_mem_insertNone.mp hb)) v stk
    exact ⟨_, ⟨h,rfl⟩, p⟩

private theorem micro_terminal (hs : TM2.Supports M S) (stop : σ) (stk : K → List Γ) :
    microOp M S hs (microNone M S stop) = .stop := rfl

private theorem micro_eval_iff (hs : TM2.Supports M S)
    (a : TM2.Cfg (fun _ : K => Γ) Λ σ) (ha : a.l ∈ Finset.insertNone S)
    (out : σ) (stk : K → List Γ) :
    Reaches (stackStep (microOp M S hs)) (microEntry M S a ha) (microNone M S out, stk) ↔
      (⟨none, out, stk⟩ : TM2.Cfg (fun _ : K => Γ) Λ σ) ∈ eval (TM2.step M) a := by
  have sm := micro_respects M S hs
  have hin : MicroRel M S a (microEntry M S a ha) := ⟨ha,rfl⟩
  constructor
  · intro h
    have he := mem_eval.mpr ⟨h, by simp [stackStep, micro_terminal]⟩
    obtain ⟨⟨l,v,s⟩, ⟨h, eq⟩, hval⟩ := tr_eval_rev sm hin he
    cases l with
    | none =>
      have hv : out = v := congrArg (fun c : MicroCfg M S => c.1.2) eq
      have hstk : stk = s := congrArg (fun c : MicroCfg M S => c.2) eq
      simpa only [hv, hstk] using hval
    | some l =>
      have hn : (none : Option (Statement K Γ Λ σ)) = some (M l) :=
        congrArg (fun c : MicroCfg M S => c.1.1.val) eq
      cases hn
  · intro h
    obtain ⟨_, ⟨_, rfl⟩, hb⟩ := tr_eval sm hin h
    exact (mem_eval.mp hb).1

end TuringSimulation

section WordDecisions

open Multiplicative StateTransition

private theorem computablePred_comp {A B : Type} [Primcodable A] [Primcodable B]
    {p : B → Prop} (hp : ComputablePred p) {f : A → B} (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨b, hb, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨b ∘ f, hb.comp hf, rfl⟩

private theorem finite_relator_words {A : Type} (R : Set (FreeGroup A)) (hR : R.Finite) :
    ∃ rs : List (Word A), wordRels rs = R := by
  classical
  have hm : Function.Surjective (@FreeGroup.mk A) := by
    intro g
    obtain ⟨w, hw⟩ := Quot.exists_rep g
    exact ⟨w, hw⟩
  choose select hs using hm
  refine ⟨hR.toFinset.toList.map select, ?_⟩
  ext g
  simp [wordRels, hs, Set.mem_setOf_eq]

private theorem finite_word_decision (solve : Input → Bool) (hc : Computable solve)
    (hs : ∀ d, Valid d → (solve d = true ↔ ExtendsInput d)) {A : Type} {r : ℕ}
    (e : A ≃ Fin r) (R : Set (FreeGroup A)) (hR : R.Finite) {w : ℕ → Word (Fin r)}
    (hw : Computable w) :
    ComputablePred (fun n => wordValue (PresentedGroup.of (rels := R) ∘ e.symm) (w n) = 1) := by
  let R' := FreeGroup.freeGroupCongr e '' R
  obtain ⟨rs, hrs⟩ := finite_relator_words R' (hR.image _)
  have h := computable_word_problem solve hc hs rs
  rw [hrs] at h
  refine (computablePred_comp h hw).of_eq (fun n => ?_)
  let f := (PresentedGroup.equivPresentedGroup R e).symm
  have hfun : (f.toMonoidHom : PresentedGroup R' → PresentedGroup R) ∘
      PresentedGroup.of (rels := R') = PresentedGroup.of (rels := R) ∘ e.symm := by
    funext x
    exact PresentedGroup.equivPresentedGroup_symm_apply_of x R e
  rw [← hfun, ← wordValue_hom]
  exact ⟨fun h => by rw [h, map_one], fun h => f.injective (h.trans (map_one f).symm)⟩

private theorem wordValue_nil {A G : Type} [Group G] (f : A → G) :
    wordValue f [] = 1 := by simp [wordValue, ← FreeGroup.one_eq_mk]

private theorem wordValue_replicate {A G : Type} [Group G] (f : A → G) (a : A × Bool) (n : ℕ) :
    wordValue f (List.replicate n a) = (if a.2 then f a.1 else (f a.1)⁻¹) ^ n := by
  induction n with
  | zero => simp [wordValue_nil]
  | succ n ih => rw [List.replicate_succ, wordValue_cons, ih, pow_succ']

private theorem prim_replicate {A : Type} [Primcodable A] (a : A) :
    Primrec (fun n => List.replicate n a) := by
  have h := Primrec.nat_rec₁ ([] : List A) (show Primrec₂ (fun (_ : ℕ) l => a :: l) from
    (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂)
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact congrArg (List.cons a) ih

private def configWord {r : ℕ} (x q : Fin r) (n : ℕ) (b : Bool) : Word (Fin r) :=
  List.replicate n (x,true) ++ [(q,b)] ++ List.replicate n (x,false)

private def commutatorWord {r : ℕ} (x q s : Fin r) (n : ℕ) : Word (Fin r) :=
  [(s,true)] ++ configWord x q n true ++ [(s,false)] ++ configWord x q n false

private theorem prim_commutatorWord {r : ℕ} (x q s : Fin r) :
    Primrec (commutatorWord x q s) := by
  have h (b : Bool) : Primrec (configWord x q · b) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (prim_replicate (x,true)) (Primrec.const [(q,b)]))
      (prim_replicate (x,false))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [(s,true)]) (h true)) (Primrec.const [(s,false)]))
    (h false)

private theorem commutatorWord_spec {r : ℕ} {G : Type} [Group G] (f : Fin r → G)
    (x q s : Fin r) (n : ℕ) :
    wordValue f (commutatorWord x q s n) = 1 ↔
      Commute (f s) (f x ^ n * f q * (f x ^ n)⁻¹) := by
  simp only [commutatorWord, configWord, wordValue_append, wordValue_replicate, wordValue_cons,
    wordValue_nil, if_true, if_false, Bool.false_eq_true, mul_one, inv_pow]
  rw [show
    f s * (f x ^ n * f q * (f x ^ n)⁻¹) * (f s)⁻¹ * (f x ^ n * (f q)⁻¹ * (f x ^ n)⁻¹) =
      (f s * (f x ^ n * f q * (f x ^ n)⁻¹)) * ((f x ^ n * f q * (f x ^ n)⁻¹) * f s)⁻¹ by group,
    mul_inv_eq_one]
  rfl

private theorem decide_stack_reach (solve : Input → Bool) (hc : Computable solve)
    (hs : ∀ d, Valid d → (solve d = true ↔ ExtendsInput d))
    {K Γ Q : Type} [DecidableEq K] [Fintype K] [Fintype Γ] [Fintype Q]
    (d : StackDigits Γ) (op : Q → Operation K Γ Q) (q : Q) (k : K)
    (stop : StackCfg K Γ Q) (ht : op stop.1 = .stop)
    (input : ℕ → List Γ) (hinput : Primrec (stackNum d ∘ input)) :
    ComputablePred (fun n => Reaches (stackStep op) (q, Function.update (fun _ => []) k (input n)) stop) := by
  classical
  let E := Rule op
  letI : Fintype E := Fintype.ofFinite E
  let L := stackLeft d op
  let R := stackRight d op
  let af := embedStack d stop
  let a (n : ℕ) : StackCfg K Γ Q := (q, Function.update (fun _ => []) k (input n))
  let p := machineRels L R af
  let f := PresentedGroup.of (rels := p)
  let e := Fintype.equivFin (Alphabet K Q E)
  let x := e (xLabel k)
  let y := e (qLabel q)
  let s := e sLabel
  let w (n : ℕ) := commutatorWord x y s (stackNum d (input n))
  have hw : Computable w := ((prim_commutatorWord x y s).comp hinput).to_comp
  refine (finite_word_decision solve hc hs e p (machineRels_finite L R af) hw).of_eq (fun n => ?_)
  change wordValue (f ∘ e.symm) (w n) = 1 ↔ Reaches (stackStep op) (a n) stop
  have hrun : Commute (f sLabel) (configElt f (embedStack d (a n))) ↔
      Relation.ReflTransGen (machineStep L R) (embedStack d (a n)) af :=
    halt_commutes L R af (embedStack d (a n)) (stack_deterministic d op) (stack_terminal d op ht _)
  rw [← stack_reach d op, ← hrun]
  rw [show w n = commutatorWord x y s (stackNum d (input n)) from rfl, commutatorWord_spec]
  have hcomm (i j : K) : Commute (f (xLabel i)) (f (xLabel j)) :=
    instruction_eq_of L R af (.inl (i,j))
  have hh : embedStack d (a n) = (q, Pi.single k (stackNum d (input n) : ℤ)) := by
    apply Prod.ext
    · rfl
    · funext i
      by_cases hi : i = k <;> simp [a, embedStack, Function.update, Pi.single_apply, stackNum, hi]
  rw [hh]
  simp [x, y, s, configElt, vectorProd_eq (f ∘ xLabel) hcomm, vectorHom_single]

end WordDecisions

section UniversalMachine

open Turing Turing.PartrecToTM2 StateTransition

private def tmDigit : Option Γ' → ℕ
  | none => 0
  | some .consₗ => 1
  | some .cons => 2
  | some .bit0 => 3
  | some .bit1 => 4

private def tmDigits : StackDigits Γ' where
  base := 5
  digit := tmDigit
  zero := rfl
  lt a := by cases a with | none => decide | some a => cases a <;> decide
  injective := by
    rintro (_|a) (_|b) h
    · rfl
    · cases b <;> contradiction
    · cases a <;> contradiction
    · cases a <;> cases b <;> first | rfl | contradiction

private def bitLetter (b : Bool) : Γ' := bif b then .bit1 else .bit0

private theorem trPos_bits (p : PosNum) : trPosNum p = (p : ℕ).bits.map bitLetter := by
  induction p with
  | one => simp [trPosNum, Nat.one_bits, bitLetter]
  | bit0 p ih =>
    rw [PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (Nat.ne_of_gt (PosNum.to_nat_pos p))]
    simp [trPosNum, ih, bitLetter]
  | bit1 p ih =>
    rw [PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
    simp [trPosNum, ih, bitLetter]

private theorem trNat_bits (n : ℕ) : trNat n = n.bits.map bitLetter := by
  let m := (n : Num)
  have he : (m : ℕ) = n := Num.to_of_nat n
  rw [← he, trNat, Num.of_to_nat]
  cases m with
  | zero => rfl
  | pos p => exact trPos_bits p

private def encodedInput (n : ℕ) : ℕ := stackNum tmDigits (trList [n])

private theorem encodedInput_zero : encodedInput 0 = 2 := rfl

private theorem encodedInput_bit (n : ℕ) (hn : n ≠ 0) :
    encodedInput n = 5 * encodedInput n.div2 + (bif n.bodd then 4 else 3) := by
  have hne : n.bits ≠ [] := by
    intro he
    apply hn
    exact Nat.size_eq_zero.mp (by rw [← Nat.size_eq_bits_len, he]; rfl)
  have hb : n.bits = n.bodd :: n.div2.bits := by
    rw [Nat.bodd_eq_bits_head, Nat.div2_bits_eq_tail]
    cases h : n.bits with
    | nil => exact (hne h).elim
    | cons b l => rfl
  simp only [encodedInput, trList, trNat_bits, hb, List.map_cons, List.cons_append]
  cases h : n.bodd <;> simp [stackNum, tmDigits, tmDigit, h, bitLetter]

private def encodedInputNext (l : List ℕ) : Option ℕ :=
  some (if l.length = 0 then 2 else
    5 * l.getD l.length.div2 0 + (bif l.length.bodd then 4 else 3))

private theorem prim_encodedInput : Primrec encodedInput := by
  have hg : Primrec encodedInputNext := by
    have hl := @Primrec.list_length ℕ _
    have hi := (Primrec.list_getD 0).comp Primrec.id (Primrec.nat_div2.comp hl)
    have hd := Primrec.cond (Primrec.nat_bodd.comp hl) (Primrec.const 4) (Primrec.const 3)
    exact Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp hl (Primrec.const 0)) (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hi) hd))
  have h := Primrec.nat_strong_rec (fun (_ : Unit) n => encodedInput n)
    (hg.comp Primrec.snd).to₂ (fun _ n => by
      by_cases hn : n = 0
      · subst n; rfl
      · have hb := Nat.binaryRec_decreasing hn
        simp [encodedInputNext, hn, List.getD, hb, encodedInput_bit n hn])
  exact h.comp (Primrec.const ()) Primrec.id

private def decodedCode (n : ℕ) : Nat.Partrec.Code :=
  (Encodable.decode n).getD .zero

private def haltingValue (n : ℕ) : Part ℕ :=
  (Nat.Partrec.Code.eval (decodedCode n) 0).map (fun _ => 0)

/- The compilation through `ToPartrec.Code.exists_code` and `PartrecToTM2.tr_eval`
also appears in the proof of `tarski-finite-basis-semigroups`. -/
private theorem compiled_halting :
    ∃ c : Turing.ToPartrec.Code, ∀ n : ℕ,
      halt [0] ∈ eval (TM2.step tr) (init c [n]) ↔ (Nat.Partrec.Code.eval (decodedCode n) 0).Dom := by
  have hd : Computable decodedCode :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const .zero)).to_comp
  have hf : Partrec haltingValue :=
    (Nat.Partrec.Code.eval_part.comp hd (Computable.const 0)).map
      (show Computable₂ (fun (_ _ : ℕ) => (0 : ℕ)) from (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code
    ((Nat.Partrec'.part_iff₁ (f := haltingValue)).mpr hf)
  refine ⟨c, fun n => ?_⟩
  have he : c.eval [n] = (fun x => [x]) <$> haltingValue n :=
    hc (⟨[n], rfl⟩ : List.Vector ℕ 1)
  rw [PartrecToTM2.tr_eval, he, Part.dom_iff_mem]
  let p : Part ℕ := Nat.Partrec.Code.eval (decodedCode n) 0
  change halt [0] ∈ Part.map halt (Part.map (fun x : ℕ => [x])
    (Part.map (fun _ : ℕ => (0 : ℕ)) p)) ↔ ∃ a, a ∈ p
  constructor
  · intro h
    obtain ⟨_, h, _⟩ := (Part.mem_map_iff halt).mp h
    obtain ⟨_, h, _⟩ := (Part.mem_map_iff (fun x : ℕ => [x])).mp h
    obtain ⟨a, ha, _⟩ := (Part.mem_map_iff (fun _ : ℕ => (0 : ℕ))).mp h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact Part.mem_map halt (Part.mem_map (fun x : ℕ => [x])
      (Part.mem_map (fun _ : ℕ => (0 : ℕ)) ha))

private theorem no_solver (solve : Input → Bool) (hc : Computable solve)
    (hs : ∀ d, Valid d → (solve d = true ↔ ExtendsInput d)) : False := by
  classical
  obtain ⟨c, hcode⟩ := compiled_halting
  let M := tr
  let S := codeSupp c .halt
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  letI : Fintype K' :=
    ⟨{.main, .rev, .aux, .stack}, fun k => by cases k <;> simp⟩
  have hh : TM2.Supports M S := tr_supports c .halt
  let op := microOp M S hh
  let q := microSome M S (M (trNormal c .halt)) (microRoot_mem M S _ hh.1) none
  let stop : MicroCfg M S := (microNone M S none, K'.elim (trList [0]) [] [] [])
  have hstop : op stop.1 = .stop := rfl
  have h := decide_stack_reach solve hc hs tmDigits op q K'.main stop hstop
    (fun n => trList [n]) prim_encodedInput
  have h' : ComputablePred (fun n => (Nat.Partrec.Code.eval (decodedCode n) 0).Dom) := by
    apply h.of_eq
    intro n
    have hinit : (init c [n]).l ∈ Finset.insertNone S := Finset.some_mem_insertNone.mpr hh.1
    have he := micro_eval_iff M S hh (init c [n]) hinit none (K'.elim (trList [0]) [] [] [])
    rw [← hcode n]
    convert he using 2
    · apply Prod.ext
      · rfl
      · funext k
        cases k <;> simp [Function.update, K'.elim, microEntry, init]
    · rfl
  apply ComputablePred.halting_problem 0
  exact (computablePred_comp h' Primrec.encode.to_comp).of_eq (fun b => by
    simp [decodedCode])

end UniversalMachine

end OMA.Mo420480

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420480.main) := by
  rintro ⟨solve, hc, hs⟩
  exact OMA.Mo420480.no_solver solve hc hs
