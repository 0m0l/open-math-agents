import OMAStatements.S_mo_155879
import Mathlib

open CategoryTheory CategoryTheory.Limits SSet Simplicial PartialOrder

namespace OMA_Helpers
noncomputable section

abbrev U := ULift.{0} (Fin 3)
abbrev P := NonemptyFiniteChains U
abbrev D := stdSimplex.{0}.obj ⦋2⦌

def cut (k : Fin 3) : ⦋2⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => min i k, fun _ _ h => min_le_min_right _ h⟩

def c (k : Fin 3) : D ⟶ D := SSet.stdSimplex.map (cut k)

def m (k : Fin 3) : U →o U :=
  ⟨fun i => min i (ULift.up k), fun _ _ h => min_le_min_right _ h⟩

def low (i : U) : P where
  finset := Finset.univ.filter (· ≤ i)
  nonempty := ⟨i, by simp⟩
  comparable a b := le_total a.val b.val

def s : U →o P :=
  ⟨low, fun _ _ h _ hx => by
    simp [low] at hx ⊢
    exact hx.trans h⟩

def r : P →o U :=
  ⟨fun p => p.finset.max' p.nonempty, fun _ _ h =>
    Finset.le_max' _ _ (h (Finset.max'_mem _ _))⟩

lemma mem (i j : U) : j ∈ (s i).finset ↔ j ≤ i := by
  change j ∈ (low i).finset ↔ _
  simp [low]

lemma rs (i : U) : r (s i) = i := by
  apply le_antisymm
  · exact Finset.max'_le _ (s i).nonempty _ (fun j hj => (mem i j).mp hj)
  · exact Finset.le_max' _ _ ((mem i i).mpr le_rfl)

lemma sm (i : U) (k : Fin 3) : s (m k i) = (s i).map (m k) := by
  apply NonemptyFiniteChains.ext
  ext j
  simp only [NonemptyFiniteChains.mem_map_iff, mem]
  constructor
  · intro h
    exact ⟨j, (le_min_iff.mp h).1, min_eq_left (le_min_iff.mp h).2⟩
  · rintro ⟨a, ha, rfl⟩
    exact (m k).monotone ha

lemma rm (p : P) (k : Fin 3) : r (p.map (m k)) = m k (r p) := by
  apply le_antisymm
  · refine Finset.max'_le _ (p.map (m k)).nonempty _ ?_
    intro j hj
    obtain ⟨a, ha, rfl⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).mp hj
    exact (m k).monotone (Finset.le_max' _ _ ha)
  · apply Finset.le_max'
    exact (NonemptyFiniteChains.mem_map_iff _ _ _).mpr ⟨r p, Finset.max'_mem _ p.nonempty, rfl⟩

lemma thin {A B : Type} [Category A] [PartialOrder B] {F G : A ⥤ B}
    (h : ∀ i, F.obj i = G.obj i) : F = G :=
  CategoryTheory.Functor.ext h (by intros; apply Subsingleton.elim)

def S : D ⟶ nerve P := (stdSimplex.isoNerve 2).hom ≫ nerveMap s.monotone.functor
def R : nerve P ⟶ D := nerveMap r.monotone.functor ≫ (stdSimplex.isoNerve 2).inv
def d (k : Fin 3) : nerve P ⟶ nerve P := SimplexCategory.sd.map (cut k)

lemma Sc (k : Fin 3) : c k ≫ S = S ≫ d k := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨n⟩⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  apply thin
  intro i
  exact sm (ULift.up ((show Δ[2] _⦋n⦌ from x) i)) k

lemma Rc (k : Fin 3) : d k ≫ R = R ≫ c k := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨n⟩⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  change (_ : Δ[2] _⦋n⦌) = _
  ext i : 1
  exact congrArg ULift.down (rm (x.obj i) k)

lemma SR : S ≫ R = 𝟙 D := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨n⟩⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  change (_ : Δ[2] _⦋n⦌) = _
  ext i : 1
  exact congrArg ULift.down (rs (ULift.up ((show Δ[2] _⦋n⦌ from x) i)))

abbrev X := coequalizer (c 0) (c 1)
abbrev q : D ⟶ X := coequalizer.π (c 0) (c 1)
abbrev I : sd.obj D ≅ nerve P := stdSimplex.sdIso.app ⦋2⦌

lemma nat (k : Fin 3) : sd.map (c k) ≫ I.hom = I.hom ≫ d k :=
  stdSimplex.sdIso.hom.naturality (cut k)

lemma nat' (k : Fin 3) : d k ≫ I.inv = I.inv ≫ sd.map (c k) :=
  stdSimplex.sdIso.inv.naturality (cut k)

lemma split : ∃ (a : X ⟶ sd.obj X) (b : sd.obj X ⟶ X), a ≫ b = 𝟙 X := by
  have h : c 0 ≫ q = c 1 ≫ q := coequalizer.condition _ _
  have ha : c 0 ≫ S ≫ I.inv ≫ sd.map q = c 1 ≫ S ≫ I.inv ≫ sd.map q := by
    rw [← Category.assoc, ← Category.assoc (c 1), Sc, Sc, Category.assoc,
      Category.assoc, ← Category.assoc (d 0), ← Category.assoc (d 1), nat', nat',
      Category.assoc, Category.assoc, ← sd.map_comp, ← sd.map_comp, h]
  have hb : sd.map (c 0) ≫ I.hom ≫ R ≫ q = sd.map (c 1) ≫ I.hom ≫ R ≫ q := by
    rw [← Category.assoc, ← Category.assoc (sd.map (c 1)), nat, nat, Category.assoc,
      Category.assoc, ← Category.assoc (d 0), ← Category.assoc (d 1), Rc, Rc,
      Category.assoc, Category.assoc, h]
  let L := isColimitOfHasCoequalizerOfPreservesColimit sd (c 0) (c 1)
  let b := L.desc (Cofork.ofπ _ hb)
  have eb : sd.map q ≫ b = I.hom ≫ R ≫ q := Cofork.IsColimit.π_desc L
  refine ⟨coequalizer.desc _ ha, b, ?_⟩
  apply (cancel_epi q).mp
  rw [← Category.assoc, coequalizer.π_desc, Category.assoc, Category.assoc, eb,
    Iso.inv_hom_id_assoc, ← Category.assoc, SR, Category.id_comp, Category.comp_id]

def edge (i : Fin 3) : Δ[2] _⦋1⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j => if j = 0 then i else 2, by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all
      omega⟩)

lemma distinct : q.app _ (edge 0) ≠ q.app _ (edge 1) := by
  let E := (evaluation SimplexCategoryᵒᵖ (Type)).obj (Opposite.op ⦋1⦌)
  let t : E.obj D ⟶ Fin 3 := TypeCat.ofHom (fun (x : Δ[2] _⦋1⦌) =>
    if x 1 = 2 then x 0 else 0)
  have ht : E.map (c 0) ≫ t = E.map (c 1) ≫ t := by
    apply ConcreteCategory.hom_ext
    intro x
    let y : Δ[2] _⦋1⦌ := x
    change (if min (y 1) 0 = 2 then min (y 0) 0 else 0) =
      (if min (y 1) 1 = 2 then min (y 0) 1 else 0)
    exact (by decide : ∀ a b : Fin 3,
      (if min a 0 = 2 then min b 0 else 0) =
      (if min a 1 = 2 then min b 1 else 0)) _ _
  let L := isColimitOfHasCoequalizerOfPreservesColimit E (c 0) (c 1)
  let b := L.desc (Cofork.ofπ _ ht)
  have eb : E.map q ≫ b = t := Cofork.IsColimit.π_desc L
  intro h
  have he : (E.map q ≫ b) (edge 0) = (E.map q ≫ b) (edge 1) :=
    congrArg (fun x => b x) h
  rw [eb] at he
  exact (by decide : (0 : Fin 3) ≠ 1) he

lemma impossible {V : Type} [PartialOrder V] (f : X ⟶ nerve V) [Mono f] : False := by
  apply distinct
  apply (mono_iff_injective (f.app (Opposite.op ⦋1⦌))).mp
    ((NatTrans.mono_iff_mono_app f).mp inferInstance _)
  let g := q ≫ f
  change g.app _ (edge 0) = g.app _ (edge 1)
  apply thin
  intro i
  let v : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk (OrderHom.const _ i)
  suffices h : g.app _ (D.map v.op (edge 0)) = g.app _ (D.map v.op (edge 1)) by
    rw [g.naturality_apply, g.naturality_apply] at h
    exact congrArg (fun x : (nerve V) _⦋0⦌ => x.obj 0) h
  have hc : c 0 ≫ g = c 1 ≫ g := by
    unfold g
    rw [← Category.assoc, ← Category.assoc, show c 0 ≫ q = c 1 ≫ q from coequalizer.condition _ _]
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc (Opposite.op ⦋0⦌))
      (D.map v.op (edge 1))
  · rfl

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155879.main) := by
  intro h
  obtain ⟨V, o, f, hf⟩ := h X
  obtain ⟨a, b, hab⟩ := OMA_Helpers.split
  have : Mono a := mono_of_mono_fac (show a ≫ b = 𝟙 X from hab)
  have : Mono (sd.map a) := mono_of_mono_fac
    (show sd.map a ≫ sd.map b = 𝟙 _ by rw [← sd.map_comp, hab, sd.map_id])
  exact impossible (a ≫ sd.map a ≫ f)
