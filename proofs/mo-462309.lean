import OMAStatements.S_mo_462309
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Opposite TopologicalSpace

namespace OMA.X123w2A

inductive Pt : Type
  | t1 | t2 | p | q | r
  deriving DecidableEq

open Pt OMA.S_mo_462309

instance : Fintype Pt := ⟨{t1, t2, p, q, r}, by intro x; cases x <;> simp⟩

instance ptTop : TopologicalSpace Pt where
  IsOpen s := ∀ x ∈ s, x ≠ t1 → x ≠ t2 → t1 ∈ s ∧ t2 ∈ s
  isOpen_univ := fun _ _ _ _ => ⟨trivial, trivial⟩
  isOpen_inter := fun s u hs hu x hx h1 h2 =>
    ⟨⟨(hs x hx.1 h1 h2).1, (hu x hx.2 h1 h2).1⟩, ⟨(hs x hx.1 h1 h2).2, (hu x hx.2 h1 h2).2⟩⟩
  isOpen_sUnion := fun S hS x hx h1 h2 => by
    obtain ⟨s, hsS, hxs⟩ := hx
    exact ⟨⟨s, hsS, (hS s hsS x hxs h1 h2).1⟩, ⟨s, hsS, (hS s hsS x hxs h1 h2).2⟩⟩

lemma spec1 (w : Pt) (h1 : w ≠ t1) (h2 : w ≠ t2) : t1 ⤳ w := by
  rw [specializes_iff_forall_open]
  intro s hs hw
  exact (hs w hw h1 h2).1

lemma spec2 (w : Pt) (h1 : w ≠ t1) (h2 : w ≠ t2) : t2 ⤳ w := by
  rw [specializes_iff_forall_open]
  intro s hs hw
  exact (hs w hw h1 h2).2

abbrev XX : TopCat.{0} := TopCat.of Pt

def incl {U V : Opens XX} (h : U ≤ V) : C(U, V) :=
  ⟨fun x => ⟨x.1, h x.2⟩, by fun_prop⟩

noncomputable def PF : XX.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of C(U.unop, ℤ)
  map {U V} i := AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom' (incl i.unop.le))
  map_id U := by ext; rfl
  map_comp f g := by ext; rfl

noncomputable def PFiso : PF ⋙ forget AddCommGrpCat ≅
    TopCat.subpresheafToTypes (TopCat.continuousPrelocal XX (TopCat.of ℤ)) :=
  NatIso.ofComponents (fun U =>
    { hom := TypeCat.ofHom (fun (f : C(U.unop, ℤ)) => ⟨fun x => f x, f.continuous⟩)
      inv := TypeCat.ofHom (fun f => (⟨f.1, f.2⟩ : C(U.unop, ℤ))) })
    (fun _ => rfl)

lemma PF_isSheaf : PF.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)]
  exact TopCat.Presheaf.isSheaf_of_iso PFiso.symm
    (TopCat.subpresheafToTypes.isSheaf (TopCat.continuousLocal XX (TopCat.of ℤ)))

noncomputable def FF : XX.Sheaf AddCommGrpCat.{0} := ⟨PF, PF_isSheaf⟩


def memb (i : Fin 3) (x : Pt) : Prop := (i = 0 → x ≠ r) ∧ (i = 1 → x ≠ q) ∧ (i = 2 → x ≠ p)

instance (i : Fin 3) (x : Pt) : Decidable (memb i x) := by unfold memb; infer_instance

lemma memb_t1 (i : Fin 3) : memb i t1 := by revert i; decide
lemma memb_t2 (i : Fin 3) : memb i t2 := by revert i; decide

def UU (i : Fin 3) : Opens XX :=
  ⟨{x | memb i x}, fun _ _ _ _ => ⟨memb_t1 i, memb_t2 i⟩⟩

def VV (j : Fin 2) : Opens XX := UU j.castSucc

def sg (i j k : Fin 3) : ℤ :=
  if i = j ∨ j = k ∨ i = k then 0 else
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else -1

lemma sg_alt (i j k l : Fin 3) : sg j k l - sg i k l + sg i j l - sg i j k = 0 := by
  revert i j k l; decide

lemma sg_ne (i j k : Fin 3) (h : sg i j k ≠ 0) (x : Pt) (hi : memb i x) (hj : memb j x)
    (hk : memb k x) : x = t1 ∨ x = t2 := by
  revert i j k x; decide

lemma sg_cs (i j k : Fin 2) : sg i.castSucc j.castSucc k.castSucc = 0 := by
  revert i j k; decide

def ind (x : Pt) : ℤ := if x = t1 then 1 else 0

lemma cont (i j k : Fin 3) :
    Continuous (fun x : (Triple UU i j k : Opens XX) => sg i j k * ind x.1) := by
  by_cases hs : sg i j k = 0
  · simp only [hs, zero_mul]; exact continuous_const
  · have hd : DiscreteTopology (Triple UU i j k : Opens XX) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro y
      rw [isOpen_induced_iff]
      refine ⟨{y.1}, ?_, ?_⟩
      · intro z hz h1 h2
        have hz' : z = y.1 := hz
        rcases sg_ne i j k hs y.1 y.2.1.1 y.2.1.2 y.2.2 with h | h
        · exact absurd (hz'.trans h) h1
        · exact absurd (hz'.trans h) h2
      · ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact Subtype.ext_iff.symm
    exact continuous_of_discreteTopology

def cc : C2 FF.presheaf UU := fun i j k => (⟨fun x => sg i j k * ind x.1, cont i j k⟩ : C(_, ℤ))

def ev {S : Opens XX} (f : Sections FF.presheaf S) (x : S) : ℤ :=
  @DFunLike.coe C(S, ℤ) S (fun _ => ℤ) _ f x

lemma eqpair (S : Opens XX) (f : Sections FF.presheaf S) (w : Pt) (hw : w ∈ S) (h1 : t1 ∈ S) (h2 : t2 ∈ S)
    (hw1 : w ≠ t1) (hw2 : w ≠ t2) : ev f ⟨t1, h1⟩ = ev f ⟨t2, h2⟩ := by
  let f : C(S, ℤ) := f
  have a1 : (⟨t1, h1⟩ : S) ⤳ ⟨w, hw⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (spec1 w hw1 hw2)
  have a2 : (⟨t2, h2⟩ : S) ⤳ ⟨w, hw⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (spec2 w hw1 hw2)
  exact (a1.map f.continuous).eq.trans (a2.map f.continuous).eq.symm

lemma hU : Cover UU := fun x => by
  cases x
  · exact ⟨0, memb_t1 0⟩
  · exact ⟨0, memb_t2 0⟩
  · exact ⟨0, show memb 0 p by decide⟩
  · exact ⟨0, show memb 0 q by decide⟩
  · exact ⟨1, show memb 1 r by decide⟩

lemma hV : Cover VV := fun x => by
  cases x
  · exact ⟨0, memb_t1 0⟩
  · exact ⟨0, memb_t2 0⟩
  · exact ⟨0, show memb 0 p by decide⟩
  · exact ⟨0, show memb 0 q by decide⟩
  · exact ⟨1, show memb 1 r by decide⟩

lemma cc_cocycle : Cocycle FF.presheaf UU cc := by
  intro i j k l
  apply ContinuousMap.ext
  intro x
  change sg j k l * ind x.1 - sg i k l * ind x.1 + sg i j l * ind x.1 - sg i j k * ind x.1 = 0
  linear_combination (ind x.1) * sg_alt i j k l

lemma refine_zero : coboundary FF.presheaf VV 0 =
    refineCocycle FF.presheaf (U := UU) (V := VV) Fin.castSucc (fun _ => le_rfl) cc := by
  funext i j k
  apply ContinuousMap.ext
  intro x
  change (0 : ℤ) - 0 + 0 = sg i.castSucc j.castSucc k.castSucc * ind x.1
  rw [sg_cs]; ring

lemma not_cob (b : C1 FF.presheaf UU) : coboundary FF.presheaf UU b ≠ cc := by
  intro hb
  have e : (coboundary FF.presheaf UU b 0 1 2 : C(Triple UU 0 1 2, ℤ)) = cc 0 1 2 :=
    congrFun (congrFun (congrFun hb 0) 1) 2
  have e1 := congrArg (fun f : C((Triple UU 0 1 2 : Opens XX), ℤ) =>
    f ⟨t1, ⟨⟨memb_t1 0, memb_t1 1⟩, memb_t1 2⟩⟩) e
  have e2 := congrArg (fun f : C((Triple UU 0 1 2 : Opens XX), ℤ) =>
    f ⟨t2, ⟨⟨memb_t2 0, memb_t2 1⟩, memb_t2 2⟩⟩) e
  change ev (b 1 2) ⟨t1, _⟩ - ev (b 0 2) ⟨t1, _⟩ + ev (b 0 1) ⟨t1, _⟩ = sg 0 1 2 * ind t1 at e1
  change ev (b 1 2) ⟨t2, _⟩ - ev (b 0 2) ⟨t2, _⟩ + ev (b 0 1) ⟨t2, _⟩ = sg 0 1 2 * ind t2 at e2
  have q12 := eqpair (Pair UU 1 2) (b 1 2) r ⟨show memb 1 r by decide, show memb 2 r by decide⟩
    ⟨memb_t1 1, memb_t1 2⟩ ⟨memb_t2 1, memb_t2 2⟩ (by decide) (by decide)
  have q02 := eqpair (Pair UU 0 2) (b 0 2) q ⟨show memb 0 q by decide, show memb 2 q by decide⟩
    ⟨memb_t1 0, memb_t1 2⟩ ⟨memb_t2 0, memb_t2 2⟩ (by decide) (by decide)
  have q01 := eqpair (Pair UU 0 1) (b 0 1) p ⟨show memb 0 p by decide, show memb 1 p by decide⟩
    ⟨memb_t1 0, memb_t1 1⟩ ⟨memb_t2 0, memb_t2 1⟩ (by decide) (by decide)
  have s1 : sg 0 1 2 = 1 := by decide
  have i1 : ind t1 = 1 := rfl
  have i2 : ind t2 = 0 := rfl
  rw [s1, i1] at e1
  rw [s1, i2] at e2
  linarith

end OMA.X123w2A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462309.main) := by
  intro H
  obtain ⟨b, hb⟩ := H OMA.X123w2A.XX OMA.X123w2A.FF (Fin 3) (Fin 2) OMA.X123w2A.UU
    OMA.X123w2A.VV OMA.X123w2A.hU OMA.X123w2A.hV Fin.castSucc (fun _ => le_rfl)
    OMA.X123w2A.cc OMA.X123w2A.cc_cocycle ⟨0, OMA.X123w2A.refine_zero⟩
  exact OMA.X123w2A.not_cob b hb
