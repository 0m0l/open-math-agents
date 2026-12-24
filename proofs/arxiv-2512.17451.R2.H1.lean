import OMAReductions.R_arxiv_2512_17451_R2
import Mathlib
open Finset SimpleGraph OMA.S_arxiv_2512_17451
open Module

private def incl {V W : Finset ℤ} {s t : Finset (ℤ × ℤ)} (h : V ⊆ W) (sub : s ⊆ t) :
    finiteGraph V s →g finiteGraph W t where
  toFun x := ⟨x.val,h x.property⟩
  map_rel' := by
    intro x y he
    exact ⟨fun e => he.1 (Subtype.ext (congrArg (fun z : ↥W => z.val) e)),he.2.imp (@sub _) (@sub _)⟩

private def pull {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    (H.ConnectedComponent → ℚ) →ₗ[ℚ] (G.ConnectedComponent → ℚ) where
  toFun z c := z (c.map f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dimBound {A B C D : Type} [Finite A] [Finite B] [Finite C] [Finite D]
    (f : ((A → ℚ) × (B → ℚ)) →ₗ[ℚ] (C → ℚ))
    (g : (D → ℚ) →ₗ[ℚ] ((A → ℚ) × (B → ℚ)))
    (ker : LinearMap.ker f ≤ LinearMap.range g) :
    Nat.card A + Nat.card B ≤ Nat.card C + Nat.card D := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  have one := Submodule.finrank_le (LinearMap.range f)
  have two := (Submodule.finrank_mono ker).trans (LinearMap.finrank_range_le g)
  have total := Nat.add_le_add one two
  rw [LinearMap.finrank_range_add_finrank_ker] at total
  simpa only [finrank_prod, finrank_pi, Nat.card_eq_fintype_card] using total

private theorem along {V : Type} {G : SimpleGraph V} (u : V → ℚ)
    (h : ∀ a b, G.Adj a b → u a = u b) {a b : V} (p : G.Walk a b) : u a = u b := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

theorem OMA.solution : OMA.R_arxiv_2512_17451_R2.H1 := by
  classical
  intro V W vw s t hs
  let i : finiteGraph V (s ∩ t) →g finiteGraph V s := incl (by rfl) inter_subset_left
  let j : finiteGraph V (s ∩ t) →g finiteGraph W t := incl vw inter_subset_right
  let a : finiteGraph V s →g finiteGraph W (s ∪ t) := incl vw subset_union_left
  let b : finiteGraph W t →g finiteGraph W (s ∪ t) := incl (by rfl) subset_union_right
  apply dimBound ((pull i).coprod (-(pull j))) ((pull a).prod (pull b))
  rintro ⟨u,v⟩ h
  let w (x : ↥W) := v ((finiteGraph W t).connectedComponentMk x)
  have agree (x : ↥V) : u ((finiteGraph V s).connectedComponentMk x) =
      w ⟨x.val,vw x.property⟩ := by
    have e := congrFun (LinearMap.mem_ker.mp h) ((finiteGraph V (s ∩ t)).connectedComponentMk x)
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact e)
  have old (x y : ↥W) (edge : (x.val,y.val) ∈ s) : w x = w y := by
    obtain ⟨xy,lt⟩ := mem_filter.mp (hs edge)
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    let x' : ↥V := ⟨x.val,hx⟩
    let y' : ↥V := ⟨y.val,hy⟩
    have adj : (finiteGraph V s).Adj x' y' :=
      ⟨fun e => (ne_of_lt lt) (congrArg (fun z : ↥V => z.val) e), Or.inl edge⟩
    exact (agree x').symm.trans ((congrArg u
      (ConnectedComponent.connectedComponentMk_eq_of_adj adj)).trans (agree y'))
  have both (x y : ↥W) (e : (finiteGraph W (s ∪ t)).Adj x y) : w x = w y := by
    have now (et : (finiteGraph W t).Adj x y) : w x = w y :=
      congrArg v (ConnectedComponent.connectedComponentMk_eq_of_adj et)
    rcases e.2 with hxy | hyx
    · rcases mem_union.mp hxy with a1 | b1
      · exact old x y a1
      · exact now ⟨e.1,Or.inl b1⟩
    · rcases mem_union.mp hyx with a1 | b1
      · exact (old y x a1).symm
      · exact now ⟨e.1,Or.inr b1⟩
  refine ⟨ConnectedComponent.lift w (fun _ _ p _ => along w both p),?_⟩
  apply Prod.ext
  · funext c
    induction c using ConnectedComponent.ind with
    | _ x => exact (agree x).symm
  · funext c
    induction c using ConnectedComponent.ind with
    | _ x => rfl
