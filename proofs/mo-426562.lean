import OMAStatements.S_mo_426562
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_426562
open Finset OMA.S_mo_426562
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Bool)

lemma equalRows {k l m : ℕ} (h : regular G k l m) (x y : V) (e : x ≠ y) :
    #(univ.filter fun z => G x z = G y z) ≤ Fintype.card V - 2*(k - max l m) := by
  have a := card_sdiff_add_card_inter (row G x) (row G y)
  have b := card_sdiff_add_card_inter (row G y) (row G x)
  rw [inter_comm (row G y)] at b
  have c := h.2.2.2 x y e
  have f := card_filter_add_card_filter_not (s := univ) (fun z => G x z = G y z)
  have w : (univ.filter fun z => ¬ G x z = G y z) =
      (row G x \ row G y) ∪ (row G y \ row G x) := by
    ext z
    cases hx : G x z <;> cases hy : G y z <;> simp [row,hx,hy]
  have dj : Disjoint (row G x \ row G y) (row G y \ row G x) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [w,card_union_of_disjoint dj,card_univ] at f
  rw [h.2.2.1 x] at a
  rw [h.2.2.1 y] at b
  split at c <;> omega

lemma resolve {k l m r : ℕ} (h : regular G k l m)
    (small : (Fintype.card V)^2 * (Fintype.card V - 2*(k - max l m))^r < (Fintype.card V)^r) :
    ∃ a : Fin r → V, Function.Injective (sig G a) := by
  let n := Fintype.card V
  let q := n - 2*(k - max l m)
  let P := (univ : Finset (V × V)).filter (fun z => z.1 ≠ z.2)
  let bad := fun z : V × V =>
    (univ : Finset (Fin r → V)).filter (fun a => sig G a z.1 = sig G a z.2)
  have b (z) (hz : z ∈ P) : #(bad z) ≤ q^r := by
    let E := univ.filter fun v => G z.1 v = G z.2 v
    let lift : ↥(bad z) → (Fin r → ↥E) :=
      fun a i => ⟨a.val i,mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp a.property).2 i⟩⟩
    have inj : Function.Injective lift := by
      intro a d e
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
    have j := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at j
    exact j.trans (Nat.pow_le_pow_left (equalRows G h _ _ (mem_filter.mp hz).2) _)
  have p : #P ≤ n^2 := by
    simpa [n,pow_two] using card_le_univ P
  have cap : #(P.biUnion bad) < Fintype.card (Fin r → V) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt _ small
    refine card_biUnion_le.trans ((sum_le_sum b).trans ?_)
    rw [sum_const_nat (m := q^r) (fun _ _ => rfl)]
    exact Nat.mul_le_mul_right _ p
  by_contra none
  apply (not_le_of_gt cap)
  rw [← card_univ]
  apply card_le_card
  intro a _
  by_contra clean
  apply none
  refine ⟨a,?_⟩
  intro x y eq
  by_contra ne
  exact clean (mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,ne⟩,
    mem_filter.mpr ⟨mem_univ _,eq⟩⟩)

end OMA.P_mo_426562

open OMA.P_mo_426562 OMA.S_mo_426562 in
theorem OMA.solution : type_of% @OMA.S_mo_426562.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro V _ _ G k l m r h _ small
    exact resolve G h small
  · intro V W _ _ G H r a size inj
    constructor
    · rintro ⟨e,iso⟩
      have matchSig (x) : sig G a x = sig H (e ∘ a) (e x) := funext fun i => iso x (a i)
      have forced (x u) (h : sig G a x = sig H (e ∘ a) u) : x = e.symm u := by
        apply inj
        rw [h,matchSig (e.symm u),e.apply_symm_apply]
      refine ⟨e ∘ a,fun x => ⟨e x,matchSig x⟩,?_⟩
      intro x y u v h j
      rw [forced x u h,forced y v j,iso,e.apply_symm_apply,e.apply_symm_apply]
    · rintro ⟨b,existsMatch,ok⟩
      choose f hf using existsMatch
      have fi : Function.Injective f := by
        intro x y h
        apply inj
        rw [hf x,hf y,h]
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,size⟩),
        fun x y => ok x y _ _ (hf x) (hf y)⟩
  · unfold regular
    decide
  · exact fun h => (by decide : (1 : Fin 5) ≠ 4) (h (by decide))
  · unfold Function.Injective
    decide
