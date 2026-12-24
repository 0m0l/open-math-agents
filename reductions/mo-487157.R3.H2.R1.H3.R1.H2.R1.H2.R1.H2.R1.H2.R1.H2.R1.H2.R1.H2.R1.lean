import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.S_mo_487157 (Cell SideConnected)

namespace Pocket

/-- A sealed pocket narrower than every tile in one coordinate cannot exist.
Only the actual side-connectivity definition and coverage are needed. -/
theorem no_thin_pocket
    {p : ℕ} (tiles : Fin p → Finset Cell)
    (ht : ∀ i, SideConnected (tiles i))
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i, z ∈ tiles i) ↔ (0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)))
    (r : ℤ)
    (hspan : ∀ (i : Fin p) (v : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      r ≤ |(if v then a.2 else a.1) - (if v then b.2 else b.1)|)
    (i : Fin p) : ¬ (∃ (Q : Set Cell) (v : Bool),
    Q.Nonempty ∧
    (∀ a ∈ Q, (0 ≤ a.1 ∧ a.1 < (p : ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (p : ℤ)) ∧ a ∉ tiles i) ∧
    (∀ a ∈ Q, ∀ b, (0 ≤ b.1 ∧ b.1 < (p : ℤ) ∧ 0 ≤ b.2 ∧ b.2 < (p : ℤ)) →
      |a.1 - b.1| + |a.2 - b.2| = 1 → b ∈ Q ∨ b ∈ tiles i) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, |(if v then a.2 else a.1) - (if v then b.2 else b.1)| < r)) := by
  intro hpocket
  obtain ⟨Q, v, ⟨q, hq⟩, hQB, hclosed, hthin⟩ := hpocket
  obtain ⟨j, hj⟩ := (hb q).mpr (hQB q hq).1
  have hji : j ≠ i := by
    intro hij
    subst j
    exact (hQB q hq).2 hj
  have hw : ∀ y ∈ tiles j, y ∈ Q := by
    intro y hy
    have hr := (ht j).2 q hj y hy
    -- Isolate induction into a generalized closure claim if dependent
    -- induction on hr leaves an extra hy argument.
    have walk : ∀ w : Cell, Relation.ReflTransGen
        (fun a b : Cell => a ∈ tiles j ∧ b ∈ tiles j ∧ (|a.1 - b.1| + |a.2 - b.2| = 1)) q w →
        w ∈ Q := by
      intro w hwalk
      induction hwalk with
      | refl => exact hq
      | @tail z w _ e ih =>
        obtain ⟨hz, hw, hzw⟩ := e
        rcases hclosed z ih w ((hb w).mp ⟨j, hw⟩) hzw with hmem | hanchor
        · exact hmem
        · exact False.elim ((Finset.disjoint_left.mp (hd j i hji)) hw hanchor)
    exact walk y hr
  obtain ⟨a, ha, b, hb', hab⟩ := hspan j v
  exact (not_lt_of_ge hab) (hthin a (hw a ha) b (hw b hb'))

/-- Exact partition of the odd-length bottom row, using actual board coverage
and disjointness, not an assumed area count. -/
theorem bottom_card_sum
    {p : ℕ} (tiles : Fin p → Finset Cell)
    (hp : 0 < p)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i, z ∈ tiles i) ↔ (0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) :
    (∑ i : Fin p, (((tiles i).filter (fun z => z.2 = 0))).card) = p := by
  classical
  let f : Fin p → Cell := fun x => ((x.val : ℤ), 0)
  let B : Finset Cell := Finset.univ.image f
  let R : Fin p → Finset Cell := fun i => ((tiles i).filter (fun z => z.2 = 0))
  have hfi : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg Prod.fst hab
    change (a.val : ℤ) = (b.val : ℤ) at h
    exact_mod_cast h
  have hBc : B.card = p := by
    change (Finset.univ.image f).card = p
    rw [Finset.card_image_of_injective _ hfi]
    simp
  have hBd : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint R := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.disjoint_left.mp (hd i j hij))
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1
  have hU : (Finset.univ : Finset (Fin p)).biUnion R = B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
      have hm : z ∈ tiles i ∧ z.2 = 0 := Finset.mem_filter.mp hi
      have hboard := (hb z).mp ⟨i, hm.1⟩
      obtain ⟨h0, hlt, _, _⟩ := hboard
      have hidx : z.1.toNat < p := by omega
      apply Finset.mem_image.mpr
      refine ⟨⟨z.1.toNat, hidx⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · change (z.1.toNat : ℤ) = z.1
        omega
      · exact hm.2.symm
    · intro hz
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
      have hboard : (0 ≤ (f x).1 ∧ (f x).1 < (p : ℤ) ∧ 0 ≤ (f x).2 ∧ (f x).2 < (p : ℤ)) := by
        dsimp [f]
        have hxl := x.isLt
        omega
      obtain ⟨i, hi⟩ := (hb (f x)).mpr hboard
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [← hx]
      exact Finset.mem_filter.mpr ⟨hi, rfl⟩
  calc
    (∑ i : Fin p, (((tiles i).filter (fun z => z.2 = 0))).card) =
        ((Finset.univ : Finset (Fin p)).biUnion R).card :=
      (Finset.card_biUnion hBd).symm
    _ = p := by rw [hU, hBc]

/-- General odd-board obstruction from thin sealed pockets.
This is the H1 family proof core, independent of primality and congruence. -/
theorem odd_boundary_thin_pocket
    {p : ℕ} (tiles : Fin p → Finset Cell)
    (hp : 0 < p) (hodd : Odd p)
    (ht : ∀ i, SideConnected (tiles i))
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i, z ∈ tiles i) ↔ (0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)))
    (r : ℤ)
    (hspan : ∀ (i : Fin p) (v : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      r ≤ |(if v then a.2 else a.1) - (if v then b.2 else b.1)|) :
    ¬ (∀ i, Even (((tiles i).filter (fun z => z.2 = 0))).card ∨ (∃ (Q : Set Cell) (v : Bool),
    Q.Nonempty ∧
    (∀ a ∈ Q, (0 ≤ a.1 ∧ a.1 < (p : ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (p : ℤ)) ∧ a ∉ tiles i) ∧
    (∀ a ∈ Q, ∀ b, (0 ≤ b.1 ∧ b.1 < (p : ℤ) ∧ 0 ≤ b.2 ∧ b.2 < (p : ℤ)) →
      |a.1 - b.1| + |a.2 - b.2| = 1 → b ∈ Q ∨ b ∈ tiles i) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, |(if v then a.2 else a.1) - (if v then b.2 else b.1)| < r))) := by
  intro h
  have hev : ∀ i, Even (((tiles i).filter (fun z => z.2 = 0))).card := by
    intro i
    exact (h i).resolve_right (no_thin_pocket tiles ht hd hb r hspan i)
  have he : Even (∑ i : Fin p, (((tiles i).filter (fun z => z.2 = 0))).card) := by
    exact Finset.even_sum _ (fun i _ => hev i)
  rw [bottom_card_sum tiles hp hd hb] at he
  exact (Nat.not_even_iff_odd.mpr hodd) he

end Pocket

open Pocket
open OMA.S_mo_487157 (Cell SideConnected Congruent Straight)

def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), 0 < p → Odd p →
  (∀ i, SideConnected (tiles i)) →
  (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
  (∀ z, (∃ i, z ∈ tiles i) ↔ (0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
  (¬ ∃ r : ℤ, 0 < r ∧
    (∀ (i : Fin p) (v : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      r ≤ |(if v then a.2 else a.1) - (if v then b.2 else b.1)|) ∧
    (∀ i, Even (((tiles i).filter (fun z => z.2 = 0))).card ∨ (∃ (Q : Set Cell) (v : Bool),
    Q.Nonempty ∧
    (∀ a ∈ Q, (0 ≤ a.1 ∧ a.1 < (p : ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (p : ℤ)) ∧ a ∉ tiles i) ∧
    (∀ a ∈ Q, ∀ b, (0 ≤ b.1 ∧ b.1 < (p : ℤ) ∧ 0 ≤ b.2 ∧ b.2 < (p : ℤ)) →
      |a.1 - b.1| + |a.2 - b.2| = 1 → b ∈ Q ∨ b ∈ tiles i) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, |(if v then a.2 else a.1) - (if v then b.2 else b.1)| < r))))

theorem proved_H1 : H1 := by
  intro p tiles hp hodd ht hd hb h
  obtain ⟨r, _, hspan, hbottom⟩ := h
  exact (odd_boundary_thin_pocket tiles hp hodd ht hd hb r hspan) hbottom

def H2 : Prop :=
  ∀(p:ℕ)(t:Fin p→Finset Cell),
  let B:Cell→Prop:=fun z=>0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ)
  let c:Bool→Cell→ℤ:=fun v z=>if v then z.2 else z.1
  let D:=fun(i:Fin p)(v:Bool)=>((t i).image fun z=>if v then z.1+z.2 else z.1-z.2).card
  p.Prime→5≤p→
  (∀ i,(t i).card=p∧SideConnected (t i))→
  (∀ i j,Congruent (t i) (t j))→
  (∀ i j,i≠j→Disjoint (t i) (t j))→
  (∀ z,(∃ i,z∈t i)↔B z)→
  (¬∃(i:Fin p)(v:Bool)(d:ℕ),0<d∧
  (2*d*d+6*d<p∨10*d+2<p∨(p=13∧d=2))∧
  ∃ a∈t i,∃ b∈t i,
  let q:=c v
  q b-q a=(p:ℤ)-d-1∧∀ z∈t i,q a≤q z∧q z≤q b)→
  ¬(∃(i:Fin p)(f x0 x1 y0 y1:ℕ),
  1<x1-x0∧x1-x0<p∧1<y1-y0∧y1-y0<p∧
  2*f<x1-x0∧2*f<y1-y0∧
  (∀ z∈t i,(x0:ℤ)≤z.1∧z.1<(x1:ℤ)∧
  (y0:ℤ)≤z.2∧z.2<(y1:ℤ))∧
  (∃ z∈t i,z.1=(x0:ℤ))∧
  (∃ z∈t i,z.1+1=(x1:ℤ))∧
  (∃ z∈t i,z.2=(y0:ℤ))∧
  (∃ z∈t i,z.2+1=(y1:ℤ))∧
  (∃(x y:ℕ),x0≤x∧x<x1∧y0≤y∧y<y1∧
  ((x:ℤ),(y:ℤ))∉t i)∧
  (∀ y:ℕ,y0≤y→y<y1→
  ((Finset.Ico x0 x1).filter (fun x:ℕ=>((x:ℤ),(y:ℤ))∉t i)).card≤f)∧
  (∀ x:ℕ,x0≤x→x<x1→
  ((Finset.Ico y0 y1).filter (fun y:ℕ=>((x:ℤ),(y:ℤ))∉t i)).card≤f))→
  ¬(∃ i m, 1 < m ∧ m < p ∧
  ∀ j < m, ∀ v : Bool,
  let n:=((t i).filter fun z=>(c v z).toNat%m=j).card
  p/m≤n∧n≤p/m+1)→
  ¬(∃(i:Fin p)(L:Type)(inst:Field L),letI:=inst
  ∃ a b:L,a≠0∧b≠0∧
  (∀ sx sy:ℤ,(sx=1∨sx= -1)→(sy=1∨sy= -1)→
  ∀ swap:Bool,
  (∑ z∈t i,
  a^(if swap then sx*z.2 else sx*z.1)*
  b^(if swap then sy*z.1 else sy*z.2))=0)∧
  ((a=1∧(p:L)≠0)∨a^p≠1)∧
  ((b=1∧(p:L)≠0)∨b^p≠1))→
  (∀ i v,D i v<p)→
  (∀ i,
  let k:=(p-D i true)+(p-D i false)
  ¬(2*k*k+6*k<p∨10*k+2<p∨(p=13∧k=2)))→
  ¬(∃(i:Fin p)(a b c:ℤ)(r:Cell)(v s:Bool),0<a∧0<b∧0<c∧
  ∀ z,z∈t i↔let x:=if v then z.2-r.2 else z.1-r.1
  let y:=if v then z.1-r.1 else z.2-r.2
  (-a≤x∧x≤b∧y=0)∨(x=0∧if s then 1≤y∧y≤c else -c≤y∧y≤ -1))→
  (¬∃ r:ℤ,0<r∧
  (∀ i v,∃ a∈t i,∃ b∈t i,
  r≤|c v a-c v b|)∧
  (∀ i,Even ((t i).filter fun z=>z.2=0).card∨(∃(Q:Set Cell)(v:Bool),
  Q.Nonempty∧
  (∀ a∈Q,B a∧a∉t i)∧
  (∀ a∈Q,∀ b,B b→
  |a.1-b.1|+|a.2-b.2|=1→b∈Q∨b∈t i)∧
  (∀ a∈Q,∀ b∈Q,|c v a-c v b|<r))))→
  ∀ i,Straight (t i)

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hPocket hremain p tiles hp hp5 ht hc hd hb hw hdense hbal hzero hdiag hdef hT
  exact hremain p tiles hp hp5 ht hc hd hb hw hdense hbal hzero hdiag hdef hT
    (hPocket p tiles hp.pos (hp.odd_of_ne_two (by omega))
      (fun i => (ht i).2) hd hb)

end OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
