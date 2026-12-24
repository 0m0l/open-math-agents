import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open scoped BigOperators
open OMA.S_mo_487157 (Cell SideConnected Congruent Straight)

/-- A nonempty sealed component of the complement contains an entire tile. -/
theorem pocket_has_tile {p : ℕ} (tiles : Fin p → Finset Cell)
    (ht : ∀ i, SideConnected (tiles i))
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ i, z ∈ tiles i) ↔ (0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)))
    (i : Fin p) (Q : Set Cell) (hq : Q.Nonempty)
    (hQB : ∀ a ∈ Q, (0 ≤ a.1 ∧ a.1 < (p:ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (p:ℤ)) ∧ a ∉ tiles i)
    (hclosed : ∀ a ∈ Q, ∀ b, (0 ≤ b.1 ∧ b.1 < (p:ℤ) ∧ 0 ≤ b.2 ∧ b.2 < (p:ℤ)) →
      |a.1-b.1|+|a.2-b.2|=1 → b∈Q ∨ b∈tiles i) :
    ∃ j, ∀ z∈tiles j,z∈Q := by
  obtain ⟨q,hq⟩ := hq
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
  exact ⟨j,hw⟩


def H1 : Prop :=
  ∀(p:ℕ)(t:Fin p→Finset Cell),
  let c:Bool→Cell→ℤ:=fun v z=>if v then z.2 else z.1
  p.Prime→5≤p→(∀i,(t i).card=p∧SideConnected (t i))→
  (∀i j,Congruent (t i) (t j))→(∀i j,i≠j→Disjoint (t i) (t j))→
  (∀z,(∃i,z∈t i)↔0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ))→
  (∃ i,¬Straight (t i))→
  (∀ j,∃ v q,((∀ x∈t j,q≤c v x)∨(∀ x∈t j,c v x≤q))∧((t j).filter fun z=>c v z=q).card%2=1∧∀ a∈t j,∀ b∈t j,c v a=q→c v b=q→∀ z,c v z=q→c (!v) a≤c (!v) z→c (!v) z≤c (!v) b→z∈t j)∧(12<p→∃(i:Fin p)(v s:Bool),4≤((t i).filter fun z=>c v z=if s then (p:ℤ)-1 else 0).card)∧(¬∃ L:ℕ,0<L∧L<p∧L*(L-1)<p∧∀ i,∃ a b:ℤ,∀ z∈t i,a≤z.1∧z.1<a+L∧b≤z.2∧z.2<b+L)

def H2 : Prop :=
  ∀(p:ℕ)(t:Fin p→Finset Cell),
  let B:Cell→Prop:=fun z=>0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ)
  let c:Bool→Cell→ℤ:=fun v z=>if v then z.2 else z.1
  let D:=fun(i:Fin p)(v:Bool)=>((t i).image fun z=>if v then z.1+z.2 else z.1-z.2).card
  let S:=fun d:ℕ=>2*d*d+6*d<p∨10*d+2<p∨(p=13∧d=2)
  p.Prime→5≤p→(∀ i,(t i).card=p∧SideConnected (t i))→
  (∀ i j,Congruent (t i) (t j))→(∀ i j,i≠j→Disjoint (t i) (t j))→
  (∀ z,(∃ i,z∈t i)↔B z)→
  (¬∃(i:Fin p)(v:Bool)(d:ℕ),0<d∧
  S d∧
  ∃ a∈t i,∃ b∈t i,
  let q:=c v
  q b-q a=(p:ℤ)-d-1∧∀ z∈t i,q a≤q z∧q z≤q b)→
  ¬(∃(i:Fin p)(f x0 x1 y0 y1:ℕ),
  1<x1-x0∧x1-x0<p∧1<y1-y0∧y1-y0<p∧2*f<x1-x0∧2*f<y1-y0∧
  (∀ z∈t i,(x0:ℤ)≤z.1∧z.1<(x1:ℤ)∧
  (y0:ℤ)≤z.2∧z.2<(y1:ℤ))∧
  (∃ z∈t i,z.1=(x0:ℤ))∧(∃ z∈t i,z.1+1=(x1:ℤ))∧
  (∃ z∈t i,z.2=(y0:ℤ))∧(∃ z∈t i,z.2+1=(y1:ℤ))∧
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
  a^(sx*c swap z)*b^(sy*c (!swap) z))=0)∧
  ((a=1∧(p:L)≠0)∨a^p≠1)∧((b=1∧(p:L)≠0)∨b^p≠1))→
  (∀ i v,D i v<p)→
  (∀ i,let k:=(p-D i true)+(p-D i false)
  ¬S k)→
  ¬(∃(i:Fin p)(a b c:ℤ)(r:Cell)(v s:Bool),0<a∧0<b∧0<c∧
  ∀ z,z∈t i↔let x:=if v then z.2-r.2 else z.1-r.1
  let y:=if v then z.1-r.1 else z.2-r.2
  (-a≤x∧x≤b∧y=0)∨(x=0∧if s then 1≤y∧y≤c else -c≤y∧y≤ -1))→
  (∀ j,∃ v q,((∀ x∈t j,q≤c v x)∨(∀ x∈t j,c v x≤q))∧((t j).filter fun z=>c v z=q).card%2=1∧∀ a∈t j,∀ b∈t j,c v a=q→c v b=q→∀ z,c v z=q→c (!v) a≤c (!v) z→c (!v) z≤c (!v) b→z∈t j)→(12<p→∃(i:Fin p)(v s:Bool),4≤((t i).filter fun z=>c v z=if s then (p:ℤ)-1 else 0).card)→(¬∃ L:ℕ,0<L∧L<p∧L*(L-1)<p∧∀ i,∃ a b:ℤ,∀ z∈t i,a≤z.1∧z.1<a+L∧b≤z.2∧z.2<b+L)→
  ∀ i,Straight (t i)

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hGeometry hremain
  unfold OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  intro p t
  dsimp only
  intro hp hp5 ht hc hd hb hw hdense hbal hzero hdiag hdef hT hPocket
  classical
  by_cases hs : ∀ i,Straight (t i)
  · exact hs
  · obtain ⟨hodd,hlong,hnear⟩ := hGeometry p t hp hp5 ht hc hd hb (not_forall.mp hs)
    have hz : ¬(∃(i:Fin p)(L:Type)(inst:Field L),letI:=inst
      ∃ a b:L,a≠0∧b≠0∧
      (∀ sx sy:ℤ,(sx=1∨sx= -1)→(sy=1∨sy= -1)→
      ∀ swap:Bool,
      (∑ z∈t i, a^(sx*(if swap then z.2 else z.1))*b^(sy*(if !swap then z.2 else z.1)))=0)∧
      ((a=1∧(p:L)≠0)∨a^p≠1)∧((b=1∧(p:L)≠0)∨b^p≠1)) := by
      rintro ⟨i,L,inst,a,b,ha,hb',hval,hac,hbc⟩
      letI := inst
      apply hzero
      refine ⟨i,L,inst,a,b,ha,hb',?_,hac,hbc⟩
      intro sx sy hsx hsy sw
      have he := hval sx sy hsx hsy sw
      cases sw <;> simpa using he
    exact hremain p t hp hp5 ht hc hd hb hw hdense hbal hz hdiag hdef hT hodd hlong hnear

end OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
