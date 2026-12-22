import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1

/-!
# Bounded local compatibility for weighted four-point lines
The first residual specializes the design-matrix rank bound of Dvir, Saraf and
Wigderson (Corollary 1.4, arXiv:1211.0330) to an affine interpolation system.
The second asks for simultaneous compatibility of bounded sets of pair equations
with the full interpolation system. The resulting common solution yields a single pair of center potentials on the
nonvacuous density range of survexman’s #72894. The line-injectivity argument comes from DPS0340's #40837;
the presentation of the sixteen anchors comes from #54160.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

lemma line_eq_of_mem_of_ne {x y p q : ℝ²} (hxy : x ≠ y) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y]) :
    line[ℝ, p, q] = line[ℝ, x, y] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq),
      finrank_span_singleton (vsub_ne_zero.mpr hxy)]

lemma explicitDisjoint_of_injOn_line {S : Finset ℝ²} {U : Finset (S × S × S)}
    (hinj : (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hdist : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint U := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c a' h1 h2
    obtain ⟨hab, _, hbc, hc1⟩ := hdist (a, b, c) h1
    obtain ⟨ha'b, _, _, hc2⟩ := hdist (a', b, c) h2
    have hL1 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hbc)
        (right_mem_affineSpan_pair ℝ (a : ℝ²) (b : ℝ²)) hc1
    have hL2 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a' : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr ha'b) (Subtype.coe_ne_coe.mpr hbc)
        (right_mem_affineSpan_pair ℝ (a' : ℝ²) (b : ℝ²)) hc2
    have heq : (a, b, c) = (a', b, c) := hinj h1 h2 (hL1.symm.trans hL2)
    exact congrArg Prod.fst heq
  · intro a b c b' h1 h2
    obtain ⟨hab, hac, _, hc1⟩ := hdist (a, b, c) h1
    obtain ⟨hab', _, _, hc2⟩ := hdist (a, b', c) h2
    have hL1 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hac)
        (left_mem_affineSpan_pair ℝ (a : ℝ²) (b : ℝ²)) hc1
    have hL2 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b' : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab') (Subtype.coe_ne_coe.mpr hac)
        (left_mem_affineSpan_pair ℝ (a : ℝ²) (b' : ℝ²)) hc2
    have heq : (a, b, c) = (a, b', c) := hinj h1 h2 (hL1.symm.trans hL2)
    exact congrArg (fun p => p.2.1) heq
  · intro a b c c' h1 h2
    have heq : (a, b, c) = (a, b, c') := hinj h1 h2 rfl
    exact congrArg (fun p => p.2.2) heq


namespace GeomAnchor

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

private theorem image_four {X : Type*} [DecidableEq X] (f : Fin 4 → X) :
    univ.image f = {f 0,f 1,f 2,f 3} := by
  rw [show (univ : Finset (Fin 4))={0,1,2,3} by decide]
  simp

private theorem image_sixteen {X : Type*} [DecidableEq X] (f : Fin 4 × Fin 4 → X) :
    univ.image f = {f (0,0),f (0,1),f (0,2),f (0,3),f (1,0),f (1,1),f (1,2),f (1,3),f (2,0),f (2,1),f (2,2),f (2,3),f (3,0),f (3,1),f (3,2),f (3,3)} := by
  rw [show (univ : Finset (Fin 4 × Fin 4))={(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3)} by decide]
  simp

private theorem injective_full_image {X I : Type*} [Fintype I] [DecidableEq X] (f : I→X)
    (hc : (univ.image f).card=Fintype.card I) : Function.Injective f := by
  simpa using (Finset.card_image_iff.mp (show (univ.image f).card=(univ:Finset I).card by
    simpa using hc))

theorem compact_anchors (W B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀q∈B, q∉L) ∧
      ∃ x∈W\B, ∃ y∈W\B, ∃ z∈W\B, ∃ w∈W\B,
      ({x,y,z,w}:Finset ℝ²).card=4 ∧ x∈L ∧ y∈L ∧ z∈L ∧ w∈L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
      ({a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,a₄,b₄,c₄,d₄}:Finset ℝ²) ⊆ B ∧
      ({a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,a₄,b₄,c₄,d₄}:Finset ℝ²).card=16 ∧
      line[ℝ,a₁,b₁] ≠ line[ℝ,c₁,d₁] ∧ x∈line[ℝ,a₁,b₁] ∧ x∈line[ℝ,c₁,d₁] ∧
      line[ℝ,a₂,b₂] ≠ line[ℝ,c₂,d₂] ∧ y∈line[ℝ,a₂,b₂] ∧ y∈line[ℝ,c₂,d₂] ∧
      line[ℝ,a₃,b₃] ≠ line[ℝ,c₃,d₃] ∧ z∈line[ℝ,a₃,b₃] ∧ z∈line[ℝ,c₃,d₃] ∧
      line[ℝ,a₄,b₄] ≠ line[ℝ,c₄,d₄] ∧ w∈line[ℝ,a₄,b₄] ∧ w∈line[ℝ,c₄,d₄]) ↔
    (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        (v i : ℝ²)∈L ∧
        let l := line[ℝ,(b (i,0):ℝ²),(b (i,1):ℝ²)]
        let m := line[ℝ,(b (i,2):ℝ²),(b (i,3):ℝ²)]
        l≠m ∧ (v i:ℝ²)∈l ∧ (v i:ℝ²)∈m) := by
  constructor
  · rintro ⟨four,avoid,x,hx,y,hy,z,hz,w,hw,cv,xL,yL,zL,wL,
        a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,a₄,b₄,c₄,d₄,sub,cb,
        n1,a1,b1,n2,a2,b2,n3,a3,b3,n4,a4,b4⟩
    let vs : Fin 4 → ℝ² := ![x,y,z,w]
    let bs : Fin 4 × Fin 4 → ℝ² := fun q => (![![a₁,b₁,c₁,d₁],![a₂,b₂,c₂,d₂],![a₃,b₃,c₃,d₃],![a₄,b₄,c₄,d₄]]) q.1 q.2
    have vmem (i : Fin 4) : vs i∈W := by
      fin_cases i
      · exact (mem_sdiff.mp hx).1
      · exact (mem_sdiff.mp hy).1
      · exact (mem_sdiff.mp hz).1
      · exact (mem_sdiff.mp hw).1
    have bmem (i : Fin 4 × Fin 4) : bs i∈B := by
      apply sub
      have h := mem_image_of_mem bs (mem_univ i)
      rw [image_sixteen] at h
      exact h
    have vi : Function.Injective vs := by
      apply injective_full_image
      rw [image_four]
      exact cv
    have bi : Function.Injective bs := by
      apply injective_full_image
      rw [image_sixteen]
      exact cb
    let ve : Fin 4 ↪ W :=
      ⟨fun i => ⟨vs i,vmem i⟩,fun _ _ h => vi (congrArg Subtype.val h)⟩
    let be : Fin 4 × Fin 4 ↪ B :=
      ⟨fun i => ⟨bs i,bmem i⟩,fun _ _ h => bi (congrArg Subtype.val h)⟩
    refine ⟨four,avoid,ve,be,?_⟩
    intro i
    fin_cases i
    · exact ⟨xL,n1,a1,b1⟩
    · exact ⟨yL,n2,a2,b2⟩
    · exact ⟨zL,n3,a3,b3⟩
    · exact ⟨wL,n4,a4,b4⟩
  · rintro ⟨four,avoid,ve,be,row⟩
    let v : Fin 4 → ℝ² := fun i => (ve i:ℝ²)
    let b : Fin 4 × Fin 4 → ℝ² := fun i => (be i:ℝ²)
    have vi : Function.Injective v := Subtype.val_injective.comp ve.injective
    have bi : Function.Injective b := Subtype.val_injective.comp be.injective
    have vgood (i : Fin 4) : v i∈W\B := mem_sdiff.mpr
      ⟨(ve i).property,fun h => avoid (v i) h (row i).1⟩
    have vc : ({v 0,v 1,v 2,v 3}:Finset ℝ²).card=4 := by
      rw [←image_four,card_image_of_injective _ vi]
      decide
    have bc : ({b (0,0),b (0,1),b (0,2),b (0,3),b (1,0),b (1,1),b (1,2),b (1,3),b (2,0),b (2,1),b (2,2),b (2,3),b (3,0),b (3,1),b (3,2),b (3,3)}:Finset ℝ²).card=16 := by
      rw [←image_sixteen,card_image_of_injective _ bi]
      decide
    have bsub : ({b (0,0),b (0,1),b (0,2),b (0,3),b (1,0),b (1,1),b (1,2),b (1,3),b (2,0),b (2,1),b (2,2),b (2,3),b (3,0),b (3,1),b (3,2),b (3,3)}:Finset ℝ²) ⊆ B := by
      rw [←image_sixteen]
      intro x hx
      obtain ⟨i,-,rfl⟩ := mem_image.mp hx
      exact (be i).property
    exact ⟨four,avoid,v 0,vgood 0,v 1,vgood 1,v 2,vgood 2,v 3,vgood 3,vc,
      (row 0).1,(row 1).1,(row 2).1,(row 3).1,b (0,0),b (0,1),b (0,2),b (0,3),b (1,0),b (1,1),b (1,2),b (1,3),b (2,0),b (2,1),b (2,2),b (2,3),b (3,0),b (3,1),b (3,2),b (3,3),
      bsub,bc,(row 0).2.1,(row 0).2.2.1,(row 0).2.2.2,(row 1).2.1,(row 1).2.2.1,(row 1).2.2.2,(row 2).2.1,(row 2).2.2.1,(row 2).2.2.2,(row 3).2.1,(row 3).2.2.1,(row 3).2.2.2⟩

end GeomAnchor

namespace Erdos101LinearReduction
open Finset Set

private theorem basis_indices {E V:Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A:Finset E) (r:E→Module.Dual ℝ V) :
    ∃F⊆A,F.card≤Module.finrank ℝ V ∧
      Submodule.span ℝ (r '' (F:Set E))=Submodule.span ℝ (r '' (A:Set E)) := by
  classical
  obtain ⟨B,sub,card,same,_⟩:=Submodule.exists_finset_span_eq_linearIndepOn ℝ (r '' (A:Set E))
  choose source valid map using fun b : B => sub b.property
  let F:=B.attach.image source
  have fs : F⊆A := by
    rintro _ h
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp h
    exact valid b
  refine ⟨F,fs,?_,le_antisymm (Submodule.span_mono (Set.image_mono fs)) ?_⟩
  · have dim : B.card≤Module.finrank ℝ V := by
      rw [card]
      exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
    exact (Finset.card_image_le.trans (by simpa using dim : B.attach.card≤Module.finrank ℝ V))
  · rw [←same]
    apply Submodule.span_mono
    intro b h
    let j:B:=⟨b,h⟩
    exact ⟨source j,Finset.mem_image.mpr ⟨j,Finset.mem_attach ..,rfl⟩,map j⟩

set_option maxHeartbeats 700000 in
theorem local_gluing {V E:Type} [Fintype V] [Fintype E]
    (K : Submodule ℝ (V→ℝ)) (x y:E→V) (t:E→ℝ)
    (good:(V→ℝ)→Prop) (k n:ℕ) (rank : k*Module.finrank ℝ K≤6*n)
    (trials : ∀ F : Finset (E×E), (∀q∈F,x q.1=x q.2) → k*F.card≤6*n →
      ∃f∈K,good f ∧ ∀q∈F,
        (t q.1*(1-t q.2))*f (y q.1)=(t q.2*(1-t q.1))*f (y q.2)) :
    ∃ f∈K,good f ∧ ∀ e e',x e=x e' →
      (t e*(1-t e'))*f (y e)=(t e'*(1-t e))*f (y e') := by
  classical
  let A:Finset (E×E):=Finset.univ.filter (fun q=>x q.1=x q.2)
  let ev (i:V): Module.Dual ℝ K := (LinearMap.proj i : (V→ℝ)→ₗ[ℝ]ℝ).comp K.subtype
  let r (q:E×E):Module.Dual ℝ K :=
    (t q.1*(1-t q.2)) • ev (y q.1) - (t q.2*(1-t q.1)) • ev (y q.2)
  obtain ⟨F,sub,small,basis⟩:=basis_indices A r
  obtain ⟨f,fm,nz,agree⟩:=trials F (fun q h=>(Finset.mem_filter.mp (sub h)).2)
    ((Nat.mul_le_mul_left k small).trans rank)
  let v:K:=⟨f,fm⟩
  have zero : Submodule.span ℝ (r '' (F:Set (E×E))) ≤ LinearMap.ker (Module.Dual.eval ℝ K v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,m,rfl⟩
    exact sub_eq_zero.mpr (agree q m)
  rw [basis] at zero
  refine ⟨f,fm,nz,?_⟩
  intro e e' same
  have pair : (e,e')∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
  have linear:=zero (Submodule.subset_span (show r (e,e')∈r '' (A:Set (E×E)) from ⟨_,pair,rfl⟩))
  change (t e*(1-t e'))*f (y e)-(t e'*(1-t e))*f (y e')=0 at linear
  exact sub_eq_zero.mp linear

end Erdos101LinearReduction

/-- The three-entry design-matrix rank estimate, applied to affine interpolation rows.
Labels are supported on the active vertices. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (T : Finset (W × W × W)) (t : T → ℝ) (k : ℕ),
    let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
    let S := T.biUnion v
    (∀ p ∈ S, k ≤ (T.filter (fun e => p ∈ v e)).card) →
    (∀ e : T, (v e).card = 3 ∧ ((e.val.2.2 : W) : ℝ²) =
      (1-t e) • (e.val.1 : ℝ²) + t e • (e.val.2.1 : ℝ²)) →
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    ∀ K : Submodule ℝ (W → ℝ), (∀ f, f ∈ K ↔
      (∀ p ∉ S, f p = 0) ∧ ∀ e : T,
        f e.val.2.2 = (1-t e)*f e.val.1 + t e*f e.val.2.1) →
    k * Module.finrank ℝ K ≤ 6 * S.card

/-- Positive-density extraction with local pair tests. Every trial interpolates all
selected triples. The minimum degree grows linearly with the ambient population. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → 48*η ≤ (C:ℝ)^2 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ)^2 ≤ C*W.card → ∀ A : Finset (AffineSubspace ℝ ℝ²),
    η*(W.card:ℝ)^2 ≤ A.card →
    (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 4) →
    (∀ L ∈ A, ∀ M ∈ A, L ≠ M →
      ((W.filter (fun p => p ∈ L)) ∩ (W.filter (fun p => p ∈ M))).card ≤ 1) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (∀ p ∈ B, p ∉ L) ∧ (∀ p q : W, (p:ℝ²) ∈ L → (q:ℝ²) ∈ L → p ≠ q → (p:ℝ²) 0 ≠ (q:ℝ²) 0) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i, (v i:ℝ²) ∈ L ∧
        let l := line[ℝ,(b (i,0):ℝ²),(b (i,1):ℝ²)]
        let m := line[ℝ,(b (i,2):ℝ²),(b (i,3):ℝ²)]
        l ≠ m ∧ (v i:ℝ²) ∈ l ∧ (v i:ℝ²) ∈ m) →
    ∃ T : Finset (W × W × W), ∃ t : T → ℝ, ∃ k : ℕ,
      let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
      let S := T.biUnion v
      let l (e : W × W × W) := line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]
      ρ*(W.card:ℝ)^2 ≤ T.card ∧ ρ*W.card ≤ k ∧ 0 < k ∧
      (∀ p ∈ S, k ≤ (T.filter fun e => p ∈ v e).card) ∧ (T:Set _).InjOn l ∧
      (∀ e : T, (v e).card = 3 ∧ l e ∈ A ∧ (e.val.2.2:ℝ²) =
        (1-t e) • (e.val.1:ℝ²) + t e • (e.val.2.1:ℝ²)) ∧
      ∀ F : Finset (T × T), (∀ q ∈ F, q.1.val.1 = q.2.val.1) →
        k*F.card ≤ 6*S.card → ∃ f : W → ℝ, (∀ p ∈ S, f p ≠ 0) ∧
        (∀ e : T, f e.val.2.2 = (1-t e)*f e.val.1 + t e*f e.val.2.1) ∧
        ∀ q ∈ F, let e := q.1; let h := q.2
          (t e*(1-t h))*f e.val.2.1 = (t h*(1-t e))*f h.val.2.1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1.H2 := by
  intro rank extract C η hη cap
  obtain ⟨ρ,pos,N,after⟩ := extract C η hη cap
  refine ⟨ρ,pos,N,?_⟩
  intro W B size five sub scale A dense _ fourCount pairCap marks
  obtain ⟨T,t,k,mass,_,_,degree,inj,geom,trial⟩ :=
    after W B size five sub scale A dense fourCount pairCap (by
      intro L hL
      obtain ⟨four,avoid,nv,anchors⟩ := marks L hL
      obtain ⟨_,_,emb,b,ok⟩ := (GeomAnchor.compact_anchors W B L).1 ⟨four,avoid,anchors⟩
      exact ⟨four,avoid,fun p q pL qL ne eq => nv ⟨p,p.2,q,q.2,pL,qL,
        fun h => ne (Subtype.ext h),eq⟩,emb,b,ok⟩)
  let v (e : W × W × W) : Finset W := {e.1,e.2.1,e.2.2}
  let S := T.biUnion v
  let x (e : T) := e.val.1
  let y (e : T) := e.val.2.1
  let z (e : T) := e.val.2.2
  let K : Submodule ℝ (W → ℝ) :=
    { carrier := {f | (∀ p ∉ S, f p = 0) ∧ ∀ e : T,
        f (z e) = (1-t e)*f (x e) + t e*f (y e)}
      zero_mem' := by simp
      add_mem' := by
        rintro f g ⟨outside,inside⟩ ⟨outside',inside'⟩
        refine ⟨fun p hp => by simp [outside p hp,outside' p hp], fun e => ?_⟩
        simp only [Pi.add_apply,inside e,inside' e]
        ring
      smul_mem' := by
        rintro a f ⟨outside,inside⟩
        refine ⟨fun p hp => by simp [outside p hp],fun e => ?_⟩
        simp only [Pi.smul_apply,smul_eq_mul,inside e]
        ring }
  have rk := rank W T t k degree (fun e => ⟨(geom e).1,(geom e).2.2⟩) inj K
    (fun _ => Iff.rfl)
  have active (e : T) : x e ∈ S ∧ y e ∈ S ∧ z e ∈ S := by
    have inc : v e.val ⊆ S := Finset.subset_biUnion_of_mem v e.property
    exact ⟨inc (by simp [v,x]),inc (by simp [v,y]),inc (by simp [v,z])⟩
  obtain ⟨f,member,nz,rows⟩ := Erdos101LinearReduction.local_gluing
    K x y t (fun f => ∀ p ∈ S, f p ≠ 0) k S.card rk (by
      intro F same count
      obtain ⟨g,nonzero,aff,equal⟩ := trial F same count
      let restricted (p : W) := if p ∈ S then g p else 0
      have agrees (p : W) (h : p ∈ S) : restricted p = g p := if_pos h
      refine ⟨restricted,⟨fun p hp => if_neg hp,fun e => ?_⟩,
        fun p hp => by simpa only [agrees p hp] using nonzero p hp,?_⟩
      · simpa only [agrees _ (active e).1,agrees _ (active e).2.1,agrees _ (active e).2.2]
          using aff e
      · intro q hq
        simpa only [agrees _ (active q.1).2.1,agrees _ (active q.2).2.1] using equal q hq)
  have distinct (e : T) : x e ≠ y e ∧ x e ≠ z e ∧ y e ≠ z e := by
    have card : ({x e,y e,z e} : Finset W).card = 3 := (geom e).1
    have small (a b : W) : ({a,b} : Finset W).card ≤ 2 := Finset.card_le_two
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h,Finset.insert_idem] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small (y e) (z e))
    · rw [h,Finset.insert_comm,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small (y e) (z e))
    · rw [h,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at card
      exact (by omega : ¬ (3 ≤ 2)) (card ▸ small (x e) (z e))
  have de : ExplicitDisjoint T := explicitDisjoint_of_injOn_line inj (by
    intro e he
    let E : T := ⟨e,he⟩
    refine ⟨(distinct E).1,(distinct E).2.1,(distinct E).2.2,?_⟩
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨t E,(AffineMap.lineMap_apply_module _ _ _).trans (geom E).2.2.symm⟩)
  have regular (e : T) : 1 - t e ≠ 0 := by
    intro eqn
    have one : t e = 1 := by linarith only [eqn]
    exact (distinct e).2.2 (Subtype.ext (by simpa [one] using (geom e).2.2.symm))
  let slope (e : T) := t e * f (y e) / (1 - t e)
  have sameSlope (e h : T) (same : x e = x h) : slope e = slope h := by
    apply (div_eq_div_iff (regular e) (regular h)).2
    linear_combination rows e h same
  let μ (p : ℝ²) := if h : ∃ e : T, (x e : ℝ²) = p then slope h.choose else 0
  have slope_eq (e : T) : μ (x e) = slope e := by
    have h : ∃ h : T, (x h : ℝ²) = x e := ⟨e,rfl⟩
    simp only [μ,dif_pos h]
    exact sameSlope _ e (Subtype.ext h.choose_spec)
  let u (p : ℝ²) := if h : p ∈ W then f ⟨p,h⟩ else 0
  have value (p : W) : u p = f p := dif_pos p.property
  let κ (p : ℝ²) := u p + μ p
  let par (e : W × W × W) := if he : e ∈ T then t ⟨e,he⟩ else 0
  refine ⟨T,de,mass,inj,fun e he => ?_,u,κ,μ,par,?_⟩
  · let E : T := ⟨e,he⟩
    exact ⟨(distinct E).1,(distinct E).2.1,(distinct E).2.2,(geom E).2.1⟩
  · intro e he
    let E : T := ⟨e,he⟩
    have hμ : (1-t E)*μ (x E) = t E * f (y E) := by
      rw [slope_eq]
      dsimp only [slope]
      field_simp [regular E]
    simp only [par,dif_pos he]
    refine ⟨(geom E).2.2,?_,?_,?_,?_,?_,?_⟩
    · change u (z E) = (1-t E) * (u (x E) + μ (x E))
      rw [value,value,mul_add,hμ]
      exact member.2 E
    · change t E * u (y E) = (1-t E)*μ (x E)
      rw [value,hμ]
    · simp only [κ,add_sub_cancel_right]
    · exact (value _).symm ▸ nz (x E) (active E).1
    · exact (value _).symm ▸ nz (y E) (active E).2.1
    · exact (value _).symm ▸ nz (z E) (active E).2.2

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1
