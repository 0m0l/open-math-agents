import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1
import Mathlib
/-!
# The area budget as a sum of local face and boundary costs

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted formalization.
The earlier plane geometry comes from PR 269695. Summing oriented triangle
edges replaces the boundary shoelace sum. Euler's count then cancels all
constant terms except the two units of slack. The separated-triangle lower
bound also makes this estimate valid after discarding any subset of faces.
-/
namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1_H2_R1
open Finset Real
def H1 : Prop :=
  ∀ (k n s : ℕ) (_ : NeZero (s * k))
    (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (F : Finset (Fin n × Fin n × Fin n)),
    let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
    let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
    let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
    (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2) →
    (∀ x y, N x y + M y x = N y x + M x y) →
    ∑ t ∈ F, D (q t.1) (q t.2.1) (q t.2.2) = ∑ i, D 0 (q (c i)) (q (c (i+1)))

def H2 : Prop :=
  ∀ (A B C O : ℂ) (R : ℝ),
    1 ≤ dist A B → 1 ≤ dist A C → 1 ≤ dist B C →
    R < 1 → dist A O = R → dist B O = R → dist C O = R →
    0 < (star (B-A)*(C-A)).im →
    0 ≤ 2/Real.sqrt 3 * (star (B-A)*(C-A)).im - 1

def H3 : Prop :=
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p | 0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
 0<D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
 ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 (∑ v,(w v-6)=5∧(∀ v,6<w v→∃ x,6<w x∧0<N v x+N x v)∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d:=fun x=> D (o i) (o i+e i) (q x)
 0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
 0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
  h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 (∀ G⊆F,(∑ t∈G,(2/√3*D (q t.1) (q t.2.1) (q t.2.2)-1))+(∑ i,(2/√3*(l i*(u i+u (i+1)))+l i-1))<2)∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
 dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧ #F+s*k+2=2*n)→
 ∃ (n:ℕ) (x:Fin n) (A:Fin n→Fin n→Bool),(n=4∨n=5)∧
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin n),l.Nodup→4*(l.map fun j=>if j=x∧n=4 then 2 else 1).sum≤12+(l.map fun j=>l.countP (A j)).sum)∧
 (n=4→¬(∃ b c d,[x,b,c,d].Nodup∧A x b∧A b c∧A c d∧A d x))∧
 (n=5→¬∃ a b c d e,[a,b,c,d,e].Nodup∧A b c∧A c d∧A d e∧(A a b∨(A e b∧∀ i,A a i=false)))

lemma transfer : H1 → H2 → H3 →
 ∀(k n s:ℕ) (_:NeZero (s*k)) (q:Fin n→ℂ) (c:ZMod (s*k)→Fin n) (r:ℂ)
 (o:ZMod (s*k)→ℂ) (u:ZMod (s*k)→ℝ) (F:Finset (Fin n×Fin n×Fin n)),
 let D:=fun x y z:ℂ=> (star (y-x)*(z-x)).im
 let T:=fun t:Fin n×Fin n×Fin n=>{p | 0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧
 0<D (q t.2.2) (q t.1) p}
 let j:=fun i:ZMod (s*k)=> if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0
 let e:=fun i=> r*Complex.exp (Real.pi/3*Complex.I)^j i
 let N:=fun x y=> #{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]}
 let M:=fun x y=> #{i|x=c i∧y=c (i+1)}
 let h:=fun i x=> (star (e i)*(x-q (c i))).re
 let l:=fun i=> h i (q (c (i+1)))
 let w:=fun v=> #{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+
 ∑ i with c (i+1)=v,(3+(j (i+1)+6-j i)%6)
 (∑ v,(w v-6)=5∧(∀ v,6<w v→∃ x,6<w x∧0<N v x+N x v)∧
 3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧
 (∀ x y,x≠y→1≤dist (q x) (q y))∧
 (∀ i,let d:=fun x=> D (o i) (o i+e i) (q x)
 0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧
 0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀ x,0≤d x∧(x≠c i→x≠c (i+1)→
  h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧
 ∑ i,l i≤ s*k∧
 ∑ i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧
 (∀ t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃ z R,R<1∧
 dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀ x,R≤dist (q x) z)∧
 (F:Set _).PairwiseDisjoint T∧
 (∀ x y,N x y≤1∧N x y+M y x=N y x+M x y)∧
 (∀ v,∃ t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧ #F+s*k+2=2*n)→
 ∃ (n:ℕ) (x:Fin n) (A:Fin n→Fin n→Bool),(n=4∨n=5)∧
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin n),l.Nodup→4*(l.map fun j=>if j=x∧n=4 then 2 else 1).sum≤12+(l.map fun j=>l.countP (A j)).sum)∧
 (n=4→¬(∃ b c d,[x,b,c,d].Nodup∧A x b∧A b c∧A c d∧A d x))∧
 (n=5→¬∃ a b c d e,[a,b,c,d,e].Nodup∧A b c∧A c d∧A d e∧(A a b∨(A e b∧∀ i,A a i=false))) := by
  intro sh minArea localCost k n s inst q c r o u F D T j e N M h l w
  rintro ⟨ex,con,hk,hs,hr,hc,hq,hi,hL,area,faces,disj,edges,cover,count⟩
  refine localCost k n s inst q c r o u F ⟨ex,con,hk,hs,hr,hc,hq,hi,hL,?_,faces,disj,edges,cover,count⟩
  have eq : ∑ t ∈ F, D (q t.1) (q t.2.1) (q t.2.2) = ∑ i, D 0 (q (c i)) (q (c (i+1))) :=
    sh k n s inst q c F (fun t ht => ⟨(faces t ht).1,(faces t ht).2.1⟩) (fun a b => (edges a b).2)
  have ct : (#F : ℝ) + (s:ℝ) * k + 2 = 2 * n := by exact_mod_cast count
  intro G sub
  have faceCost : ∀ t∈F, 0≤ 2/√3*D (q t.1) (q t.2.1) (q t.2.2)-1 := by
    intro t ht
    obtain ⟨ab,ac,orient,z,R,hR,a,b,cc,-⟩ := faces t ht
    have bc : t.2.1 ≠ t.2.2 := by
      intro same
      unfold D at orient
      rw [same] at orient
      simp [Complex.mul_im,mul_comm] at orient
      ring_nf at orient
      norm_num at orient
    exact minArea _ _ _ z R (hq _ _ ab.ne) (hq _ _ ac.ne) (hq _ _ bc) hR a b cc orient
  have fullCost : (∑ t∈F,(2/√3*D (q t.1) (q t.2.1) (q t.2.2)-1))+(∑ i,(2/√3*(l i*(u i+u (i+1)))+l i-1))<2 := by
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,card_univ,
    ZMod.card,Nat.cast_mul,eq] at area ⊢
    linarith only [area,ct]
  exact lt_of_le_of_lt (add_le_add_left (sum_le_sum_of_subset_of_nonneg sub
    (fun t ht _ => faceCost t ht)) _) fullCost
/- On the four positive vertices at excess five, density forces at least
four edges. The three possible Hamilton cycles exhaust the triangle-free cases. -/
set_option maxHeartbeats 1000000 in
lemma cycles : ∀ p q r s t u : Bool,
    4 ≤ (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) +
        (if s then 1 else 0) + (if t then 1 else 0) + (if u then 1 else 0) →
    (p → s → q → False) → (p → t → r → False) →
    (q → u → r → False) → (s → u → t → False) →
    (p ∧ s ∧ u ∧ r) ∨ (p ∧ t ∧ u ∧ q) ∨ (q ∧ s ∧ t ∧ r) := by
  intro p q r s t u
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases u <;> norm_num

lemma heavy : ¬∃ (x:Fin 4) (A:Fin 4→Fin 4→Bool),
 (∀ i j,A i j=A j i)∧(∀ i,A i i=false)∧
 (∀ i j k,A i j→A j k→A k i→False)∧
 (∀ l:List (Fin 4),l.Nodup→4*(l.map fun j=>if j=x then 2 else 1).sum≤12+(l.map fun j=>l.countP (A j)).sum)∧
 ¬(∃ b c d,[x,b,c,d].Nodup∧A x b∧A b c∧A c d∧A d x) := by
  rintro ⟨x,A,S,I,T,D,bad⟩
  obtain ⟨b,c,d,nd⟩ : ∃ b c d, [x,b,c,d].Nodup := by
    fin_cases x
    · exact ⟨1,2,3,by decide⟩
    · exact ⟨0,2,3,by decide⟩
    · exact ⟨0,1,3,by decide⟩
    · exact ⟨0,1,2,by decide⟩
  have orig := nd
  have bound := D [x,b,c,d] nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have bx := Ne.symm nd.1.1
  have cx := Ne.symm nd.1.2.1
  have dx := Ne.symm nd.1.2.2
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.countP_cons,List.countP_nil,
    I,S b x,S c x,S d x,S c b,S d b,S d c,bx,cx,dx,
    Bool.false_eq_true,↓reduceIte,add_zero,zero_add] at bound
  have cases := cycles (A x b) (A x c) (A x d) (A b c) (A b d) (A c d) (by linarith only [bound])
    (by simpa only [S c x] using T x b c)
    (by simpa only [S d x] using T x b d)
    (by simpa only [S d x] using T x c d)
    (by simpa only [S d b] using T b c d)
  rcases cases with ⟨p,s,u,r⟩|⟨p,t,u,q⟩|⟨q,s,t,r⟩
  · exact bad ⟨b,c,d,orig,p,s,u,(S d x).trans r⟩
  · refine bad ⟨b,d,c,?_,p,t,(S d c).trans u,(S c x).trans q⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    grind
  · refine bad ⟨c,b,d,?_,q,(S c b).trans s,t,(S d x).trans r⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    grind


theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3
  have geo := transfer h1 h2 h3
  intro k n s inst q c r o u F
  dsimp only
  intro h
  obtain ⟨m,x,A,hm,sym,irr,tri,dens,sq,bad⟩ := geo k n s inst q c r o u F h
  rcases hm with rfl|rfl
  · exact False.elim (heavy ⟨x,A,sym,irr,tri,by simpa using dens,sq rfl⟩)
  refine ⟨A,sym,irr,tri,by simpa using dens,?_⟩
  rintro ⟨a,b,c,d,e,nd,h|h|h⟩
  · exact bad rfl ⟨a,b,c,d,e,nd,h.2.1,h.2.2.1,h.2.2.2.1,.inl h.1⟩
  · exact bad rfl ⟨a,b,c,d,e,nd,h.2.1,h.2.2.1,h.2.2.2.1,.inl h.1⟩
  · obtain ⟨n₁,n₂,n₃,n₄,u,v,w,z⟩ := h
    refine bad rfl ⟨a,b,c,d,e,nd,u,v,w,.inr ⟨z,?_⟩⟩
    intro i
    have all : [a,b,c,d,e].toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rw [List.toFinset_card_of_nodup nd]; rfl)
    have hi : i ∈ [a,b,c,d,e] := List.mem_toFinset.mp (all ▸ Finset.mem_univ i)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    exacts [irr _,n₁,n₂,n₃,n₄]
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1_H2_R1
