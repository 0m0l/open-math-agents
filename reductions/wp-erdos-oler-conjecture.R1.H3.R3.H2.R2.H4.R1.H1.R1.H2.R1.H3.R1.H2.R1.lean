import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Excess four, a path with the point of degree 8 in the middle: from the plane to a triangulated surface

A penalty for triangles (`H2`) gives a weighted degree budget for every function on the points (`H1`). The triangulation
is glued to the outer part of the triangular lattice (`H3`): `V` and `B` are the vertices and the oriented edges, `t` the
origin of an edge, `r` its reverse, `f` the next edge of its triangle, `e` places the points, and off the finite set `E`
the map `a` identifies the oriented edges with those of the lattice off the finite set `Q`. No surface of this kind with
the same positive degrees satisfies the budget (`H4`); this part has no plane geometry.

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn). The plane
geometry also uses open-math-agents PR #269695. Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Real Finset Relation
open Complex (exp I)

/-- With a penalty for triangles, every function on the points satisfies the weighted degree budget. -/
def H1 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃p:ℝ→ℝ→ℝ,let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀u v z m n e:ℝ,V u v z m n e→|p u m|≤45*min 1 (max (u-2) 0)∧(∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z))→∀(f:Fin n→ℝ)(E:Finset (_×_)),(∀x y,(x,y)∈E→(y,x)∈E)→(∀x y z,G x y z→f x+f y-2*f z≤2)→(∀x y z t,G x y z→G y x t→(x,y)∉E→f x+f y-f z-f t≤1)→(∀i,|f (c i)-f (c (i+1))|≤12/5∧(u i≠0→2*f (c i)-f (c (i-1))-f (c (i+1))≤12/5))→60*∑v,f v*(w v-6:ℝ)<200+15*#E

/-- A penalty for triangles exists. -/
def H2 : Prop :=
 let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃p:ℝ→ℝ→ℝ,let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀u v z m n e:ℝ,V u v z m n e→|p u m|≤45*min 1 (max (u-2) 0)∧(∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z)

/-- The triangulation extends to a surface that is the triangular lattice off a finite set. -/
def H3 : Prop :=
 ∀(k n s m:ℕ)[NeZero m](q:Fin n→ℂ)(c:ZMod m→Fin n)(r:ℂ)(o:ZMod m→ℂ)(u:ZMod m→ℝ)(F:Finset (Fin n×_×_)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let j (i:ZMod m):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);m=s*k∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint (fun t:_×_×_=>{p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p})∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+m+2=2*n→∃(V B:Type)(t:B→V)(r f:B≃B)(e:Fin n→V)(E:Finset B)(Q:Finset _)(a:B→(ℤ×ℤ)×ZMod 6),let g v:={d|t d=v}.ncard;let A x y:=∃d,t d=x∧t (r d)=y;let z:ZMod 6→ℤ×ℤ:=![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)];e.Injective∧(∀v,4≤w v∧g (e v)=w v)∧(∀v∉Set.range e,g v=6)∧∑v,w v=6*n∧(∀d,r (r d)=d∧f (f (f d))=d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀d b,t d=t b→(t (r d)=t (r b)→d=b)∧∃n:ℕ,(r∘f.symm)^[n] d=b)∧(∀x y z,A x y→A y z→A z x→∃d,t d=x∧(t (f d)=y∧t (f (f d))=z∨t (f d)=z∧t (f (f d))=y))∧(∀x y,ReflTransGen A x y)∧#E+6=#Q∧(∀d∉E,let R:=((a d).1+z (a d).2,(a d).2+3);a d∉Q∧f d∉E∧a (f d)=(R.1,(a d).2+2)∧(r d∈E→R∈Q)∧(r d∉E→a (r d)=R)∧∀b∉E,(a d=a b→d=b)∧((a d).1=(a b).1↔t d=t b))∧(∀p∉Q,∃d∉E,a d=p)∧(∀p∈F,∃d,t d=e p.1∧t (f d)=e p.2.1∧t (f (f d))=e p.2.2)∧(∀x y,A (e x) (e y)→0<N x y+N y x)∧∀i,u i≠0→∃d,t d=e (c i)∧t (r d)=e (c (i-1))∧t (r ((r∘f.symm)^[3] d))=e (c (i+1))

/-- With the budget, no such surface has these positive degrees. -/
def H4 : Prop :=
 ¬∃(V B:Type)(t:B→V)(r f:Equiv.Perm B)(C:Finset V)(E:Finset B)(Q:Finset _)(a:B→(ℤ×ℤ)×ZMod 6)(x y w:V),let g v:={d|t d=v}.ncard;let A x y:=∃d,t d=x∧t (r d)=y;let z:ZMod 6→ℤ×ℤ:=![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)];let m d:=t (f (f d));g x=8∧g y=7∧g w=7∧y≠w∧A x y∧A x w∧(∀v,6<g v→v∈[x,y,w])∧(∀v,4≤g v∧(v∉C→ g v=6))∧∑v∈C,(g v-6:ℤ)=0∧(∀d,r (r d)=d∧f (f (f d))=d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀d b,t d=t b→(t (r d)=t (r b)→d=b)∧∃n:ℕ,(r∘f.symm)^[n] d=b)∧(∀x y z,A x y→A y z→A z x→∃d,t d=x∧(t (f d)=y∧t (f (f d))=z∨t (f d)=z∧t (f (f d))=y))∧(∀x y,Relation.ReflTransGen A x y)∧#E+6=#Q∧(∀d∉E,let R:=((a d).1+z (a d).2,(a d).2+3);a d∉Q∧f d∉E∧a (f d)=(R.1,(a d).2+2)∧(r d∈E→R∈Q)∧(r d∉E→a (r d)=R)∧∀b∉E,(a d=a b→d=b)∧((a d).1=(a b).1↔t d=t b))∧(∀p∉Q,∃d∉E,a d=p)∧
 (∀ (a : V → ℝ) (F : Finset B), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro budget penalty surface none k n s inst q c r o u F D T j e N M Q h l w data prof
  exfalso
  obtain ⟨a0,b0,d0,ha,hb0,hd,ne,ab,ad,-,-⟩ := prof
  obtain ⟨heq,hk,hs,hr,inj,sep,links,len,area,tri,disj,hNM,cover,euler⟩ := data
  have cover' : ∀ v, ∃ x y, (v,x,y)∈F∨(x,y,v)∈F∨(y,v,x)∈F := by
    intro v
    obtain ⟨⟨x,y,z⟩,ht,e⟩ := cover v
    rcases e with rfl|rfl|rfl
    · exact ⟨y,z,Or.inl ht⟩
    · exact ⟨z,x,Or.inr (Or.inr ht)⟩
    · exact ⟨x,y,Or.inr (Or.inl ht)⟩
  have hb := budget k n s q c r o u F ⟨hk,hs,hr,inj,sep,links,len,area,tri,disj,hNM,cover',euler⟩ penalty
  obtain ⟨V,B,t,r',f,i,E,P,a,inj',deg,out,sum0,h1,h2,h3,h4,h5,h6,h7,faces,-,walls⟩ :=
    surface k n s (s*k) q c r o u F ⟨rfl,hk,hs,hr,inj,sep,links,tri,disj,hNM,cover,euler⟩
  have two : (1 : ZMod (s*k)) + 1 ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod (s*k)) = 0 := by rw [← h]; norm_num
    have h9 : 9 ≤ s*k := Nat.mul_le_mul (show 3 ≤ s by omega) hk
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    omega
  have hf : ∀ d, t (r' (r' d)) = t d := fun d => by rw [(h1 d).1]
  have face : ∀ x y z, (x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F →
      ∃ d, t d = i x ∧ t (f d) = i y ∧ t (f (f d)) = i z := by
    rintro x y z (h|h|h)
    · exact faces _ h
    · obtain ⟨d,d1,d2,d3⟩ := faces _ h
      exact ⟨f (f d),d3,by rw [(h1 d).2.1]; exact d1,by rw [(h1 d).2.1]; exact d2⟩
    · obtain ⟨d,d1,d2,d3⟩ := faces _ h
      exact ⟨f d,d2,d3,by rw [(h1 d).2.1]; exact d1⟩
  have side : ∀ x y, 0 < N x y → ∃ d, t d = i x ∧ t (r' d) = i y := by
    intro x y h
    obtain ⟨⟨p,p',p''⟩,hp⟩ := card_pos.mp h
    obtain ⟨hF,hm⟩ := mem_filter.mp hp
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    have key : ∃ z, (x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F := by
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [⟨_,Or.inl hF⟩,⟨_,Or.inr (Or.inr hF)⟩,⟨_,Or.inr (Or.inl hF)⟩]
    obtain ⟨z,hz⟩ := key
    obtain ⟨d,d1,d2,-⟩ := face x y z hz
    exact ⟨d,d1,((h1 d).2.2.1).symm.trans d2⟩
  have link : ∀ m, ∃ d, t d = i (c m) ∧ t (r' d) = i (c (m+1)) := by
    intro m
    by_cases p : 0 < N (c m) (c (m+1))
    · exact side _ _ p
    by_cases p' : 0 < N (c (m+1)) (c m)
    · obtain ⟨d,d1,d2⟩ := side _ _ p'
      exact ⟨r' d,d2,(hf d).trans d1⟩
    exfalso
    have hh : N (c m) (c (m+1)) + M (c (m+1)) (c m) = N (c (m+1)) (c m) + M (c m) (c (m+1)) := (hNM _ _).2
    have pos : 0 < M (c m) (c (m+1)) := card_pos.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    have pos' : 0 < M (c (m+1)) (c m) := by omega
    obtain ⟨m',hm⟩ := card_pos.mp pos'
    obtain ⟨-,e1,e2⟩ := mem_filter.mp hm
    have e1 := inj e1
    have e2 := inj e2
    rw [← e1, add_assoc] at e2
    exact two (left_eq_add.mp e2)
  have imag : ∀ v, v ∉ univ.image i ↔ v ∉ Set.range i := fun v => by simp
  have tot : ∀ {A : Type} [AddCommMonoid A] (g : V → A), ∑ v ∈ univ.image i, g v = ∑ x, g (i x) :=
    fun g => sum_image fun x _ y _ h => inj' h
  have edge : ∀ x y, 0 < N x y + N y x → ∃ d, t d = i x ∧ t (r' d) = i y := by
    intro x y h
    by_cases p : 0 < N x y
    · exact side _ _ p
    · obtain ⟨d,d1,d2⟩ := side y x (by omega)
      exact ⟨r' d,d2,(hf d).trans d1⟩
  have top : ∀ L : List (Fin n), L.Nodup → ∑ x ∈ L.toFinset, (w x - 6) = 4 → ∀ v, 6 < {d | t d = v}.ncard → v ∈ L.map i := by
    intro L nd hL v hv
    by_cases hr : v ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hr
      by_contra no
      have hx : x ∉ L.toFinset := fun h => no (List.mem_map_of_mem (List.mem_toFinset.mp h))
      have le := sum_le_sum_of_subset (f := fun x => w x - 6) (subset_univ (insert x L.toFinset))
      rw [sum_insert hx, hL] at le
      have h4 : ∑ x, (w x - 6) = 4 := heq
      have h5 : {d | t d = i x}.ncard = w x := (deg x).2
      try dsimp only at le
      omega
    · have h6 : {d | t d = v}.ncard = 6 := out v hr
      omega
  have ab' : a0 ≠ b0 := fun h => by rw [h, hb0] at ha; omega
  have ad' : a0 ≠ d0 := fun h => by rw [h, hd] at ha; omega
  have s3 : ∑ x ∈ [a0,b0,d0].toFinset, (w x - 6) = 4 := by
    rw [List.sum_toFinset _ (by simp [ab',ad',ne])]
    simp [ha,hb0,hd]
  have nd0 : [a0,b0,d0].Nodup := by simp [ab',ad',ne]
  refine none ⟨V,B,t,r',f,univ.image i,E,P,a,i a0,i b0,i d0,(deg a0).2.trans ha,(deg b0).2.trans hb0,(deg d0).2.trans hd,fun h => ne (inj' h),edge _ _ ab,edge _ _ ad,top _ nd0 s3,
    fun v => ⟨?_,fun hv => out v ((imag v).mp hv)⟩,?_,h1,h2,h3,h4,h5,h6,h7,?_⟩
  · by_cases hv : v ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hv
      exact (deg x).1.trans_eq (deg x).2.symm
    · exact le_of_le_of_eq (by norm_num) (out v hv).symm
  · rw [tot, sum_congr rfl fun x _ => congrArg (fun y : ℕ => (y : ℤ) - 6) (deg x).2, sum_sub_distrib,
      ← Nat.cast_sum, show ∑ x, w x = 6*n from sum0]
    simp [mul_comm]
  · intro g G sym q1 q2 q3
    let K : Finset (Fin n × Fin n) := univ.filter fun p => ∃ d ∈ G, t d = i p.1 ∧ t (r' d) = i p.2
    have hK : #K ≤ #G := by
      have sub : K.image (fun p => (i p.1, i p.2)) ⊆ G.image fun d => (t d, t (r' d)) := by
        intro p hp
        obtain ⟨p',hp',rfl⟩ := mem_image.mp hp
        obtain ⟨d,hd,d1,d2⟩ := (mem_filter.mp hp').2
        exact mem_image.mpr ⟨d,hd,by rw [d1,d2]⟩
      rw [← card_image_of_injective K (f := fun p => (i p.1, i p.2))
        fun p p' h => Prod.ext (inj' (congrArg Prod.fst h)) (inj' (congrArg Prod.snd h))]
      exact (card_le_card sub).trans card_image_le
    have fin := hb (fun x => g (i x)) K ?_ ?_ ?_ ?_
    · rw [tot]
      refine lt_of_eq_of_lt ?_ (fin.trans_le ?_)
      · refine congrArg (60 * ·) (sum_congr rfl fun x _ => ?_)
        exact congrArg (fun y : ℕ => g (i x) * ((y : ℝ) - 6)) (deg x).2
      · have : (#K : ℝ) ≤ #G := by exact_mod_cast hK
        linarith
    · intro x y hp
      obtain ⟨d,hd,d1,d2⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _,r' d,sym d hd,d2,(hf d).trans d1⟩
    · intro x y z h
      obtain ⟨d,d1,d2,d3⟩ := face x y z h
      have := q1 d
      dsimp only at this
      rw [← (h1 d).2.2.1, d1, d2, d3] at this
      exact this
    · intro x y z z' h h' hp
      obtain ⟨d,d1,d2,d3⟩ := face x y z h
      obtain ⟨b,b1,b2,b3⟩ := face y x z' h'
      have e2 : t (r' d) = i y := (h1 d).2.2.1.symm.trans d2
      have eb : r' d = b := (h2 (r' d) b (e2.trans b1.symm)).1
        (((hf d).trans d1).trans ((h1 b).2.2.1.symm.trans b2).symm)
      have hd : d ∉ G := fun hd => hp (mem_filter.mpr ⟨mem_univ _,d,hd,d1,e2⟩)
      have := q2 d hd
      dsimp only at this
      rw [e2, d1, d3, eb, b3] at this
      exact this
    · intro m
      obtain ⟨d,d1,d2⟩ := link m
      refine ⟨?_,fun hu => ?_⟩
      · have e1 := (q3 d).1
        have e2 := (q3 (r' d)).1
        rw [hf, d1, d2] at e2
        rw [d1, d2] at e1
        exact abs_le.mpr ⟨by linarith, e1⟩
      · obtain ⟨b,b1,b2,b3⟩ := walls m hu
        have := (q3 b).2
        rw [b1, b2, b3] at this
        exact this

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
